# /// script
# dependencies = ["ortools"]
# ///
"""Referee checks for proof.md (#535, r growing with N). Independent of check_small_cases.py."""
import math, random
from itertools import combinations, product
from ortools.sat.python import cp_model

gcd = math.gcd


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\0\0"
    for i in range(2, int(n**0.5) + 1):
        if s[i]:
            s[i * i :: i] = bytes(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if s[i]]


def fac(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def S(n):
    return frozenset((p, i) for p, e in fac(n).items() for i in range(1, e + 1))


# Lemma 1: identity on all pairs, and the two directions on random r-tuples
assert all(S(a) & S(b) == S(gcd(a, b)) for a in range(1, 301) for b in range(1, 301))
assert len({S(a) for a in range(1, 5001)}) == 5000
random.seed(1)
hits = 0
for _ in range(200000):
    r = random.choice([3, 4, 5])
    T = random.sample(range(1, 61), r)
    g = len({gcd(a, b) for a, b in combinations(T, 2)}) == 1
    s = len({S(a) & S(b) for a, b in combinations(T, 2)}) == 1
    assert g == s
    hits += g
print("Lemma 1 ok; equal-gcd tuples seen:", hits)


def f_exact(N, r):
    """largest r-good subset of [1,N], every equal-gcd r-set listed as a clause"""
    m = cp_model.CpModel()
    x = [None] + [m.NewBoolVar(str(i)) for i in range(1, N + 1)]
    for d in range(1, N + 1):
        M = N // d
        # cliques of size r in the coprimality graph on 1..M, scaled by d
        def rec(c, start):
            if len(c) == r:
                m.AddBoolOr([x[d * i].Not() for i in c])
                return
            for i in range(start, M + 1):
                if all(gcd(i, j) == 1 for j in c):
                    rec(c + [i], i + 1)
        rec([], 1)
    m.Maximize(sum(x[1:]))
    s = cp_model.CpSolver()
    s.parameters.num_workers = 1
    s.parameters.max_time_in_seconds = 120
    st = s.Solve(m)
    A = [i for i in range(1, N + 1) if s.Value(x[i])]
    return len(A), st == cp_model.OPTIMAL, A


def brute(N, r):
    best = 0
    for mask in range(1 << N):
        c = bin(mask).count("1")
        if c <= best:
            continue
        A = [i + 1 for i in range(N) if mask >> i & 1]
        if not any(len({gcd(a, b) for a, b in combinations(T, 2)}) == 1 for T in combinations(A, r)):
            best = c
    return best


for N in (8, 11, 13):
    for r in (3, 4):
        assert brute(N, r) == f_exact(N, r)[0]
print("exact solver agrees with brute force for N=8,11,13, r=3,4")

tab = {}
for r in (3, 4, 5, 6):
    row = []
    for N in (12, 16, 20, 24, 28, 32, 36):
        v, opt, A = f_exact(N, r)
        assert opt
        tab[N, r] = v
        row.append((N, v))
    print("f_%d:" % r, row)
assert all(tab[N, r] <= tab[N, r + 1] for N in (12, 16, 20, 24, 28, 32, 36) for r in (3, 4, 5))
print("monotone in r ok")

# block construction: r-good, and largest product <= p_{tq}^t
P = primes_upto(2000)
for r, t in ((3, 4), (3, 5), (4, 3), (5, 2), (6, 2), (7, 2)):
    q = r - 1
    A = [math.prod(c) for c in product(*[P[i * q : (i + 1) * q] for i in range(t)])]
    assert len(set(A)) == q**t and max(A) <= P[t * q - 1] ** t
    # exhaustive search for an equal-gcd r-subset by extending cliques of constant gcd
    bad = False
    for a, b in combinations(A, 2):
        d = gcd(a, b)
        def ext(c, cand):
            if len(c) == r:
                return True
            return any(ext(c + [e], [f for f in cand if f > e and gcd(e, f) == d]) for e in cand)
        if ext([a, b], [c for c in A if c > max(a, b) and gcd(a, c) == d and gcd(b, c) == d]):
            bad = True
    assert not bad, (r, t)
    # one more prime in each block makes the construction fail
    A2 = [math.prod(P[i * r + j] for i in range(t)) for j in range(r)]
    assert len({gcd(a, b) for a, b in combinations(A2, 2)}) == 1
print("block construction ok, and it fails with r primes per block")

# Lemma 3 at the finite level: count <= N z^-k prod (1-z/p)^-1 and log prod <= y sum 1/p
N = 10**6
om = [0] * (N + 1)
lpf = [0] * (N + 1)
PN = primes_upto(N)
for p in PN:
    for m in range(p, N + 1, p):
        if lpf[m] == 0:
            lpf[m] = p
        k = m
        while k % p == 0:
            k //= p
            om[m] += 1
for y in (2.5, 4.0, 7.3, 13.8, 40.0):
    z = y / 2
    lp = -sum(math.log1p(-z / p) for p in PN if p > y)
    assert lp <= y * sum(1 / p for p in PN if p > y)
    cnt = {}
    for m in range(1, N + 1):
        if m == 1 or lpf[m] > y:
            cnt[om[m]] = cnt.get(om[m], 0) + 1
    for k, c in cnt.items():
        assert math.log(c) <= math.log(N) - k * math.log(z) + lp
        assert k <= math.log(N) / math.log(y)
print("Lemma 3 ok for N=10^6")

# the chain of inequalities in Section 3 at l = log log N (values are log f / L)
# implied constants: C0 = 1000, Mertens O(1) = 5, C1 = 2
print("   a        l       lower     upper    a/(1+a)")
for a in (0.0, 0.05, 0.5, 1.0, 3.0):
    for l in (1e2, 1e3, 1e4, 1e6, 1e8):
        rho = a * l if a else math.log(l) ** 2  # a = 0 row: rho/log l -> infinity, rho/l -> 0
        ll = math.log(l)
        logy = l - 2 * ll
        K = 1 / logy  # in units of L
        small = 3 / l**2 * (l + 1)/logy  # small-prime part with pi(y) <= 3 y/log y
        # theta grid in units k = kappa*L, 0<=kappa<=K; loglog(k+2) <= log(l+1)
        up = 0
        s1 = rho + math.log(l + 1) + math.log(1000)
        cross = (1 + (l + 5) / l**2) / (s1 + logy - math.log(2))  # b1 = b2 here
        for kap in [K * i / 2000 for i in range(2001)] + [min(cross, K)]:
            b1 = kap * (rho + math.log(l + 1) + math.log(1000))
            b2 = 1 - kap * (logy - math.log(2)) + (l + 5) / l**2
            up = max(up, min(b1, b2))
        up += small
        tL = 1 / (l + rho + math.log(l + rho + 5) + math.log(2) + 1)
        low = tL * rho
        E = rho / (rho + l)
        assert low <= E * 1.0000001 and low <= up
        print(f"{a:5} {l:9.0e} {low/E:9.5f} {up/E:9.5f} {E:9.5f}   (first two divided by E)")
