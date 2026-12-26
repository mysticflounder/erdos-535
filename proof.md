# Sets without r equal pairwise gcds, r growing with N: an answer to a question of Abbott and Gardner

Label: PROVEN (1 AI referee report, confirmed: referee/0535-proof1.json). This is a variant of Erdős #535 in which r tends
to infinity with N. The original problem has r fixed and is settled elsewhere
(see "Relation to earlier work").

## 1. Statement

Logarithms are natural. For 3 <= r <= N let f_r(N) be the largest size of a set
A ⊂ {1,...,N} with no r distinct elements whose pairwise greatest common
divisors are all equal. Call such a set A *r-good*.

**Theorem.** Let r = r(N) be integers with 3 <= r <= N and
(log r)/(log log log N) → ∞ as N → ∞. Then

    log f_r(N) = (1+o(1)) · log N · log r / (log r + log log N).

**Corollary.** For every fixed a > 0,

    f_{⌊(log N)^a⌋}(N) = N^{a/(1+a)+o(1)}.

### Relation to earlier work

- Abbott and Gardner [AG67, p. 174] ask whether f(n, [log^a n]) = n^{h(a)+o(1)}
  and, if so, to determine h(a). Their f(n,k) is f_k(n) here. Their Theorem 1
  gives, for every ε > 0 and large n,
  n^{a/(1+a)-ε} < f(n, [log^a n]) < n^{(2a+3)/(2a+4)+ε}.
  The Corollary answers yes, with h(a) = a/(1+a). The lower bound is theirs. The
  upper bound combines the sunflower bound of Bell, Chueluecha and Warnke with a
  count of integers with a given number of large prime factors.
- Abbott and Hanson [AH70] lowered the upper bound of [AG67] to
  f(n, [log^a n]) < n^{(a+1)/(a+2)+ε}. This is still larger than n^{a/(1+a)}. It is
  the closest earlier upper bound that we know of. Both papers quote from [E64] the
  sharper result f(n, [n^a]) = (c_a+o(1)) n for 0 < a < 1.
- For fixed r, the limit of (log f_r(N)) (log log N)/log N is known: Plasma AI,
  Lean project `plasma-ai/erdos-535`, Palomar entry PALOMAR-2026-12-19-000192.
  Its README mentions the growing-r regime of [AG67] and states no result for it.
  Lemmas 1 and 2 below (split at a cutoff slightly below log N) are also in that
  work; the split goes back to Erdős [E64].
- We found no earlier answer to the question of [AG67]. The upper bound of the
  Corollary for all a > 0 implies f_r(N) = N^{o(1)} for each fixed r, since
  f_r(N) is nondecreasing in r and a/(1+a) → 0 as a → 0. According to the problem
  page, the best exponent for fixed r before the sunflower bound of Alweiss,
  Lovett, Wu and Zhang (2019) was 1/2 (Abbott and Hanson 1970). So an earlier
  answer would have to date from 2019 or later.

### External results used

An *r-sunflower* is a collection of r distinct sets whose pairwise intersections
are all equal.

- [BCW21, Theorem 1]: there is an absolute constant C0 >= 4 such that every
  family of at least (C0 r log k)^k distinct k-element sets contains an
  r-sunflower, for all integers r, k >= 2.
- Chebyshev: π(x) = O(x/log x), and the n-th prime is p_n <= C1 n log(n+1).
- Mertens: Σ_{p<=x} 1/p = log log x + O(1).

At most r-1 distinct singletons, and at most one empty set, occur in a family
without r-sunflower. So a family of distinct k-sets without r-sunflower has size
at most

    (C0 r log(k+2))^k     for every k >= 0.                              (1)

## 2. Three lemmas

Notation: L = log N, ℓ = log log N, y = L/ℓ². For n >= 1 let v_p(n) be the
exponent of p in n, Ω(n) = Σ_p v_p(n), and S(n) = {(p,i) : 1 <= i <= v_p(n)}.

**Lemma 1.** |S(n)| = Ω(n), the map S is injective, and
S(m) ∩ S(n) = S(gcd(m,n)). So if distinct integers n_1,...,n_r have all pairwise
gcds equal, then S(n_1),...,S(n_r) is an r-sunflower, and conversely.

*Proof.* v_p(gcd(m,n)) = min(v_p(m), v_p(n)). ∎

**Lemma 2.** Let N be large, let 3 <= r <= N and let A ⊂ {1,...,N} be r-good.
There is a set B of integers in [1,N], all of whose prime factors exceed y, such
that B is r-good and log|A| <= log|B| + O(L/ℓ²). The implied constant is
absolute. Every m in B has Ω(m) <= K := L/log y, and K = (1+o(1))L/ℓ.

*Proof.* Write n in A as n = s·m, where all prime factors of s are at most y and
all prime factors of m exceed y. Each exponent in s is at most L/log 2, so the
number of possible s is at most (1+L/log 2)^{π(y)}. Its logarithm is
O(ℓ)·O(y/log y) = O(y) = O(L/ℓ²), because log y = ℓ - 2 log ℓ >= ℓ/2 for large N.
Choose s for which B = {m : sm in A, m has all prime factors > y} is largest.
If m_1,...,m_r in B are distinct with all pairwise gcds equal to d, then
s m_1,...,s m_r are distinct elements of A with all pairwise gcds equal to sd, a
contradiction. So B is r-good. Finally y^{Ω(m)} <= m <= N. ∎

**Lemma 3.** For N large and every k >= 0, the number of m <= N with Ω(m) = k
and all prime factors greater than y is at most
N (y/2)^{-k} exp(O(L/ℓ)), with an absolute implied constant.

*Proof.* Put z = y/2. The number is at most

    Σ_m N/m = N z^{-k} Σ_m z^{Ω(m)}/m <= N z^{-k} Π_{y<p<=N} (1 - z/p)^{-1},

where m runs over the integers that are counted. For p > y we have
0 < z/p < 1/2, and -log(1-x) <= 2x on [0,1/2]. So the logarithm of the product
is at most 2z Σ_{p<=N} 1/p <= y(ℓ+O(1)) = O(L/ℓ). ∎

## 3. Proof of the Theorem

Put ρ = log r. By hypothesis ρ/log ℓ → ∞, so ρ → ∞. Let
E = ρ/(ρ+ℓ). We show log f_r(N)/(E L) → 1. It is enough to find, in each
sequence of N tending to infinity, a subsequence along which this holds. So we
may assume that ρ/ℓ → a in [0,∞] along the sequence considered.

**Lower bound, a < ∞.** Let q = r-1, let 0 < δ < 1 be fixed and
t = ⌊(1-δ)L/(ρ+ℓ)⌋. Then t → ∞. Split the first tq primes into t blocks of q
primes, and take the q^t products of one prime from each block. The largest
product is at most p_{tq}^t, and as t <= L,

    t log p_{tq} <= t (log t + log q + log log(tq+1) + log C1)
                 <= t (ℓ + ρ + O(log(ℓ+ρ))) <= (1-δ)(1+o(1)) L <= L.

If r distinct products had all pairwise gcds equal, then in each block two of
the r products would share their prime, because the block has only r-1 primes.
That prime divides the common gcd, so all r products use it. This holds in each
block, so the products are equal, a contradiction. Hence
log f_r(N) >= t log(r-1) = (1-δ+o(1)) E L. Let δ → 0.

**The case a = ∞.** Here E → 1 and trivially log f_r(N) <= L. The function
f_r(N) is nondecreasing in r: if r distinct integers have all pairwise gcds
equal, so do any r' <= r of them (r' >= 3). For each fixed a' > 0 we have
r >= r' := ⌊(log N)^{a'}⌋ for large N, and the lower bound just proved, applied
to r', gives log f_r(N) >= (a'/(1+a') + o(1)) L. Let a' → ∞.

**Upper bound, a = 0.** Here E = (1+o(1)) ρ/ℓ. Take an extremal A, and B, K from
Lemma 2. By Lemma 1 and (1), using C0 r log(k+2) >= 1 for all k >= 0,

    |B| <= (K+1) (C0 r log(K+2))^K,

so log f_r(N) <= K (ρ + log log(K+2) + O(1)) + O(log L) + O(L/ℓ²). Since
log log(K+2) = O(log ℓ) = o(ρ), ρ → ∞, and K = (1+o(1))L/ℓ, the right side is
(1+o(1)) Lρ/ℓ = (1+o(1)) E L.

**Upper bound, 0 < a < ∞.** Here E → a/(1+a). Take B and K as before. For
0 <= k <= K let B_k = {m in B : Ω(m) = k} and θ = kℓ/L, so θ <= 1+o(1) uniformly
in k. By (1),

    log|B_k| <= k(ρ + log log(k+2) + O(1)) <= θ a L + o(L),

and by Lemma 3, as log(y/2) = ℓ + O(log ℓ),

    log|B_k| <= L - k log(y/2) + O(L/ℓ) <= (1-θ) L + o(L),

both uniformly in k. For θ <= 1/(1+a) the first bound is at most
(a/(1+a))L + o(L); for θ > 1/(1+a) the second one is. Summing over the at most
K+1 values of k and using Lemma 2, log f_r(N) <= (a/(1+a) + o(1)) L. ∎

**Proof of the Corollary.** For r = ⌊(log N)^a⌋ we have log r = (a+o(1))ℓ, so the
hypothesis of the Theorem holds and log r/(log r+ℓ) → a/(1+a). ∎

**Remark.** With the 1960 Erdős-Rado bound k!(r-1)^k in place of (1), the same
argument balances θ(a+1) against 1-θ and gives the exponent (a+1)/(a+2), and
1/2 when r is fixed; these are the exponents of [AH70]. So the logarithmic
sunflower bound is what makes the two exponents meet.

## 4. References

- [AG67] H. L. Abbott, B. Gardner, An extremal problem in number theory, Canad.
  Math. Bull. 10 (1967) 173-177. doi:10.4153/CMB-1967-015-8. Read.
- [AH70] H. L. Abbott, D. Hanson, An extremal problem in number theory, Bull.
  London Math. Soc. 2 (1970) 324-326. doi:10.1112/blms/2.3.324. Read.
- [BCW21] T. Bell, S. Chueluecha, L. Warnke, Note on sunflowers, Discrete Math.
  344 (2021) 112367. Read in the version arXiv:2009.09327v2.
- [E64] P. Erdős, On a problem in elementary number theory and a combinatorial
  problem, Math. Comp. 18 (1964) 644-646. Read:
  https://users.renyi.hu/~p_erdos/1964-10.pdf
