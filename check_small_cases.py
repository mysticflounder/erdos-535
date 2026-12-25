# /// script
# dependencies=["sympy"]
# ///
from itertools import combinations, product
from math import gcd, log
from sympy import primerange, factorint
def bad(A,r):
    # brute oracle: any r-subset with all pairwise gcds equal?
    return any(len({gcd(a,b) for a,b in combinations(T,2)})==1 for T in combinations(A,r))
def sun(F,r): return any(len({A&B for A,B in combinations(T,2)})==1 for T in combinations(F,r))
F=[frozenset(e) for e in [(0,1),(0,2),(1,2),(3,4),(3,5),(4,5)]]
assert not sun(F,3)
P=list(primerange(2,100))
A=[]
for a,b in product(F,F):
    n=1
    for x in a:n*=P[x]
    for x in b:n*=P[6+x]
    A.append(n)
print("product construction size",len(set(A)),"has equal-gcd triple:",bad(A,3))
print("oracle positive control",bad([2,3,5],3),bad([2,4,8],3),bad([4,2,6],3))
S=lambda n: frozenset((p,i) for p,e in factorint(n).items() for i in range(1,e+1))
c=0
for T in combinations(range(1,41),3):
    c+= bad(T,3)!=sun([S(x) for x in T],3)
print("encoding mismatches",c)
for r in (3,4,5):
    q=r-1; B=[P[i*q:(i+1)*q] for i in range(3 if r<5 else 2)]
    A=[]
    for t in product(*B):
        n=1
        for p in t:n*=p
        A.append(n)
    print("blocks r",r,len(A),bad(A,r))
# rough-count inequality: #{m<=N: Omega=k, all p>y} <= N z^-k prod_{y<p<=N}(1-z/p)^-1
N=200000
for y in (3,5,11):
    z=y/2; pr=1.0
    for p in primerange(y+1,N+1): pr/=1-z/p
    cnt={}
    om=[0]*(N+1); ok=[True]*(N+1)
    for p in primerange(2,N+1):
        q=p
        while q<=N:
            for m in range(q,N+1,q):
                om[m]+=1
                if p<=y: ok[m]=False
            q*=p
    for m in range(1,N+1):
        if ok[m]: cnt[om[m]]=cnt.get(om[m],0)+1
    print("y",y,all(v<=N*z**-k*pr for k,v in cnt.items()),cnt)
