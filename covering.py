"""Covering lemma prediction.
For prime p with p = c (mod k), r = (-p) mod k (1<=r<k), x = (p+r)/k.
Then k/p = 1/x + r/(p x).  Rav: r/(px) = 1/y+1/z if some u,v | px have r | u+v.
Use only the 'coarse' divisors {1, p, x, px} and, when x is forced even, {2, 2p} as well.
Class c is PROVABLY depth-0 if the coarse test succeeds for every residue of p mod 2*k*r
(coprime to 2kr, lying in class c).  Compare with the classes observed to contain depth>=1 primes."""
import math
from collections import Counter
def coarse_ok(k, c):
    r = (-c) % k
    if r == 0: return None
    L = 2 * k * r
    for P in range(L):
        if P % k != c or math.gcd(P, L) != 1: continue
        x = (P + r) // k if (P + r) % k == 0 else None
        # x mod 2r is determined by P mod 2kr
        xr = ((P + r) // k) % (2 * r)
        D = [1, P % r, xr % r, (P * xr) % r]
        if xr % 2 == 0: D += [2 % r, (2 * P) % r]
        if not any((u + v) % r == 0 for u in D for v in D): return False
    return True
for k in [5, 7, 11, 13, 17, 19, 23]:
    pred = sorted(c for c in range(1, k) if coarse_ok(k, c))
    rows = [tuple(map(int, l.split())) for l in open(f"depth_k{k}.txt")]
    seen = sorted(set(p % k for p, t in rows if t >= 1 and p > 3 * k))
    clash = [c for c in pred if c in seen]
    print(f"k={k:2d} provably-easy classes {pred}; classes with depth>=1 primes {seen}; contradictions {clash}")
