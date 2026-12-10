"""Exact 'prime-shape' predictor for depth-0 failure (Conjecture A).

Setting.  k >= 4, prime p > k, r = (-p) mod k in [1,k-1], x = (p+r)/k, so k/p = 1/x + r/(px).
Depth 0 succeeds  <=>  r/(px) = 1/y + 1/z  <=>  (Rav, exact for reduced a/b)
   exist divisors u, v of b with  u + v == 0 (mod a),   where a/b = r/(px) reduced.

Shape.  Let S = primes dividing 2r. Write x = s*m with s the S-part, gcd(m, 2r) = 1.
g = gcd(r, px) = gcd(r, s), a = r/g, b = p*(s/g)*m.  Every divisor of b is d*p^e*t with d | s/g, t | m.
Residues of divisors of m always contain {1, m}.  Hence
   D(prime shape) = { d * p^e * m^f : d | s/g, e,f in {0,1} }  (mod a)
is a SUBSET of the true divisor residues.  So:
  (E)  if D(prime shape) contains u,v with u+v == 0 (mod a), depth 0 succeeds -- unconditionally;
  (H)  otherwise every prime p with m prime fails depth 0, and Dickson's conjecture for the pair of
       linear forms (m, k*s*m - r) gives infinitely many such p.
Configurations: s = prod q^{e_q} (0 <= e_q <= cap_q, cap chosen so powers of q stabilise mod r),
m a unit mod 2r.  Then p = k*s*m - r mod 2r must be a unit mod 2r (p prime, p > 2r).
"""
import math, sys
from functools import lru_cache
from collections import defaultdict

def prime_factors(n):
    f, d = [], 2
    while d * d <= n:
        if n % d == 0:
            f.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: f.append(n)
    return f

def caps(r):
    S = sorted(set(prime_factors(2 * r)))
    out = {}
    for q in S:
        v = 0; t = r
        while t % q == 0: t //= q; v += 1
        # q^j mod (r) eventually periodic; preperiod <= v, period <= r
        out[q] = v + r + 1 if r > 1 else 1
    return out

def divisors_of(n):
    ds = [1]
    for q in prime_factors(n):
        e = 0; t = n
        while t % q == 0: t //= q; e += 1
        ds = [d * q ** i for d in ds for i in range(e + 1)]
    return ds

def config_fails(k, r, s, m):
    """m: residue mod 2r (unit). Return True if prime-shape depth-0 test FAILS, None if invalid."""
    M = 2 * r
    p = (k * s * m - r) % M
    if math.gcd(p, M) != 1:
        return None
    g = math.gcd(r, s)
    a = r // g
    if a == 1:
        return False
    sg = s // g
    D = {(d * pe * mf) % a for d in divisors_of(sg) for pe in (1, p) for mf in (1, m)}
    return not any((-u) % a in D for u in D)

def s_values(r, maxs):
    cp = caps(r)
    vals = [1]
    for q, c in cp.items():
        vals = [v * q ** i for v in vals for i in range(c + 1) if v * q ** i <= maxs]
    return vals

def analyse(k, maxs=10 ** 7):
    """Return {class c: list of failing (s, m mod 2r)} ."""
    res = {}
    for r in range(1, k):
        c = (-r) % k
        bad = []
        for s in s_values(r, maxs):
            for m in range(1, 2 * r + 1):
                if math.gcd(m, 2 * r) != 1: continue
                f = config_fails(k, r, s, m)
                if f: bad.append((s, m))
        res[c] = bad
    return res

def shape_of(k, p):
    """the (s, m mod 2r) configuration of an actual prime."""
    r = (-p) % k
    x = (p + r) // k
    s = 1
    for q in set(prime_factors(2 * r)):
        while x % q == 0: x //= q; s *= q
    return r, s, x % (2 * r)

if __name__ == "__main__":
    ks = [int(t) for t in sys.argv[1].split(",")]
    for k in ks:
        A = analyse(k)
        hard = sorted(c for c, b in A.items() if b)
        try:
            rows = [tuple(map(int, l.split())) for l in open(f"depth_k{k}.txt")]
        except FileNotFoundError:
            print(f"k={k}: predicted hard classes {hard} (no data)"); continue
        pos = [p for p, t in rows if t >= 1 and p > 2 * k]
        seen = sorted(set(p % k for p in pos))
        # theorem check: every positive-depth prime must have a failing configuration
        viol = []
        for p in pos:
            r, s, mm = shape_of(k, p)
            if not config_fails(k, r, s, mm): viol.append(p)
        # converse check, at configuration level (small s only)
        cfg_seen = set()
        for p in pos:
            r, s, mm = shape_of(k, p); cfg_seen.add((p % k, s, mm))
        missing = [(c, s, m) for c, b in A.items() for (s, m) in b if s <= 64 and (c, s, m) not in cfg_seen]
        print(f"k={k:2d} predicted hard {hard}\n      observed     {seen}\n"
              f"      theorem violations: {len(viol)} {viol[:5]}   failing configs (s<=64) never observed: {len(missing)} {missing[:8]}")
