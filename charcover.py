"""For each k and each predicted-hard class c, look for a failing configuration (s, m0) that admits an
ODD REAL character chi mod a  (chi(-1) = -1)  with  chi(p0) = chi(m0) = chi(q) = 1  for all primes q | s/g.
Such chi exists  <=>  -1 is not in K = < p0, m0, q's, squares >  inside (Z/a)^*.
If it exists, every prime p in the configuration whose m has all prime factors in ker(chi) has depth >= 1,
and a half-dimensional sieve gives infinitely many such p (Theorem 9.2 of the paper)."""
import math, sys
from predictor import analyse, prime_factors

def subgroup(gens, a):
    G = {1}
    frontier = [1]
    gens = [g % a for g in gens]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = x * g % a
            if y not in G:
                G.add(y); frontier.append(y)
    return G

def chi_ok(k, r, s, m0):
    M = 2 * r
    p0 = (k * s * m0 - r) % M
    g = math.gcd(r, s); a = r // g
    if a <= 2: return False
    units = [u for u in range(1, a) if math.gcd(u, a) == 1]
    gens = [p0, m0] + [q for q in prime_factors(s // g)] + [u * u for u in units]
    K = subgroup(gens, a)
    return (a - 1) not in K

ks = [int(t) for t in sys.argv[1].split(",")] if len(sys.argv) > 1 else range(4, 61)
bad_total = 0
for k in ks:
    A = analyse(k, maxs=10 ** 6)
    hard = sorted(c for c, b in A.items() if b)
    covered, uncovered = [], []
    for c in hard:
        r = (-c) % k
        if any(chi_ok(k, r, s, m) for s, m in A[c]): covered.append(c)
        else: uncovered.append(c)
    bad_total += len(uncovered)
    print(f"k={k:2d} hard={len(hard):2d} chi-covered={len(covered):2d} NOT covered={uncovered}")
print("total classes without odd-character configuration:", bad_total)
