"""Automatic search for 'sharp Mordell' theorems: residue classes of p mod M for which a
representation k/p = 1/x_t + 1/y + 1/z with t <= T is FORCED by congruences alone.

For depth t:  r_t = r0 + k t  (r0 = -p mod k),  x_t = (p + r_t)/k.
Known divisors of p*x_t: 1, p, x_t, and every small prime power q^e | x_t whose divisibility is
determined by p mod M; also x_t / q^e.  Their residues mod r_t are determined by p mod M when
r_t * (q-part) | M/k.  A class is covered if two known divisors u, v satisfy r_t | u + v
(Rav, sufficiency: no reduction needed).
"""
import sys, math
from itertools import product

def covered(k, P, M, T, smallq):
    r0 = (-P) % k
    if r0 == 0: return True
    Mk = M // k
    for t in range(T + 1):
        r = r0 + k * t
        if Mk % r: continue                      # cannot read x_t mod r
        X = ((P + r) // k) % Mk if (P + r) % k == 0 else None
        if X is None: continue
        # known divisors: list of residues mod r (integers mod Mk, then reduce)
        divs = [1, P % r, X % r]
        for q in smallq:
            if X % q: continue
            # largest e with q^e | X known mod Mk
            e = 0; qe = 1
            while Mk % (qe * q) == 0 and X % (qe * q) == 0:
                qe *= q; e += 1
            for j in range(1, e + 1):
                d = q ** j
                divs.append(d % r)
                if Mk % (d * r) == 0:            # x_t / d mod r is determined
                    xd = (X // d) % r if X % d == 0 else None
                    # X is known mod Mk; (X/d) mod r is determined when d*r | Mk
                    xd = ((X % (d * r)) // d) % r
                    divs.append(xd); divs.append(xd * P % r)
                divs.append(d * P % r)
        divs = set(divs)
        if any((r - u) % r in divs for u in divs):
            return True
    return False

if __name__ == "__main__":
    k = int(sys.argv[1]); M = int(sys.argv[2]); T = int(sys.argv[3])
    smallq = [q for q in [2, 3, 5, 7, 11, 13, 17, 19] if M % q == 0]
    hard = []
    tot = 0
    for P in range(1, M):
        if math.gcd(P, M) != 1: continue
        tot += 1
        if not covered(k, P, M, T, smallq): hard.append(P)
    print(f"k={k} M={M} T={T}: {len(hard)} of {tot} unit classes NOT covered by forced certificates")
    print("first uncovered classes:", hard[:24])
    open(f"forced_k{k}_M{M}_T{T}.txt", "w").write("\n".join(map(str, hard)))
