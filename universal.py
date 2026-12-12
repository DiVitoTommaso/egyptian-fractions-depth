"""Universal hard-class table.  By Theorem 3.1 the class c = -r (mod k) is easy iff no configuration
(s, m mod 2r) fails, and config_fails depends on k only through k mod 2r.  So for each shift r the set
H(r) of residues k mod 2r (with gcd(k, r) = 1) making the class -r hard is a finite table valid for
every k > r.   Usage: python universal.py RMAX KMIN KMAX   (prints H(r), then predicted hard classes)"""
import sys, math, json
sys.argv, ARGS = ["predictor.py", "4"], sys.argv[1:]
from predictor import config_fails, s_values

RMAX, KMIN, KMAX = map(int, ARGS)


def hard_residues(r, maxs=10 ** 5):
    H = []
    for kk in range(2 * r):
        if math.gcd(kk, r) != 1:
            continue
        k = kk + 2 * r * 3          # any representative k > r with this residue
        bad = False
        for s in s_values(r, maxs):
            for m in range(1, 2 * r + 1):
                if math.gcd(m, 2 * r) == 1 and config_fails(k, r, s, m):
                    bad = True
                    break
            if bad:
                break
        if bad:
            H.append(kk)
    return H


H = {r: hard_residues(r) for r in range(1, RMAX + 1)}
for r in range(1, RMAX + 1):
    units = [kk for kk in range(2 * r) if math.gcd(kk, r) == 1]
    print(f"r={r:2d}: class -r mod k is HARD iff k mod {2*r} in {H[r]}   ({len(H[r])}/{len(units)})")
pred = {}
for k in range(KMIN, KMAX + 1):
    pred[k] = sorted((-r) % k for r in range(1, k) if math.gcd(r, k) == 1 and (k % (2 * r)) in H[r]) \
        if k - 1 <= RMAX else None
json.dump({str(k): v for k, v in pred.items()}, open("universal_pred.json", "w"))
json.dump({str(r): v for r, v in H.items()}, open("universal_H.json", "w"))
print("predictions written for k =", KMIN, "...", KMAX)
