"""Closed form of the universal table: class -r mod k (gcd(r,k)=1, r<k) is EASY iff
   k = -1 (mod r),  or  r, k odd and k = -1/2 or -1/4 (mod r).
Checks the rule against the configuration table H(r) (universal_H.json, from universal.py)."""
import json, math
H = {int(r): set(v) for r, v in json.load(open("universal_H.json")).items()}
def easy_rule(r, k):
    if (k + 1) % r == 0: return True
    if r % 2 == 1 and k % 2 == 1:
        if (2 * k + 1) % r == 0 or (4 * k + 1) % r == 0: return True
    return False
bad = 0; tot = 0
for r, hard in H.items():
    for kk in range(2 * r):
        if math.gcd(kk, r) != 1: continue
        tot += 1
        if easy_rule(r, kk) == (kk in hard):
            bad += 1; print("mismatch r=%d k mod %d = %d" % (r, 2 * r, kk))
print(f"rule vs configuration table: {tot} (r, k mod 2r) pairs, {bad} mismatches")
