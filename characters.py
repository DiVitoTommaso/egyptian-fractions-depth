"""For each k, look at 'hard' primes (depth >= D) and find quadratic-character conditions
they ALL satisfy: (c*p / q) = +1 for small odd primes q and twists c, plus p mod 8.
If hard primes always satisfy a condition, the easy classes are covered by identities
(Mordell-type phenomenon) and the condition marks the 'obstruction group'."""
import sys
from collections import Counter

D = int(sys.argv[1]) if len(sys.argv) > 1 else 2
KS = range(4, 14)

def leg(a, q):
    a %= q
    if a == 0: return 0
    return 1 if pow(a, (q - 1) // 2, q) == 1 else -1

for k in KS:
    hard = [int(l.split()[0]) for l in open(f"depth_k{k}.txt") if int(l.split()[1]) >= D and int(l.split()[0]) > 200]
    if not hard: continue
    conds = []
    for q in [3, 5, 7, 11, 13]:
        for c in [1, -1, 2, -2, k, -k]:
            vals = Counter(leg(c * p, q) for p in hard if p % q)
            if vals and set(vals) == {1}:
                conds.append(f"({c}p/{q})=1")
                break
    m8 = sorted(Counter(p % 8 for p in hard))
    mk = sorted(Counter(p % k for p in hard))
    print(f"k={k:2d} #hard={len(hard):4d} p mod 8 in {m8}; p mod k in {mk}; always: {', '.join(conds) or '-'}")
