"""Symbolic certificate table for k = 5, primes p = 1 (mod 5), classes P mod M.
Depth t: r = 4 + 5 t, x = (p + r)/5.  Divisor templates of p*x whose residue mod r is fixed by P:
  ('1',)        -> 1
  ('p',)        -> p
  ('x',)        -> x            (needs 5 r | M)
  ('d', d)      -> d, if d | x  (needs 5 d | M and P + r = 0 mod 5 d)
  ('dp', d)     -> d p
Entry: (P, t, u, v) with r | u + v.  Output: entries + uncovered classes."""
import sys, math
k = 5
M = int(sys.argv[1]); T = int(sys.argv[2])
small = [d for d in range(2, 200) if M % (5 * d) == 0 and all(d % q for q in (5,))]
def templates(P, t):
    r = 4 + 5 * t
    out = [(('1',), 1 % r), (('p',), P % r)]
    if M % (5 * r) == 0:
        out.append(((('x',)), ((P % (5 * r) + r) // 5) % r))
    for d in small:
        if (P + r) % (5 * d) == 0:
            out.append((('d', d), d % r)); out.append((('dp', d), d * P % r))
    return r, out
entries, unc = [], []
for P in range(1, M, 5):
    if math.gcd(P, M) != 1: continue
    found = None
    for t in range(T + 1):
        r = 4 + 5 * t
        if M % r: continue
        r, tm = templates(P, t)
        for a, ra in tm:
            for b, rb in tm:
                if (ra + rb) % r == 0: found = (P, t, a, b); break
            if found: break
        if found: break
    (entries if found else unc).append(found or P)
print(f"M={M} T={T}: classes P=1 mod 5 coprime to M: {len(entries)+len(unc)}, covered {len(entries)}, uncovered {len(unc)} ({100*len(unc)/(len(entries)+len(unc)):.2f}%)")
import pickle; pickle.dump((M, T, entries, unc), open(f"table5_M{M}_T{T}.pkl", "wb"))
