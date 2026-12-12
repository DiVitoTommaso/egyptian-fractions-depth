from collections import defaultdict
deep = defaultdict(list)
for line in open("fastdepth/out_4e8.txt"):
    p, d = map(int, line.split()[:2])
    if p > 1000: deep[d].append(p)
Q = [q for q in range(11, 72) if all(q % d for d in range(2, int(q**.5)+1))]
def fr(ps, q):
    ps = [p for p in ps if p % q]
    return (sum(1 for p in ps if pow(p, (q-1)//2, q) != 1) / len(ps), len(ps)) if ps else (float('nan'), 0)
print("   q  q%4  t_q   before: depth in [t_q-2, t_q]     after: depth in [t_q+1, t_q+3]")
for q in Q:
    t = next(t for t in range(q) if (4*t+3) % q == 0)
    if t + 3 > 26: continue
    b = [p for d in range(max(1, t-2), t+1) for p in deep[d]]
    a = [p for d in range(t+1, t+4) for p in deep[d]]
    fb, nb = fr(b, q); fa, na = fr(a, q)
    print(f"{q:4d}  {q%4:3d} {t:4d}     non-res {fb:.3f} (n={nb:6d})          non-res {fa:.3f} (n={na:6d})")
