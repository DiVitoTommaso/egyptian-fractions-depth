from collections import defaultdict
Q = [q for q in range(11, 120) if all(q % d for d in range(2, int(q**.5)+1))]
tq = {q: next(t for t in range(q) if (4*t+3) % q == 0) for q in Q}
deep = defaultdict(list)
for line in open("fastdepth/out_4e8.txt"):
    p, d = map(int, line.split()[:2])
    if p > 1000: deep[d].append(p)
def frac_nonres(ps, q):
    ps = [p for p in ps if p % q]
    return sum(1 for p in ps if pow(p, (q-1)//2, q) != 1) / len(ps)
groups = [(1, 1), (2, 3), (4, 6), (7, 9), (10, 12), (13, 30)]
print("   q  t_q |" + "".join(f"  d∈[{a},{b}]" for a, b in groups))
for q in Q:
    row = []
    for a, b in groups:
        ps = [p for d in range(a, b + 1) for p in deep[d]]
        if len(ps) > 60000: ps = ps[::len(ps)//60000]
        f = frac_nonres(ps, q)
        mark = "*" if tq[q] < a else " "      # predicted influenced for all primes in group
        row.append(f"  {f:.3f}{mark}  ")
    print(f"{q:4d} {tq[q]:4d} |" + "".join(row))
print("* = t_q < depth (prediction: fraction of non-residues below 0.5); no * : prediction 0.5")
