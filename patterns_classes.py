from collections import defaultdict, Counter
deep = defaultdict(list)
for line in open("fastdepth/out_4e8.txt"):
    p, d = map(int, line.split()[:2])
    if p > 1000: deep[d].append(p)
for q in (13, 17):
    print(f"=== q = {q}: residue distribution of p mod {q} (expected uniform 1/{q-1} = {1/(q-1):.3f})")
    for a, b in [(1, 1), (2, 3), (4, 6), (7, 9)]:
        ps = [p for d in range(a, b+1) for p in deep[d]]
        c = Counter(p % q for p in ps if p % q)
        n = sum(c.values())
        dep = sorted(res for res in range(1, q) if c[res] / n < 0.4 / (q-1))
        # mechanism M2: q | x_t  <=>  p = -(4t+3) mod q, for t < a (all primes in group have depth >= a)
        m2 = sorted({(-(4*t+3)) % q for t in range(a)})
        qr = {pow(x, 2, q) for x in range(1, q)}
        print(f"  depth [{a},{b}]: depleted residues (<40% of uniform): {dep}")
        print(f"      M2 prediction  -(4t+3) mod {q}, t<{a}: {m2};   QR mod {q}: {sorted(qr)}")
