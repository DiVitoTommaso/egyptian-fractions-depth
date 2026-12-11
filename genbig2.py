"""Certificates for every 2 <= n <= N in the exceptional classes E of a sharp table Tab{k}_{M},
and the final Lean theorem  {name}.rep_le_N : ∀ n, 2 ≤ n → n ≤ N → EgRep k n.
Usage: python genbig2.py k M N chunk  (Tab{k}_{M}.lean must exist; small primes p | M get explicit reps)"""
import sys, math, re
k, M, N, chunk = map(int, sys.argv[1:5])
tabname = f"Tab{k}_{M}"
src = open(f"egyptlean/Egyptlean/{tabname}.lean", encoding="utf-8").read()
E = eval(re.search(r"def E : List ℕ := (\[.*?\])", src).group(1))

SP = [p for p in range(2, 40000) if all(p % q for q in range(2, int(p ** .5) + 1))]
def fac(n):
    f = {}
    for p in SP:
        if p * p > n: break
        while n % p == 0: f[p] = f.get(p, 0) + 1; n //= p
    if n > 1: f[n] = f.get(n, 0) + 1
    return f
def divisors(f):
    ds = [1]
    for p, e in f.items():
        ds = [d * p ** i for d in ds for i in range(e + 1)]
    return ds
def rep(n):
    if n <= 3 * k:
        for x in range(1, 4 * n + 1):
            for y in range(x, 8 * n * n + 1):
                num = k * x * y - n * (x + y)
                if num > 0 and (n * x * y) % num == 0:
                    return (x, y, n * x * y // num)
        raise ValueError(n)
    fn = fac(n)
    for x in range(n // k + 1, 3 * n // k + 2):
        num, den = k * x - n, n * x
        g = math.gcd(num, den); a, b = num // g, den // g
        if a == 1: return (x, b + 1, b * (b + 1))
        f = dict(fn)
        for p, e in fac(x).items(): f[p] = f.get(p, 0) + e
        for p in list(f):
            while g % p == 0 and f[p] > 0: g //= p; f[p] -= 1
        D = divisors({p: e for p, e in f.items() if e})
        res = {}
        for d in D: res.setdefault(d % a, d)
        for u in D:
            v = res.get((-u) % a)
            if v is not None:
                w = (u + v) // a
                return (x, (b // u) * w, (b // v) * w)
    raise ValueError(n)

def small_primes(M):
    return [p for p in SP if M % p == 0]

name = f"Big{k}"
import os
if os.environ.get("BIGNAME"): name = os.environ["BIGNAME"]
out = [f"import Egyptlean.TableReduce\nimport Egyptlean.{tabname}\n\nset_option maxRecDepth 200000\n\n",
       f"/-! {k}/n = 1/x + 1/y + 1/z for all 2 ≤ n ≤ {N}: sharp table mod {M} + certificates for its {len(E)} exceptional classes. -/\n\n",
       f"namespace {name}\nopen Egypt\n\n"]
total = 0
for c in E:
    j0 = 0 if c >= 2 else 1
    js = list(range(j0, (N - c) // M + 1))
    chunks = []
    for i in range(0, len(js), chunk):
        part = js[i:i + chunk]; base = c + M * part[0]
        certs = []
        for j in part:
            n = c + M * j; x, y, z = rep(n)
            assert k * x * y * z == n * (x * y + y * z + z * x) and min(x, y, z) > 0
            certs.append((x, y, z))
        total += len(certs)
        nm = f"c{c}_{i // chunk}"
        out.append(f"def {nm} : List (ℕ × ℕ × ℕ) := [{', '.join(f'({x},{y},{z})' for x, y, z in certs)}]\n")
        out.append(f"theorem {nm}_ok : okAP {k} {M} {base} {nm} = true := by decide +kernel\n")
        out.append(f"theorem {nm}_len : {nm}.length = {len(part)} := by decide +kernel\n\n")
        chunks.append((nm, part[0], len(part), base))
    out.append(f"theorem cls_{c} : ∀ n, 2 ≤ n → n ≤ {N} → n % {M} = {c} → EgRep {k} n := by\n  intro n h2 hN hc\n")
    out.append(f"  obtain ⟨j, rfl⟩ : ∃ j, n = {c} + {M} * j := ⟨n / {M}, by omega⟩\n")
    for q, (nm, s0, ln, base) in enumerate(chunks):
        out.append(f"  by_cases h{q} : j < {s0 + ln}\n")
        out.append(f"  · have := rep_of_okAP {k} {M} {base} {nm} {nm}_ok (j - {s0}) (by rw [{nm}_len]; omega)\n")
        out.append(f"    rwa [show {base} + {M} * (j - {s0}) = {c} + {M} * j by omega] at this\n")
    out.append("  omega\n\n")

sp = small_primes(M)
ODD = False
try: rep(2)
except ValueError: ODD = True; sp = [p for p in sp if p != 2]
fact = {p: e for p, e in fac(M).items()}
prod = " * ".join(f"{p}^{e}" if e > 1 else f"{p}" for p, e in fact.items())
out.append(f"theorem small (p : ℕ) (hp : p.Prime) {'(hp2 : p ≠ 2) ' if ODD else ''}(hc : ¬ Nat.Coprime p {M}) : EgRep {k} p := by\n")
out.append(f"  rw [Nat.Prime.coprime_iff_not_dvd hp, not_not, show ({M} : ℕ) = {prod} by norm_num] at hc\n")
keysp = ([2] + sp) if ODD else sp
out.append(f"  have key : {' ∨ '.join(f'p = {p}' for p in keysp)} := by\n")
# peel factors left to right: ((((a*b)*c)*d)*e)
items = list(fact.items())
def peel(level):
    lines = []
    return lines
out.append("    repeat' rcases (Nat.Prime.dvd_mul hp).1 hc with hc | hc\n")
out.append("    all_goals first\n")
for i, p in enumerate(keysp):
    tail = " ∨ ".join(f"p = {q}" for q in sp)
    out.append(f"      | (have e := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime {p})).1 (hp.dvd_of_dvd_pow hc); omega)\n")
    out.append(f"      | (have e := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime {p})).1 hc; omega)\n")
out.append("  rcases key with " + " | ".join("rfl" for _ in keysp) + "\n")
if ODD: out.append("  · exact absurd rfl hp2\n")
for p in sp:
    x, y, z = rep(p)
    out.append(f"  · exact rep_of_okOne {k} {p} {x} {y} {z} (by decide)\n")
out.append(f"\n/-- **{k}/n is a sum of three unit fractions for every {3 if ODD else 2} ≤ n ≤ {N}** (kernel-checked). -/\n")
lo = 3 if ODD else 2
out.append(f"theorem rep_le_N : ∀ n, {lo} ≤ n → n ≤ {N} → EgRep {k} n :=\n")
if ODD:
    x4, y4, z4 = rep(4)
    out.append(f"  upto_of_table_odd {k} {M} {N} (by norm_num) {tabname}.E {tabname}.L {tabname}.L_ok {tabname}.L_len small\n    (rep_of_okOne {k} 4 {x4} {y4} {z4} (by decide))\n")
else:
    out.append(f"  upto_of_table {k} {M} {N} (by norm_num) {tabname}.E {tabname}.L {tabname}.L_ok {tabname}.L_len small\n")
out.append(f"    (fun n h2 hN hE => by\n      simp only [{tabname}.E, List.mem_cons, List.not_mem_nil, or_false] at hE\n")
out.append("      rcases hE with " + " | ".join("h" for _ in E) + "\n")
for c in E:
    out.append(f"      · exact cls_{c} n h2 hN h\n")
out.append("      )\n\nend " + name + "\n")
open(f"egyptlean/Egyptlean/{name}.lean", "w", encoding="utf-8").write("".join(out))
print("certificates:", total, "exceptional classes:", len(E))
