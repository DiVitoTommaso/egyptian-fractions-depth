"""Lean certificates for every n <= N in the six square classes mod 840 (n >= 2), plus the final
theorem  ESBig.es_le_N : ∀ n, 2 ≤ n → n ≤ N → EgRep 4 n  (via Egypt.es_upto + mordell_sharp)."""
import sys
N, chunk = int(sys.argv[1]), int(sys.argv[2])
sys.argv = [sys.argv[0], str(N + 10), "4"]
import solver  # sieve up to N, loaded before gencerts can override argv
from gencerts import rep
S = [1, 121, 169, 289, 361, 529]
out = ["import Egyptlean.Reduce\n\nset_option maxRecDepth 200000\n\n",
       f"/-! Erdős–Straus for all 2 ≤ n ≤ {N}: certificates for the square classes mod 840. -/\n\n",
       "namespace ESBig\nopen Egypt\n\n"]
cls_thms = []
total = 0
for c in S:
    j0 = 1 if c == 1 else 0
    js = list(range(j0, (N - c) // 840 + 1))
    chunks = []
    for i in range(0, len(js), chunk):
        part = js[i:i + chunk]
        base = c + 840 * part[0]
        certs = [rep(4, c + 840 * j) for j in part]
        total += len(certs)
        nm = f"c{c}_{i // chunk}"
        body = ", ".join(f"({x},{y},{z})" for x, y, z in certs)
        out.append(f"def {nm} : List (ℕ × ℕ × ℕ) := [{body}]\n")
        out.append(f"theorem {nm}_ok : okAP 4 840 {base} {nm} = true := by decide +kernel\n")
        out.append(f"theorem {nm}_len : {nm}.length = {len(part)} := by decide +kernel\n\n")
        chunks.append((nm, part[0], len(part), base))
    t = [f"theorem cls_{c} : ∀ n, 2 ≤ n → n ≤ {N} → n % 840 = {c} → EgRep 4 n := by\n",
         "  intro n h2 hN hc\n",
         f"  obtain ⟨j, rfl⟩ : ∃ j, n = {c} + 840 * j := ⟨n / 840, by omega⟩\n"]
    for q, (nm, s0, ln, base) in enumerate(chunks):
        t.append(f"  by_cases h{q} : j < {s0 + ln}\n")
        t.append(f"  · have := rep_of_okAP 4 840 {base} {nm} {nm}_ok (j - {s0}) (by rw [{nm}_len]; omega)\n")
        t.append(f"    rwa [show {base} + 840 * (j - {s0}) = {c} + 840 * j by omega] at this\n")
    t.append("  omega\n\n")
    out.extend(t)
    cls_thms.append(c)
out.append(f"/-- **Erdős–Straus holds for every 2 ≤ n ≤ {N}** (kernel-checked). -/\n")
out.append(f"theorem es_le_N : ∀ n, 2 ≤ n → n ≤ {N} → EgRep 4 n :=\n")
out.append(f"  es_upto {N} (fun n h2 hN hs => by\n    rcases hs with h | h | h | h | h | h\n")
for c in S:
    out.append(f"    · exact cls_{c} n h2 hN h\n")
out.append("    )\n\nend ESBig\n")
open("egyptlean/Egyptlean/ESBig.lean", "w", encoding="utf-8").write("".join(out))
print("certificates:", total)
