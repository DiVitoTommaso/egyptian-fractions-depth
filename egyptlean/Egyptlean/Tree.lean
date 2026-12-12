import Egyptlean.Table

/-!
# Covering trees: tables refined to arbitrary depth

A node sits at a residue class c mod M (with c < M).  It is either
* `ent r a b`: a table entry (shift r, templates a, b) covering the whole class,
* `nc`: the class is not coprime to M,
* `ex`: an allowed exception, a class with L ∣ M and c ≡ 1 (mod L),
* `spl Q ks`: the class is split into c + M i mod M Q (i < Q), child i being `ks[i]`.

Every modulus must divide a fixed bound B, so that n coprime to B is coprime to every modulus.
`tree_sound`: if the root (class 0 mod 1) checks, then k/n is a sum of three unit fractions for
every n coprime to B with n mod L ≠ 1.
-/

namespace Egypt

inductive CT where
  | ent (r : ℕ) (a b : Tm)
  | nc
  | ex
  | spl (Q : ℕ) (ks : List CT)

mutual
def chkT (k L B : ℕ) : ℕ → ℕ → CT → Bool
  | c, M, .ent r a b => okEntry k M c r a b
  | c, M, .nc => Nat.gcd c M != 1
  | c, M, .ex => M % L == 0 && c % L == 1
  | c, M, .spl Q ks => 0 < Q && B % (M * Q) == 0 && ks.length == Q && chkTL k L B c M (M * Q) ks

def chkTL (k L B : ℕ) : ℕ → ℕ → ℕ → List CT → Bool
  | _, _, _, [] => true
  | c, M, M', t :: ts => chkT k L B c M' t && chkTL k L B (c + M) M M' ts
end

mutual
theorem chkT_sound (k L B : ℕ) : ∀ (t : CT) (c M n : ℕ), chkT k L B c M t = true → c < M →
    B % M = 0 → Nat.Coprime n B → n % M = c → n % L ≠ 1 → EgRep k n
  | .ent r a b, c, M, n, h, _, _, _, hn, _ => by
    have := okEntry_sound k M c r a b h (n / M)
    rwa [← hn, Nat.mod_add_div] at this
  | .nc, c, M, n, h, _, hB, hc, hn, _ => by
    simp only [chkT, bne_iff_ne, ne_eq] at h
    exfalso; apply h
    have hM : M ∣ B := Nat.dvd_of_mod_eq_zero hB
    have h1 : Nat.Coprime n M := Nat.Coprime.coprime_dvd_right hM hc
    rw [← hn, ← Nat.gcd_rec]
    exact h1.symm
  | .ex, c, M, n, h, _, _, _, hn, hL => by
    simp only [chkT, Bool.and_eq_true, beq_iff_eq] at h
    exfalso; apply hL
    rw [← Nat.mod_mod_of_dvd n (Nat.dvd_of_mod_eq_zero h.1), hn, h.2]
  | .spl Q ks, c, M, n, h, hcM, _, hc, hn, hL => by
    simp only [chkT, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hQ, hB⟩, hl⟩, h⟩ := h
    have hM : 0 < M := by omega
    have hi : n / M % Q < ks.length := by rw [hl]; exact Nat.mod_lt _ hQ
    have hmod : n % (M * Q) = c + M * (n / M % Q) := by rw [Nat.mod_mul, hn]
    have hlt : c + M * (n / M % Q) < M * Q := by rw [← hmod]; exact Nat.mod_lt _ (Nat.mul_pos hM hQ)
    exact chkTL_sound k L B ks c M (M * Q) n h (n / M % Q) hi hlt hB hc hmod hL

theorem chkTL_sound (k L B : ℕ) : ∀ (ks : List CT) (c M M' n : ℕ),
    chkTL k L B c M M' ks = true → ∀ i, i < ks.length → c + M * i < M' → B % M' = 0 →
    Nat.Coprime n B → n % M' = c + M * i → n % L ≠ 1 → EgRep k n
  | [], _, _, _, _, _, i, hi, _, _, _, _, _ => by simp at hi
  | t :: ts, c, M, M', n, h, i, hi, hlt, hB, hc, hn, hL => by
    simp only [chkTL, Bool.and_eq_true] at h
    rcases i with _ | i
    · simp only [mul_zero, Nat.add_zero] at hlt hn
      exact chkT_sound k L B t c M' n h.1 hlt hB hc hn hL
    · have e : c + M + M * i = c + M * (i + 1) := by ring
      exact chkTL_sound k L B ts (c + M) M M' n h.2 i (by simp at hi; omega) (by rw [e]; exact hlt)
        hB hc (by rw [e]; exact hn) hL
end

/-- Soundness of a covering tree rooted at the class 0 mod 1. -/
theorem tree_sound (k L B : ℕ) (t : CT) (h : chkT k L B 0 1 t = true) (n : ℕ)
    (hc : Nat.Coprime n B) (hL : n % L ≠ 1) : EgRep k n :=
  chkT_sound k L B t 0 1 n h (by norm_num) (Nat.mod_one B) hc (Nat.mod_one n) hL

end Egypt
