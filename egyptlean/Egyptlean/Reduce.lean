import Egyptlean.Basic
import Egyptlean.Checker

/-!
# From primes to all n, and certificates along arithmetic progressions

* `rep_mul`  : a representation of k/n gives one of k/(n m).
* `okAP`     : checks certificates for n, n + step, n + 2 step, …
* `es_of_prime_rep` : Erdős–Straus for every n ≤ N follows from Erdős–Straus for the primes
  p ≤ N lying in the six square classes mod 840 (all other primes are covered by `mordell_sharp`).
-/

namespace Egypt

theorem rep_mul (k n m : ℕ) (hm : 0 < m) (h : EgRep k n) : EgRep k (n * m) := by
  obtain ⟨x, y, z, hx, hy, hz, e⟩ := h
  refine ⟨x * m, y * m, z * m, Nat.mul_pos hx hm, Nat.mul_pos hy hm, Nat.mul_pos hz hm, ?_⟩
  have hm' : (m : ℚ) ≠ 0 := by positivity
  push_cast
  rw [div_mul_eq_div_div, e]
  field_simp

/-- Check certificates for n, n + step, n + 2·step, … -/
def okAP (k step : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, (x, y, z) :: t => okOne k n x y z && okAP k step (n + step) t

theorem rep_of_okAP (k step : ℕ) : ∀ (n : ℕ) (L : List (ℕ × ℕ × ℕ)), okAP k step n L = true →
    ∀ j, j < L.length → EgRep k (n + step * j) := by
  intro n L
  induction L generalizing n with
  | nil => intro _ j hj; simp at hj
  | cons c t ih =>
    obtain ⟨x, y, z⟩ := c
    intro h j hj
    simp only [okAP, Bool.and_eq_true] at h
    rcases j with _ | j
    · simpa using rep_of_okOne k n x y z h.1
    · have := ih (n + step) h.2 j (by simp at hj; omega)
      have e : n + step + step * j = n + step * (j + 1) := by ring
      rwa [e] at this

/-- The six square classes mod 840. -/
def SqClass (p : ℕ) : Prop :=
  p % 840 = 1 ∨ p % 840 = 121 ∨ p % 840 = 169 ∨ p % 840 = 289 ∨ p % 840 = 361 ∨ p % 840 = 529

/-- Reduction: if every n ≤ N in a square class mod 840 is representable, then every
2 ≤ n ≤ N is (Erdős–Straus up to N). -/
theorem es_upto (N : ℕ) (hsq : ∀ n, 2 ≤ n → n ≤ N → SqClass n → EgRep 4 n) :
    ∀ n, 2 ≤ n → n ≤ N → EgRep 4 n := by
  intro n h2 hN
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  obtain ⟨m, rfl⟩ := hpn
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; omega
    · exact h0
  have hpN : p ≤ N := le_trans (Nat.le_mul_of_pos_right p hm) hN
  apply rep_mul 4 p m hm
  by_cases h7 : p ≤ 7
  · have hp2 := hp.two_le
    interval_cases p
    · exact ⟨1, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hp (by norm_num)
    · exact ⟨2, 4, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hp (by norm_num)
    · exact ⟨2, 15, 210, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · by_cases hs : SqClass p
    · exact hsq p hp.two_le hpN hs
    · obtain ⟨x, y, z, h1, _, hy, hz, e⟩ := mordell_sharp p hp (by omega) hs
      exact ⟨x, y, z, by omega, hy, hz, e⟩

end Egypt
