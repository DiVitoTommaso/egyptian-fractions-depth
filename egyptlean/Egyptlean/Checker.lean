import Mathlib

/-!
# A certified checker for Egyptian-fraction representations

`EgRep k n` : k/n is a sum of three unit fractions (positive denominators).
`okList k n L` checks a list of certificates (x, y, z) for n, n+1, n+2, … using only
natural-number arithmetic; `rep_of_okList` proves the checker sound. Concrete instances are then
discharged by the kernel (`decide +kernel`) in the generated `Certs*.lean` files.
-/

namespace Egypt

/-- k/n is a sum of three unit fractions. -/
def EgRep (k n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (k : ℚ) / n = 1 / x + 1 / y + 1 / z

/-- Boolean check of one certificate. -/
def okOne (k n x y z : ℕ) : Bool :=
  0 < n && 0 < x && 0 < y && 0 < z && k * x * y * z == n * (x * y + y * z + z * x)

/-- Check certificates for n, n+1, …, n + L.length - 1. -/
def okList (k : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, (x, y, z) :: t => okOne k n x y z && okList k (n + 1) t

theorem rep_of_okOne (k n x y z : ℕ) (h : okOne k n x y z = true) : EgRep k n := by
  simp only [okOne, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hn, hx⟩, hy⟩, hz⟩, he⟩ := h
  refine ⟨x, y, z, hx, hy, hz, ?_⟩
  have hn' : (n : ℚ) ≠ 0 := by positivity
  have hx' : (x : ℚ) ≠ 0 := by positivity
  have hy' : (y : ℚ) ≠ 0 := by positivity
  have hz' : (z : ℚ) ≠ 0 := by positivity
  have hQ : (k : ℚ) * x * y * z = n * (x * y + y * z + z * x) := by exact_mod_cast he
  rw [div_add_div _ _ hx' hy', div_add_div _ _ (mul_ne_zero hx' hy') hz',
    div_eq_div_iff hn' (mul_ne_zero (mul_ne_zero hx' hy') hz')]
  linear_combination hQ

/-- Soundness of the list checker. -/
theorem rep_of_okList (k : ℕ) : ∀ (n : ℕ) (L : List (ℕ × ℕ × ℕ)), okList k n L = true →
    ∀ m, n ≤ m → m < n + L.length → EgRep k m := by
  intro n L
  induction L generalizing n with
  | nil => intro _ m h1 h2; simp at h2; omega
  | cons c t ih =>
    obtain ⟨x, y, z⟩ := c
    intro h m h1 h2
    simp only [okList, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; exact rep_of_okOne k n x y z h.1
    · exact ih (n + 1) h.2 m (by omega) (by simp at h2; omega)

end Egypt
