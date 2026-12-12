import Egyptlean.Table
import Egyptlean.Shape

/-!
# Depth-0 tables: Corollary 3.2 class by class

`chkS0` checks a table along n ≡ c (mod s) in which every entry uses the same shift r₀.
Its soundness theorem gives representations with the first denominator fixed to
x₀ = (n + r₀)/k, i.e. depth 0, for every n of the class coprime to the modulus.
-/

namespace Egypt

theorem okE_at (k M P X Q r : ℕ) (a b : Tm) (h : okE k M P X Q r a b = true) (j : ℕ) :
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧
      (k : ℚ) / (P + M * j : ℕ) = 1 / ((P + M * j + r) / k : ℕ) + 1 / y + 1 / z := by
  simp only [okE, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hP, hX⟩, hQ⟩, ha⟩, hb⟩, hal⟩, hbe⟩, hga⟩ := h
  have hp : 0 < P + M * j := by omega
  have hx : 0 < X + Q * j := by
    rcases Nat.eq_zero_or_pos X with h0 | h0
    · rw [h0, mul_zero] at hX; omega
    · omega
  have hk : k * (X + Q * j) = P + M * j + r := by rw [mul_add, hX, ← mul_assoc, hQ]; ring
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, zero_mul] at hk; omega
    · exact h0
  have hdiv : (P + M * j + r) / k = X + Q * j := by
    rw [← hk, Nat.mul_div_cancel_left _ hk0]
  rw [hdiv]
  apply split_at k (P + M * j) (X + Q * j) r (a.val (P + M * j) (X + Q * j))
    (b.val (P + M * j) (X + Q * j)) hp hx (a.val_pos P M j X Q hp hx ha)
    (b.val_pos P M j X Q hp hx hb) (by rw [hk])
  · exact a.val_dvd P X M Q j ha
  · exact b.val_dvd P X M Q j hb
  · rw [a.val_lin P X M Q j ha, b.val_lin P X M Q j hb]
    have e : a.al P X + a.be P X M Q * j + a.ga M Q * (j * j) +
        (b.al P X + b.be P X M Q * j + b.ga M Q * (j * j)) =
        (a.al P X + b.al P X) + (a.be P X M Q + b.be P X M Q) * j +
          (a.ga M Q + b.ga M Q) * (j * j) := by ring
    rw [e]
    exact Nat.dvd_add (Nat.dvd_add (Nat.dvd_of_mod_eq_zero hal)
      (Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero hbe) _))
      (Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero hga) _)

/-- Table along c, c + s, … with one fixed shift r₀ and no exceptions. -/
def chkS0 (k M s r₀ : ℕ) : ℕ → List (Option (ℕ × Tm × Tm)) → Bool
  | _, [] => true
  | c, none :: t => Nat.gcd c M != 1 && chkS0 k M s r₀ (c + s) t
  | c, some (r, a, b) :: t => r == r₀ && okEntry k M c r a b && chkS0 k M s r₀ (c + s) t

theorem chkS0_sound (k M s r₀ : ℕ) : ∀ (c : ℕ) (L : List (Option (ℕ × Tm × Tm))),
    chkS0 k M s r₀ c L = true → ∀ i, i < L.length → Nat.gcd (c + s * i) M = 1 → ∀ j,
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (k : ℚ) / (c + s * i + M * j : ℕ) =
      1 / ((c + s * i + M * j + r₀) / k : ℕ) + 1 / y + 1 / z := by
  intro c L
  induction L generalizing c with
  | nil => intro _ i hi; simp at hi
  | cons e t ih =>
    intro h i hi hg j
    rcases i with _ | i
    · cases e with
      | none =>
        simp only [chkS0, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
        simp only [mul_zero, Nat.add_zero] at hg
        exact absurd hg h.1
      | some v =>
        obtain ⟨r, a, b⟩ := v
        simp only [chkS0, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, h1⟩, _⟩ := h
        simpa using okE_at k M c _ _ r a b h1 j
    · have h2 : chkS0 k M s r₀ (c + s) t = true := by
        cases e with
        | none => simp only [chkS0, Bool.and_eq_true] at h; exact h.2
        | some v => obtain ⟨r, a, b⟩ := v; simp only [chkS0, Bool.and_eq_true] at h; exact h.2
      have e1 : c + s + s * i = c + s * (i + 1) := by ring
      have := ih (c + s) h2 i (by simp at hi; omega) (by rw [e1]; exact hg) j
      rwa [e1] at this

/-- **Depth 0 on a whole class.** If the table checks, every n ≡ e (mod M₁) coprime to
M₁ Q satisfies k/n = 1/((n + r₀)/k) + 1/y + 1/z. -/
theorem depth0_of_table (k M₁ Q r₀ e : ℕ) (hQ : 0 < Q) (L : List (Option (ℕ × Tm × Tm)))
    (h : chkS0 k (M₁ * Q) M₁ r₀ e L = true) (hl : L.length = Q) (n : ℕ)
    (hn : Nat.Coprime n (M₁ * Q)) (he : n % M₁ = e) :
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (k : ℚ) / n = 1 / ((n + r₀) / k : ℕ) + 1 / y + 1 / z := by
  have hmod : n % (M₁ * Q) = e + M₁ * (n / M₁ % Q) := by rw [Nat.mod_mul, he]
  have hg : Nat.gcd (e + M₁ * (n / M₁ % Q)) (M₁ * Q) = 1 := by
    rw [← hmod, ← Nat.gcd_rec]
    exact hn.symm
  have := chkS0_sound k (M₁ * Q) M₁ r₀ e L h (n / M₁ % Q) (by rw [hl]; exact Nat.mod_lt _ hQ)
    hg (n / (M₁ * Q))
  rwa [← hmod, Nat.mod_add_div] at this

end Egypt
