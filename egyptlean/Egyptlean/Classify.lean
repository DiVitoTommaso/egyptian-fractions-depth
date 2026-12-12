import Egyptlean.Shape

/-!
# Closed-form classification of the depth-0 classes, for every k

Write n ≡ -r (mod k), 1 ≤ r < k, and x = (n + r)/k, i.e. k x = n + r.

* `easy_classify`: if r ∣ k + 1, or r, k, n are odd and r ∣ 2k + 1 or r ∣ 4k + 1, then
  k/n = 1/x + 1/y + 1/z.  So every prime of such a class has depth 0, for every k.
* `hard_opp`, `hard_odd`: otherwise (r ≥ 3, gcd(r, k) = 1) every prime p = k m - r
  (r, k of opposite parity) or p = 2 k m - r (r, k odd) with m a prime ≡ 1 (mod r) has
  depth ≥ 1.  Infinitely many such p exist under Dickson's conjecture.
-/

namespace Egypt

theorem easy_classify (k n x r : ℕ) (hn : 0 < n) (hx : 0 < x) (hk : k * x = n + r)
    (h : r ∣ k + 1 ∨ (Odd r ∧ Odd k ∧ Odd n ∧ (r ∣ 2 * k + 1 ∨ r ∣ 4 * k + 1))) :
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (k : ℚ) / n = 1 / x + 1 / y + 1 / z := by
  rcases h with h | ⟨hr, hk', hn', h⟩
  · -- n + x ≡ (k + 1) x (mod r)
    apply split_at k n x r n x hn hx hn hx hk (dvd_mul_right n x) (dvd_mul_left x n)
    have e : n + x + r = (k + 1) * x := by rw [add_mul, hk]; ring
    have : r ∣ n + x + r := by rw [e]; exact Dvd.dvd.mul_right h x
    exact (Nat.dvd_add_left (dvd_refl r)).mp this
  · -- x is even
    have hev : Even (k * x) := by rw [hk]; exact Odd.add_odd hn' hr
    have hxe : Even x := (Nat.even_mul.mp hev).resolve_left (Nat.not_even_iff_odd.mpr hk')
    obtain ⟨t, ht⟩ := hxe
    have ht0 : 0 < t := by omega
    have hcop : Nat.Coprime r 2 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
        (by rcases hr with ⟨j, hj⟩; omega)).symm
    rcases h with h | h
    · apply split_at k n x r (2 * n) x hn hx (by omega) hx hk
        ⟨t, by rw [ht]; ring⟩ (dvd_mul_left x n)
      have e : 2 * n + x + 2 * r = (2 * k + 1) * x := by
        rw [add_mul, mul_assoc, hk]; ring
      have : r ∣ 2 * n + x + 2 * r := by rw [e]; exact Dvd.dvd.mul_right h x
      exact (Nat.dvd_add_left (Dvd.dvd.mul_left (dvd_refl r) 2)).mp this
    · apply split_at k n x r (2 * n) t hn hx (by omega) ht0 hk
        ⟨t, by rw [ht]; ring⟩ ⟨2 * n, by rw [ht]; ring⟩
      have e : (2 * n + t) * 2 + 4 * r = (4 * k + 1) * x := by
        calc (2 * n + t) * 2 + 4 * r = 4 * (n + r) + (t + t) := by ring
          _ = 4 * (k * x) + x := by rw [hk, ht]
          _ = (4 * k + 1) * x := by ring
      have : r ∣ (2 * n + t) * 2 + 4 * r := by rw [e]; exact Dvd.dvd.mul_right h x
      exact hcop.dvd_of_dvd_mul_right
        ((Nat.dvd_add_left (Dvd.dvd.mul_left (dvd_refl r) 4)).mp this)

/-- r, k of opposite parity, r ∤ k + 1: p = k m - r with m prime ≡ 1 (mod r) has depth ≥ 1. -/
theorem hard_opp (k p m r : ℕ) (hp : p.Prime) (hm : m.Prime) (hr3 : 3 ≤ r) (hrp : r < p)
    (hk : k * m = p + r) (hm1 : m % r = 1) (hkr : Nat.Coprime k r) (h1 : ¬ r ∣ k + 1) :
    ¬ ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (k : ℚ) / p = 1 / m + 1 / y + 1 / z := by
  have hmr : Nat.Coprime m r := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm1, Nat.gcd_one_left]
  have hm1' : m ≡ 1 [MOD r] := by rw [Nat.ModEq, hm1, Nat.mod_eq_of_lt (by omega)]
  have hpk : p ≡ k [MOD r] := by
    have h1 : p + r ≡ p [MOD r] := by rw [Nat.ModEq, Nat.add_mod_right]
    have h2 : k * m ≡ k * 1 [MOD r] := Nat.ModEq.mul_left k hm1'
    rw [mul_one, hk] at h2
    exact h1.symm.trans h2
  have term : ∀ e f, e ≤ 1 → f ≤ 1 → p ^ e * m ^ f ≡ k ^ e [MOD r] := by
    intro e f _ _
    have := Nat.ModEq.mul (Nat.ModEq.pow e hpk) (Nat.ModEq.pow f hm1')
    rwa [one_pow, mul_one] at this
  have h2 : ¬ r ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h2k : ¬ r ∣ 2 * k := fun h => h2 (hkr.symm.dvd_of_dvd_mul_right h)
  apply shape_nec k p m r 1 m hp (by omega) hrp hk (by ring) one_pos hmr (Or.inr hm)
  intro d₁ d₂ e₁ e₂ f₁ f₂ hd₁ hd₂ he₁ he₂ hf₁ hf₂ hdiv
  simp only [Nat.gcd_one_right, Nat.div_one, Nat.dvd_one] at hd₁ hd₂ hdiv
  subst hd₁ hd₂
  have hs : 1 * p ^ e₁ * m ^ f₁ + 1 * p ^ e₂ * m ^ f₂ ≡ k ^ e₁ + k ^ e₂ [MOD r] := by
    simp only [one_mul]; exact Nat.ModEq.add (term e₁ f₁ he₁ hf₁) (term e₂ f₂ he₂ hf₂)
  have hz : r ∣ k ^ e₁ + k ^ e₂ :=
    (Nat.modEq_zero_iff_dvd).mp (hs.symm.trans ((Nat.modEq_zero_iff_dvd).mpr hdiv))
  interval_cases e₁ <;> interval_cases e₂ <;> simp only [pow_zero, pow_one] at hz
  · exact h2 hz
  · exact h1 (by rwa [add_comm] at hz)
  · exact h1 hz
  · exact h2k (by rwa [two_mul])

/-- r, k odd, r ∤ k + 1, 2k + 1, 4k + 1: p = 2 k m - r with m prime ≡ 1 (mod r) has depth ≥ 1. -/
theorem hard_odd (k p m r : ℕ) (hp : p.Prime) (hm : m.Prime) (hr3 : 3 ≤ r) (hro : Odd r)
    (hrp : r < p) (hk : k * (2 * m) = p + r) (hm1 : m % r = 1) (hkr : Nat.Coprime k r)
    (h1 : ¬ r ∣ k + 1) (h2 : ¬ r ∣ 2 * k + 1) (h4 : ¬ r ∣ 4 * k + 1) :
    ¬ ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (k : ℚ) / p = 1 / (2 * m : ℕ) + 1 / y + 1 / z := by
  have hc2 : Nat.Coprime r 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (by rcases hro with ⟨j, hj⟩; omega)).symm
  have hr5 : 5 ≤ r := by
    rcases hro with ⟨j, hj⟩
    by_contra hlt
    have : r = 3 := by omega
    subst this
    have hk3 : ¬ 3 ∣ k := fun h =>
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hkr.symm h
    have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases this with h | h | h <;> omega
  have hmr : Nat.Coprime m r := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm1, Nat.gcd_one_left]
  have hm1' : m ≡ 1 [MOD r] := by rw [Nat.ModEq, hm1, Nat.mod_eq_of_lt (by omega)]
  have hpk : p ≡ 2 * k [MOD r] := by
    have e1 : p + r ≡ p [MOD r] := by rw [Nat.ModEq, Nat.add_mod_right]
    have e2 : k * (2 * m) ≡ k * (2 * 1) [MOD r] := Nat.ModEq.mul_left k (Nat.ModEq.mul_left 2 hm1')
    rw [hk] at e2
    exact e1.symm.trans (by rw [show 2 * k = k * (2 * 1) by ring]; exact e2)
  have term : ∀ d e f, e ≤ 1 → f ≤ 1 → d * p ^ e * m ^ f ≡ d * (2 * k) ^ e [MOD r] := by
    intro d e f _ _
    have := Nat.ModEq.mul (Nat.ModEq.mul_left d (Nat.ModEq.pow e hpk)) (Nat.ModEq.pow f hm1')
    rwa [one_pow, mul_one] at this
  have hsmall : ∀ c, 0 < c → c ≤ 4 → ¬ r ∣ c := fun c hc hc4 h => by
    have := Nat.le_of_dvd hc h; omega
  have hck : ∀ c, 0 < c → c ≤ 8 → c ≠ 5 → c ≠ 7 → ¬ r ∣ c * k := fun c hc hc8 h5 h7 h => by
    have hrc := hkr.symm.dvd_of_dvd_mul_right h
    have := Nat.le_of_dvd hc hrc
    rcases hro with ⟨j, hj⟩
    interval_cases c <;> interval_cases r <;> omega
  have hk2 : ¬ r ∣ 2 * k + 2 := fun h =>
    h1 (hc2.dvd_of_dvd_mul_right (by rw [show (k + 1) * 2 = 2 * k + 2 by ring]; exact h))
  have hk42 : ¬ r ∣ 4 * k + 2 := fun h =>
    h2 (hc2.dvd_of_dvd_mul_right (by rw [show (2 * k + 1) * 2 = 4 * k + 2 by ring]; exact h))
  have hg : Nat.gcd r 2 = 1 := hc2
  apply shape_nec k p (2 * m) r 2 m hp (by omega) hrp hk (by ring) two_pos hmr (Or.inr hm)
  intro d₁ d₂ e₁ e₂ f₁ f₂ hd₁ hd₂ he₁ he₂ hf₁ hf₂ hdiv
  rw [hg, Nat.div_one] at hd₁ hd₂ hdiv
  have hs : d₁ * p ^ e₁ * m ^ f₁ + d₂ * p ^ e₂ * m ^ f₂ ≡
      d₁ * (2 * k) ^ e₁ + d₂ * (2 * k) ^ e₂ [MOD r] :=
    Nat.ModEq.add (term d₁ e₁ f₁ he₁ hf₁) (term d₂ e₂ f₂ he₂ hf₂)
  have hz : r ∣ d₁ * (2 * k) ^ e₁ + d₂ * (2 * k) ^ e₂ :=
    (Nat.modEq_zero_iff_dvd).mp (hs.symm.trans ((Nat.modEq_zero_iff_dvd).mpr hdiv))
  rcases (Nat.dvd_prime Nat.prime_two).mp hd₁ with rfl | rfl <;>
  rcases (Nat.dvd_prime Nat.prime_two).mp hd₂ with rfl | rfl <;>
  interval_cases e₁ <;> interval_cases e₂ <;> simp only [pow_zero, pow_one] at hz <;>
  first
    | exact hsmall 2 (by norm_num) (by norm_num) hz
    | exact hsmall 3 (by norm_num) (by norm_num) hz
    | exact hsmall 4 (by norm_num) (by norm_num) hz
    | (apply h2; convert hz using 1; ring1)
    | (apply h4; convert hz using 1; ring1)
    | (apply hk2; convert hz using 1; ring1)
    | (apply hk42; convert hz using 1; ring1)
    | (apply hck 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num); convert hz using 1; ring1)
    | (apply hck 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num); convert hz using 1; ring1)
    | (apply hck 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num); convert hz using 1; ring1)

/-- Sanity check: k = 4, r = 3, m = 19 gives back p = 73, the first example of the paper. -/
example : ¬ ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ ((4 : ℕ) : ℚ) / (73 : ℕ) = 1 / (19 : ℕ) + 1 / y + 1 / z :=
  hard_opp 4 73 19 3 (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- k = 13, r = 5 (both odd, 5 ∤ 14, 27, 53): m = 11, p = 2·13·11 - 5 = 281 has depth ≥ 1. -/
example : ¬ ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ ((13 : ℕ) : ℚ) / (281 : ℕ) = 1 / (2 * 11 : ℕ) + 1 / y + 1 / z :=
  hard_odd 13 281 11 5 (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Egypt
