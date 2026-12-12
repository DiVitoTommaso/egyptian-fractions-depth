import Egyptlean.Basic

/-!
# Theorem 3.1 (shape criterion) for every k

Setting: p + r = k x, 0 < r < p, x = s m with gcd(m, r) = 1; g = gcd(r, s), a = r / g,
c = s / g.  Then r/(p x) = a/b with b = p c m in lowest terms.  A *shape* is a number
d · p^e · m^f with d ∣ c and e, f ≤ 1.

* `shape_suff` (part 1): if two shapes have a ∣ u + v, then k/p = 1/x + 1/y + 1/z
  (depth 0), for any p.
* `shape_nec` (part 2): if p is prime, m is 1 or prime and no two shapes have a ∣ u + v
  (a failing configuration), then k/p − 1/x is not a sum of two unit fractions (depth ≥ 1).
-/

namespace Egypt

/-- Bridge with the first denominator fixed. -/
theorem split_at (k p x r u v : ℕ) (hp : 0 < p) (hx : 0 < x) (hu : 0 < u) (hv : 0 < v)
    (hk : k * x = p + r) (hdu : u ∣ p * x) (hdv : v ∣ p * x) (hr : r ∣ u + v) :
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (k : ℚ) / p = 1 / x + 1 / y + 1 / z := by
  obtain ⟨U, hU⟩ := hdu
  obtain ⟨V, hV⟩ := hdv
  obtain ⟨w, hw⟩ := hr
  have hN : 0 < p * x := Nat.mul_pos hp hx
  have hUp : 0 < U := by
    rcases Nat.eq_zero_or_pos U with h | h
    · rw [h, mul_zero] at hU; omega
    · exact h
  have hVp : 0 < V := by
    rcases Nat.eq_zero_or_pos V with h | h
    · rw [h, mul_zero] at hV; omega
    · exact h
  have hwp : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h, mul_zero] at hw; omega
    · exact h
  refine ⟨U * w, V * w, Nat.mul_pos hUp hwp, Nat.mul_pos hVp hwp, ?_⟩
  have hU' : (p : ℚ) * x = u * U := by exact_mod_cast hU
  have hV' : (p : ℚ) * x = v * V := by exact_mod_cast hV
  have hw' : (u : ℚ) + v = r * w := by exact_mod_cast hw
  have hk' : (k : ℚ) * x = p + r := by exact_mod_cast hk
  have h0 : (p : ℚ) ≠ 0 := by positivity
  have h1 : (x : ℚ) ≠ 0 := by positivity
  have h2 : (U : ℚ) * w ≠ 0 := by positivity
  have h3 : (V : ℚ) * w ≠ 0 := by positivity
  push_cast
  rw [div_add_div _ _ h1 h2, div_add_div _ _ (mul_ne_zero h1 h2) h3,
    div_eq_div_iff h0 (mul_ne_zero (mul_ne_zero h1 h2) h3)]
  linear_combination (w * U * V * w) * hk' - (w * U * V) * hw' - (w * V) * hU' - (w * U) * hV'

/-- **Theorem 3.1 (1).** Two shapes with a ∣ u + v give depth 0. -/
theorem shape_suff (k p x r s m d₁ d₂ e₁ e₂ f₁ f₂ : ℕ) (hp : 0 < p) (hr : 0 < r)
    (hk : k * x = p + r) (hx : x = s * m) (hs : 0 < s) (hm : 0 < m)
    (hd₁ : d₁ ∣ s / Nat.gcd r s) (hd₂ : d₂ ∣ s / Nat.gcd r s)
    (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1) (hf₁ : f₁ ≤ 1) (hf₂ : f₂ ≤ 1)
    (ha : r / Nat.gcd r s ∣ d₁ * p ^ e₁ * m ^ f₁ + d₂ * p ^ e₂ * m ^ f₂) :
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (k : ℚ) / p = 1 / x + 1 / y + 1 / z := by
  set g := Nat.gcd r s with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left s hr
  have hsg : s = g * (s / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right r s)).symm
  have hrg : r = g * (r / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left r s)).symm
  have hx0 : 0 < x := by rw [hx]; exact Nat.mul_pos hs hm
  have hpe : ∀ e, e ≤ 1 → p ^ e ∣ p := by
    intro e he; interval_cases e <;> simp
  have hme : ∀ f, f ≤ 1 → m ^ f ∣ m := by
    intro f hf; interval_cases f <;> simp
  have hdiv : ∀ d e f, d ∣ s / g → e ≤ 1 → f ≤ 1 → g * (d * p ^ e * m ^ f) ∣ p * x := by
    intro d e f hd he hf
    have : p * x = g * (s / g * p * m) := by
      rw [hx]; conv_lhs => rw [hsg]
      ring
    rw [this]
    exact Nat.mul_dvd_mul_left g (Nat.mul_dvd_mul (Nat.mul_dvd_mul hd (hpe e he)) (hme f hf))
  have hpos : ∀ d e f, d ∣ s / g → 0 < g * (d * p ^ e * m ^ f) := by
    intro d e f hd
    have hsg0 : 0 < s / g := Nat.div_pos (Nat.le_of_dvd hs (Nat.gcd_dvd_right r s)) hg0
    exact Nat.mul_pos hg0 (Nat.mul_pos (Nat.mul_pos (Nat.pos_of_dvd_of_pos hd hsg0)
      (pow_pos hp _)) (pow_pos hm _))
  refine split_at k p x r _ _ hp hx0 (hpos d₁ e₁ f₁ hd₁) (hpos d₂ e₂ f₂ hd₂) hk
    (hdiv d₁ e₁ f₁ hd₁ he₁ hf₁) (hdiv d₂ e₂ f₂ hd₂ he₂ hf₂) ?_
  rw [← mul_add, hrg]
  exact Nat.mul_dvd_mul_left g ha

/-- Every divisor of p · c · m (p prime, m equal to 1 or prime) is a shape. -/
theorem shape_of_dvd (p c m u : ℕ) (hp : p.Prime) (hm : m = 1 ∨ m.Prime)
    (hu : u ∣ p * c * m) : ∃ d e f, d ∣ c ∧ e ≤ 1 ∧ f ≤ 1 ∧ u = d * p ^ e * m ^ f := by
  rw [show p * c * m = c * (p * m) by ring] at hu
  obtain ⟨u₁, u₂, h₁, h₂, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hu
  obtain ⟨w₁, w₂, h₃, h₄, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h₂
  have hw₁ : w₁ = 1 ∨ w₁ = p := (Nat.dvd_prime hp).1 h₃
  have hw₂ : w₂ = 1 ∨ w₂ = m := by
    rcases hm with rfl | hm
    · left; exact Nat.dvd_one.1 h₄
    · exact (Nat.dvd_prime hm).1 h₄
  rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
  · exact ⟨u₁, 0, 0, h₁, by norm_num, by norm_num, by ring⟩
  · exact ⟨u₁, 0, 1, h₁, by norm_num, by norm_num, by ring⟩
  · exact ⟨u₁, 1, 0, h₁, by norm_num, by norm_num, by ring⟩
  · exact ⟨u₁, 1, 1, h₁, by norm_num, by norm_num, by ring⟩

/-- **Theorem 3.1 (2).** A failing configuration with m equal to 1 or prime has depth ≥ 1:
k/p − 1/x is not a sum of two unit fractions. -/
theorem shape_nec (k p x r s m : ℕ) (hp : p.Prime) (hr : 0 < r) (hrp : r < p)
    (hk : k * x = p + r) (hx : x = s * m) (hs : 0 < s) (hmr : Nat.Coprime m r)
    (hm : m = 1 ∨ m.Prime)
    (hfail : ∀ d₁ d₂ e₁ e₂ f₁ f₂, d₁ ∣ s / Nat.gcd r s → d₂ ∣ s / Nat.gcd r s →
      e₁ ≤ 1 → e₂ ≤ 1 → f₁ ≤ 1 → f₂ ≤ 1 →
      ¬ r / Nat.gcd r s ∣ d₁ * p ^ e₁ * m ^ f₁ + d₂ * p ^ e₂ * m ^ f₂) :
    ¬ ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (k : ℚ) / p = 1 / x + 1 / y + 1 / z := by
  rintro ⟨y, z, hy, hz, hrep⟩
  set g := Nat.gcd r s with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left s hr
  have hm0 : 0 < m := by rcases hm with rfl | hm; · norm_num
                         exact hm.pos
  have hx0 : 0 < x := by rw [hx]; exact Nat.mul_pos hs hm0
  have hsg : s = g * (s / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right r s)).symm
  have hrg : r = g * (r / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left r s)).symm
  -- r y z = p x (y + z)
  have hp' : (p : ℚ) ≠ 0 := by have := hp.pos; positivity
  have hx' : (x : ℚ) ≠ 0 := by positivity
  have hy' : (y : ℚ) ≠ 0 := by positivity
  have hz' : (z : ℚ) ≠ 0 := by positivity
  have hk' : (k : ℚ) * x = p + r := by exact_mod_cast hk
  have hsplit : (k : ℚ) / p = 1 / x + r / (p * x) := by
    rw [div_add_div _ _ hx' (mul_ne_zero hp' hx'),
      div_eq_div_iff hp' (mul_ne_zero hx' (mul_ne_zero hp' hx'))]
    linear_combination ((p : ℚ) * x) * hk'
  have h3 : (r : ℚ) / (p * x) = 1 / y + 1 / z := by
    rw [hsplit, add_assoc] at hrep; linarith
  have hN : r * y * z = (p * x) * (y + z) := by
    rw [div_add_div _ _ hy' hz', div_eq_div_iff (mul_ne_zero hp' hx')
      (mul_ne_zero hy' hz')] at h3
    exact_mod_cast (by linarith : (r : ℚ) * y * z = (p * x) * (y + z))
  -- cancel g:  a y z = b (y + z)  with a = r/g, b = p (s/g) m
  have hN' : r / g * y * z = p * (s / g) * m * (y + z) := by
    have e1 : r * y * z = g * (r / g * y * z) := by
      conv_lhs => rw [hrg]
      ring
    have e2 : (p * x) * (y + z) = g * (p * (s / g) * m * (y + z)) := by
      rw [hx]; conv_lhs => rw [hsg]
      ring
    rw [e1, e2] at hN
    exact Nat.eq_of_mul_eq_mul_left hg0 hN
  -- gcd(a, b) = 1
  have hac : Nat.Coprime (r / g) (s / g) := Nat.coprime_div_gcd_div_gcd hg0
  have ham : Nat.Coprime (r / g) m :=
    (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left r s)) hmr).symm
  have hap : Nat.Coprime (r / g) p := by
    have ha0 : 0 < r / g := Nat.div_pos (Nat.gcd_le_left s hr) hg0
    have hale : r / g < p := lt_of_le_of_lt (Nat.div_le_self r g) hrp
    exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
      (fun hd => absurd (Nat.le_of_dvd ha0 hd) (by omega))))
  have hcop : Nat.Coprime (r / g) (p * (s / g) * m) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right hap hac) ham
  obtain ⟨u, v, hu, hv, huv⟩ := rav_nec (r / g) (p * (s / g) * m) y z hy hz hcop hN'
  obtain ⟨d₁, e₁, f₁, hd₁, he₁, hf₁, rfl⟩ := shape_of_dvd p (s / g) m u hp hm hu
  obtain ⟨d₂, e₂, f₂, hd₂, he₂, hf₂, rfl⟩ := shape_of_dvd p (s / g) m v hp hm hv
  exact hfail d₁ d₂ e₁ e₂ f₁ f₂ hd₁ hd₂ he₁ he₂ hf₁ hf₂ huv

/-- Example of Theorem 3.1 (2): for p = 73 and k = 4 (r = 3, x = 19 = 1 · 19, a = 3), every
shape is ≡ 1 (mod 3), so 4/73 − 1/19 is not a sum of two unit fractions: d₄(73) ≥ 1. -/
theorem depth73 : ¬ ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (4 : ℚ) / 73 = 1 / 19 + 1 / y + 1 / z := by
  have h := shape_nec 4 73 19 3 1 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by
      intro d₁ d₂ e₁ e₂ f₁ f₂ hd₁ hd₂ he₁ he₂ hf₁ hf₂
      have h1 : d₁ = 1 := by simpa using hd₁
      have h2 : d₂ = 1 := by simpa using hd₂
      subst h1 h2
      interval_cases e₁ <;> interval_cases e₂ <;> interval_cases f₁ <;> interval_cases f₂ <;>
        norm_num)
  simpa using h

end Egypt
