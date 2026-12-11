import Egyptlean.Checker

/-!
# A certified checker for NON-representability

`noRep k n = true` proves that k/n is not a sum of three unit fractions.
For sorted x ≤ y ≤ z, any solution satisfies n < kx ≤ 3n and (kx - n)·y ≤ 2nx, and z is then
determined by D·z = n·x·y with D = (kx - n)·y - n·x. The checker scans this finite box.
-/

namespace Egypt

/-- Does the pair (x, y) admit some z? -/
def pairHit (k n x y : ℕ) : Bool :=
  let D := (k * x - n) * y - n * x
  0 < D && n * x * y % D == 0

/-- Finite search over all admissible (x, y). -/
def noRep (k n : ℕ) : Bool :=
  (List.range' (n / k + 1) (3 * n / k)).all fun x =>
    (List.range' x (2 * n * x / (k * x - n) + 1)).all fun y => !pairHit k n x y

/-- Integer form of the equation, ordered case. -/
theorem no_sorted (k n x y z : ℕ) (hk : 0 < k) (hn : 0 < n) (hx : 0 < x) (hxy : x ≤ y)
    (hyz : y ≤ z) (h : k * x * y * z = n * (x * y + y * z + z * x)) (hc : noRep k n = true) :
    False := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hz : 0 < z := lt_of_lt_of_le hy hyz
  have hyz0 : 0 < y * z := Nat.mul_pos hy hz
  -- n < k x
  have h1 : n < k * x := by
    by_contra hc'
    push Not at hc'
    have : k * x * (y * z) ≤ n * (y * z) := Nat.mul_le_mul_right _ hc'
    have : n * (y * z) < n * (x * y + y * z + z * x) := by
      have : 0 < x * y + z * x := by positivity
      nlinarith
    nlinarith
  -- k x ≤ 3 n
  have h2 : k * x ≤ 3 * n := by
    have a1 : x * y ≤ y * z := by nlinarith
    have a2 : z * x ≤ y * z := by nlinarith
    have : k * x * (y * z) ≤ 3 * n * (y * z) := by nlinarith
    exact Nat.le_of_mul_le_mul_right this hyz0
  -- (k x - n) y ≤ 2 n x
  obtain ⟨e, hkx⟩ : ∃ e, k * x = e + n := ⟨k * x - n, by omega⟩
  have he : k * x - n = e := by omega
  have hh : (e + n) * y * z = n * (x * y + y * z + z * x) := by rw [← hkx]; exact h
  have h3 : e * y * z = n * x * (y + z) := by nlinarith [hh]
  have h4 : e * y ≤ 2 * n * x := by
    have hm : n * x * y ≤ n * x * z := Nat.mul_le_mul_left _ hyz
    have : e * y * z ≤ 2 * n * x * z := by nlinarith [h3, hm]
    exact Nat.le_of_mul_le_mul_right this hz
  -- z is determined
  have h5 : (e * y - n * x) * z = n * x * y := by
    have : e * y * z = n * x * y + n * x * z := by rw [h3]; ring
    rw [Nat.sub_mul]; omega
  have hD : 0 < e * y - n * x := by
    rcases Nat.eq_zero_or_pos (e * y - n * x) with h0 | h0
    · rw [h0, zero_mul] at h5
      have : 0 < n * x * y := by positivity
      omega
    · exact h0
  -- the checker visits (x, y)
  have hA : n / k < x := by rw [Nat.div_lt_iff_lt_mul hk]; linarith
  have hB : x ≤ 3 * n / k := by rw [Nat.le_div_iff_mul_le hk]; linarith
  have he0 : 0 < e := by omega
  have hC : y ≤ 2 * n * x / e := by rw [Nat.le_div_iff_mul_le he0]; linarith
  have hxr : x ∈ List.range' (n / k + 1) (3 * n / k) := by
    rw [List.mem_range'_1]
    generalize n / k = A at *
    generalize 3 * n / k = B at *
    omega
  have hyr : y ∈ List.range' x (2 * n * x / (k * x - n) + 1) := by
    rw [List.mem_range'_1, he]
    generalize 2 * n * x / e = C at *
    omega
  have hdiv : (e * y - n * x) ∣ n * x * y := ⟨z, h5.symm⟩
  have key : pairHit k n x y = true := by
    simp only [pairHit, he, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨hD, Nat.mod_eq_zero_of_dvd hdiv⟩
  unfold noRep at hc
  rw [List.all_eq_true] at hc
  have hx' := hc x hxr
  rw [List.all_eq_true] at hx'
  have hy' := hx' y hyr
  rw [key] at hy'
  exact absurd hy' (by decide)

/-- Soundness: a successful `noRep` check rules out every representation. -/
theorem not_rep_of_noRep (k n : ℕ) (hk : 0 < k) (hn : 0 < n) (hc : noRep k n = true) :
    ¬ EgRep k n := by
  rintro ⟨x, y, z, hx, hy, hz, e⟩
  have hn' : (n : ℚ) ≠ 0 := by positivity
  have hx' : (x : ℚ) ≠ 0 := by positivity
  have hy' : (y : ℚ) ≠ 0 := by positivity
  have hz' : (z : ℚ) ≠ 0 := by positivity
  rw [div_add_div _ _ hx' hy', div_add_div _ _ (mul_ne_zero hx' hy') hz',
    div_eq_div_iff hn' (mul_ne_zero (mul_ne_zero hx' hy') hz')] at e
  have hN : k * x * y * z = n * (x * y + y * z + z * x) := by
    exact_mod_cast (by linear_combination e : (k : ℚ) * x * y * z = n * (x * y + y * z + z * x))
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
    rcases le_total x z with h3 | h3
  all_goals first
    | exact no_sorted k n x y z hk hn hx h1 h2 hN hc
    | exact no_sorted k n x z y hk hn hx h3 h2 (by linarith) hc
    | exact no_sorted k n y x z hk hn hy h1 h3 (by linarith) hc
    | exact no_sorted k n y z x hk hn hy h2 h3 (by linarith) hc
    | exact no_sorted k n z x y hk hn hz h3 h1 (by linarith) hc
    | exact no_sorted k n z y x hk hn hz h2 h1 (by linarith) hc

end Egypt
