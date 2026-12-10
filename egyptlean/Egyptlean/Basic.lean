import Mathlib

/-!
# Egyptian fractions: formal companion to PAPER.md

1. `rav_suff`        : Rav's sufficiency criterion  a/b = 1/y + 1/z  from divisors u v of b with u+v = a*m.
2. `five_div_prime`  : Theorem 2 of the paper for k = 5: every prime p > 5 with p ≢ 1 (mod 5)
                       has 5/p = 1/x + 1/y + 1/z with x = ⌈p/5⌉  (the "depth 0" statement).
3. `eight_eleven`    : 8/11 is NOT a sum of three unit fractions (smallest exception to the naive
                       Schinzel statement, found by the experiments).
-/

/-- Rav's criterion, sufficiency direction. -/
theorem rav_suff (a b u v m : ℕ) (hb : 0 < b) (hu : u ∣ b) (hv : v ∣ b)
    (hu0 : 0 < u) (hv0 : 0 < v) (hm : 0 < m) (h : u + v = a * m) :
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (a : ℚ) / b = 1 / y + 1 / z := by
  obtain ⟨s, hs⟩ := hu
  obtain ⟨t, ht⟩ := hv
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0; simp at hs; omega
    · exact h0
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; simp at ht; omega
    · exact h0
  refine ⟨s * m, t * m, Nat.mul_pos hs0 hm, Nat.mul_pos ht0 hm, ?_⟩
  have hq : ((u : ℚ) + v) = a * m := by exact_mod_cast h
  have hbs : (b : ℚ) = u * s := by exact_mod_cast hs
  have hbt : (b : ℚ) = v * t := by exact_mod_cast ht
  have hb' : (b : ℚ) ≠ 0 := by positivity
  have hs' : (s : ℚ) ≠ 0 := by positivity
  have ht' : (t : ℚ) ≠ 0 := by positivity
  have hm' : (m : ℚ) ≠ 0 := by positivity
  have hu' : (u : ℚ) ≠ 0 := by positivity
  have hv' : (v : ℚ) ≠ 0 := by positivity
  push_cast
  calc (a : ℚ) / b = (u + v) / (b * m) := by rw [hq, mul_div_mul_right _ _ hm']
    _ = u / (b * m) + v / (b * m) := by ring
    _ = 1 / (s * m) + 1 / (t * m) := by
      congr 1
      · rw [hbs]; field_simp
      · rw [hbt]; field_simp

/-! ### Theorem 2, k = 5 : explicit identities -/

lemma id_r1 (p x : ℚ) (hp : p ≠ 0) (hx : x ≠ 0) (h : p + 1 = 5 * x) :
    5 / p = 1 / x + 1 / (2 * p * x) + 1 / (2 * p * x) := by
  obtain rfl : p = 5 * x - 1 := by linarith
  field_simp; ring

lemma id_r2 (p x : ℚ) (hp : p ≠ 0) (hx : x ≠ 0) (h : p + 2 = 5 * x) :
    5 / p = 1 / x + 1 / (p * x) + 1 / (p * x) := by
  obtain rfl : p = 5 * x - 2 := by linarith
  field_simp; ring

lemma id_r3a (p x m : ℚ) (hp : p ≠ 0) (hx : x ≠ 0) (hm : m ≠ 0)
    (h : p + 3 = 5 * x) (h' : 1 + p = 3 * m) :
    5 / p = 1 / x + 1 / (p * x * m) + 1 / (x * m) := by
  obtain rfl : p = 5 * x - 3 := by linarith
  obtain rfl : m = (5 * x - 2) / 3 := by linarith
  have h2 : 5 * x - 2 ≠ 0 := by intro h0; apply hm; rw [h0]; simp
  field_simp; ring

lemma id_r3b (p w : ℚ) (hp : p ≠ 0) (hw : w ≠ 0) (h : p + 3 = 5 * (2 * w)) :
    5 / p = 1 / (2 * w) + 1 / (p * (2 * w)) + 1 / (p * w) := by
  obtain rfl : p = 10 * w - 3 := by linarith
  field_simp; ring

/-- Theorem 2 (k = 5): every prime p > 5, p ≢ 1 mod 5, is a sum of three unit fractions
with smallest denominator x = (p + r)/5 where r ≡ -p mod 5. -/
theorem five_div_prime (p : ℕ) (hp : p.Prime) (h5 : 5 < p) (h1 : p % 5 ≠ 1) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (5 : ℚ) / p = 1 / x + 1 / y + 1 / z := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have h50 : p % 5 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hcase : p % 5 = 4 ∨ p % 5 = 3 ∨ p % 5 = 2 := by omega
  rcases hcase with h | h | h
  · -- r = 1
    obtain ⟨x, hx⟩ : ∃ x, p + 1 = 5 * x := ⟨(p + 1) / 5, by omega⟩
    have hx0 : (x : ℚ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
    refine ⟨x, 2 * p * x, 2 * p * x, by omega, Nat.mul_pos (by omega) (by omega),
      Nat.mul_pos (by omega) (by omega), ?_⟩
    push_cast
    exact id_r1 _ _ hpQ hx0 (by exact_mod_cast hx)
  · -- r = 2
    obtain ⟨x, hx⟩ : ∃ x, p + 2 = 5 * x := ⟨(p + 2) / 5, by omega⟩
    have hx0 : (x : ℚ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
    refine ⟨x, p * x, p * x, by omega, Nat.mul_pos (by omega) (by omega),
      Nat.mul_pos (by omega) (by omega), ?_⟩
    push_cast
    exact id_r2 _ _ hpQ hx0 (by exact_mod_cast hx)
  · -- r = 3 : split on p mod 3
    rcases (by omega : p % 3 = 2 ∨ p % 3 = 1) with h' | h'
    · obtain ⟨x, hx⟩ : ∃ x, p + 3 = 5 * x := ⟨(p + 3) / 5, by omega⟩
      obtain ⟨m, hm⟩ : ∃ m, 1 + p = 3 * m := ⟨(1 + p) / 3, by omega⟩
      have hx0 : (x : ℚ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
      have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      refine ⟨x, p * x * m, x * m, by omega, ?_, ?_, ?_⟩
      · exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      · exact Nat.mul_pos (by omega) (by omega)
      push_cast
      exact id_r3a _ _ _ hpQ hx0 hm0 (by exact_mod_cast hx) (by exact_mod_cast hm)
    · obtain ⟨w, hw⟩ : ∃ w, p + 3 = 5 * (2 * w) := ⟨(p + 3) / 10, by omega⟩
      have hw0 : (w : ℚ) ≠ 0 := by exact_mod_cast (by omega : w ≠ 0)
      refine ⟨2 * w, p * (2 * w), p * w, by omega, ?_, ?_, ?_⟩
      · exact Nat.mul_pos (by omega) (by omega)
      · exact Nat.mul_pos (by omega) (by omega)
      push_cast
      exact id_r3b _ _ hpQ hw0 (by exact_mod_cast hw)

/-! ### 8/11 is not a sum of three unit fractions -/

/-- The ordered case, as a statement about natural numbers. -/
lemma eight_eleven_ordered (x y z : ℕ) (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) :
    8 * x * y * z ≠ 11 * (x * y + y * z + z * x) := by
  intro h
  have hy : 0 < y := by omega
  have hz : 0 < z := by omega
  -- x ≤ 4 : 8xyz = 11(xy+yz+zx) ≤ 33 yz
  have hx4 : x ≤ 4 := by
    have h1 : x * y ≤ z * y := Nat.mul_le_mul_right y (hxy.trans hyz)
    have h2 : z * x ≤ z * y := Nat.mul_le_mul_left z hxy
    have key : 8 * x * (y * z) ≤ 33 * (y * z) := by nlinarith
    have := Nat.le_of_mul_le_mul_right key (Nat.mul_pos hy hz)
    omega
  have hx2 : 2 ≤ x := by
    by_contra hc
    have hx1 : x = 1 := by omega
    subst hx1; nlinarith [Nat.mul_pos hy hz]
  -- y bound : (8x - 11) y z = 11 x (y + z) ≤ 22 x z
  have hy8 : y ≤ 8 := by
    by_contra hc
    have h9 : 9 * z ≤ y * z := Nat.mul_le_mul_right z (by omega)
    interval_cases x <;> nlinarith
  interval_cases x <;> interval_cases y <;> omega

/-- 8/11 ≠ 1/x + 1/y + 1/z for all positive integers x, y, z. -/
theorem eight_eleven (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (8 : ℚ) / 11 ≠ 1 / x + 1 / y + 1 / z := by
  intro h
  have hx' : (x : ℚ) ≠ 0 := by positivity
  have hy' : (y : ℚ) ≠ 0 := by positivity
  have hz' : (z : ℚ) ≠ 0 := by positivity
  have e : (1 : ℚ) / x + 1 / y + 1 / z = (x * y + y * z + z * x) / (x * y * z) := by
    rw [div_add_div _ _ hx' hy', div_add_div _ _ (mul_ne_zero hx' hy') hz']; ring
  rw [e, div_eq_div_iff (by norm_num) (by positivity)] at h
  have key : (8 : ℚ) * x * y * z = 11 * (x * y + y * z + z * x) := by linarith
  have hN : 8 * x * y * z = 11 * (x * y + y * z + z * x) := by exact_mod_cast key
  -- reduce to the ordered case by symmetry
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
    rcases le_total x z with h3 | h3
  all_goals first
    | exact eight_eleven_ordered x y z hx h1 h2 hN
    | exact eight_eleven_ordered x z y hx h3 h2 (by linarith)
    | exact eight_eleven_ordered y x z hy h1 h3 (by linarith)
    | exact eight_eleven_ordered y z x hy h2 h3 (by linarith)
    | exact eight_eleven_ordered z x y hz h3 h1 (by linarith)
    | exact eight_eleven_ordered z y x hz h2 h1 (by linarith)

/-! ### Rav's criterion, necessity direction (the half used by the shape theorem, part (ii)) -/

/-- If  a/b = 1/y + 1/z  (written as  a*y*z = b*(y+z))  with gcd(a,b)=1, then b has divisors
u, v with a ∣ u + v. -/
theorem rav_nec (a b y z : ℕ) (hy : 0 < y) (hz : 0 < z) (hcop : Nat.Coprime a b)
    (h : a * y * z = b * (y + z)) : ∃ u v, u ∣ b ∧ v ∣ b ∧ a ∣ u + v := by
  obtain ⟨y', z', hc, hy', hz'⟩ := Nat.exists_coprime y z
  set d := Nat.gcd y z with hd
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left z hy
  -- cancel d from  a (y'd)(z'd) = b (y'd + z'd)
  have h1 : a * y' * z' * d = b * (y' + z') := by
    have : (a * y' * z' * d) * d = (b * (y' + z')) * d := by
      rw [hy', hz'] at h; nlinarith [h]
    exact Nat.eq_of_mul_eq_mul_right hd0 this
  have hc1 : Nat.Coprime y' (y' + z') := by
    rw [Nat.coprime_self_add_right]; exact hc
  have hc2 : Nat.Coprime z' (y' + z') := by
    rw [Nat.coprime_add_self_right]; exact hc.symm
  have hdiv : y' * z' ∣ b := by
    have : y' * z' ∣ b * (y' + z') := ⟨a * d, by rw [← h1]; ring⟩
    exact (Nat.coprime_mul_iff_left.mpr ⟨hc1, hc2⟩).dvd_of_dvd_mul_right this
  obtain ⟨t, ht⟩ := hdiv
  refine ⟨y', z', ⟨z' * t, by rw [ht]; ring⟩, ⟨y' * t, by rw [ht]; ring⟩, ?_⟩
  have hyz : 0 < y' * z' := by
    rcases Nat.eq_zero_or_pos (y' * z') with h0 | h0
    · rw [h0, zero_mul] at ht; subst ht; simp at hcop
      subst hcop; simp at h; omega
    · exact h0
  have h2 : a * d = t * (y' + z') := by
    apply Nat.eq_of_mul_eq_mul_left hyz
    rw [ht] at h1; linarith [h1]
  have hat : Nat.Coprime a t := Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ ht.symm) hcop
  exact hat.dvd_of_dvd_mul_left ⟨d, by rw [← h2]⟩

/-! ### Bridge lemma and Theorem 2 for k = 7 -/

/-- If p + r = k x and two divisors u, v of p x satisfy u + v = r m, then k/p is a sum of three
unit fractions (first denominator x). This is Proposition 1 of the paper in formal form. -/
theorem three_of_rav (k p x r u v m : ℕ) (hp : 0 < p) (hx : 0 < x)
    (h : p + r = k * x) (hu : u ∣ p * x) (hv : v ∣ p * x) (hu0 : 0 < u) (hv0 : 0 < v)
    (hm : 0 < m) (huv : u + v = r * m) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (k : ℚ) / p = 1 / x + 1 / y + 1 / z := by
  obtain ⟨y, z, hy, hz, hyz⟩ :=
    rav_suff r (p * x) u v m (Nat.mul_pos hp hx) hu hv hu0 hv0 hm huv
  refine ⟨x, y, z, hx, hy, hz, ?_⟩
  rw [add_assoc, ← hyz]
  have hp' : (p : ℚ) ≠ 0 := by positivity
  have hx' : (x : ℚ) ≠ 0 := by positivity
  have hQ : (p : ℚ) + r = k * x := by exact_mod_cast h
  push_cast
  rw [div_add_div _ _ hx' (mul_ne_zero hp' hx'),
    div_eq_div_iff hp' (mul_ne_zero hx' (mul_ne_zero hp' hx'))]
  linear_combination (-((p : ℚ) * x)) * hQ

/-- Theorem 2 (k = 7): every prime p > 7 with p ≢ 1 (mod 7) has 7/p = 1/x + 1/y + 1/z. -/
theorem seven_div_prime (p : ℕ) (hp : p.Prime) (h7 : 7 < p) (h1 : p % 7 ≠ 1) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (7 : ℚ) / p = 1 / x + 1 / y + 1 / z := by
  have hodd : p % 2 = 1 := by rcases hp.eq_two_or_odd with h | h <;> omega
  have h3 : p % 3 ≠ 0 := fun h =>
    absurd (hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)) (by omega)
  have h5 : p % 5 ≠ 0 := fun h =>
    absurd (hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h)) (by omega)
  have h70 : p % 7 ≠ 0 := fun h =>
    absurd (hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h)) (by omega)
  have hp0 : 0 < p := by omega
  have dp : p ∣ p * p := dvd_mul_right p p
  rcases (by omega : p % 7 = 6 ∨ p % 7 = 5 ∨ p % 7 = 4 ∨ p % 7 = 3 ∨ p % 7 = 2) with
    h | h | h | h | h
  · -- r = 1 : u = v = 1, m = 2
    obtain ⟨x, hx⟩ : ∃ x, p + 1 = 7 * x := ⟨(p + 1) / 7, by omega⟩
    exact three_of_rav 7 p x 1 1 1 2 hp0 (by omega) hx (one_dvd _) (one_dvd _)
      one_pos one_pos two_pos rfl
  · -- r = 2 : u = v = 1, m = 1
    obtain ⟨x, hx⟩ : ∃ x, p + 2 = 7 * x := ⟨(p + 2) / 7, by omega⟩
    exact three_of_rav 7 p x 2 1 1 1 hp0 (by omega) hx (one_dvd _) (one_dvd _)
      one_pos one_pos one_pos rfl
  · -- r = 3
    obtain ⟨x, hx⟩ : ∃ x, p + 3 = 7 * x := ⟨(p + 3) / 7, by omega⟩
    rcases (by omega : p % 3 = 2 ∨ p % 3 = 1) with h' | h'
    · obtain ⟨m, hm⟩ : ∃ m, 1 + p = 3 * m := ⟨(1 + p) / 3, by omega⟩
      exact three_of_rav 7 p x 3 1 p m hp0 (by omega) hx (one_dvd _) (dvd_mul_right p x)
        one_pos hp0 (by omega) hm
    · obtain ⟨w, hw⟩ : ∃ w, x = 2 * w := ⟨x / 2, by omega⟩
      exact three_of_rav 7 p x 3 1 2 1 hp0 (by omega) hx (one_dvd _)
        ⟨p * w, by rw [hw]; ring⟩ one_pos two_pos one_pos rfl
  · -- r = 4
    obtain ⟨x, hx⟩ : ∃ x, p + 4 = 7 * x := ⟨(p + 4) / 7, by omega⟩
    rcases (by omega : p % 4 = 3 ∨ p % 4 = 1) with h' | h'
    · obtain ⟨m, hm⟩ : ∃ m, 1 + p = 4 * m := ⟨(1 + p) / 4, by omega⟩
      exact three_of_rav 7 p x 4 1 p m hp0 (by omega) hx (one_dvd _) (dvd_mul_right p x)
        one_pos hp0 (by omega) hm
    · obtain ⟨m, hm⟩ : ∃ m, 1 + x = 4 * m := ⟨(1 + x) / 4, by omega⟩
      exact three_of_rav 7 p x 4 1 x m hp0 (by omega) hx (one_dvd _) (dvd_mul_left x p)
        one_pos (by omega) (by omega) hm
  · -- r = 5 : x is even
    obtain ⟨x, hx⟩ : ∃ x, p + 5 = 7 * x := ⟨(p + 5) / 7, by omega⟩
    obtain ⟨w, hw⟩ : ∃ w, x = 2 * w := ⟨x / 2, by omega⟩
    have d2 : 2 ∣ p * x := ⟨p * w, by rw [hw]; ring⟩
    rcases (by omega : p % 5 = 4 ∨ p % 5 = 3 ∨ p % 5 = 2 ∨ p % 5 = 1) with h' | h' | h' | h'
    · obtain ⟨m, hm⟩ : ∃ m, 1 + p = 5 * m := ⟨(1 + p) / 5, by omega⟩
      exact three_of_rav 7 p x 5 1 p m hp0 (by omega) hx (one_dvd _) (dvd_mul_right p x)
        one_pos hp0 (by omega) hm
    · obtain ⟨m, hm⟩ : ∃ m, 2 + p = 5 * m := ⟨(2 + p) / 5, by omega⟩
      exact three_of_rav 7 p x 5 2 p m hp0 (by omega) hx d2 (dvd_mul_right p x)
        two_pos hp0 (by omega) hm
    · obtain ⟨m, hm⟩ : ∃ m, 1 + 2 * p = 5 * m := ⟨(1 + 2 * p) / 5, by omega⟩
      exact three_of_rav 7 p x 5 1 (2 * p) m hp0 (by omega) hx (one_dvd _)
        ⟨w, by rw [hw]; ring⟩ one_pos (by omega) (by omega) hm
    · obtain ⟨m, hm⟩ : ∃ m, 2 + x = 5 * m := ⟨(2 + x) / 5, by omega⟩
      exact three_of_rav 7 p x 5 2 x m hp0 (by omega) hx d2 (dvd_mul_left x p)
        two_pos (by omega) (by omega) hm

/-! ### Erdős–Straus at depth 0: an exact characterization -/

/-- A positive integer all of whose prime factors are ≡ 1 (mod 3) is itself ≡ 1 (mod 3). -/
lemma mod3_of_prime_factors : ∀ n : ℕ, n ≠ 0 → (∀ q, q.Prime → q ∣ n → q % 3 = 1) → n % 3 = 1 := by
  intro n
  induction n using Nat.recOnMul with
  | zero => intro h; exact absurd rfl h
  | one => intro _ _; rfl
  | prime p hp => intro _ h; exact h p hp dvd_rfl
  | mul a b ha hb =>
    intro hab h
    have ha0 : a ≠ 0 := fun h0 => hab (by simp [h0])
    have hb0 : b ≠ 0 := fun h0 => hab (by simp [h0])
    have h1 := ha ha0 (fun q hq hqa => h q hq (dvd_mul_of_dvd_left hqa b))
    have h2 := hb hb0 (fun q hq hqb => h q hq (dvd_mul_of_dvd_right hqb a))
    rw [Nat.mul_mod, h1, h2]

/-- 4/p = 1/x + 3/(p x) when p + 3 = 4 x. -/
lemma four_split (p x : ℕ) (hp : 0 < p) (hx : 0 < x) (h : p + 3 = 4 * x) :
    (4 : ℚ) / p = 1 / x + 3 / (p * x) := by
  have hp' : (p : ℚ) ≠ 0 := by positivity
  have hx' : (x : ℚ) ≠ 0 := by positivity
  have hQ : (p : ℚ) + 3 = 4 * x := by exact_mod_cast h
  rw [div_add_div _ _ hx' (mul_ne_zero hp' hx'),
    div_eq_div_iff hp' (mul_ne_zero hx' (mul_ne_zero hp' hx'))]
  linear_combination (-((p : ℚ) * x)) * hQ

/-- **Erdős–Straus, depth 0.** For a prime p with p + 3 = 4x (i.e. p ≡ 1 mod 4, x = ⌈p/4⌉),
4/p is a sum of three unit fractions with first denominator x **if and only if** it is NOT the case
that p ≡ 1 (mod 3) and every prime factor of x is ≡ 1 (mod 3). -/
theorem erdos_straus_depth0 (p x : ℕ) (hp : p.Prime) (h : p + 3 = 4 * x) :
    (∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (4 : ℚ) / p = 1 / x + 1 / y + 1 / z) ↔
      ¬ (p % 3 = 1 ∧ ∀ q, q.Prime → q ∣ x → q % 3 = 1) := by
  have hp0 : 0 < p := hp.pos
  have hx0 : 0 < x := by omega
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  constructor
  · -- a representation forces a "good" prime factor
    rintro ⟨y, z, hy, hz, hrep⟩ ⟨hp1, hq_all⟩
    have hx1 : x % 3 = 1 := mod3_of_prime_factors x (by omega) hq_all
    -- 3/(p x) = 1/y + 1/z  ⇒  3 y z = (p x)(y + z)
    have hsplit := four_split p x hp0 hx0 h
    have hp' : (p : ℚ) ≠ 0 := by positivity
    have hx' : (x : ℚ) ≠ 0 := by positivity
    have hy' : (y : ℚ) ≠ 0 := by positivity
    have hz' : (z : ℚ) ≠ 0 := by positivity
    have h3 : (3 : ℚ) / (p * x) = 1 / y + 1 / z := by
      rw [hsplit, add_assoc] at hrep; linarith
    have hN : 3 * y * z = (p * x) * (y + z) := by
      rw [div_add_div _ _ hy' hz', div_eq_div_iff (mul_ne_zero hp' hx')
        (mul_ne_zero hy' hz')] at h3
      exact_mod_cast (by linarith : (3 : ℚ) * y * z = (p * x) * (y + z))
    have hm : (p * x) % 3 = 1 := by rw [Nat.mul_mod, hp1, hx1]
    have hcop : Nat.Coprime 3 (p * x) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
        (fun hd => absurd (Nat.mod_eq_zero_of_dvd hd) (by rw [hm]; decide))
    obtain ⟨u, v, hu, hv, huv⟩ := rav_nec 3 (p * x) y z hy hz hcop hN
    have hpx0 : p * x ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have good : ∀ w, w ∣ p * x → w % 3 = 1 := by
      intro w hw
      apply mod3_of_prime_factors w (fun h0 => hpx0 (Nat.eq_zero_of_zero_dvd (h0 ▸ hw)))
      intro q hq hqw
      rcases (Nat.Prime.dvd_mul hq).mp (dvd_trans hqw hw) with hqp | hqx
      · rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hqp]; exact hp1
      · exact hq_all q hq hqx
    have := good u hu
    have := good v hv
    omega
  · intro hnot
    have close : ∀ u v m, u ∣ p * x → v ∣ p * x → 0 < u → 0 < v → 0 < m → u + v = 3 * m →
        ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (4 : ℚ) / p = 1 / x + 1 / y + 1 / z := by
      intro u v m hu hv hu0 hv0 hm0 huv
      obtain ⟨y, z, hy, hz, hyz⟩ :=
        rav_suff 3 (p * x) u v m (Nat.mul_pos hp0 hx0) hu hv hu0 hv0 hm0 huv
      refine ⟨y, z, hy, hz, ?_⟩
      rw [four_split p x hp0 hx0 h, add_assoc, ← hyz]
      push_cast; ring
    by_cases hp1 : p % 3 = 1
    · have : ∃ q, q.Prime ∧ q ∣ x ∧ q % 3 ≠ 1 := by
        by_contra hc
        push Not at hc
        exact hnot ⟨hp1, fun q hq hqx => hc q hq hqx⟩
      obtain ⟨q, hq, hqx, hq1⟩ := this
      have hqpx : q ∣ p * x := dvd_mul_of_dvd_right hqx p
      by_cases hq0 : q % 3 = 0
      · have hq3 : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
          (Nat.dvd_of_mod_eq_zero hq0)).symm
        subst hq3
        exact close 3 3 2 hqpx hqpx (by norm_num) (by norm_num) (by norm_num) rfl
      · obtain ⟨m, hm⟩ : ∃ m, 1 + q = 3 * m := ⟨(1 + q) / 3, by omega⟩
        exact close 1 q m (one_dvd _) hqpx one_pos hq.pos (by omega) hm
    · obtain ⟨m, hm⟩ : ∃ m, 1 + p = 3 * m := ⟨(1 + p) / 3, by omega⟩
      exact close 1 p m (one_dvd _) (dvd_mul_right p x) one_pos hp0 (by omega) hm

/-! ### Mordell's theorem in sharp "depth ≤ 1" form -/

/-- Fixed-first-denominator version of the bridge lemma for k = 4. -/
lemma rep_at (p x r u v m : ℕ) (hp : 0 < p) (hx : 0 < x) (h : p + r = 4 * x)
    (hu : u ∣ p * x) (hv : v ∣ p * x) (hu0 : 0 < u) (hv0 : 0 < v) (hm : 0 < m)
    (huv : u + v = r * m) :
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (4 : ℚ) / p = 1 / x + 1 / y + 1 / z := by
  obtain ⟨y, z, hy, hz, hyz⟩ :=
    rav_suff r (p * x) u v m (Nat.mul_pos hp hx) hu hv hu0 hv0 hm huv
  refine ⟨y, z, hy, hz, ?_⟩
  rw [add_assoc, ← hyz]
  have hp' : (p : ℚ) ≠ 0 := by positivity
  have hx' : (x : ℚ) ≠ 0 := by positivity
  have hQ : (p : ℚ) + r = 4 * x := by exact_mod_cast h
  push_cast
  rw [div_add_div _ _ hx' (mul_ne_zero hp' hx'),
    div_eq_div_iff hp' (mul_ne_zero hx' (mul_ne_zero hp' hx'))]
  linear_combination (-((p : ℚ) * x)) * hQ

set_option maxHeartbeats 4000000 in
/-- **Sharp Mordell theorem.** If p > 7 is prime and p is not in one of the six square classes
1, 121, 169, 289, 361, 529 (mod 840), then 4/p = 1/x + 1/y + 1/z with p < 4x ≤ p + 7, i.e. the first
denominator is one of the two smallest admissible values (Erdős–Straus depth ≤ 1). -/
theorem mordell_sharp (p : ℕ) (hp : p.Prime) (h7 : 7 < p)
    (hsq : ¬ (p % 840 = 1 ∨ p % 840 = 121 ∨ p % 840 = 169 ∨ p % 840 = 289 ∨
      p % 840 = 361 ∨ p % 840 = 529)) :
    ∃ x y z : ℕ, p < 4 * x ∧ 4 * x ≤ p + 7 ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / p = 1 / x + 1 / y + 1 / z := by
  have hp0 : 0 < p := hp.pos
  have hodd : p % 2 = 1 := by rcases hp.eq_two_or_odd with h | h <;> omega
  have nd : ∀ q, q.Prime → q ∣ p → q = p := fun q hq hqp =>
    (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
  have h3 : p % 3 ≠ 0 := fun h => by
    have := nd 3 Nat.prime_three (Nat.dvd_of_mod_eq_zero h); omega
  have h5 : p % 5 ≠ 0 := fun h => by
    have := nd 5 (by norm_num) (Nat.dvd_of_mod_eq_zero h); omega
  have h7' : p % 7 ≠ 0 := fun h => by
    have := nd 7 (by norm_num) (Nat.dvd_of_mod_eq_zero h); omega
  -- helper: produce the final existential from a representation at a given x
  have fin : ∀ x, p < 4 * x → 4 * x ≤ p + 7 →
      (∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (4 : ℚ) / p = 1 / x + 1 / y + 1 / z) →
      ∃ x y z : ℕ, p < 4 * x ∧ 4 * x ≤ p + 7 ∧ 0 < y ∧ 0 < z ∧
        (4 : ℚ) / p = 1 / x + 1 / y + 1 / z := by
    rintro x h1 h2 ⟨y, z, hy, hz, e⟩; exact ⟨x, y, z, h1, h2, hy, hz, e⟩
  rcases (by omega : p % 4 = 3 ∨ p % 4 = 1) with h4 | h4
  · -- r = 1
    obtain ⟨x, hx⟩ : ∃ x, p + 1 = 4 * x := ⟨(p + 1) / 4, by omega⟩
    exact fin x (by omega) (by omega) (rep_at p x 1 1 1 2 hp0 (by omega) hx (one_dvd _)
      (one_dvd _) one_pos one_pos two_pos rfl)
  obtain ⟨x, hx⟩ : ∃ x, p + 3 = 4 * x := ⟨(p + 3) / 4, by omega⟩
  have hx0 : 0 < x := by omega
  have d0 : ∀ q, q ∣ x → q ∣ p * x := fun q hq => Dvd.dvd.mul_left hq p
  rcases (by omega : p % 3 = 2 ∨ p % 3 = 1) with h3' | h3'
  · obtain ⟨m, hm⟩ : ∃ m, 1 + p = 3 * m := ⟨(1 + p) / 3, by omega⟩
    exact fin x (by omega) (by omega) (rep_at p x 3 1 p m hp0 hx0 hx (one_dvd _)
      (dvd_mul_right p x) one_pos hp0 (by omega) hm)
  rcases (by omega : p % 8 = 5 ∨ p % 8 = 1) with h8 | h8
  · -- x even: u = 1, v = 2
    exact fin x (by omega) (by omega) (rep_at p x 3 1 2 1 hp0 hx0 hx (one_dvd _)
      (d0 2 (by omega)) one_pos two_pos one_pos rfl)
  rcases (by omega : p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 1 ∨ p % 5 = 4) with h5' | h5' | h5' | h5'
  · -- 5 ∣ x : u = 1, v = 5
    exact fin x (by omega) (by omega) (rep_at p x 3 1 5 2 hp0 hx0 hx (one_dvd _)
      (d0 5 (by omega)) one_pos (by norm_num) two_pos rfl)
  · -- depth 1 : 2 ∣ x₁ and 5 ∣ x₁, u = 2, v = 5
    obtain ⟨x1, hx1⟩ : ∃ x1, p + 7 = 4 * x1 := ⟨(p + 7) / 4, by omega⟩
    have d1 : ∀ q, q ∣ x1 → q ∣ p * x1 := fun q hq => Dvd.dvd.mul_left hq p
    exact fin x1 (by omega) (by omega) (rep_at p x1 7 2 5 1 hp0 (by omega) hx1
      (d1 2 (by omega)) (d1 5 (by omega)) two_pos (by norm_num) one_pos rfl)
  all_goals
    obtain ⟨x1, hx1⟩ : ∃ x1, p + 7 = 4 * x1 := ⟨(p + 7) / 4, by omega⟩
    have d1 : ∀ q, q ∣ x1 → q ∣ p * x1 := fun q hq => Dvd.dvd.mul_left hq p
    rcases (by omega : p % 7 = 6 ∨ p % 7 = 3 ∨ p % 7 = 5 ∨
      p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) with h7'' | h7'' | h7'' | h7'' | h7'' | h7''
    · obtain ⟨m, hm⟩ : ∃ m, 1 + p = 7 * m := ⟨(1 + p) / 7, by omega⟩
      exact fin x1 (by omega) (by omega) (rep_at p x1 7 1 p m hp0 (by omega) hx1 (one_dvd _)
        (dvd_mul_right p x1) one_pos hp0 (by omega) hm)
    · obtain ⟨m, hm⟩ : ∃ m, 1 + x1 = 7 * m := ⟨(1 + x1) / 7, by omega⟩
      exact fin x1 (by omega) (by omega) (rep_at p x1 7 1 x1 m hp0 (by omega) hx1 (one_dvd _)
        (dvd_mul_left x1 p) one_pos (by omega) (by omega) hm)
    · obtain ⟨m, hm⟩ : ∃ m, 2 + p = 7 * m := ⟨(2 + p) / 7, by omega⟩
      exact fin x1 (by omega) (by omega) (rep_at p x1 7 2 p m hp0 (by omega) hx1
        (d1 2 (by omega)) (dvd_mul_right p x1) two_pos hp0 (by omega) hm)
    all_goals exfalso; omega
