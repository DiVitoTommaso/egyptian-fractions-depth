import Egyptlean.Tree6
import Egyptlean.Tab7_27720
import Egyptlean.Reduce

/-!
# Stewart-type theorems for 6/n and 7/n

From tables modulo 27720 and induction over prime factors:

* `six`: 6/n is a sum of three unit fractions for every n ≥ 2 with n ≢ 1 (mod 180) (from the
  covering tree `Tree6` modulo 27720, whose only open classes are ≡ 1 mod 180);
* `seven`: 7/n is a sum of three unit fractions for every n ≥ 2 with n ≢ 1 (mod 210) and
  n ≢ 2 (mod 420).  (7/2 > 3 is not a sum of three unit fractions, so the class 2 mod 420,
  n = 2m with m ≡ 1 mod 210, cannot be dropped from the hypothesis in this form.)
-/

namespace StewartSmall
open Egypt

theorem E7 : ∀ x ∈ Tab7_27720.E, x % 210 = 1 := by decide +kernel

theorem small_prime (p : ℕ) (hp : p.Prime) (hc : ¬ Nat.Coprime p 27720) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
  rw [Nat.Prime.coprime_iff_not_dvd hp, not_not,
    show (27720 : ℕ) = 2 ^ 3 * 3 ^ 2 * 5 * 7 * 11 by norm_num] at hc
  repeat' rcases (Nat.Prime.dvd_mul hp).1 hc with hc | hc
  all_goals first
    | (have e := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2)).1
        (hp.dvd_of_dvd_pow hc); omega)
    | (have e := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2)).1 hc; omega)
    | (have e := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)).1
        (hp.dvd_of_dvd_pow hc); omega)
    | (have e := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)).1 hc; omega)
    | (have e := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).1 hc; omega)
    | (have e := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)).1 hc; omega)
    | (have e := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11)).1 hc; omega)

/-- **6/n is a sum of three unit fractions for every n ≥ 2 with n ≢ 1 (mod 180).** -/
theorem six : ∀ n, 2 ≤ n → n % 180 ≠ 1 → EgRep 6 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h2 h1
  obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; omega
    · exact h0
  by_cases hc : Nat.Coprime p 27720
  · by_cases hp1 : p % 180 = 1
    · have hm1 : m % 180 ≠ 1 := by
        intro hm1; apply h1; rw [Nat.mul_mod, hp1, hm1]
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have : m = 1 := by omega
        subst this
        simp at h1
        exact h1 hp1
      have hlt : m < p * m := by have := hp.two_le; nlinarith
      rw [mul_comm]
      exact rep_mul 6 m p hp.pos (ih m hlt hm2 hm1)
    · apply rep_mul 6 p m hm
      exact Tree6.cover p hc hp1
  · apply rep_mul 6 p m hm
    rcases small_prime p hp hc with rfl | rfl | rfl | rfl | rfl
    · exact rep_of_okOne 6 2 1 1 1 (by decide)
    · exact rep_of_okOne 6 3 1 2 2 (by decide)
    · exact rep_of_okOne 6 5 1 6 30 (by decide)
    · exact rep_of_okOne 6 7 2 3 42 (by decide)
    · exact rep_of_okOne 6 11 2 23 506 (by decide)

/-- **7/n is a sum of three unit fractions for every n ≥ 2 with n ≢ 1 (mod 210) and
n ≢ 2 (mod 420).** -/
theorem seven : ∀ n, 2 ≤ n → n % 210 ≠ 1 → n % 420 ≠ 2 → EgRep 7 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h2 h1 h22
  obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; omega
    · exact h0
  by_cases hc : Nat.Coprime p 27720
  · by_cases hp1 : p % 210 = 1
    · have hm1 : m % 210 ≠ 1 := by
        intro hm1; apply h1; rw [Nat.mul_mod, hp1, hm1]
      have hm22 : m % 420 ≠ 2 := by
        intro hm2; apply h22
        have hp4 : p % 420 = 1 ∨ p % 420 = 211 := by omega
        rw [Nat.mul_mod, hm2]
        rcases hp4 with h | h <;> rw [h]
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have : m = 1 := by omega
        subst this
        simp at h1
        exact h1 hp1
      have hlt : m < p * m := by have := hp.two_le; nlinarith
      rw [mul_comm]
      exact rep_mul 7 m p hp.pos (ih m hlt hm2 hm1 hm22)
    · apply rep_mul 7 p m hm
      apply Tab7_27720.sharp p hc
      intro hE
      apply hp1
      rw [← Nat.mod_mod_of_dvd p (show 210 ∣ 27720 by norm_num)]
      exact E7 _ hE
  · rcases small_prime p hp hc with rfl | rfl | rfl | rfl | rfl
    · -- p = 2
      rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
      · have ht0 : 0 < t := by omega
        rw [show 2 * m = 4 * t by omega]
        exact rep_mul 7 4 t ht0 (rep_of_okOne 7 4 1 2 4 (by decide))
      · have hm3 : 2 ≤ m := by omega
        have hm1 : m % 210 ≠ 1 := by omega
        have hm22 : m % 420 ≠ 2 := by omega
        rw [mul_comm]
        exact rep_mul 7 m 2 (by norm_num) (ih m (by omega) hm3 hm1 hm22)
    · exact rep_mul 7 3 m hm (rep_of_okOne 7 3 1 1 3 (by decide))
    · exact rep_mul 7 5 m hm (rep_of_okOne 7 5 1 3 15 (by decide))
    · exact rep_mul 7 7 m hm (rep_of_okOne 7 7 2 3 6 (by decide))
    · exact rep_mul 7 11 m hm (rep_of_okOne 7 11 2 8 88 (by decide))

end StewartSmall
