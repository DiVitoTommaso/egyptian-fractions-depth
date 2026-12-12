import Egyptlean.Checker

/-!
# Symbolic certificate tables: theorems about whole residue classes

For a residue class p ≡ P (mod M), write p = P + M j and x = X + Q j with k X = P + r,
k Q = M, so that k x = p + r and k/p = 1/x + r/(p x).  A *template* is a divisor of p x
whose value is linear in j: 1, p, x, a fixed d with d ∣ X and d ∣ Q (so d ∣ x), or d p.
If two templates u, v satisfy r ∣ u + v identically in j, then (Rav) every p in the class
is representable.  `okEntry` checks this for one class; `chk` checks a whole table, one
entry per residue mod M; `rep_of_chk` turns a successful check into a theorem about all
n coprime to M outside a finite list of exceptional classes.
-/

namespace Egypt

/-- The basic split: k x = p + r and two divisors u, v of p x with r ∣ u + v. -/
theorem rep_of_split (k p x r u v : ℕ) (hp : 0 < p) (hx : 0 < x) (hu : 0 < u) (hv : 0 < v)
    (hk : k * x = p + r) (hdu : u ∣ p * x) (hdv : v ∣ p * x) (hr : r ∣ u + v) :
    EgRep k p := by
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
  refine ⟨x, U * w, V * w, hx, Nat.mul_pos hUp hwp, Nat.mul_pos hVp hwp, ?_⟩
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

/-- Divisor templates of p x. -/
inductive Tm where
  | one
  | pp
  | xx
  | dv (d : ℕ)
  | dp (d : ℕ)
  | xd (d : ℕ)
  | pxd (d : ℕ)
  deriving DecidableEq, Repr

/-- constant term (j = 0) -/
def Tm.al (P X : ℕ) : Tm → ℕ
  | .one => 1
  | .pp => P
  | .xx => X
  | .dv d => d
  | .dp d => d * P
  | .xd d => X / d
  | .pxd d => P * (X / d)

/-- coefficient of j -/
def Tm.be (P X M Q : ℕ) : Tm → ℕ
  | .one => 0
  | .pp => M
  | .xx => Q
  | .dv _ => 0
  | .dp d => d * M
  | .xd d => Q / d
  | .pxd d => P * (Q / d) + M * (X / d)

/-- coefficient of j² -/
def Tm.ga (M Q : ℕ) : Tm → ℕ
  | .pxd d => M * (Q / d)
  | _ => 0

def Tm.ok (X Q : ℕ) : Tm → Bool
  | .dv d => 0 < d && X % d == 0 && Q % d == 0
  | .dp d => 0 < d && X % d == 0 && Q % d == 0
  | .xd d => 0 < d && X % d == 0 && Q % d == 0
  | .pxd d => 0 < d && X % d == 0 && Q % d == 0
  | _ => true

def Tm.val (p x : ℕ) : Tm → ℕ
  | .one => 1
  | .pp => p
  | .xx => x
  | .dv d => d
  | .dp d => d * p
  | .xd d => x / d
  | .pxd d => p * (x / d)

theorem Tm.val_lin (t : Tm) (P X M Q j : ℕ) (h : t.ok X Q = true) :
    t.val (P + M * j) (X + Q * j) = t.al P X + t.be P X M Q * j + t.ga M Q * (j * j) := by
  cases t with
  | xd d =>
    simp only [Tm.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hd, hX⟩, hQ⟩ := h
    obtain ⟨a, rfl⟩ := Nat.dvd_of_mod_eq_zero hX
    obtain ⟨b, rfl⟩ := Nat.dvd_of_mod_eq_zero hQ
    simp only [Tm.val, Tm.al, Tm.be, Tm.ga]
    rw [show d * a + d * b * j = d * (a + b * j) by ring, Nat.mul_div_cancel_left _ hd,
      Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd]
    ring
  | pxd d =>
    simp only [Tm.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hd, hX⟩, hQ⟩ := h
    obtain ⟨a, rfl⟩ := Nat.dvd_of_mod_eq_zero hX
    obtain ⟨b, rfl⟩ := Nat.dvd_of_mod_eq_zero hQ
    simp only [Tm.val, Tm.al, Tm.be, Tm.ga]
    rw [show d * a + d * b * j = d * (a + b * j) by ring, Nat.mul_div_cancel_left _ hd,
      Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd]
    ring
  | _ => simp [Tm.val, Tm.al, Tm.be, Tm.ga]; try ring

theorem Tm.val_dvd (t : Tm) (P X M Q j : ℕ) (h : t.ok X Q = true) :
    t.val (P + M * j) (X + Q * j) ∣ (P + M * j) * (X + Q * j) := by
  have dx : ∀ d, X % d = 0 → Q % d = 0 → d ∣ X + Q * j := fun d h1 h2 =>
    Nat.dvd_add (Nat.dvd_of_mod_eq_zero h1) (Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h2) _)
  cases t with
  | one => exact one_dvd _
  | pp => exact Dvd.intro _ rfl
  | xx => exact Dvd.intro_left _ rfl
  | dv d =>
    simp only [Tm.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact Dvd.dvd.mul_left (dx d h.1.2 h.2) _
  | dp d =>
    simp only [Tm.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    simp only [Tm.val]
    rw [mul_comm d]
    exact Nat.mul_dvd_mul_left _ (dx d h.1.2 h.2)
  | xd d =>
    simp only [Tm.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact Dvd.dvd.mul_left (Nat.div_dvd_of_dvd (dx d h.1.2 h.2)) _
  | pxd d =>
    simp only [Tm.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact Nat.mul_dvd_mul_left _ (Nat.div_dvd_of_dvd (dx d h.1.2 h.2))

theorem Tm.val_pos (t : Tm) (P M j : ℕ) (X Q : ℕ) (hp : 0 < P + M * j) (hx : 0 < X + Q * j)
    (h : t.ok X Q = true) : 0 < t.val (P + M * j) (X + Q * j) := by
  cases t with
  | one => simp [Tm.val]
  | pp => exact hp
  | xx => exact hx
  | dv d =>
    simp only [Tm.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1
  | dp d =>
    simp only [Tm.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Nat.mul_pos h.1.1 hp
  | xd d =>
    simp only [Tm.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    have hdx : d ∣ X + Q * j := Nat.dvd_add (Nat.dvd_of_mod_eq_zero h.1.2)
      (Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h.2) _)
    exact Nat.div_pos (Nat.le_of_dvd hx hdx) h.1.1
  | pxd d =>
    simp only [Tm.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    have hdx : d ∣ X + Q * j := Nat.dvd_add (Nat.dvd_of_mod_eq_zero h.1.2)
      (Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h.2) _)
    exact Nat.mul_pos hp (Nat.div_pos (Nat.le_of_dvd hx hdx) h.1.1)

/-- Check one class p ≡ P (mod M) at shift r with templates a, b. -/
def okE (k M P X Q r : ℕ) (a b : Tm) : Bool :=
  0 < P && k * X == P + r && k * Q == M && a.ok X Q && b.ok X Q &&
    (a.al P X + b.al P X) % r == 0 && (a.be P X M Q + b.be P X M Q) % r == 0 &&
    (a.ga M Q + b.ga M Q) % r == 0

def okEntry (k M P r : ℕ) (a b : Tm) : Bool := okE k M P ((P + r) / k) (M / k) r a b

theorem okE_sound (k M P X Q r : ℕ) (a b : Tm) (h : okE k M P X Q r a b = true) (j : ℕ) :
    EgRep k (P + M * j) := by
  simp only [okE, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hP, hX⟩, hQ⟩, ha⟩, hb⟩, hal⟩, hbe⟩, hga⟩ := h
  have hp : 0 < P + M * j := by omega
  have hx : 0 < X + Q * j := by
    rcases Nat.eq_zero_or_pos X with h0 | h0
    · rw [h0, mul_zero] at hX; omega
    · omega
  apply rep_of_split k (P + M * j) (X + Q * j) r (a.val (P + M * j) (X + Q * j))
    (b.val (P + M * j) (X + Q * j)) hp hx (a.val_pos P M j X Q hp hx ha)
    (b.val_pos P M j X Q hp hx hb)
  · rw [mul_add, hX, ← mul_assoc, hQ]; ring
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

theorem okEntry_sound (k M P r : ℕ) (a b : Tm) (h : okEntry k M P r a b = true) (j : ℕ) :
    EgRep k (P + M * j) := okE_sound k M P _ _ r a b h j

/-- A table: one entry per residue c = c₀, c₀+1, … ; `none` is allowed only for classes not
coprime to M or listed in the exceptions E. -/
def chk (k M : ℕ) (E : List ℕ) : ℕ → List (Option (ℕ × Tm × Tm)) → Bool
  | _, [] => true
  | c, none :: t => (Nat.gcd c M != 1 || E.contains c) && chk k M E (c + 1) t
  | c, some (r, a, b) :: t => okEntry k M c r a b && chk k M E (c + 1) t

theorem chk_sound (k M : ℕ) (E : List ℕ) : ∀ (c : ℕ) (L : List (Option (ℕ × Tm × Tm))),
    chk k M E c L = true → ∀ i, i < L.length → Nat.gcd (c + i) M = 1 → c + i ∉ E →
    ∀ j, EgRep k (c + i + M * j) := by
  intro c L
  induction L generalizing c with
  | nil => intro _ i hi; simp at hi
  | cons e t ih =>
    intro h i hi hg hE j
    rcases i with _ | i
    · cases e with
      | none =>
        simp only [chk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
          List.contains_iff_mem] at h
        simp only [Nat.add_zero] at hg hE
        rcases h.1 with h1 | h1
        · exact absurd hg h1
        · exact absurd h1 hE
      | some v =>
        obtain ⟨r, a, b⟩ := v
        simp only [chk, Bool.and_eq_true] at h
        simpa using okEntry_sound k M c r a b h.1 j
    · have h2 : chk k M E (c + 1) t = true := by
        cases e with
        | none => simp only [chk, Bool.and_eq_true] at h; exact h.2
        | some v => obtain ⟨r, a, b⟩ := v; simp only [chk, Bool.and_eq_true] at h; exact h.2
      have := ih (c + 1) h2 i (by simp at hi; omega) (by rw [show c + 1 + i = c + (i + 1) by ring]; exact hg) (by
        intro hm; apply hE; rwa [show c + 1 + i = c + (i + 1) by ring] at hm) j
      rwa [show c + 1 + i = c + (i + 1) by ring] at this

/-- From a checked full table (length M, starting at 0): every n coprime to M whose residue
is not exceptional is representable. -/
theorem rep_of_chk (k M : ℕ) (hM : 0 < M) (E : List ℕ) (L : List (Option (ℕ × Tm × Tm)))
    (h : chk k M E 0 L = true) (hl : L.length = M) (n : ℕ) (hn : Nat.Coprime n M)
    (hE : n % M ∉ E) : EgRep k n := by
  have hg : Nat.gcd (0 + n % M) M = 1 := by
    rw [Nat.zero_add, ← Nat.gcd_rec]
    exact hn.symm
  have := chk_sound k M E 0 L h (n % M) (by rw [hl]; exact Nat.mod_lt _ hM) hg
    (by simpa using hE) (n / M)
  rwa [Nat.zero_add, Nat.mod_add_div] at this

end Egypt
