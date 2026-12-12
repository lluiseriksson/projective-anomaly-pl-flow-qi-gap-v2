/-
  LinearAlgebraBase.lean
  Standalone zero-Mathlib Lean 4.36.0 foundations for:
  - Commutative rings, fields, and linearly ordered fields
  - Concrete inhabited exact rational field `Q` and Eisenstein cyclotomic field `EisensteinQ = Q[omega_3]`
  - Finite sums over `Fin n`, vectors `Vec n R`, matrices `Mat n R`, trace, commutators, inner products
  - Core theorems: trace cyclicity, commutator tracelessness, conjugation invariance,
    finite-dimensional Cauchy-Schwarz inequality, symmetric quadratic expansion.
-/

namespace ProjectiveAnomalyPLQI

/-- Commutative ring with unity, stated with explicit operations so zero external libraries are needed. -/
class CommRingOps (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

/-- Commutative field extending `CommRingOps`. -/
class FieldOps (K : Type) extends CommRingOps K where
  inv : K → K
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one

/-- Linearly ordered field extending `FieldOps`. -/
class OrderedFieldOps (F : Type) extends FieldOps F where
  le : F → F → Prop
  le_refl : ∀ a : F, le a a
  le_trans : ∀ {a b c : F}, le a b → le b c → le a c
  le_antisymm : ∀ {a b : F}, le a b → le b a → a = b
  le_total : ∀ a b : F, le a b ∨ le b a
  add_le_add_left : ∀ {a b : F}, le a b → ∀ c : F, le (add c a) (add c b)
  mul_nonneg : ∀ {a b : F}, le zero a → le zero b → le zero (mul a b)

section RingLemmas
variable {R : Type} [CommRingOps R]

def rSub (a b : R) : R := CommRingOps.add a (CommRingOps.neg b)

def rNatCast : Nat → R
  | 0 => CommRingOps.zero
  | n + 1 => CommRingOps.add (rNatCast n) CommRingOps.one

def rPow (a : R) : Nat → R
  | 0 => CommRingOps.one
  | n + 1 => CommRingOps.mul (rPow a n) a

theorem add_zero (a : R) : CommRingOps.add a CommRingOps.zero = a := by
  rw [CommRingOps.add_comm, CommRingOps.zero_add]

theorem neg_add (a : R) : CommRingOps.add (CommRingOps.neg a) a = CommRingOps.zero := by
  rw [CommRingOps.add_comm, CommRingOps.add_neg]

theorem mul_one (a : R) : CommRingOps.mul a CommRingOps.one = a := by
  rw [CommRingOps.mul_comm, CommRingOps.one_mul]

theorem right_distrib (a b c : R) :
    CommRingOps.mul (CommRingOps.add a b) c =
      CommRingOps.add (CommRingOps.mul a c) (CommRingOps.mul b c) := by
  rw [CommRingOps.mul_comm, CommRingOps.left_distrib,
      CommRingOps.mul_comm c a, CommRingOps.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : CommRingOps.add a b = CommRingOps.add a c) : b = c := by
  have h1 := congrArg (CommRingOps.add (CommRingOps.neg a)) h
  rw [← CommRingOps.add_assoc, ← CommRingOps.add_assoc, neg_add,
      CommRingOps.zero_add, CommRingOps.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : CommRingOps.add a c = CommRingOps.add b c) : a = b := by
  rw [CommRingOps.add_comm a c, CommRingOps.add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : R) : CommRingOps.mul a CommRingOps.zero = CommRingOps.zero := by
  have h : CommRingOps.add (CommRingOps.mul a CommRingOps.zero) (CommRingOps.mul a CommRingOps.zero) =
           CommRingOps.add (CommRingOps.mul a CommRingOps.zero) CommRingOps.zero := by
    rw [← CommRingOps.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : CommRingOps.mul CommRingOps.zero a = CommRingOps.zero := by
  rw [CommRingOps.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : CommRingOps.add a b = CommRingOps.zero) :
    CommRingOps.neg a = b := by
  apply add_left_cancel (a := a)
  rw [CommRingOps.add_neg, h]

theorem neg_zero : CommRingOps.neg (CommRingOps.zero : R) = CommRingOps.zero :=
  neg_eq_of_add_eq_zero (add_zero CommRingOps.zero)

theorem neg_neg (a : R) : CommRingOps.neg (CommRingOps.neg a) = a :=
  neg_eq_of_add_eq_zero (neg_add a)

theorem neg_add_distrib (a b : R) :
    CommRingOps.neg (CommRingOps.add a b) = CommRingOps.add (CommRingOps.neg a) (CommRingOps.neg b) := by
  apply neg_eq_of_add_eq_zero
  rw [CommRingOps.add_assoc, ← CommRingOps.add_assoc b, CommRingOps.add_comm b (CommRingOps.neg a),
      CommRingOps.add_assoc (CommRingOps.neg a), CommRingOps.add_neg, add_zero, CommRingOps.add_neg]

theorem mul_neg (a b : R) : CommRingOps.mul a (CommRingOps.neg b) = CommRingOps.neg (CommRingOps.mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← CommRingOps.left_distrib, CommRingOps.add_neg, mul_zero]

theorem neg_mul (a b : R) : CommRingOps.mul (CommRingOps.neg a) b = CommRingOps.neg (CommRingOps.mul a b) := by
  rw [CommRingOps.mul_comm, mul_neg, CommRingOps.mul_comm]

theorem neg_mul_neg (a b : R) :
    CommRingOps.mul (CommRingOps.neg a) (CommRingOps.neg b) = CommRingOps.mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : R) : rSub a a = CommRingOps.zero := CommRingOps.add_neg a

theorem sub_zero (a : R) : rSub a CommRingOps.zero = a := by
  unfold rSub; rw [neg_zero, add_zero]

theorem sub_eq_zero_iff {a b : R} : rSub a b = CommRingOps.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => CommRingOps.add x b) h
    simp only [rSub] at h1
    rw [CommRingOps.add_assoc, neg_add, add_zero, CommRingOps.zero_add] at h1
    exact h1
  · intro h; subst h; exact sub_self a

theorem mul_sub (a b c : R) :
    CommRingOps.mul a (rSub b c) = rSub (CommRingOps.mul a b) (CommRingOps.mul a c) := by
  unfold rSub; rw [CommRingOps.left_distrib, mul_neg]

theorem sub_mul (a b c : R) :
    CommRingOps.mul (rSub a b) c = rSub (CommRingOps.mul a c) (CommRingOps.mul b c) := by
  unfold rSub; rw [right_distrib, neg_mul]

theorem add_left_comm (a b c : R) :
    CommRingOps.add a (CommRingOps.add b c) = CommRingOps.add b (CommRingOps.add a c) := by
  rw [← CommRingOps.add_assoc, CommRingOps.add_comm a b, CommRingOps.add_assoc]

theorem add_right_comm (a b c : R) :
    CommRingOps.add (CommRingOps.add a b) c = CommRingOps.add (CommRingOps.add a c) b := by
  rw [CommRingOps.add_assoc, CommRingOps.add_comm b c, ← CommRingOps.add_assoc]

theorem add_add_add_comm (a b c d : R) :
    CommRingOps.add (CommRingOps.add a b) (CommRingOps.add c d) =
      CommRingOps.add (CommRingOps.add a c) (CommRingOps.add b d) := by
  rw [CommRingOps.add_assoc, add_left_comm b c d, ← CommRingOps.add_assoc]

theorem mul_left_comm (a b c : R) :
    CommRingOps.mul a (CommRingOps.mul b c) = CommRingOps.mul b (CommRingOps.mul a c) := by
  rw [← CommRingOps.mul_assoc, CommRingOps.mul_comm a b, CommRingOps.mul_assoc]

theorem rPow_add (a : R) (m n : Nat) :
    rPow a (m + n) = CommRingOps.mul (rPow a m) (rPow a n) := by
  induction n with
  | zero => simp [rPow, mul_one]
  | succ k ih =>
    rw [Nat.add_succ, rPow, ih, rPow, CommRingOps.mul_assoc]

end RingLemmas

section FieldLemmas
variable {K : Type} [FieldOps K]

theorem inv_mul_cancel {a : K} (h : a ≠ CommRingOps.zero) :
    CommRingOps.mul (FieldOps.inv a) a = CommRingOps.one := by
  rw [CommRingOps.mul_comm]; exact FieldOps.mul_inv_cancel a h

theorem mul_eq_zero_iff {a b : K} :
    CommRingOps.mul a b = CommRingOps.zero ↔ a = CommRingOps.zero ∨ b = CommRingOps.zero := by
  constructor
  · intro h
    by_cases ha : a = CommRingOps.zero
    · exact Or.inl ha
    · right
      have h1 := congrArg (CommRingOps.mul (FieldOps.inv a)) h
      rw [← CommRingOps.mul_assoc, inv_mul_cancel ha, CommRingOps.one_mul, mul_zero] at h1
      exact h1
  · rintro (rfl | rfl)
    · exact zero_mul b
    · exact mul_zero a

theorem mul_left_cancel_ne_zero {a b c : K} (ha : a ≠ CommRingOps.zero)
    (h : CommRingOps.mul a b = CommRingOps.mul a c) : b = c := by
  have h1 := congrArg (CommRingOps.mul (FieldOps.inv a)) h
  rw [← CommRingOps.mul_assoc, ← CommRingOps.mul_assoc, inv_mul_cancel ha,
      CommRingOps.one_mul, CommRingOps.one_mul] at h1
  exact h1

theorem inv_ne_zero {a : K} (ha : a ≠ CommRingOps.zero) : FieldOps.inv a ≠ CommRingOps.zero := by
  intro h0
  have h1 := FieldOps.mul_inv_cancel a ha
  rw [h0, mul_zero] at h1
  exact FieldOps.zero_ne_one h1

theorem rPow_ne_zero {a : K} (ha : a ≠ CommRingOps.zero) (k : Nat) :
    rPow a k ≠ CommRingOps.zero := by
  induction k with
  | zero => intro h; exact FieldOps.zero_ne_one h.symm
  | succ m ih =>
    intro h
    rcases mul_eq_zero_iff.mp h with h1 | h2
    · exact ih h1
    · exact ha h2

end FieldLemmas

section OrderedFieldLemmas
variable {F : Type} [OrderedFieldOps F]

def fLt (a b : F) : Prop := OrderedFieldOps.le a b ∧ a ≠ b

theorem add_le_add_right {a b : F} (h : OrderedFieldOps.le a b) (c : F) :
    OrderedFieldOps.le (CommRingOps.add a c) (CommRingOps.add b c) := by
  rw [CommRingOps.add_comm a c, CommRingOps.add_comm b c]
  exact OrderedFieldOps.add_le_add_left h c

theorem add_le_add {a b c d : F}
    (h1 : OrderedFieldOps.le a b) (h2 : OrderedFieldOps.le c d) :
    OrderedFieldOps.le (CommRingOps.add a c) (CommRingOps.add b d) :=
  OrderedFieldOps.le_trans (add_le_add_right h1 c) (OrderedFieldOps.add_le_add_left h2 b)

theorem sub_nonneg_of_le {a b : F} (h : OrderedFieldOps.le a b) :
    OrderedFieldOps.le CommRingOps.zero (rSub b a) := by
  have h1 := add_le_add_right h (CommRingOps.neg a)
  rw [CommRingOps.add_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : F} (h : OrderedFieldOps.le CommRingOps.zero (rSub b a)) :
    OrderedFieldOps.le a b := by
  have h1 := add_le_add_right h a
  simp only [rSub] at h1
  rw [CommRingOps.zero_add, CommRingOps.add_assoc, neg_add, add_zero] at h1
  exact h1

theorem neg_nonneg_of_nonpos {a : F} (h : OrderedFieldOps.le a CommRingOps.zero) :
    OrderedFieldOps.le CommRingOps.zero (CommRingOps.neg a) := by
  have h1 := sub_nonneg_of_le h
  simp only [rSub, CommRingOps.zero_add] at h1
  exact h1

theorem neg_le_neg {a b : F} (h : OrderedFieldOps.le a b) :
    OrderedFieldOps.le (CommRingOps.neg b) (CommRingOps.neg a) := by
  have h1 := sub_nonneg_of_le h
  have h2 := OrderedFieldOps.add_le_add_left h1 (CommRingOps.neg b)
  simp only [rSub] at h2
  rw [add_zero, ← CommRingOps.add_assoc, neg_add, CommRingOps.zero_add] at h2
  exact h2

theorem sq_nonneg (a : F) : OrderedFieldOps.le CommRingOps.zero (CommRingOps.mul a a) := by
  rcases OrderedFieldOps.le_total CommRingOps.zero a with h | h
  · exact OrderedFieldOps.mul_nonneg h h
  · have hn := neg_nonneg_of_nonpos h
    have hsq := OrderedFieldOps.mul_nonneg hn hn
    rw [neg_mul_neg] at hsq
    exact hsq

theorem zero_le_one : OrderedFieldOps.le (CommRingOps.zero : F) CommRingOps.one := by
  have h := sq_nonneg (CommRingOps.one : F)
  rw [CommRingOps.one_mul] at h
  exact h

theorem zero_lt_one : fLt (CommRingOps.zero : F) CommRingOps.one :=
  ⟨zero_le_one, FieldOps.zero_ne_one⟩

theorem mul_le_mul_of_nonneg_left {a b c : F}
    (h : OrderedFieldOps.le a b) (hc : OrderedFieldOps.le CommRingOps.zero c) :
    OrderedFieldOps.le (CommRingOps.mul c a) (CommRingOps.mul c b) := by
  apply le_of_sub_nonneg
  rw [← mul_sub]
  exact OrderedFieldOps.mul_nonneg hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : F}
    (h : OrderedFieldOps.le a b) (hc : OrderedFieldOps.le CommRingOps.zero c) :
    OrderedFieldOps.le (CommRingOps.mul a c) (CommRingOps.mul b c) := by
  rw [CommRingOps.mul_comm a c, CommRingOps.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem lt_of_le_of_lt {a b c : F} (h1 : OrderedFieldOps.le a b) (h2 : fLt b c) : fLt a c := by
  refine ⟨OrderedFieldOps.le_trans h1 h2.1, ?_⟩
  intro heq
  subst heq
  exact h2.2 (OrderedFieldOps.le_antisymm h2.1 h1)

theorem lt_of_lt_of_le {a b c : F} (h1 : fLt a b) (h2 : OrderedFieldOps.le b c) : fLt a c := by
  refine ⟨OrderedFieldOps.le_trans h1.1 h2, ?_⟩
  intro heq
  subst heq
  exact h1.2 (OrderedFieldOps.le_antisymm h1.1 h2)

theorem lt_trans {a b c : F} (h1 : fLt a b) (h2 : fLt b c) : fLt a c :=
  lt_of_le_of_lt h1.1 h2

theorem add_lt_add_left {a b : F} (h : fLt a b) (c : F) :
    fLt (CommRingOps.add c a) (CommRingOps.add c b) := by
  refine ⟨OrderedFieldOps.add_le_add_left h.1 c, ?_⟩
  intro heq
  exact h.2 (add_left_cancel heq)

theorem add_pos_of_pos_of_nonneg {a b : F} (ha : fLt CommRingOps.zero a)
    (hb : OrderedFieldOps.le CommRingOps.zero b) :
    fLt CommRingOps.zero (CommRingOps.add a b) := by
  have h1 : OrderedFieldOps.le a (CommRingOps.add a b) := by
    have := OrderedFieldOps.add_le_add_left hb a
    rw [add_zero] at this
    exact this
  exact lt_of_lt_of_le ha h1

theorem mul_pos {a b : F} (ha : fLt CommRingOps.zero a) (hb : fLt CommRingOps.zero b) :
    fLt CommRingOps.zero (CommRingOps.mul a b) := by
  refine ⟨OrderedFieldOps.mul_nonneg ha.1 hb.1, ?_⟩
  intro heq
  rcases mul_eq_zero_iff.mp heq.symm with h1 | h2
  · exact ha.2 h1.symm
  · exact hb.2 h2.symm

theorem inv_pos {a : F} (ha : fLt CommRingOps.zero a) : fLt CommRingOps.zero (FieldOps.inv a) := by
  have ha_ne : a ≠ CommRingOps.zero := ha.2.symm
  rcases OrderedFieldOps.le_total CommRingOps.zero (FieldOps.inv a) with h | h
  · refine ⟨h, ?_⟩
    intro heq
    exact inv_ne_zero ha_ne heq.symm
  · exfalso
    have hneg := neg_nonneg_of_nonpos h
    have hmul := OrderedFieldOps.mul_nonneg ha.1 hneg
    rw [mul_neg, FieldOps.mul_inv_cancel a ha_ne] at hmul
    have h1 := OrderedFieldOps.add_le_add_left hmul CommRingOps.one
    rw [add_zero, CommRingOps.add_neg] at h1
    exact FieldOps.zero_ne_one (OrderedFieldOps.le_antisymm zero_le_one h1)

theorem natCast_pos {n : Nat} (hn : 0 < n) : fLt (CommRingOps.zero : F) (rNatCast n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [rNatCast, CommRingOps.zero_add]
      exact zero_lt_one
    | succ m =>
      have hk : 0 < m + 1 := Nat.succ_pos m
      have hih := ih hk
      simp only [rNatCast]
      exact add_pos_of_pos_of_nonneg hih zero_le_one

theorem natCast_ne_zero {n : Nat} (hn : 0 < n) : (rNatCast n : F) ≠ CommRingOps.zero :=
  (natCast_pos (F := F) hn).2.symm

theorem two_pos : fLt (CommRingOps.zero : F) (CommRingOps.add CommRingOps.one CommRingOps.one) :=
  add_pos_of_pos_of_nonneg zero_lt_one zero_le_one

theorem two_ne_zero : (CommRingOps.add CommRingOps.one CommRingOps.one : F) ≠ CommRingOps.zero :=
  two_pos.2.symm

end OrderedFieldLemmas

/-! ### Finite Sums over `Fin n` -/

def finSum {R : Type} [CommRingOps R] : {n : Nat} → (Fin n → R) → R
  | 0, _ => CommRingOps.zero
  | n + 1, f => CommRingOps.add (finSum (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

section FinSumLemmas
variable {R : Type} [CommRingOps R]

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (CommRingOps.zero : R)) = CommRingOps.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum, ih, add_zero]

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum (fun i => CommRingOps.add (f i) (g i)) = CommRingOps.add (finSum f) (finSum g) := by
  induction n with
  | zero => simp only [finSum, add_zero]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc), add_add_add_comm]

theorem finSum_neg {n : Nat} (f : Fin n → R) :
    finSum (fun i => CommRingOps.neg (f i)) = CommRingOps.neg (finSum f) := by
  induction n with
  | zero => simp only [finSum, neg_zero]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), neg_add_distrib]

theorem finSum_sub {n : Nat} (f g : Fin n → R) :
    finSum (fun i => rSub (f i) (g i)) = rSub (finSum f) (finSum g) := by
  unfold rSub
  rw [finSum_add, finSum_neg]

theorem finSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    finSum (fun i => CommRingOps.mul c (f i)) = CommRingOps.mul c (finSum f) := by
  induction n with
  | zero => simp only [finSum, mul_zero]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), ← CommRingOps.left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    finSum (fun i => CommRingOps.mul (f i) c) = CommRingOps.mul (finSum f) c := by
  induction n with
  | zero => simp only [finSum, zero_mul]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), ← right_distrib]

theorem finSum_const (n : Nat) (c : R) :
    finSum (fun _ : Fin n => c) = CommRingOps.mul (rNatCast n) c := by
  induction n with
  | zero => simp only [finSum, rNatCast, zero_mul]
  | succ k ih =>
    simp only [finSum, rNatCast]
    rw [ih, right_distrib, CommRingOps.one_mul]

/-- Exchange of order of summation for double finite sums `∑_i ∑_j f i j = ∑_j ∑_i f i j`. -/
theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → R) :
    finSum (fun i => finSum (fun j => f i j)) =
      finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero n
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

theorem finSum_single {n : Nat} (k : Fin n) (f : Fin n → R)
    (h0 : ∀ i : Fin n, i ≠ k → f i = CommRingOps.zero) :
    finSum f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [finSum]
    by_cases hk : k = Fin.last m
    · subst hk
      have hz : finSum (fun i : Fin m => f i.castSucc) = CommRingOps.zero := by
        rw [finSum_congr (fun i => h0 i.castSucc (by intro h; have := congrArg Fin.val h; simp at this; omega))]
        exact finSum_zero m
      rw [hz, CommRingOps.zero_add]
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hk
      have hlast : f (Fin.last m) = CommRingOps.zero :=
        h0 (Fin.last m) (by intro h; have := congrArg Fin.val h; simp at this; omega)
      rw [hlast, add_zero]
      exact ih j (fun i => f i.castSucc) (fun i hi => h0 i.castSucc (fun heq => hi (Fin.castSucc_inj.mp heq)))

end FinSumLemmas

section FinSumOrder
variable {F : Type} [OrderedFieldOps F]

theorem finSum_nonneg {n : Nat} {f : Fin n → F}
    (h : ∀ i : Fin n, OrderedFieldOps.le CommRingOps.zero (f i)) :
    OrderedFieldOps.le CommRingOps.zero (finSum f) := by
  induction n with
  | zero => exact OrderedFieldOps.le_refl CommRingOps.zero
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last k)
    have h3 := add_le_add h1 h2
    rw [add_zero] at h3
    exact h3

theorem finSum_le_finSum {n : Nat} {f g : Fin n → F}
    (h : ∀ i : Fin n, OrderedFieldOps.le (f i) (g i)) :
    OrderedFieldOps.le (finSum f) (finSum g) := by
  apply le_of_sub_nonneg
  rw [← finSum_sub]
  exact finSum_nonneg (fun i => sub_nonneg_of_le (h i))

end FinSumOrder

/-! ### Finite Vectors, Matrices, Trace, Commutators, and Inner Products -/

abbrev Vec (n : Nat) (R : Type) := Fin n → R
abbrev Mat (n : Nat) (R : Type) := Fin n → Fin n → R

section MatrixOps
variable {R : Type} [CommRingOps R]

def vecZero (n : Nat) : Vec n R := fun _ => CommRingOps.zero
def vecAdd {n : Nat} (u v : Vec n R) : Vec n R := fun i => CommRingOps.add (u i) (v i)
def vecNeg {n : Nat} (u : Vec n R) : Vec n R := fun i => CommRingOps.neg (u i)
def vecSub {n : Nat} (u v : Vec n R) : Vec n R := fun i => rSub (u i) (v i)
def vecSmul {n : Nat} (c : R) (u : Vec n R) : Vec n R := fun i => CommRingOps.mul c (u i)

def dot {n : Nat} (u v : Vec n R) : R := finSum (fun i => CommRingOps.mul (u i) (v i))
def normSq {n : Nat} (u : Vec n R) : R := dot u u

def matZero (n : Nat) : Mat n R := fun _ _ => CommRingOps.zero
def matId (n : Nat) : Mat n R := fun i j => if i = j then CommRingOps.one else CommRingOps.zero
def matAdd {n : Nat} (A B : Mat n R) : Mat n R := fun i j => CommRingOps.add (A i j) (B i j)
def matSub {n : Nat} (A B : Mat n R) : Mat n R := fun i j => rSub (A i j) (B i j)
def matSmul {n : Nat} (c : R) (A : Mat n R) : Mat n R := fun i j => CommRingOps.mul c (A i j)
def matTrans {n : Nat} (A : Mat n R) : Mat n R := fun i j => A j i
def matMul {n : Nat} (A B : Mat n R) : Mat n R :=
  fun i j => finSum (fun k => CommRingOps.mul (A i k) (B k j))
def matVec {n : Nat} (A : Mat n R) (v : Vec n R) : Vec n R :=
  fun i => finSum (fun j => CommRingOps.mul (A i j) (v j))
def matTrace {n : Nat} (A : Mat n R) : R := finSum (fun i => A i i)
def matComm {n : Nat} (A B : Mat n R) : Mat n R := matSub (matMul A B) (matMul B A)

def matPow {n : Nat} (A : Mat n R) : Nat → Mat n R
  | 0 => matId n
  | k + 1 => matMul (matPow A k) A

def IsSymMat {n : Nat} (A : Mat n R) : Prop := ∀ i j, A i j = A j i

/-- Theorem 1.1: Trace is additive. -/
theorem matTrace_add {n : Nat} (A B : Mat n R) :
    matTrace (matAdd A B) = CommRingOps.add (matTrace A) (matTrace B) :=
  finSum_add (fun i => A i i) (fun i => B i i)

/-- Theorem 1.2: Trace is homogeneous under scalar multiplication. -/
theorem matTrace_smul {n : Nat} (c : R) (A : Mat n R) :
    matTrace (matSmul c A) = CommRingOps.mul c (matTrace A) :=
  finSum_mul_left c (fun i => A i i)

/-- Theorem 1.3: Trace of the `n × n` identity matrix equals `n`. -/
theorem matTrace_id (n : Nat) :
    matTrace (matId n : Mat n R) = rNatCast n := by
  unfold matTrace matId
  have h1 : (fun i : Fin n => if i = i then (CommRingOps.one : R) else CommRingOps.zero) =
            (fun _ : Fin n => CommRingOps.one) := by
    funext i; simp
  rw [h1, finSum_const, mul_one]

/-- Theorem 1.4: Exact cyclicity of finite-dimensional matrix trace `tr(A B) = tr(B A)`. -/
theorem matTrace_mul_comm {n : Nat} (A B : Mat n R) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  unfold matTrace matMul
  rw [finSum_comm]
  apply finSum_congr
  intro k
  apply finSum_congr
  intro i
  exact CommRingOps.mul_comm (A i k) (B k i)

/-- Theorem 1.5: Every finite-dimensional matrix commutator is identically traceless `tr([A, B]) = 0`. -/
theorem matTrace_commutator_zero {n : Nat} (A B : Mat n R) :
    matTrace (matComm A B) = CommRingOps.zero := by
  unfold matComm matSub matTrace
  rw [finSum_sub]
  change rSub (matTrace (matMul A B)) (matTrace (matMul B A)) = CommRingOps.zero
  rw [matTrace_mul_comm A B, sub_self]

/-- Theorem 1.6: Associativity of finite matrix multiplication. -/
theorem matMul_assoc {n : Nat} (A B C : Mat n R) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  calc
    finSum (fun k => CommRingOps.mul (finSum (fun l => CommRingOps.mul (A i l) (B l k))) (C k j))
        = finSum (fun k => finSum (fun l => CommRingOps.mul (CommRingOps.mul (A i l) (B l k)) (C k j))) := by
          apply finSum_congr; intro k; rw [← finSum_mul_right]
    _ = finSum (fun l => finSum (fun k => CommRingOps.mul (CommRingOps.mul (A i l) (B l k)) (C k j))) := by
          rw [finSum_comm]
    _ = finSum (fun l => finSum (fun k => CommRingOps.mul (A i l) (CommRingOps.mul (B l k) (C k j)))) := by
          apply finSum_congr; intro l; apply finSum_congr; intro k; rw [CommRingOps.mul_assoc]
    _ = finSum (fun l => CommRingOps.mul (A i l) (finSum (fun k => CommRingOps.mul (B l k) (C k j)))) := by
          apply finSum_congr; intro l; rw [finSum_mul_left]

theorem matMul_id_left {n : Nat} (A : Mat n R) : matMul (matId n) A = A := by
  funext i j
  unfold matMul matId
  rw [finSum_single i]
  · simp [CommRingOps.one_mul]
  · intro k hk
    have hne : i ≠ k := Ne.symm hk
    simp [hne, zero_mul]

theorem matMul_id_right {n : Nat} (A : Mat n R) : matMul A (matId n) = A := by
  funext i j
  unfold matMul matId
  rw [finSum_single j]
  · simp [mul_one]
  · intro k hk
    simp [hk, mul_zero]

theorem matVec_mul {n : Nat} (A B : Mat n R) (v : Vec n R) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i
  unfold matVec matMul
  calc
    finSum (fun j => CommRingOps.mul (finSum (fun k => CommRingOps.mul (A i k) (B k j))) (v j))
        = finSum (fun j => finSum (fun k => CommRingOps.mul (CommRingOps.mul (A i k) (B k j)) (v j))) := by
          apply finSum_congr; intro j; rw [← finSum_mul_right]
    _ = finSum (fun k => finSum (fun j => CommRingOps.mul (CommRingOps.mul (A i k) (B k j)) (v j))) := by
          rw [finSum_comm]
    _ = finSum (fun k => finSum (fun j => CommRingOps.mul (A i k) (CommRingOps.mul (B k j) (v j)))) := by
          apply finSum_congr; intro k; apply finSum_congr; intro j; rw [CommRingOps.mul_assoc]
    _ = finSum (fun k => CommRingOps.mul (A i k) (finSum (fun j => CommRingOps.mul (B k j) (v j)))) := by
          apply finSum_congr; intro k; rw [finSum_mul_left]

theorem matVec_id {n : Nat} (v : Vec n R) : matVec (matId n) v = v := by
  funext i
  unfold matVec matId
  rw [finSum_single i]
  · simp [CommRingOps.one_mul]
  · intro j hj
    have hne : i ≠ j := Ne.symm hj
    simp [hne, zero_mul]

theorem matVec_smul {n : Nat} (A : Mat n R) (c : R) (v : Vec n R) :
    matVec A (vecSmul c v) = vecSmul c (matVec A v) := by
  funext i
  unfold matVec vecSmul
  rw [← finSum_mul_left]
  apply finSum_congr; intro j
  rw [mul_left_comm]

theorem matVec_add {n : Nat} (A : Mat n R) (u v : Vec n R) :
    matVec A (vecAdd u v) = vecAdd (matVec A u) (matVec A v) := by
  funext i
  unfold matVec vecAdd
  rw [← finSum_add]
  apply finSum_congr; intro j
  exact CommRingOps.left_distrib (A i j) (u j) (v j)

theorem matVec_sub {n : Nat} (A : Mat n R) (u v : Vec n R) :
    matVec A (vecSub u v) = vecSub (matVec A u) (matVec A v) := by
  funext i
  unfold matVec vecSub
  rw [← finSum_sub]
  apply finSum_congr; intro j
  exact mul_sub (A i j) (u j) (v j)

theorem matSmul_matVec {n : Nat} (c : R) (A : Mat n R) (v : Vec n R) :
    matVec (matSmul c A) v = vecSmul c (matVec A v) := by
  funext i
  unfold matVec matSmul vecSmul
  rw [← finSum_mul_left]
  apply finSum_congr; intro j
  exact CommRingOps.mul_assoc c (A i j) (v j)

theorem matMul_smul_left {n : Nat} (c : R) (A B : Mat n R) :
    matMul (matSmul c A) B = matSmul c (matMul A B) := by
  funext i j
  unfold matMul matSmul
  rw [← finSum_mul_left]
  apply finSum_congr; intro k
  exact CommRingOps.mul_assoc c (A i k) (B k j)

theorem matMul_smul_right {n : Nat} (c : R) (A B : Mat n R) :
    matMul A (matSmul c B) = matSmul c (matMul A B) := by
  funext i j
  unfold matMul matSmul
  rw [← finSum_mul_left]
  apply finSum_congr; intro k
  rw [mul_left_comm]

/-- Theorem 1.7: Trace invariance under similarity / invertible conjugation. -/
theorem matTrace_conjugation_invariant {n : Nat} (U V A : Mat n R)
    (hUV : matMul V U = matId n) :
    matTrace (matMul U (matMul A V)) = matTrace A := by
  rw [matTrace_mul_comm U (matMul A V), matMul_assoc, hUV, matMul_id_right]

theorem dot_comm {n : Nat} (u v : Vec n R) : dot u v = dot v u := by
  unfold dot
  apply finSum_congr; intro i
  exact CommRingOps.mul_comm (u i) (v i)

theorem dot_add_left {n : Nat} (u v w : Vec n R) :
    dot (vecAdd u v) w = CommRingOps.add (dot u w) (dot v w) := by
  unfold dot vecAdd
  rw [← finSum_add]
  apply finSum_congr; intro i
  exact right_distrib (u i) (v i) (w i)

theorem dot_add_right {n : Nat} (u v w : Vec n R) :
    dot u (vecAdd v w) = CommRingOps.add (dot u v) (dot u w) := by
  rw [dot_comm, dot_add_left, dot_comm v u, dot_comm w u]

theorem dot_sub_left {n : Nat} (u v w : Vec n R) :
    dot (vecSub u v) w = rSub (dot u w) (dot v w) := by
  unfold dot vecSub
  rw [← finSum_sub]
  apply finSum_congr; intro i
  exact sub_mul (u i) (v i) (w i)

theorem dot_sub_right {n : Nat} (u v w : Vec n R) :
    dot u (vecSub v w) = rSub (dot u v) (dot u w) := by
  rw [dot_comm, dot_sub_left, dot_comm v u, dot_comm w u]

theorem dot_smul_left {n : Nat} (c : R) (u v : Vec n R) :
    dot (vecSmul c u) v = CommRingOps.mul c (dot u v) := by
  unfold dot vecSmul
  rw [← finSum_mul_left]
  apply finSum_congr; intro i
  exact CommRingOps.mul_assoc c (u i) (v i)

theorem dot_smul_right {n : Nat} (c : R) (u v : Vec n R) :
    dot u (vecSmul c v) = CommRingOps.mul c (dot u v) := by
  rw [dot_comm, dot_smul_left, dot_comm v u]

theorem dot_matVec_trans {n : Nat} (A : Mat n R) (u v : Vec n R) :
    dot u (matVec A v) = dot (matVec (matTrans A) u) v := by
  unfold dot matVec matTrans
  calc
    finSum (fun i => CommRingOps.mul (u i) (finSum (fun j => CommRingOps.mul (A i j) (v j))))
        = finSum (fun i => finSum (fun j => CommRingOps.mul (u i) (CommRingOps.mul (A i j) (v j)))) := by
          apply finSum_congr; intro i; rw [← finSum_mul_left]
    _ = finSum (fun j => finSum (fun i => CommRingOps.mul (u i) (CommRingOps.mul (A i j) (v j)))) := by
          rw [finSum_comm]
    _ = finSum (fun j => finSum (fun i => CommRingOps.mul (CommRingOps.mul (A i j) (u i)) (v j))) := by
          apply finSum_congr; intro j; apply finSum_congr; intro i
          rw [← CommRingOps.mul_assoc, CommRingOps.mul_comm (u i) (A i j)]
    _ = finSum (fun j => CommRingOps.mul (finSum (fun i => CommRingOps.mul (A i j) (u i))) (v j)) := by
          apply finSum_congr; intro j; rw [finSum_mul_right]

theorem dot_sym_matVec {n : Nat} (A : Mat n R) (hSym : IsSymMat A) (u v : Vec n R) :
    dot u (matVec A v) = dot (matVec A u) v := by
  rw [dot_matVec_trans]
  have hT : matTrans A = A := by
    funext i j; exact (hSym i j).symm
  rw [hT]

/-- Theorem 1.8: Exact symmetric bilinear expansion `⟨x + h, A(x + h)⟩ = ⟨x, Ax⟩ + 2⟨h, Ax⟩ + ⟨h, Ah⟩`. -/
theorem bilinear_sym_expand {n : Nat} (A : Mat n R) (hSym : IsSymMat A) (x h : Vec n R) :
    dot (vecAdd x h) (matVec A (vecAdd x h)) =
      CommRingOps.add
        (CommRingOps.add (dot x (matVec A x))
          (CommRingOps.mul (CommRingOps.add CommRingOps.one CommRingOps.one) (dot h (matVec A x))))
        (dot h (matVec A h)) := by
  rw [matVec_add, dot_add_left, dot_add_right, dot_add_right]
  have hcross : dot x (matVec A h) = dot h (matVec A x) := by
    rw [dot_sym_matVec A hSym x h, dot_comm]
  rw [hcross]
  have htwo : CommRingOps.mul (CommRingOps.add CommRingOps.one CommRingOps.one) (dot h (matVec A x)) =
              CommRingOps.add (dot h (matVec A x)) (dot h (matVec A x)) := by
    rw [right_distrib, CommRingOps.one_mul]
  rw [htwo]
  rw [CommRingOps.add_assoc (dot x (matVec A x)),
      ← CommRingOps.add_assoc (dot h (matVec A x)) (dot h (matVec A x)) (dot h (matVec A h)),
      ← CommRingOps.add_assoc]

end MatrixOps

section OrderedMatrixOps
variable {F : Type} [OrderedFieldOps F]

theorem normSq_nonneg {n : Nat} (u : Vec n F) :
    OrderedFieldOps.le CommRingOps.zero (normSq u) :=
  finSum_nonneg (fun i => sq_nonneg (u i))

/-- Theorem 1.9: Exact algebraic Lagrange identity for finite-dimensional vectors:
    `2 (‖u‖² ‖v‖² - ⟨u, v⟩²) = ∑_i ∑_j (u_i v_j - u_j v_i)²`. -/
theorem lagrange_identity {n : Nat} (u v : Vec n F) :
    CommRingOps.mul (CommRingOps.add CommRingOps.one CommRingOps.one)
      (rSub (CommRingOps.mul (normSq u) (normSq v)) (CommRingOps.mul (dot u v) (dot u v))) =
    finSum (fun i => finSum (fun j =>
      CommRingOps.mul (rSub (CommRingOps.mul (u i) (v j)) (CommRingOps.mul (u j) (v i)))
                      (rSub (CommRingOps.mul (u i) (v j)) (CommRingOps.mul (u j) (v i))))) := by
  have hterm : ∀ i j : Fin n,
      CommRingOps.mul (rSub (CommRingOps.mul (u i) (v j)) (CommRingOps.mul (u j) (v i)))
                      (rSub (CommRingOps.mul (u i) (v j)) (CommRingOps.mul (u j) (v i))) =
      rSub
        (CommRingOps.add
          (CommRingOps.mul (CommRingOps.mul (u i) (u i)) (CommRingOps.mul (v j) (v j)))
          (CommRingOps.mul (CommRingOps.mul (u j) (u j)) (CommRingOps.mul (v i) (v i))))
        (CommRingOps.add
          (CommRingOps.mul (CommRingOps.mul (u i) (v i)) (CommRingOps.mul (u j) (v j)))
          (CommRingOps.mul (CommRingOps.mul (u i) (v i)) (CommRingOps.mul (u j) (v j)))) := by
    intro i j
    let a := CommRingOps.mul (u i) (v j)
    let b := CommRingOps.mul (u j) (v i)
    have h1 : CommRingOps.mul (rSub a b) (rSub a b) =
              rSub (CommRingOps.add (CommRingOps.mul a a) (CommRingOps.mul b b))
                   (CommRingOps.add (CommRingOps.mul a b) (CommRingOps.mul a b)) := by
      unfold rSub
      rw [right_distrib, CommRingOps.left_distrib, CommRingOps.left_distrib,
          mul_neg, neg_mul, neg_mul_neg, CommRingOps.mul_comm b a,
          neg_add_distrib, add_add_add_comm]
      rw [CommRingOps.add_comm (CommRingOps.neg (CommRingOps.mul a b)) (CommRingOps.mul b b)]
      rw [add_add_add_comm]
    change CommRingOps.mul (rSub a b) (rSub a b) = _
    rw [h1]
    have haa : CommRingOps.mul a a = CommRingOps.mul (CommRingOps.mul (u i) (u i)) (CommRingOps.mul (v j) (v j)) := by
      dsimp only [a]
      rw [CommRingOps.mul_assoc, mul_left_comm (v j) (u i) (v j), ← CommRingOps.mul_assoc]
    have hbb : CommRingOps.mul b b = CommRingOps.mul (CommRingOps.mul (u j) (u j)) (CommRingOps.mul (v i) (v i)) := by
      dsimp only [b]
      rw [CommRingOps.mul_assoc, mul_left_comm (v i) (u j) (v i), ← CommRingOps.mul_assoc]
    have hab : CommRingOps.mul a b = CommRingOps.mul (CommRingOps.mul (u i) (v i)) (CommRingOps.mul (u j) (v j)) := by
      dsimp only [a, b]
      calc CommRingOps.mul (CommRingOps.mul (u i) (v j)) (CommRingOps.mul (u j) (v i))
          = CommRingOps.mul (u i) (CommRingOps.mul (v j) (CommRingOps.mul (u j) (v i))) := CommRingOps.mul_assoc _ _ _
        _ = CommRingOps.mul (u i) (CommRingOps.mul (v j) (CommRingOps.mul (v i) (u j))) := by rw [CommRingOps.mul_comm (u j) (v i)]
        _ = CommRingOps.mul (u i) (CommRingOps.mul (v i) (CommRingOps.mul (v j) (u j))) := by rw [mul_left_comm (v j) (v i) (u j)]
        _ = CommRingOps.mul (u i) (CommRingOps.mul (v i) (CommRingOps.mul (u j) (v j))) := by rw [CommRingOps.mul_comm (v j) (u j)]
        _ = CommRingOps.mul (CommRingOps.mul (u i) (v i)) (CommRingOps.mul (u j) (v j)) := (CommRingOps.mul_assoc _ _ _).symm
    rw [haa, hbb, hab]
  have hrhs :
      finSum (fun i => finSum (fun j =>
        CommRingOps.mul (rSub (CommRingOps.mul (u i) (v j)) (CommRingOps.mul (u j) (v i)))
                        (rSub (CommRingOps.mul (u i) (v j)) (CommRingOps.mul (u j) (v i))))) =
      rSub
        (CommRingOps.add (CommRingOps.mul (normSq u) (normSq v)) (CommRingOps.mul (normSq u) (normSq v)))
        (CommRingOps.add (CommRingOps.mul (dot u v) (dot u v)) (CommRingOps.mul (dot u v) (dot u v))) := by
    calc
      finSum (fun i => finSum (fun j =>
        CommRingOps.mul (rSub (CommRingOps.mul (u i) (v j)) (CommRingOps.mul (u j) (v i)))
                        (rSub (CommRingOps.mul (u i) (v j)) (CommRingOps.mul (u j) (v i)))))
          = finSum (fun i => finSum (fun j =>
              rSub
                (CommRingOps.add
                  (CommRingOps.mul (CommRingOps.mul (u i) (u i)) (CommRingOps.mul (v j) (v j)))
                  (CommRingOps.mul (CommRingOps.mul (u j) (u j)) (CommRingOps.mul (v i) (v i))))
                (CommRingOps.add
                  (CommRingOps.mul (CommRingOps.mul (u i) (v i)) (CommRingOps.mul (u j) (v j)))
                  (CommRingOps.mul (CommRingOps.mul (u i) (v i)) (CommRingOps.mul (u j) (v j)))))) := by
            apply finSum_congr; intro i; apply finSum_congr; intro j; exact hterm i j
      _ = rSub
            (CommRingOps.add
              (finSum (fun i => finSum (fun j => CommRingOps.mul (CommRingOps.mul (u i) (u i)) (CommRingOps.mul (v j) (v j)))))
              (finSum (fun i => finSum (fun j => CommRingOps.mul (CommRingOps.mul (u j) (u j)) (CommRingOps.mul (v i) (v i))))))
            (CommRingOps.add
              (finSum (fun i => finSum (fun j => CommRingOps.mul (CommRingOps.mul (u i) (v i)) (CommRingOps.mul (u j) (v j)))))
              (finSum (fun i => finSum (fun j => CommRingOps.mul (CommRingOps.mul (u i) (v i)) (CommRingOps.mul (u j) (v j)))))) := by
            simp only [finSum_sub, finSum_add]
      _ = rSub
            (CommRingOps.add (CommRingOps.mul (normSq u) (normSq v)) (CommRingOps.mul (normSq u) (normSq v)))
            (CommRingOps.add (CommRingOps.mul (dot u v) (dot u v)) (CommRingOps.mul (dot u v) (dot u v))) := by
            have hA : finSum (fun i => finSum (fun j => CommRingOps.mul (CommRingOps.mul (u i) (u i)) (CommRingOps.mul (v j) (v j)))) =
                      CommRingOps.mul (normSq u) (normSq v) := by
              unfold normSq dot
              simp only [finSum_mul_left, finSum_mul_right]
            have hB : finSum (fun i => finSum (fun j => CommRingOps.mul (CommRingOps.mul (u j) (u j)) (CommRingOps.mul (v i) (v i)))) =
                      CommRingOps.mul (normSq u) (normSq v) := by
              rw [finSum_comm]
              exact hA
            have hC : finSum (fun i => finSum (fun j => CommRingOps.mul (CommRingOps.mul (u i) (v i)) (CommRingOps.mul (u j) (v j)))) =
                      CommRingOps.mul (dot u v) (dot u v) := by
              unfold dot
              simp only [finSum_mul_left, finSum_mul_right]
            rw [hA, hB, hC]
  rw [hrhs]
  rw [mul_sub, right_distrib, right_distrib, CommRingOps.one_mul, CommRingOps.one_mul]

/-- Theorem 1.10: Exact finite-dimensional Cauchy-Schwarz inequality `⟨u, v⟩² ≤ ‖u‖² ‖v‖²`
    over any linearly ordered field. -/
theorem dot_cauchy_schwarz {n : Nat} (u v : Vec n F) :
    OrderedFieldOps.le (CommRingOps.mul (dot u v) (dot u v))
                       (CommRingOps.mul (normSq u) (normSq v)) := by
  apply le_of_sub_nonneg
  have hlag := lagrange_identity u v
  have hnn : OrderedFieldOps.le CommRingOps.zero
      (CommRingOps.mul (CommRingOps.add CommRingOps.one CommRingOps.one)
        (rSub (CommRingOps.mul (normSq u) (normSq v)) (CommRingOps.mul (dot u v) (dot u v)))) := by
    rw [hlag]
    exact finSum_nonneg (fun i => finSum_nonneg (fun j => sq_nonneg _))
  have hinv := inv_pos (two_pos (F := F))
  have hmul := mul_le_mul_of_nonneg_left hnn hinv.1
  rw [mul_zero, ← CommRingOps.mul_assoc, inv_mul_cancel (two_ne_zero (F := F)), CommRingOps.one_mul] at hmul
  exact hmul

end OrderedMatrixOps

/-! ### Concrete Exact Rational Field `Q` and Cyclotomic Field `EisensteinQ = Q[ω₃]` -/

structure QRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

def qEquiv (a b : QRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem qEquiv_refl (a : QRaw) : qEquiv a a := rfl

theorem qEquiv_symm {a b : QRaw} (h : qEquiv a b) : qEquiv b a := h.symm

theorem qEquiv_trans {a b c : QRaw} (h1 : qEquiv a b) (h2 : qEquiv b c) : qEquiv a c := by
  unfold qEquiv at *
  have hbpos := b.den_pos
  have hb : (b.den : Int) ≠ 0 := by omega
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by grind
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by grind
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance qSetoid : Setoid QRaw where
  r := qEquiv
  iseqv := ⟨qEquiv_refl, qEquiv_symm, qEquiv_trans⟩

/-- Exact rational numbers constructed as a quotient of integer/positive-denominator pairs. -/
def Q : Type := Quotient qSetoid

def Q.mk (n : Int) (d : Nat) (hd : 0 < d := by omega) : Q :=
  Quotient.mk qSetoid ⟨n, d, hd⟩

def Q.ofInt (n : Int) : Q := Q.mk n 1 (by omega)

def Q.addRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def Q.negRaw (a : QRaw) : QRaw := ⟨-a.num, a.den, a.den_pos⟩

def Q.mulRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def Q.invRaw (a : QRaw) : QRaw :=
  if h : a.num > 0 then
    ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then
    ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else
    ⟨0, 1, by omega⟩

def Q.leRaw (a b : QRaw) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

theorem Q.addRaw_resp {a₁ a₂ b₁ b₂ : QRaw} (ha : qEquiv a₁ a₂) (hb : qEquiv b₁ b₂) :
    qEquiv (Q.addRaw a₁ b₁) (Q.addRaw a₂ b₂) := by
  unfold qEquiv Q.addRaw at *
  have h1 : a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
            a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
        = (a₁.num * (a₂.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by grind
      _ = (a₂.num * (a₁.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by rw [ha]
      _ = a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by grind
  have h2 : b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
            b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
        = (b₁.num * (b₂.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by grind
      _ = (b₂.num * (b₁.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by rw [hb]
      _ = b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by grind
  have hcast1 : ((a₁.den * b₁.den : Nat) : Int) = (a₁.den : Int) * (b₁.den : Int) := Int.natCast_mul _ _
  have hcast2 : ((a₂.den * b₂.den : Nat) : Int) = (a₂.den : Int) * (b₂.den : Int) := Int.natCast_mul _ _
  rw [hcast1, hcast2]
  grind

theorem Q.negRaw_resp {a₁ a₂ : QRaw} (ha : qEquiv a₁ a₂) :
    qEquiv (Q.negRaw a₁) (Q.negRaw a₂) := by
  unfold qEquiv Q.negRaw at *; grind

theorem Q.mulRaw_resp {a₁ a₂ b₁ b₂ : QRaw} (ha : qEquiv a₁ a₂) (hb : qEquiv b₁ b₂) :
    qEquiv (Q.mulRaw a₁ b₁) (Q.mulRaw a₂ b₂) := by
  unfold qEquiv Q.mulRaw at *
  have hcast1 : ((a₁.den * b₁.den : Nat) : Int) = (a₁.den : Int) * (b₁.den : Int) := Int.natCast_mul _ _
  have hcast2 : ((a₂.den * b₂.den : Nat) : Int) = (a₂.den : Int) * (b₂.den : Int) := Int.natCast_mul _ _
  rw [hcast1, hcast2]
  calc a₁.num * b₁.num * ((a₂.den : Int) * (b₂.den : Int))
      = (a₁.num * (a₂.den : Int)) * (b₁.num * (b₂.den : Int)) := by grind
    _ = (a₂.num * (a₁.den : Int)) * (b₂.num * (b₁.den : Int)) := by rw [ha, hb]
    _ = a₂.num * b₂.num * ((a₁.den : Int) * (b₁.den : Int)) := by grind

theorem int_pos_of_mul_pos {a b : Int} (hb : 0 < b) (hab : 0 < a * b) : 0 < a := by
  by_cases ha : 0 < a
  · exact ha
  · have hle : a ≤ 0 := by omega
    have hmul : a * b ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
    omega

theorem int_neg_of_mul_neg {a b : Int} (hb : 0 < b) (hab : a * b < 0) : a < 0 := by
  by_cases ha : a < 0
  · exact ha
  · have hge : 0 ≤ a := by omega
    have hmul : 0 ≤ a * b := Int.mul_nonneg hge (by omega)
    omega

theorem int_le_of_mul_le_mul_pos {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : 0 < a - b := by omega
    have hm : 0 < (a - b) * c := Int.mul_pos hlt hc
    have hexp : (a - b) * c = a * c - b * c := Int.sub_mul a b c
    omega

theorem Q.invRaw_resp {a₁ a₂ : QRaw} (ha : qEquiv a₁ a₂) :
    qEquiv (Q.invRaw a₁) (Q.invRaw a₂) := by
  unfold qEquiv Q.invRaw at *
  have hd1p := a₁.den_pos
  have hd2p := a₂.den_pos
  have hd1 : (0 : Int) < (a₁.den : Int) := by omega
  have hd2 : (0 : Int) < (a₂.den : Int) := by omega
  by_cases h1 : a₁.num > 0
  · have hpos : 0 < a₂.num * (a₁.den : Int) := by
      rw [← ha]; exact Int.mul_pos h1 hd2
    have h2 : a₂.num > 0 := int_pos_of_mul_pos hd1 hpos
    simp only [h1, h2, ↓reduceDIte]
    have ht1 : ((a₁.num.toNat : Nat) : Int) = a₁.num := by omega
    have ht2 : ((a₂.num.toNat : Nat) : Int) = a₂.num := by omega
    rw [ht1, ht2]; grind
  · by_cases h1n : a₁.num < 0
    · have hneg : a₂.num * (a₁.den : Int) < 0 := by
        rw [← ha]
        have hpos2 : 0 < (-a₁.num) * (a₂.den : Int) := Int.mul_pos (by omega) hd2
        grind
      have h2n : a₂.num < 0 := int_neg_of_mul_neg hd1 hneg
      have h2p : ¬ a₂.num > 0 := by omega
      simp only [h1, h1n, h2p, h2n, ↓reduceDIte]
      have ht1 : (((-a₁.num).toNat : Nat) : Int) = -a₁.num := by omega
      have ht2 : (((-a₂.num).toNat : Nat) : Int) = -a₂.num := by omega
      rw [ht1, ht2]; grind
    · have h1z : a₁.num = 0 := by omega
      have h2z : a₂.num = 0 := by
        rw [h1z, Int.zero_mul] at ha
        exact (Int.mul_eq_zero.mp ha.symm).resolve_right (by omega)
      have h2p : ¬ a₂.num > 0 := by omega
      have h2n : ¬ a₂.num < 0 := by omega
      simp only [h1, h1n, h2p, h2n, ↓reduceDIte]

theorem Q.leRaw_resp {a₁ a₂ b₁ b₂ : QRaw} (ha : qEquiv a₁ a₂) (hb : qEquiv b₁ b₂) :
    Q.leRaw a₁ b₁ = Q.leRaw a₂ b₂ := by
  apply propext
  unfold Q.leRaw qEquiv at *
  have h1p := a₁.den_pos; have h2p := a₂.den_pos; have h3p := b₁.den_pos; have h4p := b₂.den_pos
  have hd1 : (0 : Int) < (a₁.den : Int) := by omega
  have hd2 : (0 : Int) < (a₂.den : Int) := by omega
  have hdb1 : (0 : Int) < (b₁.den : Int) := by omega
  have hdb2 : (0 : Int) < (b₂.den : Int) := by omega
  have hp1 : 0 < (a₁.den : Int) * (b₁.den : Int) := Int.mul_pos hd1 hdb1
  have hp2 : 0 < (a₂.den : Int) * (b₂.den : Int) := Int.mul_pos hd2 hdb2
  constructor <;> intro h
  · have hm : (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) ≤
              (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right h (by omega)
    have heq1 : (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) =
                (a₂.num * (b₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by
      calc (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int))
          = (a₁.num * (a₂.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by grind
        _ = (a₂.num * (a₁.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by rw [ha]
        _ = (a₂.num * (b₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by grind
    have heq2 : (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) =
                (b₂.num * (a₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by
      calc (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int))
          = (b₁.num * (b₂.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by grind
        _ = (b₂.num * (b₁.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by rw [hb]
        _ = (b₂.num * (a₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by grind
    rw [heq1, heq2] at hm
    exact int_le_of_mul_le_mul_pos hp1 hm
  · have hm : (a₂.num * (b₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) ≤
              (b₂.num * (a₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right h (by omega)
    have heq1 : (a₂.num * (b₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) =
                (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) := by
      calc (a₂.num * (b₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int))
          = (a₂.num * (a₁.den : Int)) * ((b₂.den : Int) * (b₁.den : Int)) := by grind
        _ = (a₁.num * (a₂.den : Int)) * ((b₂.den : Int) * (b₁.den : Int)) := by rw [ha]
        _ = (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) := by grind
    have heq2 : (b₂.num * (a₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) =
                (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) := by
      calc (b₂.num * (a₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int))
          = (b₂.num * (b₁.den : Int)) * ((a₂.den : Int) * (a₁.den : Int)) := by grind
        _ = (b₁.num * (b₂.den : Int)) * ((a₂.den : Int) * (a₁.den : Int)) := by rw [hb]
        _ = (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) := by grind
    rw [heq1, heq2] at hm
    exact int_le_of_mul_le_mul_pos hp2 hm

def Q.add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (Q.addRaw a b))
    (fun _ _ _ _ ha hb => Quotient.sound (Q.addRaw_resp ha hb))

def Q.neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk qSetoid (Q.negRaw a))
    (fun _ _ ha => Quotient.sound (Q.negRaw_resp ha))

def Q.mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (Q.mulRaw a b))
    (fun _ _ _ _ ha hb => Quotient.sound (Q.mulRaw_resp ha hb))

def Q.inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk qSetoid (Q.invRaw a))
    (fun _ _ ha => Quotient.sound (Q.invRaw_resp ha))

def Q.le : Q → Q → Prop :=
  Quotient.lift₂ Q.leRaw (fun _ _ _ _ ha hb => Q.leRaw_resp ha hb)

/-- Theorem 1.11: Exact rationals `Q` form a linearly ordered field (`OrderedFieldOps Q`). -/
instance instOrderedFieldQ : OrderedFieldOps Q where
  zero := Q.ofInt 0
  one := Q.ofInt 1
  add := Q.add
  neg := Q.neg
  mul := Q.mul
  inv := Q.inv
  le := Q.le
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
    change qEquiv _ _; unfold qEquiv Q.addRaw
    simp only [Int.natCast_mul]; grind
  add_comm a b := by
    refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
    change qEquiv _ _; unfold qEquiv Q.addRaw
    simp only [Int.natCast_mul]; grind
  zero_add a := by
    refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
    change qEquiv _ _; unfold qEquiv Q.addRaw
    simp only [Int.natCast_mul]; grind
  add_neg a := by
    refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
    change qEquiv _ _; unfold qEquiv Q.addRaw Q.negRaw
    simp only [Int.natCast_mul]; grind
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
    change qEquiv _ _; unfold qEquiv Q.mulRaw
    simp only [Int.natCast_mul]; grind
  mul_comm a b := by
    refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
    change qEquiv _ _; unfold qEquiv Q.mulRaw
    simp only [Int.natCast_mul]; grind
  one_mul a := by
    refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
    change qEquiv _ _; unfold qEquiv Q.mulRaw
    simp only [Int.natCast_mul]; grind
  left_distrib a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
    change qEquiv _ _; unfold qEquiv Q.addRaw Q.mulRaw
    simp only [Int.natCast_mul]; grind
  zero_ne_one := by
    intro h
    have hq : qEquiv ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩ := Quotient.exact h
    unfold qEquiv at hq
    simp at hq
  mul_inv_cancel a ha := by
    refine Quotient.inductionOn a (fun x hx => Quotient.sound ?_) ha
    have hnz : x.num ≠ 0 := by
      intro hz
      apply hx
      apply Quotient.sound
      change qEquiv _ _; unfold qEquiv; rw [hz]; simp
    change qEquiv _ _; unfold qEquiv Q.mulRaw Q.invRaw
    by_cases hp : x.num > 0
    · simp only [hp, ↓reduceDIte, Int.natCast_mul]
      have ht : ((x.num.toNat : Nat) : Int) = x.num := by omega
      rw [ht]; grind
    · have hn : x.num < 0 := by omega
      simp only [hp, hn, ↓reduceDIte, Int.natCast_mul]
      have ht : (((-x.num).toNat : Nat) : Int) = -x.num := by omega
      rw [ht]; grind
  le_refl a := by
    refine Quotient.inductionOn a (fun x => ?_)
    change Q.leRaw x x; unfold Q.leRaw; exact Int.le_refl _
  le_trans {a b c} h1 h2 := by
    refine Quotient.inductionOn₃ a b c (fun x y z hxy hyz => ?_) h1 h2
    change Q.leRaw x y at hxy
    change Q.leRaw y z at hyz
    change Q.leRaw x z
    unfold Q.leRaw at *
    have hxp := x.den_pos; have hyp := y.den_pos; have hzp := z.den_pos
    have hdx : (0 : Int) < (x.den : Int) := by omega
    have hdy : (0 : Int) < (y.den : Int) := by omega
    have hdz : (0 : Int) < (z.den : Int) := by omega
    have hm1 : x.num * (y.den : Int) * (z.den : Int) ≤ y.num * (x.den : Int) * (z.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hxy (by omega)
    have hm2 : y.num * (z.den : Int) * (x.den : Int) ≤ z.num * (y.den : Int) * (x.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hyz (by omega)
    have hmid : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by grind
    have hcomb : x.num * (z.den : Int) * (y.den : Int) ≤ z.num * (x.den : Int) * (y.den : Int) := by
      have hl : x.num * (z.den : Int) * (y.den : Int) = x.num * (y.den : Int) * (z.den : Int) := by grind
      have hr : z.num * (x.den : Int) * (y.den : Int) = z.num * (y.den : Int) * (x.den : Int) := by grind
      omega
    exact int_le_of_mul_le_mul_pos hdy hcomb
  le_antisymm {a b} h1 h2 := by
    refine Quotient.inductionOn₂ a b (fun x y hxy hyx => Quotient.sound ?_) h1 h2
    change Q.leRaw x y at hxy; change Q.leRaw y x at hyx
    change qEquiv x y; unfold Q.leRaw qEquiv at *; omega
  le_total a b := by
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    change Q.leRaw x y ∨ Q.leRaw y x; unfold Q.leRaw; omega
  add_le_add_left {a b} hab c := by
    refine Quotient.inductionOn₃ a b c (fun x y z hxy => ?_) hab
    change Q.leRaw x y at hxy
    change Q.leRaw (Q.addRaw z x) (Q.addRaw z y)
    unfold Q.leRaw Q.addRaw at *
    have hzp := z.den_pos
    have hdz : (0 : Int) < (z.den : Int) := by omega
    have hdz2 : 0 ≤ (z.den : Int) * (z.den : Int) := Int.mul_nonneg (by omega) (by omega)
    have hm := Int.mul_le_mul_of_nonneg_right hxy hdz2
    simp only [Int.natCast_mul]
    have hl : (z.num * (x.den : Int) + x.num * (z.den : Int)) * ((z.den : Int) * (y.den : Int)) =
              z.num * (z.den : Int) * ((x.den : Int) * (y.den : Int)) +
              x.num * (y.den : Int) * ((z.den : Int) * (z.den : Int)) := by grind
    have hr : (z.num * (y.den : Int) + y.num * (z.den : Int)) * ((z.den : Int) * (x.den : Int)) =
              z.num * (z.den : Int) * ((x.den : Int) * (y.den : Int)) +
              y.num * (x.den : Int) * ((z.den : Int) * (z.den : Int)) := by grind
    omega
  mul_nonneg {a b} ha hb := by
    refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_) ha hb
    change Q.leRaw ⟨0, 1, by omega⟩ x at hx
    change Q.leRaw ⟨0, 1, by omega⟩ y at hy
    change Q.leRaw ⟨0, 1, by omega⟩ (Q.mulRaw x y)
    unfold Q.leRaw Q.mulRaw at *
    simp only [Int.natCast_mul] at *
    have hxn : 0 ≤ x.num := by omega
    have hyn : 0 ≤ y.num := by omega
    have hm : 0 ≤ x.num * y.num := Int.mul_nonneg hxn hyn
    omega

/-- Exact Eisenstein cyclotomic field `Q[ω₃]`, elements `a + b ω` with `ω² + ω + 1 = 0`. -/
structure EisensteinQ where
  re : Q
  om : Q

def EisensteinQ.add (x y : EisensteinQ) : EisensteinQ :=
  ⟨CommRingOps.add x.re y.re, CommRingOps.add x.om y.om⟩

def EisensteinQ.neg (x : EisensteinQ) : EisensteinQ :=
  ⟨CommRingOps.neg x.re, CommRingOps.neg x.om⟩

/-- Multiplication using `ω² = -1 - ω`:
    `(a + b ω)(c + d ω) = (ac - bd) + (ad + bc - bd) ω`. -/
def EisensteinQ.mul (x y : EisensteinQ) : EisensteinQ :=
  ⟨rSub (CommRingOps.mul x.re y.re) (CommRingOps.mul x.om y.om),
   rSub (CommRingOps.add (CommRingOps.mul x.re y.om) (CommRingOps.mul x.om y.re))
        (CommRingOps.mul x.om y.om)⟩

/-- Eisenstein norm `N(a + b ω) = a² - ab + b² ∈ Q`. -/
def EisensteinQ.norm (x : EisensteinQ) : Q :=
  CommRingOps.add (rSub (CommRingOps.mul x.re x.re) (CommRingOps.mul x.re x.om))
                  (CommRingOps.mul x.om x.om)

/-- Multiplicative inverse `(a + b ω)⁻¹ = ((a - b) - b ω) / (a² - ab + b²)`. -/
def EisensteinQ.inv (x : EisensteinQ) : EisensteinQ :=
  let invN := FieldOps.inv (EisensteinQ.norm x)
  ⟨CommRingOps.mul (rSub x.re x.om) invN,
   CommRingOps.mul (CommRingOps.neg x.om) invN⟩

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have h := Int.mul_nonneg hnx hnx
    grind

theorem int_eisenstein_zero {u v : Int} (h : u * u - u * v + v * v = 0) : u = 0 ∧ v = 0 := by
  have hs1 : 0 ≤ (2 * u - v) * (2 * u - v) := int_sq_nonneg (2 * u - v)
  have hs2 : 0 ≤ v * v := int_sq_nonneg v
  have hid : (2 * u - v) * (2 * u - v) + 3 * (v * v) = 4 * (u * u - u * v + v * v) := by grind
  have hsum : (2 * u - v) * (2 * u - v) + 3 * (v * v) = 0 := by omega
  have hvsq : v * v = 0 := by omega
  have hv : v = 0 := (Int.mul_eq_zero.mp hvsq).elim id id
  have husq : (2 * u - v) * (2 * u - v) = 0 := by omega
  have hu2 : 2 * u - v = 0 := (Int.mul_eq_zero.mp husq).elim id id
  omega

theorem eisenstein_norm_eq_zero_iff (x : EisensteinQ) :
    EisensteinQ.norm x = CommRingOps.zero ↔ x = ⟨CommRingOps.zero, CommRingOps.zero⟩ := by
  constructor
  · intro h
    cases x with
    | mk a b =>
      refine Quotient.inductionOn₂ a b (fun ra rb hq => ?_) h
      have h0 : qEquiv (Q.addRaw (Q.addRaw (Q.mulRaw ra ra) (Q.negRaw (Q.mulRaw ra rb))) (Q.mulRaw rb rb))
                       ⟨0, 1, by omega⟩ := Quotient.exact hq
      unfold qEquiv Q.addRaw Q.negRaw Q.mulRaw at h0
      simp only [Int.natCast_mul] at h0
      have hap := ra.den_pos; have hbp := rb.den_pos
      have hda : (0 : Int) < (ra.den : Int) := by omega
      have hdb : (0 : Int) < (rb.den : Int) := by omega
      let u : Int := ra.num * (rb.den : Int)
      let v : Int := rb.num * (ra.den : Int)
      have hquad : u * u - u * v + v * v = 0 := by
        have hstep :
            ((ra.num * ra.num * ((ra.den : Int) * (rb.den : Int)) +
              -(ra.num * rb.num) * ((ra.den : Int) * (ra.den : Int))) *
              ((rb.den : Int) * (rb.den : Int)) +
              rb.num * rb.num * (((ra.den : Int) * (ra.den : Int)) * ((ra.den : Int) * (rb.den : Int)))) =
            (ra.den : Int) * (ra.den : Int) * (ra.den : Int) * (rb.den : Int) *
              (u * u - u * v + v * v) := by
          dsimp only [u, v]; grind
        have h0' :
            (ra.num * ra.num * ((ra.den : Int) * (rb.den : Int)) +
              -(ra.num * rb.num) * ((ra.den : Int) * (ra.den : Int))) *
              ((rb.den : Int) * (rb.den : Int)) +
              rb.num * rb.num * (((ra.den : Int) * (ra.den : Int)) * ((ra.den : Int) * (rb.den : Int))) = 0 := by
          omega
        have hpos_a3b : 0 < (ra.den : Int) * (ra.den : Int) * (ra.den : Int) * (rb.den : Int) :=
          Int.mul_pos (Int.mul_pos (Int.mul_pos hda hda) hda) hdb
        rw [hstep] at h0'
        exact (Int.mul_eq_zero.mp h0').resolve_left (by omega)
      obtain ⟨hu0, hv0⟩ := int_eisenstein_zero hquad
      have ha0 : ra.num = 0 := (Int.mul_eq_zero.mp hu0).resolve_right (by omega)
      have hb0 : rb.num = 0 := (Int.mul_eq_zero.mp hv0).resolve_right (by omega)
      congr 1
      · apply Quotient.sound; change qEquiv _ _; unfold qEquiv; rw [ha0]; simp
      · apply Quotient.sound; change qEquiv _ _; unfold qEquiv; rw [hb0]; simp
  · rintro rfl
    unfold EisensteinQ.norm rSub
    rw [mul_zero, neg_zero, add_zero, add_zero]

/-- Theorem 1.12: `EisensteinQ = Q[ω₃]` forms a commutative field (`FieldOps EisensteinQ`). -/
instance instFieldEisensteinQ : FieldOps EisensteinQ where
  zero := ⟨CommRingOps.zero, CommRingOps.zero⟩
  one := ⟨CommRingOps.one, CommRingOps.zero⟩
  add := EisensteinQ.add
  neg := EisensteinQ.neg
  mul := EisensteinQ.mul
  inv := EisensteinQ.inv
  add_assoc a b c := by
    cases a; cases b; cases c
    simp only [EisensteinQ.add, CommRingOps.add_assoc]
  add_comm a b := by
    cases a; cases b
    simp only [EisensteinQ.add, CommRingOps.add_comm]
  zero_add a := by
    cases a
    simp only [EisensteinQ.add, CommRingOps.zero_add]
  add_neg a := by
    cases a
    simp only [EisensteinQ.add, EisensteinQ.neg, CommRingOps.add_neg]
  mul_assoc a b c := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    refine Quotient.inductionOn₃ a1 b1 c1 (fun xa1 xb1 xc1 => ?_)
    refine Quotient.inductionOn₃ a2 b2 c2 (fun xa2 xb2 xc2 => ?_)
    unfold EisensteinQ.mul
    congr 1 <;> (apply Quotient.sound; change qEquiv _ _; unfold qEquiv Q.addRaw Q.negRaw Q.mulRaw; simp only [Int.natCast_mul]; grind)
  mul_comm a b := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    refine Quotient.inductionOn₂ a1 b1 (fun xa1 xb1 => ?_)
    refine Quotient.inductionOn₂ a2 b2 (fun xa2 xb2 => ?_)
    unfold EisensteinQ.mul
    congr 1 <;> (apply Quotient.sound; change qEquiv _ _; unfold qEquiv Q.addRaw Q.negRaw Q.mulRaw; simp only [Int.natCast_mul]; grind)
  one_mul a := by
    rcases a with ⟨a1, a2⟩
    unfold EisensteinQ.mul rSub
    simp only [CommRingOps.one_mul, zero_mul, neg_zero, add_zero]
  left_distrib a b c := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    refine Quotient.inductionOn₃ a1 b1 c1 (fun xa1 xb1 xc1 => ?_)
    refine Quotient.inductionOn₃ a2 b2 c2 (fun xa2 xb2 xc2 => ?_)
    unfold EisensteinQ.mul EisensteinQ.add
    congr 1 <;> (apply Quotient.sound; change qEquiv _ _; unfold qEquiv Q.addRaw Q.negRaw Q.mulRaw; simp only [Int.natCast_mul]; grind)
  zero_ne_one := by
    intro h
    have hre := congrArg EisensteinQ.re h
    exact FieldOps.zero_ne_one hre
  mul_inv_cancel a ha := by
    have hN : EisensteinQ.norm a ≠ CommRingOps.zero := by
      intro h0
      exact ha ((eisenstein_norm_eq_zero_iff a).mp h0)
    rcases a with ⟨x, y⟩
    have hfactor : ∀ (u v c : Q),
        rSub (CommRingOps.mul u (CommRingOps.mul (rSub u v) c))
             (CommRingOps.mul v (CommRingOps.mul (CommRingOps.neg v) c)) =
        CommRingOps.mul (EisensteinQ.norm ⟨u, v⟩) c := by
      intro u v c
      refine Quotient.inductionOn₃ u v c (fun ru rv rc => Quotient.sound ?_)
      change qEquiv _ _; unfold qEquiv Q.addRaw Q.negRaw Q.mulRaw
      simp only [Int.natCast_mul]; grind
    have hzero : ∀ (u v c : Q),
        rSub (CommRingOps.add
               (CommRingOps.mul u (CommRingOps.mul (CommRingOps.neg v) c))
               (CommRingOps.mul v (CommRingOps.mul (rSub u v) c)))
             (CommRingOps.mul v (CommRingOps.mul (CommRingOps.neg v) c)) =
        CommRingOps.zero := by
      intro u v c
      refine Quotient.inductionOn₃ u v c (fun ru rv rc => Quotient.sound ?_)
      change qEquiv _ _; unfold qEquiv Q.addRaw Q.negRaw Q.mulRaw
      simp only [Int.natCast_mul]; grind
    unfold EisensteinQ.mul EisensteinQ.inv
    dsimp only
    rw [hfactor x y _, hzero x y _, FieldOps.mul_inv_cancel _ hN]

end ProjectiveAnomalyPLQI
