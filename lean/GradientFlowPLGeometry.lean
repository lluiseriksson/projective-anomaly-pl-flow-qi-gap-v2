/-
  GradientFlowPLGeometry.lean
  Pillar 2: Discrete Gradient-Flow Descent, Polyak-Lojasiewicz (PL) Geometric Contraction,
  Quadratic Lattice Hessian Spectral-Gap Characterization, Quartic Toron Non-PL Obstruction,
  and Exact C_4 Lattice Plaquette Gauge-Orbit / Hodge-Laplacian / Harmonic-Mode Witnesses.
-/
import LinearAlgebraBase

namespace ProjectiveAnomalyPLQI

section SmoothPLContraction
variable {F : Type} [OrderedFieldOps F]

def fTwo : F := CommRingOps.add CommRingOps.one CommRingOps.one
def fHalf : F := FieldOps.inv fTwo

theorem fTwo_mul_fHalf : CommRingOps.mul (fTwo (F := F)) (fHalf (F := F)) = CommRingOps.one :=
  FieldOps.mul_inv_cancel (fTwo (F := F)) (two_ne_zero (F := F))

theorem fHalf_mul_fTwo : CommRingOps.mul (fHalf (F := F)) (fTwo (F := F)) = CommRingOps.one :=
  inv_mul_cancel (two_ne_zero (F := F))

theorem fHalf_pos : fLt (CommRingOps.zero : F) (fHalf (F := F)) :=
  inv_pos (two_pos (F := F))

theorem fHalf_add_fHalf : CommRingOps.add (fHalf (F := F)) (fHalf (F := F)) = CommRingOps.one := by
  have h : CommRingOps.mul (fTwo (F := F)) (fHalf (F := F)) = CommRingOps.add fHalf fHalf := by
    unfold fTwo; rw [right_distrib, CommRingOps.one_mul]
  rw [← h, fTwo_mul_fHalf]

/-- `L`-smoothness quadratic upper bound at point `x` with gradient `g`. -/
def IsLSmoothAt {n : Nat} (E : Vec n F → F) (gradE : Vec n F → Vec n F) (L : F) (x : Vec n F) : Prop :=
  ∀ y : Vec n F,
    OrderedFieldOps.le (E y)
      (CommRingOps.add
        (CommRingOps.add (E x) (dot (gradE x) (vecSub y x)))
        (CommRingOps.mul (CommRingOps.mul fHalf L) (normSq (vecSub y x))))

/-- `μ`-Polyak-Lojasiewicz (PL) inequality at `x` relative to minimum `Estar`. -/
def IsPLAt {n : Nat} (E : Vec n F → F) (gradE : Vec n F → Vec n F) (mu Estar : F) (x : Vec n F) : Prop :=
  OrderedFieldOps.le
    (CommRingOps.mul mu (rSub (E x) Estar))
    (CommRingOps.mul fHalf (normSq (gradE x)))

/-- One discrete gradient-flow step `x_{k+1} = x_k - η ∇E(x_k)`. -/
def gdStep {n : Nat} (gradE : Vec n F → Vec n F) (eta : F) (x : Vec n F) : Vec n F :=
  vecSub x (vecSmul eta (gradE x))

/-- `k`-step discrete gradient-flow trajectory. -/
def gdIter {n : Nat} (gradE : Vec n F → Vec n F) (eta : F) (x₀ : Vec n F) : Nat → Vec n F
  | 0 => x₀
  | k + 1 => gdStep gradE eta (gdIter gradE eta x₀ k)

theorem vecSub_gdStep {n : Nat} (gradE : Vec n F → Vec n F) (eta : F) (x : Vec n F) :
    vecSub (gdStep gradE eta x) x = vecSmul (CommRingOps.neg eta) (gradE x) := by
  funext i
  simp only [vecSub, gdStep, vecSmul, rSub]
  rw [add_right_comm, CommRingOps.add_neg, CommRingOps.zero_add, neg_mul]

theorem normSq_smul {n : Nat} (c : F) (u : Vec n F) :
    normSq (vecSmul c u) = CommRingOps.mul (CommRingOps.mul c c) (normSq u) := by
  unfold normSq
  rw [dot_smul_left, dot_smul_right, CommRingOps.mul_assoc]

/-- Theorem 3.1 (Exact L-Smooth Discrete Gradient Descent Lemma):
    For any `L`-smooth energy `E` at `x` and step size `η`,
    `E(x - η ∇E(x)) ≤ E(x) - η (1 - (L η)/2) ‖∇E(x)‖²`. -/
theorem smooth_descent_lemma {n : Nat} (E : Vec n F → F) (gradE : Vec n F → Vec n F)
    (L eta : F) (x : Vec n F) (hSm : IsLSmoothAt E gradE L x) :
    OrderedFieldOps.le (E (gdStep gradE eta x))
      (rSub (E x)
        (CommRingOps.mul (CommRingOps.mul eta (rSub CommRingOps.one (CommRingOps.mul fHalf (CommRingOps.mul L eta))))
                         (normSq (gradE x)))) := by
  have h1 := hSm (gdStep gradE eta x)
  rw [vecSub_gdStep] at h1
  have hdot : dot (gradE x) (vecSmul (CommRingOps.neg eta) (gradE x)) =
              CommRingOps.neg (CommRingOps.mul eta (normSq (gradE x))) := by
    rw [dot_smul_right, neg_mul]; rfl
  have hnsq : normSq (vecSmul (CommRingOps.neg eta) (gradE x)) =
              CommRingOps.mul (CommRingOps.mul eta eta) (normSq (gradE x)) := by
    rw [normSq_smul, neg_mul_neg]
  rw [hdot, hnsq] at h1
  have hterm :
      CommRingOps.mul (CommRingOps.mul fHalf L) (CommRingOps.mul (CommRingOps.mul eta eta) (normSq (gradE x))) =
      CommRingOps.mul (CommRingOps.mul eta (CommRingOps.mul fHalf (CommRingOps.mul L eta))) (normSq (gradE x)) := by
    calc CommRingOps.mul (CommRingOps.mul fHalf L) (CommRingOps.mul (CommRingOps.mul eta eta) (normSq (gradE x)))
        = CommRingOps.mul (CommRingOps.mul (CommRingOps.mul fHalf L) (CommRingOps.mul eta eta)) (normSq (gradE x)) :=
          (CommRingOps.mul_assoc _ _ _).symm
      _ = CommRingOps.mul (CommRingOps.mul eta (CommRingOps.mul fHalf (CommRingOps.mul L eta))) (normSq (gradE x)) := by
          congr 1
          calc CommRingOps.mul (CommRingOps.mul fHalf L) (CommRingOps.mul eta eta)
              = CommRingOps.mul fHalf (CommRingOps.mul L (CommRingOps.mul eta eta)) := CommRingOps.mul_assoc _ _ _
            _ = CommRingOps.mul fHalf (CommRingOps.mul (CommRingOps.mul L eta) eta) := by rw [CommRingOps.mul_assoc]
            _ = CommRingOps.mul fHalf (CommRingOps.mul eta (CommRingOps.mul L eta)) := by rw [CommRingOps.mul_comm (CommRingOps.mul L eta) eta]
            _ = CommRingOps.mul eta (CommRingOps.mul fHalf (CommRingOps.mul L eta)) := mul_left_comm _ _ _
  have halg :
      CommRingOps.add
        (CommRingOps.add (E x) (CommRingOps.neg (CommRingOps.mul eta (normSq (gradE x)))))
        (CommRingOps.mul (CommRingOps.mul fHalf L) (CommRingOps.mul (CommRingOps.mul eta eta) (normSq (gradE x)))) =
      rSub (E x)
        (CommRingOps.mul (CommRingOps.mul eta (rSub CommRingOps.one (CommRingOps.mul fHalf (CommRingOps.mul L eta))))
                         (normSq (gradE x))) := by
    rw [hterm]
    rw [mul_sub, mul_one, sub_mul]
    unfold rSub
    rw [CommRingOps.add_assoc, neg_add_distrib, neg_neg]
  rw [← halg]
  exact h1

/-- Theorem 3.2 (Optimal Step `η = 1/L` Energy Dissipation):
    At `η = 1/L` (`L > 0`), `E(x - (1/L) ∇E(x)) ≤ E(x) - (1/(2L)) ‖∇E(x)‖²`. -/
theorem smooth_optimal_step_descent {n : Nat} (E : Vec n F → F) (gradE : Vec n F → Vec n F)
    (L : F) (hL : fLt CommRingOps.zero L) (x : Vec n F) (hSm : IsLSmoothAt E gradE L x) :
    OrderedFieldOps.le (E (gdStep gradE (FieldOps.inv L) x))
      (rSub (E x) (CommRingOps.mul (CommRingOps.mul fHalf (FieldOps.inv L)) (normSq (gradE x)))) := by
  have h := smooth_descent_lemma E gradE L (FieldOps.inv L) x hSm
  have h1 : CommRingOps.mul L (FieldOps.inv L) = CommRingOps.one :=
    FieldOps.mul_inv_cancel L hL.2.symm
  have h2 : rSub (CommRingOps.one : F) (CommRingOps.mul fHalf CommRingOps.one) = fHalf := by
    rw [mul_one]
    unfold rSub
    have hadd := fHalf_add_fHalf (F := F)
    rw [← hadd, CommRingOps.add_assoc, CommRingOps.add_neg, add_zero]
  rw [h1, h2, CommRingOps.mul_comm (FieldOps.inv L) fHalf] at h
  exact h

/-- Theorem 3.3 (Condition-Number Consistency Bound `μ ≤ L`):
    If `E` is `L`-smooth (`L > 0`), satisfies `μ`-PL at `x` relative to global minimum `E_*`,
    and `E(x) > E_*`, then `μ ≤ L`. -/
theorem pl_mu_le_L_smooth {n : Nat} (E : Vec n F → F) (gradE : Vec n F → Vec n F)
    (L mu Estar : F) (hL : fLt CommRingOps.zero L) (x : Vec n F)
    (hSm : IsLSmoothAt E gradE L x) (hPL : IsPLAt E gradE mu Estar x)
    (hMin : OrderedFieldOps.le Estar (E (gdStep gradE (FieldOps.inv L) x)))
    (hGap : fLt Estar (E x)) :
    OrderedFieldOps.le mu L := by
  have hdesc := smooth_optimal_step_descent E gradE L hL x hSm
  have hinvL_pos := inv_pos hL
  have hpl_scaled :
      OrderedFieldOps.le
        (CommRingOps.mul (FieldOps.inv L) (CommRingOps.mul mu (rSub (E x) Estar)))
        (CommRingOps.mul (CommRingOps.mul fHalf (FieldOps.inv L)) (normSq (gradE x))) := by
    have h := mul_le_mul_of_nonneg_left hPL hinvL_pos.1
    rw [← CommRingOps.mul_assoc (FieldOps.inv L) fHalf, CommRingOps.mul_comm (FieldOps.inv L) fHalf] at h
    exact h
  have hchain : OrderedFieldOps.le Estar
      (rSub (E x) (CommRingOps.mul (FieldOps.inv L) (CommRingOps.mul mu (rSub (E x) Estar)))) := by
    refine OrderedFieldOps.le_trans hMin (OrderedFieldOps.le_trans hdesc ?_)
    unfold rSub
    exact OrderedFieldOps.add_le_add_left (neg_le_neg hpl_scaled) (E x)
  have hsub_nonneg :
      OrderedFieldOps.le CommRingOps.zero
        (CommRingOps.mul (rSub CommRingOps.one (CommRingOps.mul (FieldOps.inv L) mu)) (rSub (E x) Estar)) := by
    have h0 := sub_nonneg_of_le hchain
    have heq :
        rSub (rSub (E x) (CommRingOps.mul (FieldOps.inv L) (CommRingOps.mul mu (rSub (E x) Estar)))) Estar =
        CommRingOps.mul (rSub CommRingOps.one (CommRingOps.mul (FieldOps.inv L) mu)) (rSub (E x) Estar) := by
      unfold rSub
      rw [right_distrib, CommRingOps.one_mul, neg_mul, CommRingOps.mul_assoc]
      rw [add_right_comm]
    rw [heq] at h0
    exact h0
  have hd_pos : fLt CommRingOps.zero (rSub (E x) Estar) := by
    refine ⟨sub_nonneg_of_le hGap.1, ?_⟩
    intro heq
    exact hGap.2 (sub_eq_zero_iff.mp heq.symm).symm
  have hcoef_nn : OrderedFieldOps.le CommRingOps.zero (rSub CommRingOps.one (CommRingOps.mul (FieldOps.inv L) mu)) := by
    have hinvd := inv_pos hd_pos
    have hm := mul_le_mul_of_nonneg_right hsub_nonneg hinvd.1
    rw [zero_mul, CommRingOps.mul_assoc, FieldOps.mul_inv_cancel _ hd_pos.2.symm, mul_one] at hm
    exact hm
  have hle1 : OrderedFieldOps.le (CommRingOps.mul (FieldOps.inv L) mu) CommRingOps.one :=
    le_of_sub_nonneg hcoef_nn
  have hmulL := mul_le_mul_of_nonneg_left hle1 hL.1
  rw [← CommRingOps.mul_assoc, FieldOps.mul_inv_cancel L hL.2.symm, CommRingOps.one_mul, mul_one] at hmulL
  exact hmulL

/-- Theorem 3.4 (One-Step PL Contraction at Arbitrary Valid Step Size `0 ≤ η ≤ 2/L`):
    Under `L`-smoothness and `μ`-PL at `x`, if `0 ≤ η (1 - L η / 2)`, then
    `E(x_{k+1}) - E_* ≤ (1 - 2 μ η (1 - L η / 2)) (E(x_k) - E_*)`. -/
theorem pl_one_step_contraction {n : Nat} (E : Vec n F → F) (gradE : Vec n F → Vec n F)
    (L mu Estar eta : F) (x : Vec n F)
    (hSm : IsLSmoothAt E gradE L x) (hPL : IsPLAt E gradE mu Estar x)
    (hStep : OrderedFieldOps.le CommRingOps.zero
      (CommRingOps.mul eta (rSub CommRingOps.one (CommRingOps.mul fHalf (CommRingOps.mul L eta))))) :
    let alpha := CommRingOps.mul eta (rSub CommRingOps.one (CommRingOps.mul fHalf (CommRingOps.mul L eta)))
    OrderedFieldOps.le (rSub (E (gdStep gradE eta x)) Estar)
      (CommRingOps.mul (rSub CommRingOps.one (CommRingOps.mul fTwo (CommRingOps.mul alpha mu)))
                       (rSub (E x) Estar)) := by
  intro alpha
  have hdesc := smooth_descent_lemma E gradE L eta x hSm
  have hpl2 : OrderedFieldOps.le (CommRingOps.mul fTwo (CommRingOps.mul mu (rSub (E x) Estar)))
                                 (normSq (gradE x)) := by
    have h := mul_le_mul_of_nonneg_left hPL (two_pos (F := F)).1
    change OrderedFieldOps.le (CommRingOps.mul fTwo (CommRingOps.mul mu (rSub (E x) Estar)))
                              (CommRingOps.mul fTwo (CommRingOps.mul fHalf (normSq (gradE x)))) at h
    rw [← CommRingOps.mul_assoc fTwo fHalf, fTwo_mul_fHalf, CommRingOps.one_mul] at h
    exact h
  have hmul := mul_le_mul_of_nonneg_left hpl2 hStep
  have hsub := add_le_add_right hdesc (CommRingOps.neg Estar)
  have hbound :
      OrderedFieldOps.le
        (rSub (rSub (E x) (CommRingOps.mul alpha (normSq (gradE x)))) Estar)
        (rSub (rSub (E x) (CommRingOps.mul alpha (CommRingOps.mul fTwo (CommRingOps.mul mu (rSub (E x) Estar))))) Estar) := by
    unfold rSub
    exact add_le_add_right (OrderedFieldOps.add_le_add_left (neg_le_neg hmul) (E x)) (CommRingOps.neg Estar)
  have hcomb := OrderedFieldOps.le_trans hsub hbound
  have halg :
      rSub (rSub (E x) (CommRingOps.mul alpha (CommRingOps.mul fTwo (CommRingOps.mul mu (rSub (E x) Estar))))) Estar =
      CommRingOps.mul (rSub CommRingOps.one (CommRingOps.mul fTwo (CommRingOps.mul alpha mu)))
                      (rSub (E x) Estar) := by
    unfold rSub
    rw [right_distrib, CommRingOps.one_mul, neg_mul, add_right_comm]
    congr 1; congr 1
    calc CommRingOps.mul alpha (CommRingOps.mul fTwo (CommRingOps.mul mu (CommRingOps.add (E x) (CommRingOps.neg Estar))))
        = CommRingOps.mul fTwo (CommRingOps.mul alpha (CommRingOps.mul mu (CommRingOps.add (E x) (CommRingOps.neg Estar)))) :=
          mul_left_comm alpha fTwo _
      _ = CommRingOps.mul fTwo (CommRingOps.mul (CommRingOps.mul alpha mu) (CommRingOps.add (E x) (CommRingOps.neg Estar))) := by
          rw [CommRingOps.mul_assoc alpha mu]
      _ = CommRingOps.mul (CommRingOps.mul fTwo (CommRingOps.mul alpha mu)) (CommRingOps.add (E x) (CommRingOps.neg Estar)) :=
          (CommRingOps.mul_assoc _ _ _).symm
  rw [halg] at hcomb
  exact hcomb

/-- Theorem 3.5 (Optimal-Step `η = 1/L` Exact `(1 - μ/L)` Contraction):
    `E(x - (1/L) ∇E(x)) - E_* ≤ (1 - μ/L) (E(x) - E_*)`. -/
theorem pl_optimal_step_contraction {n : Nat} (E : Vec n F → F) (gradE : Vec n F → Vec n F)
    (L mu Estar : F) (hL : fLt CommRingOps.zero L) (x : Vec n F)
    (hSm : IsLSmoothAt E gradE L x) (hPL : IsPLAt E gradE mu Estar x) :
    OrderedFieldOps.le (rSub (E (gdStep gradE (FieldOps.inv L) x)) Estar)
      (CommRingOps.mul (rSub CommRingOps.one (CommRingOps.mul (FieldOps.inv L) mu))
                       (rSub (E x) Estar)) := by
  have hinvL := inv_pos hL
  have h1 : CommRingOps.mul L (FieldOps.inv L) = CommRingOps.one :=
    FieldOps.mul_inv_cancel L hL.2.symm
  have h2 : rSub (CommRingOps.one : F) (CommRingOps.mul fHalf CommRingOps.one) = fHalf := by
    rw [mul_one]; unfold rSub
    have hadd := fHalf_add_fHalf (F := F)
    rw [← hadd, CommRingOps.add_assoc, CommRingOps.add_neg, add_zero]
  have hstep : OrderedFieldOps.le CommRingOps.zero
      (CommRingOps.mul (FieldOps.inv L)
        (rSub CommRingOps.one (CommRingOps.mul fHalf (CommRingOps.mul L (FieldOps.inv L))))) := by
    rw [h1, h2]; exact OrderedFieldOps.mul_nonneg hinvL.1 (fHalf_pos (F := F)).1
  have hc := pl_one_step_contraction E gradE L mu Estar (FieldOps.inv L) x hSm hPL hstep
  dsimp only at hc
  rw [h1, h2] at hc
  have hcoef :
      CommRingOps.mul fTwo (CommRingOps.mul (CommRingOps.mul (FieldOps.inv L) fHalf) mu) =
      CommRingOps.mul (FieldOps.inv L) mu := by
    rw [CommRingOps.mul_comm (FieldOps.inv L) fHalf, ← CommRingOps.mul_assoc fTwo,
        ← CommRingOps.mul_assoc fTwo, fTwo_mul_fHalf, CommRingOps.one_mul]
  rw [hcoef] at hc
  exact hc

/-- Theorem 3.6 (Iterated Geometric Convergence of Discrete Gradient Flow under Global PL):
    For all `k : Nat`, `E(x_k) - E_* ≤ (1 - μ/L)^k (E(x_0) - E_*)`. -/
theorem pl_iterated_geometric_convergence {n : Nat} (E : Vec n F → F) (gradE : Vec n F → Vec n F)
    (L mu Estar : F) (hL : fLt CommRingOps.zero L)
    (hRate : OrderedFieldOps.le CommRingOps.zero (rSub CommRingOps.one (CommRingOps.mul (FieldOps.inv L) mu)))
    (hSmAll : ∀ x, IsLSmoothAt E gradE L x)
    (hPLAll : ∀ x, IsPLAt E gradE mu Estar x)
    (x₀ : Vec n F) (k : Nat) :
    OrderedFieldOps.le
      (rSub (E (gdIter gradE (FieldOps.inv L) x₀ k)) Estar)
      (CommRingOps.mul (rPow (rSub CommRingOps.one (CommRingOps.mul (FieldOps.inv L) mu)) k)
                       (rSub (E x₀) Estar)) := by
  induction k with
  | zero =>
    simp only [gdIter, rPow, CommRingOps.one_mul]
    exact OrderedFieldOps.le_refl _
  | succ m ih =>
    simp only [gdIter, rPow]
    have hstep := pl_optimal_step_contraction E gradE L mu Estar hL (gdIter gradE (FieldOps.inv L) x₀ m)
      (hSmAll _) (hPLAll _)
    have hmul := mul_le_mul_of_nonneg_left ih hRate
    have hcomb := OrderedFieldOps.le_trans hstep hmul
    rw [← CommRingOps.mul_assoc, CommRingOps.mul_comm (rSub CommRingOps.one (CommRingOps.mul (FieldOps.inv L) mu))] at hcomb
    exact hcomb

end SmoothPLContraction

section QuadraticLatticeHessian
variable {F : Type} [OrderedFieldOps F]

/-- Quadratic lattice energy `E_A(x) = (1/2) ⟨x, A x⟩`. -/
def quadEnergy {n : Nat} (A : Mat n F) (x : Vec n F) : F :=
  CommRingOps.mul fHalf (dot x (matVec A x))

/-- Exact gradient `∇E_A(x) = A x` for symmetric `A`. -/
def quadGrad {n : Nat} (A : Mat n F) (x : Vec n F) : Vec n F :=
  matVec A x

/-- Theorem 3.7 (Exact Quadratic Smoothness from Hessian Upper Bound):
    If `A` is symmetric and `⟨h, A h⟩ ≤ L ‖h‖²` for all `h`, then `E_A` is globally `L`-smooth. -/
theorem quadratic_is_L_smooth {n : Nat} (A : Mat n F) (L : F)
    (hSym : IsSymMat A)
    (hUpper : ∀ h : Vec n F, OrderedFieldOps.le (dot h (matVec A h)) (CommRingOps.mul L (normSq h)))
    (x : Vec n F) :
    IsLSmoothAt (quadEnergy A) (quadGrad A) L x := by
  intro y
  let h := vecSub y x
  have hy : y = vecAdd x h := by
    funext i; unfold h vecAdd vecSub rSub
    rw [CommRingOps.add_comm (y i), ← CommRingOps.add_assoc, CommRingOps.add_neg, CommRingOps.zero_add]
  have hexp : quadEnergy A y =
      CommRingOps.add
        (CommRingOps.add (quadEnergy A x) (dot (quadGrad A x) h))
        (CommRingOps.mul fHalf (dot h (matVec A h))) := by
    unfold quadEnergy quadGrad
    rw [hy, bilinear_sym_expand A hSym x h, CommRingOps.left_distrib, CommRingOps.left_distrib]
    congr 1; congr 1
    change CommRingOps.mul fHalf (CommRingOps.mul fTwo (dot h (matVec A x))) = dot (matVec A x) h
    rw [← CommRingOps.mul_assoc, fHalf_mul_fTwo, CommRingOps.one_mul, dot_comm]
  rw [hexp]
  have hle := mul_le_mul_of_nonneg_left (hUpper h) (fHalf_pos (F := F)).1
  rw [← CommRingOps.mul_assoc] at hle
  exact OrderedFieldOps.add_le_add_left hle _

/-- Theorem 3.8 (Spectral Gap Implies Exact μ-PL for Arbitrary Finite Dimension `n`):
    If symmetric `A : Mat n F` satisfies the spectral-gap lower bound `μ ‖x‖² ≤ ⟨x, A x⟩` (`μ > 0`),
    then `E_A` satisfies the exact `μ`-PL inequality `(1/2) ‖A x‖² ≥ μ E_A(x)` for ALL `x`. -/
theorem quadratic_pl_from_spectral_gap {n : Nat} (A : Mat n F) (mu : F)
    (hMu : fLt CommRingOps.zero mu)
    (hGap : ∀ x : Vec n F, OrderedFieldOps.le (CommRingOps.mul mu (normSq x)) (dot x (matVec A x)))
    (x : Vec n F) :
    IsPLAt (quadEnergy A) (quadGrad A) mu CommRingOps.zero x := by
  unfold IsPLAt quadEnergy quadGrad
  rw [sub_zero]
  -- Goal: mu * (fHalf * ⟨x, Ax⟩) ≤ fHalf * ‖Ax‖², i.e., mu * ⟨x, Ax⟩ ≤ ‖Ax‖²
  have hcs := dot_cauchy_schwarz x (matVec A x)
  have hgx := hGap x
  have hq_nn : OrderedFieldOps.le CommRingOps.zero (dot x (matVec A x)) :=
    OrderedFieldOps.le_trans (OrderedFieldOps.mul_nonneg hMu.1 (normSq_nonneg x)) hgx
  have hmain : OrderedFieldOps.le (CommRingOps.mul mu (dot x (matVec A x))) (normSq (matVec A x)) := by
    by_cases hq0 : dot x (matVec A x) = CommRingOps.zero
    · rw [hq0, mul_zero]; exact normSq_nonneg _
    · have hq_pos : fLt CommRingOps.zero (dot x (matVec A x)) := ⟨hq_nn, fun h => hq0 h.symm⟩
      -- From `mu * ‖x‖² ≤ q`, multiply by `‖Ax‖² ≥ 0`: `mu * ‖x‖² * ‖Ax‖² ≤ q * ‖Ax‖²`
      -- Combine with `q² ≤ ‖x‖² * ‖Ax‖²`: `mu * q² ≤ q * ‖Ax‖²`, divide by `q > 0`!
      have h1 := mul_le_mul_of_nonneg_left hcs hMu.1
      have h2 := mul_le_mul_of_nonneg_right hgx (normSq_nonneg (matVec A x))
      rw [CommRingOps.mul_assoc] at h2
      have h3 := OrderedFieldOps.le_trans h1 h2
      have hinvq := inv_pos hq_pos
      have h4 := mul_le_mul_of_nonneg_left h3 hinvq.1
      have hl : CommRingOps.mul (FieldOps.inv (dot x (matVec A x)))
                  (CommRingOps.mul mu (CommRingOps.mul (dot x (matVec A x)) (dot x (matVec A x)))) =
                CommRingOps.mul mu (dot x (matVec A x)) := by
        rw [mul_left_comm (FieldOps.inv _) mu, ← CommRingOps.mul_assoc (FieldOps.inv _),
            inv_mul_cancel hq0, CommRingOps.one_mul]
      have hr : CommRingOps.mul (FieldOps.inv (dot x (matVec A x)))
                  (CommRingOps.mul (dot x (matVec A x)) (normSq (matVec A x))) =
                normSq (matVec A x) := by
        rw [← CommRingOps.mul_assoc, inv_mul_cancel hq0, CommRingOps.one_mul]
      rw [hl, hr] at h4
      exact h4
  have hscaled := mul_le_mul_of_nonneg_left hmain (fHalf_pos (F := F)).1
  rw [mul_left_comm fHalf mu] at hscaled
  exact hscaled

/-- Theorem 3.9 (Exact Eigenmode Geometric Contraction Rate `(1 - η λ)^{2k}`):
    Along an eigenmode `A v = λ v`, `gdIter` produces `x_k = (1 - η λ)^k v` with exact
    energy `E_A(x_k) = (1 - η λ)^{2k} E_A(v)`. -/
theorem quadratic_eigenmode_exact_rate {n : Nat} (A : Mat n F) (lam eta : F) (v : Vec n F)
    (hev : matVec A v = vecSmul lam v) (k : Nat) :
    gdIter (quadGrad A) eta v k = vecSmul (rPow (rSub CommRingOps.one (CommRingOps.mul eta lam)) k) v ∧
    quadEnergy A (gdIter (quadGrad A) eta v k) =
      CommRingOps.mul (rPow (CommRingOps.mul (rSub CommRingOps.one (CommRingOps.mul eta lam))
                                             (rSub CommRingOps.one (CommRingOps.mul eta lam))) k)
                      (quadEnergy A v) := by
  have hvec : ∀ m : Nat,
      gdIter (quadGrad A) eta v m = vecSmul (rPow (rSub CommRingOps.one (CommRingOps.mul eta lam)) m) v := by
    intro m
    induction m with
    | zero =>
      simp only [gdIter, rPow]
      funext i; unfold vecSmul; rw [CommRingOps.one_mul]
    | succ r ih =>
      simp only [gdIter, gdStep, quadGrad, rPow]
      rw [ih, matVec_smul, hev]
      funext i; unfold vecSub vecSmul
      rw [mul_sub, mul_one, sub_mul]
      congr 1
      rw [CommRingOps.mul_assoc, CommRingOps.mul_assoc, mul_left_comm eta]
  refine ⟨hvec k, ?_⟩
  rw [hvec k]
  unfold quadEnergy
  rw [matVec_smul, dot_smul_left, dot_smul_right]
  have hsq : ∀ (a : F) (m : Nat),
      CommRingOps.mul (rPow a m) (rPow a m) = rPow (CommRingOps.mul a a) m := by
    intro a m
    induction m with
    | zero => simp only [rPow, CommRingOps.one_mul]
    | succ r ih =>
      simp only [rPow]
      rw [← ih]
      calc CommRingOps.mul (CommRingOps.mul (rPow a r) a) (CommRingOps.mul (rPow a r) a)
          = CommRingOps.mul (rPow a r) (CommRingOps.mul a (CommRingOps.mul (rPow a r) a)) := CommRingOps.mul_assoc _ _ _
        _ = CommRingOps.mul (rPow a r) (CommRingOps.mul (rPow a r) (CommRingOps.mul a a)) := by rw [mul_left_comm a]
        _ = CommRingOps.mul (CommRingOps.mul (rPow a r) (rPow a r)) (CommRingOps.mul a a) := (CommRingOps.mul_assoc _ _ _).symm
  calc CommRingOps.mul fHalf
        (CommRingOps.mul (rPow (rSub CommRingOps.one (CommRingOps.mul eta lam)) k)
          (CommRingOps.mul (rPow (rSub CommRingOps.one (CommRingOps.mul eta lam)) k) (dot v (matVec A v))))
      = CommRingOps.mul fHalf
          (CommRingOps.mul (CommRingOps.mul (rPow (rSub CommRingOps.one (CommRingOps.mul eta lam)) k)
                                            (rPow (rSub CommRingOps.one (CommRingOps.mul eta lam)) k))
            (dot v (matVec A v))) := by rw [CommRingOps.mul_assoc]
    _ = CommRingOps.mul fHalf
          (CommRingOps.mul (rPow (CommRingOps.mul (rSub CommRingOps.one (CommRingOps.mul eta lam))
                                                  (rSub CommRingOps.one (CommRingOps.mul eta lam))) k)
            (dot v (matVec A v))) := by rw [hsq]
    _ = CommRingOps.mul
          (rPow (CommRingOps.mul (rSub CommRingOps.one (CommRingOps.mul eta lam))
                                 (rSub CommRingOps.one (CommRingOps.mul eta lam))) k)
          (CommRingOps.mul fHalf (dot v (matVec A v))) := mul_left_comm fHalf _ _

/-- Theorem 3.10 (Gauge-Orbit Flat Mode Kills Global Coercivity / Spectral Gap):
    If `A : Mat n F` has a nonzero flat mode `g ≠ 0` with `A g = 0` (such as a pure-gauge orbit
    vector), then NO positive constant `μ > 0` can satisfy `∀ x, μ ‖x‖² ≤ ⟨x, A x⟩`. -/
theorem gauge_orbit_flat_mode_kills_coercivity {n : Nat} (A : Mat n F) (g : Vec n F)
    (hgnz : g ≠ vecZero n) (hker : matVec A g = vecZero n)
    (mu : F) (hMu : fLt CommRingOps.zero mu)
    (hGap : ∀ x : Vec n F, OrderedFieldOps.le (CommRingOps.mul mu (normSq x)) (dot x (matVec A x))) :
    False := by
  have hdot0 : dot g (matVec A g) = CommRingOps.zero := by
    rw [hker]; unfold dot vecZero
    rw [finSum_congr (fun i => mul_zero (g i)), finSum_zero]
  have hex : ∃ i : Fin n, g i ≠ CommRingOps.zero :=
    Classical.byContradiction fun hall => hgnz (funext fun i =>
      Classical.byContradiction fun hne => hall ⟨i, hne⟩)
  obtain ⟨i₀, hi₀⟩ := hex
  have hsq_pos : fLt CommRingOps.zero (CommRingOps.mul (g i₀) (g i₀)) := by
    refine ⟨sq_nonneg (g i₀), ?_⟩
    intro h0
    rcases mul_eq_zero_iff.mp h0.symm with h | h <;> exact hi₀ h
  have hnorm_ge : OrderedFieldOps.le (CommRingOps.mul (g i₀) (g i₀)) (normSq g) := by
    have hsingle : finSum (fun i : Fin n => if i = i₀ then CommRingOps.mul (g i) (g i) else CommRingOps.zero) =
                   CommRingOps.mul (g i₀) (g i₀) := by
      rw [finSum_single i₀]
      · simp
      · intro i hi; simp [hi]
    rw [← hsingle]
    apply finSum_le_finSum
    intro i
    by_cases hi : i = i₀
    · simp [hi]; exact OrderedFieldOps.le_refl _
    · simp [hi]; exact sq_nonneg (g i)
  have hnorm_pos : fLt CommRingOps.zero (normSq g) := lt_of_lt_of_le hsq_pos hnorm_ge
  have hprod_pos : fLt CommRingOps.zero (CommRingOps.mul mu (normSq g)) := mul_pos hMu hnorm_pos
  have hle0 := hGap g
  rw [hdot0] at hle0
  exact hprod_pos.2 (OrderedFieldOps.le_antisymm hprod_pos.1 hle0)

/-- Theorem 3.11 (Quartic Toron Flat-Valley Non-PL Obstruction):
    On the 1D quartic flat-valley landscape `E(t) = t⁴` (gradient `4 t³`, minimum `0`),
    NO positive global PL constant `μ > 0` exists: for every `μ > 0`, there is `t > 0`
    strictly violating `(1/2)(4 t³)² ≥ μ t⁴`. -/
theorem quartic_toron_flat_valley_kills_pl (mu : F) (hMu : fLt CommRingOps.zero mu) :
    ∃ t : F, fLt CommRingOps.zero t ∧
      fLt (CommRingOps.mul fHalf (CommRingOps.mul (CommRingOps.mul (rNatCast 4) (rPow t 3))
                                                  (CommRingOps.mul (rNatCast 4) (rPow t 3))))
          (CommRingOps.mul mu (rPow t 4)) := by
  -- Choose `t = mu / (mu + 16)`: then `0 < t < 1`, so `t² < t < mu / 16`, hence `8 t² < mu / 2 < mu`.
  let c16 : F := rNatCast 16
  let denom : F := CommRingOps.add mu c16
  have hc16_pos : fLt (CommRingOps.zero : F) c16 := natCast_pos (F := F) (by omega)
  have hden_pos : fLt CommRingOps.zero denom := add_pos_of_pos_of_nonneg hMu hc16_pos.1
  let t : F := CommRingOps.mul mu (FieldOps.inv denom)
  have ht_pos : fLt CommRingOps.zero t := mul_pos hMu (inv_pos hden_pos)
  have ht_lt1 : fLt t CommRingOps.one := by
    have hlt_den : fLt mu denom := by
      have h := add_lt_add_left hc16_pos mu
      rw [add_zero] at h; exact h
    have hinv_pos := inv_pos hden_pos
    refine ⟨?_, ?_⟩
    · have hm := mul_le_mul_of_nonneg_right hlt_den.1 hinv_pos.1
      rw [FieldOps.mul_inv_cancel denom hden_pos.2.symm] at hm
      exact hm
    · intro heq
      have hm := congrArg (fun z => CommRingOps.mul z denom) heq
      dsimp only [t] at hm
      rw [CommRingOps.mul_assoc, inv_mul_cancel hden_pos.2.symm, mul_one, CommRingOps.one_mul] at hm
      exact hlt_den.2 hm
  -- Prove `8 t² < mu`: since `t < 1` and `0 < t`, `t² < t`, and `16 t = 16 mu / (mu + 16) < mu`
  have ht2_lt_t : fLt (CommRingOps.mul t t) t := by
    refine ⟨?_, ?_⟩
    · have h := mul_le_mul_of_nonneg_left ht_lt1.1 ht_pos.1
      rw [mul_one] at h; exact h
    · intro heq
      have h1 : CommRingOps.mul t t = CommRingOps.mul t CommRingOps.one := by rw [mul_one]; exact heq
      exact ht_lt1.2 (mul_left_cancel_ne_zero ht_pos.2.symm h1)
  have h16t_lt_mu : fLt (CommRingOps.mul c16 t) mu := by
    have hlt_den : fLt c16 denom := by
      have h := add_lt_add_left hMu c16
      rw [add_zero, CommRingOps.add_comm] at h; exact h
    have hinv := inv_pos hden_pos
    have hfrac_lt1 : fLt (CommRingOps.mul c16 (FieldOps.inv denom)) CommRingOps.one := by
      refine ⟨?_, ?_⟩
      · have hm := mul_le_mul_of_nonneg_right hlt_den.1 hinv.1
        rw [FieldOps.mul_inv_cancel denom hden_pos.2.symm] at hm; exact hm
      · intro heq
        have hm := congrArg (fun z => CommRingOps.mul z denom) heq
        rw [CommRingOps.mul_assoc, inv_mul_cancel hden_pos.2.symm, mul_one, CommRingOps.one_mul] at hm
        exact hlt_den.2 hm
    have heq : CommRingOps.mul c16 t = CommRingOps.mul (CommRingOps.mul c16 (FieldOps.inv denom)) mu := by
      dsimp only [t]; rw [CommRingOps.mul_assoc, CommRingOps.mul_comm mu, ← CommRingOps.mul_assoc]
    rw [heq]
    refine ⟨?_, ?_⟩
    · have hm := mul_le_mul_of_nonneg_right hfrac_lt1.1 hMu.1
      rw [CommRingOps.one_mul] at hm; exact hm
    · intro hEq
      have h1 : CommRingOps.mul mu (CommRingOps.mul c16 (FieldOps.inv denom)) = CommRingOps.mul mu CommRingOps.one := by
        rw [CommRingOps.mul_comm, mul_one]; exact hEq
      exact hfrac_lt1.2 (mul_left_cancel_ne_zero hMu.2.symm h1)
  have h8_le_16 : OrderedFieldOps.le (rNatCast 8 : F) c16 := by
    have h8pos : OrderedFieldOps.le (CommRingOps.zero : F) (rNatCast 8) := (natCast_pos (F := F) (by omega)).1
    have hadd : (rNatCast 16 : F) = CommRingOps.add (rNatCast 8) (rNatCast 8) := by
      simp only [rNatCast, CommRingOps.zero_add, CommRingOps.add_assoc]
    change OrderedFieldOps.le (rNatCast 8) (rNatCast 16)
    rw [hadd]
    have h := OrderedFieldOps.add_le_add_left h8pos (rNatCast 8)
    rw [add_zero] at h; exact h
  have h8t2_lt_mu : fLt (CommRingOps.mul (rNatCast 8) (CommRingOps.mul t t)) mu := by
    have h1 : OrderedFieldOps.le (CommRingOps.mul (rNatCast 8) (CommRingOps.mul t t))
                                 (CommRingOps.mul c16 (CommRingOps.mul t t)) :=
      mul_le_mul_of_nonneg_right h8_le_16 (sq_nonneg t)
    have h2 : fLt (CommRingOps.mul c16 (CommRingOps.mul t t)) (CommRingOps.mul c16 t) := by
      refine ⟨mul_le_mul_of_nonneg_left ht2_lt_t.1 hc16_pos.1, ?_⟩
      intro heq
      exact ht2_lt_t.2 (mul_left_cancel_ne_zero hc16_pos.2.symm heq)
    exact lt_trans (lt_of_le_of_lt h1 h2) h16t_lt_mu
  refine ⟨t, ht_pos, ?_⟩
  -- Simplify `(1/2) * (4 t³)² = 8 t² * t⁴`
  have hcoef8 : CommRingOps.mul fHalf (CommRingOps.mul (rNatCast 4 : F) (rNatCast 4)) = rNatCast 8 := by
    have h16eq : CommRingOps.mul (rNatCast 4 : F) (rNatCast 4) = CommRingOps.mul fTwo (rNatCast 8) := by
      simp only [rNatCast, fTwo, CommRingOps.zero_add, CommRingOps.left_distrib, right_distrib,
                 CommRingOps.one_mul, CommRingOps.add_assoc]
    rw [h16eq, ← CommRingOps.mul_assoc, fHalf_mul_fTwo, CommRingOps.one_mul]
  have hlhs_eq :
      CommRingOps.mul fHalf (CommRingOps.mul (CommRingOps.mul (rNatCast 4) (rPow t 3))
                                             (CommRingOps.mul (rNatCast 4) (rPow t 3))) =
      CommRingOps.mul (CommRingOps.mul (rNatCast 8) (CommRingOps.mul t t)) (rPow t 4) := by
    have hp6 : CommRingOps.mul (rPow t 3) (rPow t 3) = CommRingOps.mul (CommRingOps.mul t t) (rPow t 4) := by
      rw [← rPow_add]
      change rPow t (2 + 4) = _
      rw [rPow_add]
      congr 1
      simp only [rPow, CommRingOps.one_mul]
    calc CommRingOps.mul fHalf (CommRingOps.mul (CommRingOps.mul (rNatCast 4) (rPow t 3))
                                                (CommRingOps.mul (rNatCast 4) (rPow t 3)))
        = CommRingOps.mul fHalf (CommRingOps.mul (CommRingOps.mul (rNatCast 4) (rNatCast 4))
                                                 (CommRingOps.mul (rPow t 3) (rPow t 3))) := by
          congr 1
          calc CommRingOps.mul (CommRingOps.mul (rNatCast 4) (rPow t 3)) (CommRingOps.mul (rNatCast 4) (rPow t 3))
              = CommRingOps.mul (rNatCast 4) (CommRingOps.mul (rPow t 3) (CommRingOps.mul (rNatCast 4) (rPow t 3))) :=
                CommRingOps.mul_assoc _ _ _
            _ = CommRingOps.mul (rNatCast 4) (CommRingOps.mul (rNatCast 4) (CommRingOps.mul (rPow t 3) (rPow t 3))) := by
                rw [mul_left_comm (rPow t 3)]
            _ = CommRingOps.mul (CommRingOps.mul (rNatCast 4) (rNatCast 4)) (CommRingOps.mul (rPow t 3) (rPow t 3)) :=
                (CommRingOps.mul_assoc _ _ _).symm
      _ = CommRingOps.mul (CommRingOps.mul fHalf (CommRingOps.mul (rNatCast 4) (rNatCast 4)))
                          (CommRingOps.mul (rPow t 3) (rPow t 3)) := (CommRingOps.mul_assoc _ _ _).symm
      _ = CommRingOps.mul (rNatCast 8) (CommRingOps.mul (CommRingOps.mul t t) (rPow t 4)) := by
          rw [hcoef8, hp6]
      _ = CommRingOps.mul (CommRingOps.mul (rNatCast 8) (CommRingOps.mul t t)) (rPow t 4) :=
          (CommRingOps.mul_assoc _ _ _).symm
  rw [hlhs_eq]
  have ht4_pos : fLt CommRingOps.zero (rPow t 4) := by
    simp only [rPow, CommRingOps.one_mul]
    exact mul_pos (mul_pos (mul_pos ht_pos ht_pos) ht_pos) ht_pos
  refine ⟨mul_le_mul_of_nonneg_right h8t2_lt_mu.1 ht4_pos.1, ?_⟩
  intro heq
  rw [CommRingOps.mul_comm _ (rPow t 4), CommRingOps.mul_comm mu (rPow t 4)] at heq
  exact h8t2_lt_mu.2 (mul_left_cancel_ne_zero ht4_pos.2.symm heq)

end QuadraticLatticeHessian

/-! ### Concrete Rational Lattice Gauge Witness: Square Plaquette `C_4` (4 Vertices, 4 Links) -/

section SquarePlaquetteWitness

/-- Discrete exterior derivative (gauge gradient) `d₀ : C⁰(C₄) → C¹(C₄)`:
    `(d₀ φ)_e = φ_{(e+1) mod 4} - φ_e`. -/
def plaquetteD0 : Mat 4 Q := fun e v =>
  match e.val, v.val with
  | 0, 1 | 1, 2 | 2, 3 | 3, 0 => Q.ofInt 1
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => Q.ofInt (-1)
  | _, _ => Q.ofInt 0

/-- Linearized 1-plaquette Yang-Mills Hessian `H_YM = d₁ᵀ d₁` (all-ones 4×4 matrix),
    corresponding to `E_YM(A) = (1/2)(A₀ + A₁ + A₂ + A₃)²`. -/
def plaquetteYM : Mat 4 Q := fun _ _ => Q.ofInt 1

/-- Coulomb/Landau gauge-fixing Laplacian `G = d₀ d₀ᵀ` on `C_4`. -/
def plaquetteGaugeFix : Mat 4 Q := matMul plaquetteD0 (matTrans plaquetteD0)

/-- Full Hodge 1-Laplacian `Δ₁ = d₁ᵀ d₁ + d₀ d₀ᵀ` on the filled square plaquette (`H¹ = 0`). -/
def plaquetteHodge : Mat 4 Q := matAdd plaquetteYM plaquetteGaugeFix

/-- Pure-gauge flat mode `g₁ = (1, -1, 0, 0) = d₀(0, 1, 0, 0)`. -/
def plaquetteGaugeMode1 : Vec 4 Q := fun i =>
  match i.val with
  | 0 => Q.ofInt 1
  | 1 => Q.ofInt (-1)
  | _ => Q.ofInt 0

/-- Harmonic / Wilson-loop mode `h = (1, 1, 1, 1)`. -/
def plaquetteHarmonicMode : Vec 4 Q := fun _ => Q.ofInt 1

/-- Theorem 3.12 (Exact Lattice Gauge Invariance `d₁ ∘ d₀ = 0` on `C_4`):
    `H_YM · d₀ = 0`, so every pure-gauge deformation lies in `Ker(H_YM)`. -/
theorem plaquette_gauge_invariance :
    matMul plaquetteYM plaquetteD0 = matZero 4 := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
    exact Quotient.sound rfl

/-- Theorem 3.13 (Un-Gauge-Fixed Plaquette Yang-Mills Hessian Has Zero Spectral Gap):
    `g₁ = (1, -1, 0, 0)` is a nonzero pure-gauge zero mode of `H_YM`, forcing global
    coercivity `μ = 0` (no `μ > 0` exists). -/
theorem plaquette_ym_flat_mode_kills_gap :
    plaquetteGaugeMode1 ≠ vecZero 4 ∧
    matVec plaquetteYM plaquetteGaugeMode1 = vecZero 4 ∧
    (∀ muQ : Q, fLt CommRingOps.zero muQ →
      ¬ (∀ x : Vec 4 Q, OrderedFieldOps.le (CommRingOps.mul muQ (normSq x)) (dot x (matVec plaquetteYM x)))) := by
  have hgnz : plaquetteGaugeMode1 ≠ vecZero 4 := by
    intro h0
    have h := congrFun h0 ⟨0, by omega⟩
    have hq : qEquiv _ _ := Quotient.exact h
    unfold qEquiv at hq; simp at hq
  have hker : matVec plaquetteYM plaquetteGaugeMode1 = vecZero 4 := by
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => exact Quotient.sound rfl
  refine ⟨hgnz, hker, ?_⟩
  intro muQ hMu hGap
  exact gauge_orbit_flat_mode_kills_coercivity plaquetteYM plaquetteGaugeMode1 hgnz hker muQ hMu hGap

/-- Theorem 3.14 (Exact Transverse Coulomb-Gauge Spectral Gap `μ_⊥ = 4` on `C_4`):
    On any Landau/Coulomb-gauge-fixed configuration (`d₀ᵀ A = 0`, equivalently `A₀ = A₁ = A₂ = A₃`),
    `H_YM A = 4 A`, restoring exact PL constant `μ_⊥ = 4` and 1-step exact convergence at `η = 1/4`. -/
theorem plaquette_transverse_pl_exact (A : Vec 4 Q)
    (hCoulomb : A ⟨0, by omega⟩ = A ⟨1, by omega⟩ ∧
                A ⟨1, by omega⟩ = A ⟨2, by omega⟩ ∧
                A ⟨2, by omega⟩ = A ⟨3, by omega⟩) :
    matVec plaquetteYM A = vecSmul (Q.ofInt 4) A := by
  obtain ⟨h01, h12, h23⟩ := hCoulomb
  have h02 : A ⟨0, by omega⟩ = A ⟨2, by omega⟩ := h01.trans h12
  have h03 : A ⟨0, by omega⟩ = A ⟨3, by omega⟩ := h02.trans h23
  funext i
  have hval : A i = A ⟨0, by omega⟩ := by
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact h01.symm
    | ⟨2, _⟩ => exact h02.symm
    | ⟨3, _⟩ => exact h03.symm
  unfold matVec vecSmul
  simp only [finSum, plaquetteYM, CommRingOps.zero_add]
  have hc0 : (Fin.last 0).castSucc.castSucc.castSucc = (⟨0, by omega⟩ : Fin 4) := rfl
  have hc1 : (Fin.last 1).castSucc.castSucc = (⟨1, by omega⟩ : Fin 4) := rfl
  have hc2 : (Fin.last 2).castSucc = (⟨2, by omega⟩ : Fin 4) := rfl
  have hc3 : Fin.last 3 = (⟨3, by omega⟩ : Fin 4) := rfl
  rw [hc0, hc1, hc2, hc3, ← h01, ← h02, ← h03, hval]
  generalize A ⟨0, by omega⟩ = a
  refine Quotient.inductionOn a (fun ra => Quotient.sound ?_)
  change qEquiv _ _; unfold qEquiv Q.addRaw Q.mulRaw
  simp only [Int.natCast_mul]; grind

/-- Theorem 3.15 (Hodge 1-Laplacian `Δ₁ = d₁ᵀ d₁ + d₀ d₀ᵀ` Exact Spectral Sandwich `2‖x‖² ≤ ⟨x, Δ₁ x⟩ ≤ 4‖x‖²`):
    On the filled plaquette (`H¹ = 0`), gauge fixing eliminates all zero modes with exact
    spectral bounds `μ = 2` and `L = 4` (condition number `κ = 2`). -/
theorem plaquette_hodge_laplacian_spectral_bounds (x : Vec 4 Q) :
    OrderedFieldOps.le (CommRingOps.mul (Q.ofInt 2) (normSq x)) (dot x (matVec plaquetteHodge x)) ∧
    OrderedFieldOps.le (dot x (matVec plaquetteHodge x)) (CommRingOps.mul (Q.ofInt 4) (normSq x)) := by
  have hmat : ∀ i j : Fin 4, plaquetteHodge i j =
      match i.val, j.val with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => Q.ofInt 3
      | 0, 2 | 1, 3 | 2, 0 | 3, 1 => Q.ofInt 1
      | _, _ => Q.ofInt 0 := by
    intro i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
      apply Quotient.sound; change qEquiv _ _; rfl
  let x0 := x ⟨0, by omega⟩
  let x1 := x ⟨1, by omega⟩
  let x2 := x ⟨2, by omega⟩
  let x3 := x ⟨3, by omega⟩
  have hquad_eq :
      dot x (matVec plaquetteHodge x) =
      CommRingOps.add
        (CommRingOps.mul (Q.ofInt 2) (normSq x))
        (CommRingOps.add
          (CommRingOps.mul (CommRingOps.add x0 x2) (CommRingOps.add x0 x2))
          (CommRingOps.mul (CommRingOps.add x1 x3) (CommRingOps.add x1 x3))) := by
    have hmv : matVec plaquetteHodge x = fun i =>
        match i.val with
        | 0 => CommRingOps.add (CommRingOps.mul (Q.ofInt 3) x0) x2
        | 1 => CommRingOps.add (CommRingOps.mul (Q.ofInt 3) x1) x3
        | 2 => CommRingOps.add x0 (CommRingOps.mul (Q.ofInt 3) x2)
        | _ => CommRingOps.add x1 (CommRingOps.mul (Q.ofInt 3) x3) := by
      funext i
      unfold matVec
      rw [finSum_congr (fun j => by rw [hmat i j])]
      have hc0 : (Fin.last 0).castSucc.castSucc.castSucc = (⟨0, by omega⟩ : Fin 4) := rfl
      have hc1 : (Fin.last 1).castSucc.castSucc = (⟨1, by omega⟩ : Fin 4) := rfl
      have hc2 : (Fin.last 2).castSucc = (⟨2, by omega⟩ : Fin 4) := rfl
      have hc3 : Fin.last 3 = (⟨3, by omega⟩ : Fin 4) := rfl
      match i with
      | ⟨0, _⟩ =>
        simp only [finSum, hc0, hc1, hc2, hc3, CommRingOps.zero_add]
        dsimp only [x0, x2]
        generalize x ⟨0, by omega⟩ = a0; generalize x ⟨1, by omega⟩ = a1
        generalize x ⟨2, by omega⟩ = a2; generalize x ⟨3, by omega⟩ = a3
        refine Quotient.inductionOn₃ a0 a1 a2 (fun r0 r1 r2 => Quotient.inductionOn a3 (fun r3 => Quotient.sound ?_))
        change qEquiv _ _; unfold qEquiv Q.addRaw Q.mulRaw; simp only [Int.natCast_mul]; grind
      | ⟨1, _⟩ =>
        simp only [finSum, hc0, hc1, hc2, hc3, CommRingOps.zero_add]
        dsimp only [x1, x3]
        generalize x ⟨0, by omega⟩ = a0; generalize x ⟨1, by omega⟩ = a1
        generalize x ⟨2, by omega⟩ = a2; generalize x ⟨3, by omega⟩ = a3
        refine Quotient.inductionOn₃ a0 a1 a2 (fun r0 r1 r2 => Quotient.inductionOn a3 (fun r3 => Quotient.sound ?_))
        change qEquiv _ _; unfold qEquiv Q.addRaw Q.mulRaw; simp only [Int.natCast_mul]; grind
      | ⟨2, _⟩ =>
        simp only [finSum, hc0, hc1, hc2, hc3, CommRingOps.zero_add]
        dsimp only [x0, x2]
        generalize x ⟨0, by omega⟩ = a0; generalize x ⟨1, by omega⟩ = a1
        generalize x ⟨2, by omega⟩ = a2; generalize x ⟨3, by omega⟩ = a3
        refine Quotient.inductionOn₃ a0 a1 a2 (fun r0 r1 r2 => Quotient.inductionOn a3 (fun r3 => Quotient.sound ?_))
        change qEquiv _ _; unfold qEquiv Q.addRaw Q.mulRaw; simp only [Int.natCast_mul]; grind
      | ⟨3, _⟩ =>
        simp only [finSum, hc0, hc1, hc2, hc3, CommRingOps.zero_add]
        dsimp only [x1, x3]
        generalize x ⟨0, by omega⟩ = a0; generalize x ⟨1, by omega⟩ = a1
        generalize x ⟨2, by omega⟩ = a2; generalize x ⟨3, by omega⟩ = a3
        refine Quotient.inductionOn₃ a0 a1 a2 (fun r0 r1 r2 => Quotient.inductionOn a3 (fun r3 => Quotient.sound ?_))
        change qEquiv _ _; unfold qEquiv Q.addRaw Q.mulRaw; simp only [Int.natCast_mul]; grind
    rw [hmv]
    have hc0 : (Fin.last 0).castSucc.castSucc.castSucc = (⟨0, by omega⟩ : Fin 4) := rfl
    have hc1 : (Fin.last 1).castSucc.castSucc = (⟨1, by omega⟩ : Fin 4) := rfl
    have hc2 : (Fin.last 2).castSucc = (⟨2, by omega⟩ : Fin 4) := rfl
    have hc3 : Fin.last 3 = (⟨3, by omega⟩ : Fin 4) := rfl
    simp only [normSq, dot, finSum, hc0, hc1, hc2, hc3, CommRingOps.zero_add]
    dsimp only [x0, x1, x2, x3]
    generalize x ⟨0, by omega⟩ = a0
    generalize x ⟨1, by omega⟩ = a1
    generalize x ⟨2, by omega⟩ = a2
    generalize x ⟨3, by omega⟩ = a3
    refine Quotient.inductionOn₃ a0 a1 a2 (fun r0 r1 r2 => Quotient.inductionOn a3 (fun r3 => Quotient.sound ?_))
    change qEquiv _ _
    unfold qEquiv Q.addRaw Q.mulRaw
    simp only [Int.natCast_mul]; grind
  have hquad_upper :
      CommRingOps.mul (Q.ofInt 4) (normSq x) =
      CommRingOps.add
        (dot x (matVec plaquetteHodge x))
        (CommRingOps.add
          (CommRingOps.mul (rSub x0 x2) (rSub x0 x2))
          (CommRingOps.mul (rSub x1 x3) (rSub x1 x3))) := by
    rw [hquad_eq]
    have hc0 : (Fin.last 0).castSucc.castSucc.castSucc = (⟨0, by omega⟩ : Fin 4) := rfl
    have hc1 : (Fin.last 1).castSucc.castSucc = (⟨1, by omega⟩ : Fin 4) := rfl
    have hc2 : (Fin.last 2).castSucc = (⟨2, by omega⟩ : Fin 4) := rfl
    have hc3 : Fin.last 3 = (⟨3, by omega⟩ : Fin 4) := rfl
    simp only [normSq, dot, finSum, hc0, hc1, hc2, hc3, CommRingOps.zero_add]
    dsimp only [x0, x1, x2, x3]
    generalize x ⟨0, by omega⟩ = a0
    generalize x ⟨1, by omega⟩ = a1
    generalize x ⟨2, by omega⟩ = a2
    generalize x ⟨3, by omega⟩ = a3
    refine Quotient.inductionOn₃ a0 a1 a2 (fun r0 r1 r2 => Quotient.inductionOn a3 (fun r3 => Quotient.sound ?_))
    change qEquiv _ _
    unfold qEquiv Q.addRaw Q.negRaw Q.mulRaw
    simp only [Int.natCast_mul]; grind
  constructor
  · rw [hquad_eq]
    have hnn : OrderedFieldOps.le CommRingOps.zero
        (CommRingOps.add
          (CommRingOps.mul (CommRingOps.add x0 x2) (CommRingOps.add x0 x2))
          (CommRingOps.mul (CommRingOps.add x1 x3) (CommRingOps.add x1 x3))) := by
      have h := add_le_add (sq_nonneg (CommRingOps.add x0 x2)) (sq_nonneg (CommRingOps.add x1 x3))
      rw [add_zero] at h; exact h
    have h2 := OrderedFieldOps.add_le_add_left hnn (CommRingOps.mul (Q.ofInt 2) (normSq x))
    rw [add_zero] at h2; exact h2
  · rw [hquad_upper]
    have hnn : OrderedFieldOps.le CommRingOps.zero
        (CommRingOps.add
          (CommRingOps.mul (rSub x0 x2) (rSub x0 x2))
          (CommRingOps.mul (rSub x1 x3) (rSub x1 x3))) := by
      have h := add_le_add (sq_nonneg (rSub x0 x2)) (sq_nonneg (rSub x1 x3))
      rw [add_zero] at h; exact h
    have h2 := OrderedFieldOps.add_le_add_left hnn (dot x (matVec plaquetteHodge x))
    rw [add_zero] at h2; exact h2

/-- Theorem 3.16 (Unfilled 1-Torus / Cycle Harmonic Flat-Mode Obstruction, `H¹ ≠ 0`):
    Without a 2-cell killing the holonomy (`d₁ = 0`), the pure Coulomb/Landau gauge-fixing
    Laplacian `G = d₀ d₀ᵀ` on `C_4` STILL retains the nonzero harmonic flat mode
    `h = (1, 1, 1, 1) ∈ Ker(d₀ᵀ)` with `G h = 0`, preventing a positive spectral gap. -/
theorem torus_cycle_harmonic_obstruction :
    plaquetteHarmonicMode ≠ vecZero 4 ∧
    matVec (matTrans plaquetteD0) plaquetteHarmonicMode = vecZero 4 ∧
    matVec plaquetteGaugeFix plaquetteHarmonicMode = vecZero 4 ∧
    (∀ muQ : Q, fLt CommRingOps.zero muQ →
      ¬ (∀ x : Vec 4 Q, OrderedFieldOps.le (CommRingOps.mul muQ (normSq x)) (dot x (matVec plaquetteGaugeFix x)))) := by
  have hnz : plaquetteHarmonicMode ≠ vecZero 4 := by
    intro h0
    have h := congrFun h0 ⟨0, by omega⟩
    have hq : qEquiv _ _ := Quotient.exact h
    unfold qEquiv at hq; simp at hq
  have hd0T : matVec (matTrans plaquetteD0) plaquetteHarmonicMode = vecZero 4 := by
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => exact Quotient.sound rfl
  have hker : matVec plaquetteGaugeFix plaquetteHarmonicMode = vecZero 4 := by
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      apply Quotient.sound; change qEquiv _ _; rfl
  refine ⟨hnz, hd0T, hker, ?_⟩
  intro muQ hMu hGap
  exact gauge_orbit_flat_mode_kills_coercivity plaquetteGaugeFix plaquetteHarmonicMode hnz hker muQ hMu hGap

end SquarePlaquetteWitness

end ProjectiveAnomalyPLQI
