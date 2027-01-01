/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.MultivariateMixedModelAssociation.Likelihood
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import MathlibExt.Analysis.Matrix.InverseLogDetDerivative

/-!
# Covariance derivatives of the multivariate mixed model

Differentiate each row using the inverse and log determinant along a matrix curve.
The residual is fixed throughout, and all derivatives are evaluated at zero.
-/

public section

namespace WantedExt.Biology.MultivariateMixedModelAssociationWanted

open Matrix Filter Topology
open scoped Matrix.Norms.Operator

variable {n d c : ℕ} {K U : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
  {Vg Ve Hg He Jg Je D H J : Matrix (Fin d) (Fin d) ℝ}

private lemma dot_deriv {u v : ℝ → Fin d → ℝ} {a b : Fin d → ℝ}
    (hu : HasDerivAt u a 0) (hv : HasDerivAt v b 0) :
    HasDerivAt (fun t => u t ⬝ᵥ v t) (a ⬝ᵥ v 0 + u 0 ⬝ᵥ b) 0 := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp hu i).mul (hasDerivAt_pi.mp hv i)

private lemma mulVec_deriv {M : ℝ → Matrix (Fin d) (Fin d) ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    {u : ℝ → Fin d → ℝ} {a : Fin d → ℝ} (hm : HasDerivAt M A 0) (hu : HasDerivAt u a 0) :
    HasDerivAt (fun t => M t *ᵥ u t) (A *ᵥ u 0 + M 0 *ᵥ a) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  exact dot_deriv (hasDerivAt_pi.mp hm i) hu

private lemma trace_deriv {M : ℝ → Matrix (Fin d) (Fin d) ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hm : HasDerivAt M A 0) : HasDerivAt (fun t => (M t).trace) A.trace 0 := by
  exact HasDerivAt.fun_sum fun i _ => hasDerivAt_pi.mp (hasDerivAt_pi.mp hm i) i

private lemma row_deriv (l : ℝ) :
    HasDerivAt (fun t : ℝ => rowCov l (Vg + t • Hg) (Ve + t • He)) (rowCov l Hg He) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).smul_const (rowCov l Hg He)).const_add (rowCov l Vg Ve)
  simp only [one_smul] at h
  convert h using 1 <;> try rfl
  funext t
  rw [rowCov, rowCov, rowCov, smul_add, smul_add, smul_comm l t]
  abel

private lemma inverse_deriv {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hm : HasDerivAt M J 0) (h0 : M 0 = D) (hd : D.PosDef) :
    HasDerivAt (fun t => (M t)⁻¹) (-D⁻¹ * J * D⁻¹) 0 := by
  simpa only [h0] using hasDerivAt_nonsingInv_curve hm (h0.symm ▸ hd.isUnit)

private lemma solve_deriv {M : ℝ → Matrix (Fin d) (Fin d) ℝ} (r : Fin d → ℝ)
    (hm : HasDerivAt M J 0) (h0 : M 0 = D) (hd : D.PosDef) :
    HasDerivAt (fun t => (M t)⁻¹ *ᵥ r) (-(D⁻¹ *ᵥ J *ᵥ D⁻¹ *ᵥ r)) 0 := by
  simpa only [← mulVec_mulVec, neg_mulVec, mulVec_zero, add_zero] using
    mulVec_deriv (inverse_deriv hm h0 hd) (hasDerivAt_const (0 : ℝ) r)

private lemma dot_move (hs : D.IsHermitian) (u v : Fin d → ℝ) :
    u ⬝ᵥ D *ᵥ v = (D *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, ← conjTranspose_eq_transpose_of_trivial, hs.eq]

private lemma block_deriv {M : ℝ → Matrix (Fin d) (Fin d) ℝ} (r : Fin d → ℝ) (a : ℝ)
    (hm : HasDerivAt M H 0) (h0 : M 0 = D) (hd : D.PosDef) :
    let z := D⁻¹ *ᵥ r
    HasDerivAt (fun t => a + Real.log (M t).det + r ⬝ᵥ (M t)⁻¹ *ᵥ r)
      (- (z ⬝ᵥ H *ᵥ z - (D⁻¹ * H).trace)) 0 := by
  have hl := hasDerivAt_logDet_curve hm (h0.symm ▸ hd.isUnit)
  have hq := dot_deriv (hasDerivAt_const (0 : ℝ) r) (solve_deriv r hm h0 hd)
  simp only [h0, zero_dotProduct, zero_add, dotProduct_neg, dot_move hd.inv.isHermitian r] at hl hq
  intro z
  rw [neg_sub, sub_eq_add_neg]
  exact (hl.const_add a).fun_add hq

private lemma score_deriv {M : ℝ → Matrix (Fin d) (Fin d) ℝ} (r : Fin d → ℝ)
    (hm : HasDerivAt M J 0) (h0 : M 0 = D) (hd : D.PosDef) (hh : H.IsHermitian)
    (hj : J.IsHermitian) :
    let z := D⁻¹ *ᵥ r
    HasDerivAt (fun t => ((M t)⁻¹ *ᵥ r) ⬝ᵥ H *ᵥ ((M t)⁻¹ *ᵥ r) - ((M t)⁻¹ * H).trace)
      (2 * (-(z ⬝ᵥ J *ᵥ (D⁻¹ *ᵥ (H *ᵥ z))) + (1 / 2 : ℝ) * (D⁻¹ * J * (D⁻¹ * H)).trace)) 0 := by
  have hz := solve_deriv r hm h0 hd
  have hh' := mulVec_deriv (hasDerivAt_const (0 : ℝ) H) hz
  have ht := trace_deriv ((inverse_deriv hm h0 hd).mul_const H)
  have h := (dot_deriv hz hh').sub ht
  simp only [h0, zero_mulVec, zero_add, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_mul,
    Matrix.trace_neg, Matrix.mul_assoc] at h
  convert h using 1
  let z := D⁻¹ *ᵥ r
  have h1 : (D⁻¹ *ᵥ J *ᵥ z) ⬝ᵥ H *ᵥ z = z ⬝ᵥ J *ᵥ D⁻¹ *ᵥ H *ᵥ z := by
    rw [← dot_move hd.inv.isHermitian, ← dot_move hj]
  have h2 : z ⬝ᵥ H *ᵥ D⁻¹ *ᵥ J *ᵥ z = z ⬝ᵥ J *ᵥ D⁻¹ *ᵥ H *ᵥ z := by
    rw [dot_move hh, dotProduct_comm, h1]
  dsimp only [z] at h1 h2 ⊢
  rw [h1, h2, Matrix.mul_assoc]
  ring

private lemma row_symmetric (l : ℝ) (hg : Hg.IsHermitian) (he : He.IsHermitian) :
    (rowCov l Hg He).IsHermitian := by
  rw [IsHermitian, rowCov, conjTranspose_add, conjTranspose_smul, star_trivial, hg.eq, he.eq]

lemma likelihood_derivatives (hU : Uᵀ * U = 1) (hK : K = U * diagonal lam * Uᵀ)
    (y : Matrix (Fin n) (Fin d) ℝ) (W : Matrix (Fin n) (Fin c) ℝ) (x : Fin n → ℝ)
    (A : Matrix (Fin c) (Fin d) ℝ) (β : Fin d → ℝ)
    (hp : ∀ i, (rowCov (lam i) Vg Ve).PosDef)
    (hhg : Hg.IsHermitian) (hhe : He.IsHermitian) (hjg : Jg.IsHermitian) (hje : Je.IsHermitian) :
    let r := Uᵀ * (y - modelMean W x A β)
    HasDerivAt (fun t : ℝ => logLikelihood y W x K A β (Vg + t • Hg) (Ve + t • He))
      (covarianceScore lam r Vg Ve Hg He) 0 ∧
    HasDerivAt (fun t : ℝ => covarianceScore lam r (Vg + t • Jg) (Ve + t • Je) Hg He)
      (covarianceCurvature lam r Vg Ve Hg He Jg Je) 0 := by
  intro r
  constructor
  · have hpos : ∀ᶠ t : ℝ in 𝓝 0, ∀ i,
        0 < (rowCov (lam i) (Vg + t • Hg) (Ve + t • He)).det := by
      apply eventually_all.mpr
      intro i
      apply ContinuousAt.eventually_lt continuousAt_const _ (by simpa using (hp i).det_pos)
      unfold rowCov
      fun_prop
    have heq : (fun t : ℝ => logLikelihood y W x K A β (Vg + t • Hg) (Ve + t • He)) =ᶠ[𝓝 0]
        (fun t => blockLogLikelihood lam r (Vg + t • Hg) (Ve + t • He)) :=
      hpos.mono fun _ ht => likelihood_blocks hU hK y W x A β ht
    apply HasDerivAt.congr_of_eventuallyEq _ heq
    unfold blockLogLikelihood covarianceScore
    rw [← neg_mul_neg (1 / 2 : ℝ), ← Finset.sum_neg_distrib]
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro i _
    exact block_deriv _ _ (row_deriv _) (by simp) (hp i)
  · unfold covarianceScore covarianceCurvature
    have twice (f : Fin n → ℝ) : (∑ i, f i) = (1 / 2 : ℝ) * ∑ i, 2 * f i := by
      rw [← Finset.mul_sum]; ring
    rw [twice]
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro i _
    exact score_deriv _ (row_deriv _) (by simp) (hp i) (row_symmetric _ hhg hhe)
      (row_symmetric _ hjg hje)

end WantedExt.Biology.MultivariateMixedModelAssociationWanted
