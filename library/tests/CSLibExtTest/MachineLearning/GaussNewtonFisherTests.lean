/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GaussNewtonFisher
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the Fisher and the empirical Fisher matrices

* With $3$ classes and the uniform softmax $p = (1/3, 1/3, 1/3)$, labels always $0$ give an
  empirical Fisher matrix different from the Fisher matrix.
* With $2$ classes and $p = (1/2, 1/2)$, labels always $0$ give the Fisher matrix.
* With $3$ classes and $p = (1/2, 1/2, 0)$, which is not positive, $M(e_0, p) = M(p, p)$ although
  $e_0 \ne p$.
* For linear logits $\theta \mapsto W \theta$, the Jacobian is $W$ and the score of a label $y$ is
  $W^\top (e_y - p)$.
* For one parameter at $\theta = \log 9$, where $p_0 = 9/10$, minus the gradient divided by the
  Fisher number is $10/9$ and divided by the empirical Fisher number is $10$.

The linear-logit example assumes $K \ge 2$; the others have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.GaussNewtonFisher

open Matrix Cslib.MachineLearning Cslib.MachineLearning.GaussNewtonFisher

-- The softmax of equal logits is uniform.
private theorem softmax_zero {K : ℕ} [NeZero K] (k : Fin K) :
    softmax (0 : Fin K → ℝ) k = 1 / K := by
  simp [softmax, Real.softmax]

/-- With $3$ classes, uniform logits and labels always $0$, the empirical Fisher matrix differs
from the Fisher matrix. -/
example : scoreMoment (Pi.single 0 1) (softmax (0 : Fin 3 → ℝ)) ≠
    scoreMoment (softmax (0 : Fin 3 → ℝ)) (softmax (0 : Fin 3 → ℝ)) := by
  have hp : ∀ k, softmax (0 : Fin 3 → ℝ) k = 1 / 3 := fun k => by
    rw [softmax_zero]; norm_num
  rw [Ne, empirical_eq_fisher_iff (le_refl 3) _ _ (by simp) (by simp [hp])
    (fun k => by rw [hp]; norm_num)]
  intro h
  have := congrFun h 0
  rw [hp] at this
  norm_num at this

/-- With $2$ classes, $p = (1/2, 1/2)$ and labels always $0$, the empirical Fisher matrix is the
Fisher matrix. -/
example : scoreMoment (Pi.single 0 1) (softmax (0 : Fin 2 → ℝ)) =
    scoreMoment (softmax (0 : Fin 2 → ℝ)) (softmax (0 : Fin 2 → ℝ)) := by
  have hp : ∀ k, softmax (0 : Fin 2 → ℝ) k = 1 / 2 := fun k => by
    rw [softmax_zero]; norm_num
  rw [empirical_eq_fisher_iff_two _ _ (by simp) (by simp [hp])]
  right
  rw [hp, hp]

/-- With $3$ classes and $p = (1/2, 1/2, 0)$, $M(e_0, p) = M(p, p)$ although $e_0 \ne p$: for $3$
classes the positivity of $p$ cannot be dropped. -/
example : scoreMoment (Pi.single 0 1) ![1 / 2, 1 / 2, 0] =
    scoreMoment ![1 / 2, 1 / 2, 0] ![(1 : ℝ) / 2, 1 / 2, 0] := by
  have hs : ∑ k, (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) k = 1 := by
    simp [Fin.sum_univ_three]; norm_num
  rw [empirical_fisher _ _ (by simp), (gaussNewton_eq_fisher _ hs (1 : Matrix (Fin 3) (Fin 3) ℝ)).1]
  ext k l
  simp only [Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply, diagonal_apply, Pi.sub_apply,
    Pi.single_apply]
  fin_cases k <;> fin_cases l <;> norm_num

/-- For linear logits $\theta \mapsto W \theta$, the score of a label $y$ is
$W^\top (e_y - p)$, and the Gauss–Newton matrix is the Fisher matrix. -/
example {K d : ℕ} (hK : 2 ≤ K) (W : Matrix (Fin K) (Fin d) ℝ) (θ : Fin d → ℝ) (y : Fin K) :
    HasFDerivAt (fun ϑ => Real.log (softmax (W *ᵥ ϑ) y))
      (Real.dotL (Wᵀ *ᵥ (Pi.single y 1 - softmax (W *ᵥ θ)))) θ ∧
    Wᵀ * (diagonal (softmax (W *ᵥ θ)) - vecMulVec (softmax (W *ᵥ θ)) (softmax (W *ᵥ θ))) * W =
      ∑ y, softmax (W *ᵥ θ) y • vecMulVec (Wᵀ *ᵥ (Pi.single y 1 - softmax (W *ᵥ θ)))
        (Wᵀ *ᵥ (Pi.single y 1 - softmax (W *ᵥ θ))) := by
  have : NeZero K := ⟨by omega⟩
  have hd : DifferentiableAt ℝ (fun ϑ => W *ᵥ ϑ) θ :=
    (Matrix.mulVecLin W).toContinuousLinearMap.differentiableAt
  have hs := score_eq hK (fun ϑ => W *ᵥ ϑ) θ hd y
  rw [MetaMathlibExt.jacobianMatrix_fun_mulVec] at hs
  exact ⟨hs, (gaussNewton_eq_fisher _ (sum_softmax _) W).2⟩

/-- For one parameter at $\theta = \log 9$, minus the gradient divided by the Fisher number is
$10/9$, and divided by the empirical Fisher number it is $10$. -/
example :
    1 / softmax ![Real.log 9, 0] 0 = 10 / 9 ∧ 1 / (1 - softmax ![Real.log 9, 0] 0) = 10 := by
  have h : softmax ![Real.log 9, 0] 0 = 9 / 10 := by
    simp [softmax, Real.softmax, Fin.sum_univ_two, Real.exp_log (by norm_num : (0 : ℝ) < 9)]
    norm_num
  rw [h]
  norm_num

/-- The steps of the one-parameter example, as stated in the module, at every $\theta$. -/
example (θ : ℝ) :
    -deriv (fun ϑ => -Real.log (softmax ![ϑ, 0] 0)) θ /
        scoreMoment (softmax ![θ, 0]) (softmax ![θ, 0]) 0 0 = 1 / softmax ![θ, 0] 0 :=
  (empirical_step_unbounded.1 θ).1

end CSLibExtTest.MachineLearning.GaussNewtonFisher
