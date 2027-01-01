/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.TraceEstimatorRelativeError
import Mathlib.Algebra.Order.Star.Real

/-! # Checks of the stochastic trace estimators -/

open MeasureTheory Matrix BooleanCube ProbabilityTheory ProbabilityTheory.TraceSampling
open MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence (quadForm)
open MathlibExt.Probability.TracyWidom (gaussianVec)
open scoped ProbabilityTheory

-- A diagonal form is evaluated exactly for every choice of signs, not only in expectation.
example {n : ℕ} (d : Fin n → ℝ) (x : BoolCube n) :
    signSample (diagonal d) x = ∑ i, d i := by
  simp only [signSample, mulVec_diagonal, dotProduct, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  cases x i <;> simp [cubeVal]

-- All entries one: one sign probe returns 0 or 4, never its mean of 2.
private def ones : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun _ _ => 1)

private theorem ones_sample (x : BoolCube 2) :
    signSample ones x = if x 0 = x 1 then 4 else 0 := by
  simp only [signSample, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ones, Matrix.of_apply,
    Function.comp_apply]
  cases x 0 <;> cases x 1 <;> norm_num [cubeVal]

-- At relative tolerance one, the closed error event is the whole space, not the empty set.
example : signLaw 2 {x | 2 ≤ |signSample ones x - 2|} = 1 := by
  have h : {x | 2 ≤ |signSample ones x - 2|} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, ones_sample]
    split <;> norm_num
  simp [h]

example : signLaw 2 {x | 2 < |signSample ones x - 2|} = 0 := by
  have h : {x | 2 < |signSample ones x - 2|} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, ones_sample]
    split <;> norm_num
  simp [h]

-- For two independent draws the exact variance is 2, not the single-draw value 4.
example : Var[fun x : Fin 2 → BoolCube 2 => (∑ b, signSample ones (x b)) / ((2 : ℕ) : ℝ);
    Measure.pi (fun _ : Fin 2 => signLaw 2)] = 2 := by
  have hs : ones.IsSymm := by ext; rfl
  rw [(rademacher_moments hs (by decide : 0 < 2)).2]
  norm_num [upperSum, Finset.sum_filter, Fintype.sum_prod_type,
    Fin.sum_univ_two, ones]
  decide

-- The zero matrix is PSD, but strict improvement over Gaussian probes fails there.
example : ¬ Var[fun x : Fin 1 → BoolCube 2 => (∑ b, signSample 0 (x b)) / 1;
      Measure.pi (fun _ : Fin 1 => signLaw 2)] <
    Var[fun x : Fin 1 → Fin 2 → ℝ => (∑ b, quadForm 0 (x b)) / 1;
      Measure.pi (fun _ : Fin 1 => gaussianVec 2)] := by
  have hr : (fun x : Fin 1 → BoolCube 2 => (∑ b, signSample 0 (x b)) / 1) = 0 := by
    funext x; simp [signSample]
  have hg : (fun x : Fin 1 → Fin 2 → ℝ => (∑ b, quadForm 0 (x b)) / 1) = 0 := by
    funext x; simp [quadForm]
  rw [hr, hg, ProbabilityTheory.variance_zero, ProbabilityTheory.variance_zero]
  exact lt_irrefl _

-- The very same non-diagonal PSD example has larger variance under Gaussian sampling.
example : Var[fun x : Fin 2 → Fin 2 → ℝ => (∑ b, quadForm ones (x b)) / ((2 : ℕ) : ℝ);
    Measure.pi (fun _ : Fin 2 => gaussianVec 2)] = 4 := by
  have hA : ones.PosSemidef := by
    convert Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin 2 => (1 : ℝ)) using 1
    ext i j
    simp [ones, Matrix.vecMulVec]
  have hn : ones ≠ 0 := by
    intro h
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    simp [ones] at he
  have hv := (trace_estimator_relative_error hA hn (by decide : 0 < 2)).2.2.2.2.2.1
  rw [hv, sq]
  norm_num [Matrix.trace, Matrix.mul_apply, Matrix.diag, Fin.sum_univ_two, ones]

-- Every two-bit probe has probability 1/4; two independent fair draws both equal a fixed probe
-- with probability 1/16.
private theorem twoBit_mass (x : BoolCube 2) : (signLaw 2).real {x} = 1 / 4 := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hb (b : Bool) : (bernoulliMeasure true false p).real {b} = 1 / 2 := by
    cases b <;> norm_num [bernoulliMeasure_real_apply _ (measurableSet_singleton _), p,
      unitInterval.symm]
  simp only [Measure.real, signLaw, Measure.pi_singleton, ENNReal.toReal_prod]
  change (∏ i, (bernoulliMeasure true false p).real {x i}) = _
  norm_num [hb]

example (x : BoolCube 2) : (Measure.pi fun _ : Fin 2 => signLaw 2).real {fun _ => x} = 1 / 16 := by
  rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  change (∏ _i : Fin 2, (signLaw 2).real {x}) = _
  norm_num [twoBit_mass]

-- The reusable bounds apply directly to matrices indexed by Bool, with no reindexing to Fin.
open scoped Matrix.Norms.L2Operator in
example (A : Matrix Bool Bool ℝ) (hA : A.PosSemidef) :
    ‖A‖ ≤ A.trace ∧ A.trace ≤ A.rank * ‖A‖ ∧ (A * A).trace ≤ ‖A‖ * A.trace :=
  ⟨hA.l2_opNorm_le_trace, hA.trace_le_rank_mul_l2_opNorm,
    hA.trace_mul_self_le_l2_opNorm_mul_trace⟩

-- For the two-dimensional identity the intrinsic dimension attains the rank bound.
example : (1 : Matrix (Fin 2) (Fin 2) ℝ).trace /
    ‖toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 2 := by
  simp
