/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.PenalizedGastricSourceReconstruction

/-!
# Tests for the penalized gastric source estimators

One electrode, one dipole, one basis function and one time, with unit conductivity, distance and
basis, zero angle, zero source weights and noise of variance zero on a one-point probability space,
satisfy every hypothesis of `penalizedEstimators`. The observations then vanish, so the zero weight
matrix minimizes each of the four objectives and, paired with its source activity, lies in all four
estimator sets. For the Tikhonov penalty with coefficient `1` the all-ones weight matrix does not:
its objective is at least `1`, while the zero matrix gives `0`.
-/

namespace DomainsTest.Biology.Physiology.PenalizedGastricSourceReconstruction

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.PenalizedGastricSourceReconstructionWanted

-- The unit `1 × 1` matrix used for the distances and the basis.
private abbrev ones : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 1

private lemma noise_independent :
    iIndepFun (fun nt : Fin 1 × Fin 1 => fun (_ : Unit) => (0 : Matrix (Fin 1) (Fin 1) ℝ) nt.1 nt.2)
      (Measure.dirac ()) :=
  iIndepFun.of_subsingleton

private lemma noise_gaussian (n t : Fin 1) :
    HasLaw (fun (_ : Unit) => (0 : Matrix (Fin 1) (Fin 1) ℝ) n t) (gaussianReal 0 0)
      (Measure.dirac ()) where
  aemeasurable := aemeasurable_const
  map_eq := by simp [gaussianReal_zero_var]

private lemma observation_equation :
    ∀ᵐ ω ∂(Measure.dirac ()), ∀ n t,
      (fun (_ : Unit) => (0 : Matrix (Fin 1) (Fin 1) ℝ)) ω n t =
        ((forwardMatrix 1 ones 0).mulVec (fun i => sourceActivity ones 0 i t)) n +
          (fun (_ : Unit) => (0 : Matrix (Fin 1) (Fin 1) ℝ)) ω n t :=
  Filter.Eventually.of_forall fun _ n t => by simp [sourceActivity, Matrix.mulVec, dotProduct]

-- The estimator sets of the instance, for a nonnegative coefficient `lam`.
private noncomputable abbrev estimators (lam : ℝ) (hlam : 0 ≤ lam) :=
  penalizedEstimators 1 1 1 1 one_pos one_pos one_pos one_pos 1 one_pos ones 0
    (fun _ _ => one_pos) ones 0 (sourceActivity ones 0) rfl (Measure.dirac ())
    (fun _ => 0) (fun _ => 0) 0 noise_independent noise_gaussian observation_equation lam hlam

private lemma objective_zero (lam : ℝ) (p : Fin 4) :
    objective (0 : Matrix (Fin 1) (Fin 1) ℝ) (forwardMatrix 1 ones 0) ones lam p 0 = 0 := by
  fin_cases p <;>
    simp [objective, penalty, tikhonovPenalty, lassoPenalty, randomWalkPenalty,
      groupDifferencePenalty, temporalDifference, sourceActivity, Matrix.mulVec, dotProduct]

private lemma penalty_nonneg (p : Fin 4) (W : Matrix (Fin 1) (Fin 1) ℝ) :
    0 ≤ penalty p W := by
  fin_cases p <;>
    simp only [penalty, tikhonovPenalty, lassoPenalty, randomWalkPenalty,
      groupDifferencePenalty] <;>
    positivity

/-- Non-vacuity: with vanishing observations, the zero weight matrix and its source activity lie
in each of the four estimator sets. -/
example (p : Fin 4) :
    ((0 : Matrix (Fin 1) (Fin 1) ℝ), sourceActivity ones 0) ∈
      (estimators 1 zero_le_one).1 () p := by
  rw [(estimators 1 zero_le_one).2]
  refine ⟨isMinOn_iff.mpr fun W _ => ?_, rfl⟩
  rw [objective_zero]
  have hres : 0 ≤ ∑ t, ∑ n, ((0 : Matrix (Fin 1) (Fin 1) ℝ) n t -
      ((forwardMatrix 1 ones 0).mulVec (fun i => sourceActivity ones W i t)) n) ^ 2 := by
    positivity
  have := penalty_nonneg p W
  unfold objective
  linarith

/-- The sets are proper: for the Tikhonov penalty (index `0`) with coefficient `1`, the all-ones
weight matrix is not a minimizer, so it is not in the estimator set. -/
example :
    (ones, sourceActivity ones ones) ∉ (estimators 1 zero_le_one).1 () 0 := by
  rw [(estimators 1 zero_le_one).2]
  rintro ⟨hmin, -⟩
  have hle := isMinOn_iff.mp hmin 0 (Set.mem_univ _)
  rw [objective_zero] at hle
  have hres : 0 ≤ ∑ t, ∑ n, ((0 : Matrix (Fin 1) (Fin 1) ℝ) n t -
      ((forwardMatrix 1 ones 0).mulVec (fun i => sourceActivity ones ones i t)) n) ^ 2 := by
    positivity
  have hpen : penalty 0 ones = 1 := by simp [penalty, tikhonovPenalty]
  unfold objective at hle
  rw [hpen] at hle
  linarith

end DomainsTest.Biology.Physiology.PenalizedGastricSourceReconstruction
