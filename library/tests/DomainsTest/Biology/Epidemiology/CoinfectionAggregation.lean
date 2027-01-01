/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.CoinfectionAggregation
import Domains.Biology.Dynamics.PlanarStability
import Mathlib.Tactic.FinCases

/-!
# Tests for approximate aggregation

At the threshold the fast equation has no linear decay at zero. The two-dimensional
equilibrium `(1, 1)` nevertheless lifts to nearby stable equilibria, as it does above the threshold.
-/

open WantedExt.Biology.CoinfectionAggregationWanted
open scoped Matrix

namespace DomainsTest.Biology.Epidemiology.CoinfectionAggregation

private noncomputable def critical : Parameters where
  r := 2
  m := 1
  aU := 1 / 4
  aV := 1 / 8
  βU := 1
  βV := 1
  γ := 0
  μU := 0
  μV := 0
  transmission := 1
  δ := 1
  c := !![1/2, 0, 0; 0, 0, 0; 0, 0, 0]

-- Transmission and recovery alone determine `fastFraction`; `cII` uses both `c 1 2` and `c 2 1`.
example : let p := { critical with transmission := 4, c := !![0, 0, 0; 0, 1, 2; 0, 6, 3] }
    fastFraction p = 3 / 4 ∧ (averagedCoefficients p).cII = 13 / 4 := by
  norm_num [critical, fastFraction, averagedCoefficients]

-- The fast transfers cancel even with the totalized denominator at zero.
example (ε : ℝ) : aggregate (fullField critical ε ![1, -1, 1]) = ![ε / 4, 0] := by
  ext i
  fin_cases i <;> norm_num [aggregate, fullField, slowField, critical] <;> ring

private theorem derivative_at_ones : HasFDerivAt (reducedField critical)
    (LinearMap.toContinuousLinearMap (Matrix.toLin' !![-1, -(1/2); 1, 0])) ![1, 1] := by
  let e : Fin 2 → ℝ := ![1, 1]
  have hS := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) e
  have hI := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) e
  apply hasFDerivAt_pi'.mpr
  intro i
  fin_cases i
  · have hd := (((hS.add (hI.const_mul (1/2 : ℝ))).sub ((hS.const_mul (1/2 : ℝ)).mul hS)).sub
        (hS.mul hI))
    refine (hd.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · ext v
      norm_num [e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · apply Filter.Eventually.of_forall
      intro x
      norm_num [critical, reducedField, averagedCoefficients, fastFraction]
      ring
  · have hd := (hS.mul hI).sub hI
    refine (hd.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · ext v
      norm_num [e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · apply Filter.Eventually.of_forall
      intro x
      norm_num [critical, reducedField, averagedCoefficients, fastFraction]
      ring

-- These two choices give the same reduced field, but different physical lifts.
private noncomputable def regime : Bool → Parameters
  | false => critical
  | true => { critical with transmission := 2, aU := 3 / 8 }

private theorem same_reduction (b : Bool) : reducedField (regime b) = reducedField critical := by
  cases b
  · rfl
  · funext x i
    fin_cases i <;> norm_num [regime, critical, reducedField, averagedCoefficients, fastFraction]

example (b : Bool) (η : ℝ) (hη : 0 < η) : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ E : Fin 3 → ℝ, (∀ i, 0 ≤ E i) ∧ 0 < E 1 + E 2 ∧
      dist E (if b then ![1, 1/2, 1/2] else ![1, 1, 0]) < η ∧
      IsAsymptoticallyStable 3 (fullField (regime b) ε) E := by
  have hc : ∀ i j, 0 ≤ (regime b).c i j := by
    intro i j
    cases b <;> fin_cases i <;> fin_cases j <;> norm_num [regime, critical]
  have he : reducedField (regime b) ![1, 1] = 0 := by
    rw [same_reduction]
    ext i
    fin_cases i <;> norm_num [critical, reducedField, averagedCoefficients, fastFraction]
  have hJ : (!![-1, -(1/2); 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz := by
    rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos]
    norm_num [Matrix.trace_fin_two, Matrix.det_fin_two]
  have hd := derivative_at_ones
  rw [← same_reduction b] at hd
  have hl : liftState (regime b) ![1, 1] = if b then ![1, 1/2, 1/2] else ![1, 1, 0] := by
    cases b <;> norm_num [regime, critical, liftState, fastFraction]
  rw [← hl]
  apply (approximate_aggregation (regime b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hc).2.2.2.2
    ![1, 1] _ (by norm_num) (by norm_num) he hd hJ η hη
  all_goals cases b <;> norm_num [regime, critical]

end DomainsTest.Biology.Epidemiology.CoinfectionAggregation
