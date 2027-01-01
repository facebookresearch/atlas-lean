/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.LogScoreDecomposition
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Tests for the decomposition of the log score

An input $X$, a fair bit, and an outcome $Y$ with $P(Y = X) = 3/4$, on the $4$ cases $(X, Y)$ with
the weights $3/8$ and $1/8$. The forecast gives the outcome $X$ the probability $9/10$:

* its mean log loss is $-\frac{1}{4} \log \frac{1}{10} - \frac{3}{4} \log \frac{9}{10}$;
* the law of $Y$ on each level set of the forecast gives $X$ the probability $3/4$, and the
  recalibrated forecast has the mean log loss
  $-\frac{1}{4} \log \frac{1}{4} - \frac{3}{4} \log \frac{3}{4}$, the refinement term;
* the calibration term is the difference of the two losses, and it is positive: the forecast is not
  calibrated;
* the refinement term is at most $\log 2$, the entropy of $Y$;
* the constant forecast $1/2$ is calibrated, and its calibration term is $0$.

Every hypothesis of the theorems is proved for these examples.
-/

namespace MathlibExtTest.Probability.Statistics.LogScoreDecomposition

open Finset Real MathlibExt.Probability.FiniteConditioning MathlibExt.Probability.FiniteProbability
  MathlibExt.Probability.Statistics.LogScoreDecomposition

-- The weights of the cases (input, outcome).
private noncomputable def P : Bool × Bool → ℝ :=
  fun ω => 1 / 2 * (if ω.2 = ω.1 then 3 / 4 else 1 / 4)

-- The outcome.
private def Y : Bool × Bool → Bool := fun ω => ω.2

-- The forecast: probability `9 / 10` for the outcome equal to the input.
private noncomputable def fc : Bool × Bool → Bool → ℝ :=
  fun ω a => if a = ω.1 then 9 / 10 else 1 / 10

-- The weights are nonnegative with total `1`.
private lemma P_nonneg (ω : Bool × Bool) : 0 ≤ P ω := by
  simp only [P]
  split_ifs <;> norm_num

-- The weights have total `1`.
private lemma P_sum : ∑ ω, P ω = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, P]
  norm_num

-- Two cases have the same forecast exactly when they have the same input.
private lemma fc_eq (ω ω' : Bool × Bool) : fc ω' = fc ω ↔ ω'.1 = ω.1 := by
  constructor
  · intro h
    have := congrFun h true
    simp only [fc] at this
    revert this
    cases ω'.1 <;> cases ω.1 <;> norm_num
  · intro h
    funext a
    simp only [fc, h]

-- The forecast gives every outcome a positive probability.
private lemma fc_pos (ω : Bool × Bool) (a : Bool) : 0 < fc ω a := by
  simp only [fc]
  split_ifs <;> norm_num

-- The forecast is a law.
private lemma fc_sum (ω : Bool × Bool) : ∑ a, fc ω a = 1 := by
  simp only [Fintype.sum_bool, fc]
  cases ω.1 <;> norm_num

-- The law of the outcome on each level set gives the input the probability `3 / 4`.
private lemma levelLaw_fc (ω : Bool × Bool) (y : Bool) :
    levelLaw P Y fc (fc ω) y = if y = ω.1 then 3 / 4 else 1 / 4 := by
  have hm : cellMass P fc (fc ω) = 1 / 2 := by
    rw [cellMass, sum_filter]
    simp only [fc_eq, Fintype.sum_prod_type, Fintype.sum_bool, P]
    cases ω.1 <;> norm_num
  have hmy : cellMass P (fun ω' => (fc ω', Y ω')) (fc ω, y) =
      if y = ω.1 then 3 / 8 else 1 / 8 := by
    rw [cellMass, sum_filter]
    simp only [Prod.mk.injEq, fc_eq, Fintype.sum_prod_type, Fintype.sum_bool, P, Y]
    cases ω.1 <;> cases y <;> norm_num
  rw [levelLaw, hm, hmy]
  split_ifs <;> norm_num

/-- The mean log loss of the forecast is
$-\frac{1}{4} \log \frac{1}{10} - \frac{3}{4} \log \frac{9}{10}$. -/
example : expectation P (fun ω => -log (fc ω (Y ω))) =
    -(1 / 4) * log (1 / 10) - 3 / 4 * log (9 / 10) := by
  simp only [expectation, Fintype.sum_prod_type, Fintype.sum_bool, P, fc, Y]
  norm_num
  ring

/-- The recalibrated forecast has the mean log loss
$-\frac{1}{4} \log \frac{1}{4} - \frac{3}{4} \log \frac{3}{4}$, which is the refinement term. -/
example : expectation P (fun ω => -log (levelLaw P Y fc (fc ω) (Y ω))) =
      -(1 / 4) * log (1 / 4) - 3 / 4 * log (3 / 4) ∧
    refinementTerm P Y fc = -(1 / 4) * log (1 / 4) - 3 / 4 * log (3 / 4) := by
  have h : expectation P (fun ω => -log (levelLaw P Y fc (fc ω) (Y ω))) =
      -(1 / 4) * log (1 / 4) - 3 / 4 * log (3 / 4) := by
    simp only [expectation, levelLaw_fc, Fintype.sum_prod_type, Fintype.sum_bool, P, Y]
    norm_num
    ring
  refine ⟨h, ?_⟩
  rw [← (recalibration (fun ω => P_nonneg ω) (fun ω _ => fc_pos ω (Y ω))
    (fun ω a => (fc_pos ω a).le) fc_sum).1, h]

/-- The calibration term is the difference of the two losses, and it is positive: the forecast is
not calibrated. -/
example : calibrationTerm P Y fc = (-(1 / 4) * log (1 / 10) - 3 / 4 * log (9 / 10)) -
      (-(1 / 4) * log (1 / 4) - 3 / 4 * log (3 / 4)) ∧ 0 < calibrationTerm P Y fc := by
  have hr := recalibration (fun ω => P_nonneg ω) (fun ω _ => fc_pos ω (Y ω))
    (fun ω a => (fc_pos ω a).le) fc_sum
  have hloss : expectation P (fun ω => -log (fc ω (Y ω))) =
      -(1 / 4) * log (1 / 10) - 3 / 4 * log (9 / 10) := by
    simp only [expectation, Fintype.sum_prod_type, Fintype.sum_bool, P, fc, Y]
    norm_num
    ring
  have hrec : expectation P (fun ω => -log (levelLaw P Y fc (fc ω) (Y ω))) =
      -(1 / 4) * log (1 / 4) - 3 / 4 * log (3 / 4) := by
    simp only [expectation, levelLaw_fc, Fintype.sum_prod_type, Fintype.sum_bool, P, Y]
    norm_num
    ring
  refine ⟨by rw [← hr.2.1, hloss, hrec], lt_of_le_of_ne hr.2.2.1 fun h => ?_⟩
  have := hr.2.2.2.1 h.symm (fc (true, true)) true
  rw [sum_filter] at this
  simp only [fc_eq, Fintype.sum_prod_type, Fintype.sum_bool, P, Y, fc] at this
  norm_num at this

/-- The refinement term is at most $\log 2$, the entropy of the outcome. -/
example : refinementTerm P Y fc ≤ log 2 := by
  have hb := (refinement_bounds (Y := Y) (p := fc) (fun ω => P_nonneg ω) P_sum (fun ω => ω.1)
    (fun x a => if a = x then (9 / 10 : ℝ) else 1 / 10) (fun ω => rfl)).2
  have hY : ∀ y, cellMass P Y y = 1 / 2 := by
    intro y
    rw [cellMass, sum_filter]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, P, Y]
    cases y <;> norm_num
  simp only [hY, Fintype.sum_bool, negMulLog] at hb
  have : -(1 / 2 : ℝ) * log (1 / 2) + -(1 / 2) * log (1 / 2) = log 2 := by
    rw [one_div, log_inv]
    ring
  linarith

/-- The constant forecast $1/2$ is calibrated: its calibration term is $0$. -/
example : calibrationTerm P Y (fun _ _ => 1 / 2) = 0 := by
  refine ((recalibration (p := fun _ _ => (1 / 2 : ℝ)) (fun ω => P_nonneg ω)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ => by simp only [Fintype.sum_bool]; norm_num)).2.2.2).2 fun q y => ?_
  by_cases hq : (fun _ : Bool => (1 / 2 : ℝ)) = q
  · subst hq
    rw [filter_true_of_mem fun _ _ => rfl, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, P, Y]
    cases y <;> norm_num
  · exact sum_eq_zero fun ω hω => absurd (mem_filter.1 hω).2 hq

end MathlibExtTest.Probability.Statistics.LogScoreDecomposition
