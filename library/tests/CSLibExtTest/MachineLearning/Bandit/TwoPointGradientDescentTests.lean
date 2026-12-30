/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.TwoPointGradientDescent

/-!
# Online gradient descent with two-point bandit feedback: tests

Checks in dimension one, with the closed unit ball `[-1, 1]` as the convex set and `r = R = 1`:
* with `δ = r` the shrunken set is `{0}`, the iterates never move, and the played point is the
  direction or its opposite, as the coin says;
* one round computed by hand: from `x 0 = 0`, with the loss `x ↦ x₀`, the direction `+1`,
  `δ = 1 / 2` and `η = 1`, the two queried values are `± 1 / 2`, the estimate is the direction,
  and the next iterate is the projection of `-1` onto `[-1/2, 1/2]`, the point `-1/2`;
* the iterates stay in the shrunken set, the played points are measurable for this loss, and
  the law of the played points is a probability measure.
-/

open MeasureTheory
open scoped Pointwise
open MathlibExt.Probability.FiniteKernelLearner (UnitSphere)
open MathlibExt.Analysis.InnerProductSpace.ConvexProjection

namespace Cslib.MachineLearning.Bandit.ConvexOptimization

-- The closed unit ball of `ℝ¹`.
private noncomputable abbrev ball1 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1

private theorem zero_mem_ball1 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ ball1 :=
  Metric.mem_closedBall_self zero_le_one

-- The unit direction `+1` of `ℝ¹`.
private noncomputable def plusOne : UnitSphere 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-! ## The degenerate case `δ = r`: the shrunken set is `{0}` -/

private theorem iterate_eq_zero_of_eq (η : ℝ) (ℓ : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ)
    (s : ℕ → UnitSphere 1) (t : ℕ) : twoPointIterate ball1 1 1 η ℓ s t = 0 := by
  have h := twoPointIterate_mem (r := 1) (δ := 1) (η := η) (ℓ := ℓ) Metric.isClosed_closedBall
    (convex_closedBall 0 1) zero_mem_ball1 s t
  rw [show (1 : ℝ) - 1 / 1 = 0 by norm_num, Set.zero_smul_set ⟨0, zero_mem_ball1⟩] at h
  simpa using h

-- With `δ = r = 1` the iterates never move.
example (η : ℝ) (ℓ : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ) (s : ℕ → UnitSphere 1) (t : ℕ) :
    twoPointIterate ball1 1 1 η ℓ s t = 0 :=
  iterate_eq_zero_of_eq η ℓ s t

-- ... so the played point is the direction when the coin is `true`, and its opposite otherwise.
example (η : ℝ) (ℓ : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ) (ω : ℕ → UnitSphere 1 × Bool) (t : ℕ)
    (h : (ω t).2 = true) :
    twoPointPlayed ball1 1 1 η ℓ ω t = ((ω t).1 : EuclideanSpace ℝ (Fin 1)) := by
  simp [twoPointPlayed, h, iterate_eq_zero_of_eq]

example (η : ℝ) (ℓ : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ) (ω : ℕ → UnitSphere 1 × Bool) (t : ℕ)
    (h : (ω t).2 = false) :
    twoPointPlayed ball1 1 1 η ℓ ω t = -((ω t).1 : EuclideanSpace ℝ (Fin 1)) := by
  simp [twoPointPlayed, h, iterate_eq_zero_of_eq]

/-! ## One round by hand -/

-- The loss `x ↦ x₀`.
private def coord (_ : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0

-- From `x 0 = 0`, the queried values at `± 1/2` are `± 1/2`, the estimate is the direction `+1`,
-- and the step `0 - 1 • (+1)` is projected onto `(1/2) • [-1, 1] = [-1/2, 1/2]`, giving `-1/2`.
example : twoPointIterate ball1 1 (1 / 2) 1 coord (fun _ => plusOne) 1 =
    -(1 / 2 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
  have hstep : (0 : EuclideanSpace ℝ (Fin 1)) -
      (1 : ℝ) • (((1 : ℕ) : ℝ) / (2 * (1 / 2)) *
        (coord 0 (0 + (1 / 2 : ℝ) • ((plusOne : UnitSphere 1) : EuclideanSpace ℝ (Fin 1))) -
          coord 0 (0 - (1 / 2 : ℝ) • ((plusOne : UnitSphere 1) : EuclideanSpace ℝ (Fin 1))))) •
        ((plusOne : UnitSphere 1) : EuclideanSpace ℝ (Fin 1)) =
      -(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
    ext i
    fin_cases i
    simp [coord, plusOne]
    norm_num
  have hset : (1 - 1 / 2 / 1 : ℝ) • ball1 = Metric.closedBall 0 (1 / 2) := by
    rw [smul_closedBall _ _ zero_le_one]
    norm_num
  rw [twoPointIterate_succ, twoPointIterate_zero, hstep, hset]
  have hmem : -(1 / 2 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) := by
    rw [mem_closedBall_zero_iff, norm_smul]
    simp
  refine convexProjection_eq_of_isNearestPoint ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
    Metric.isClosed_closedBall.isComplete (convex_closedBall 0 _) hmem ?_
  refine (norm_eq_iInf_iff_real_inner_le_zero (convex_closedBall 0 _) hmem).2 fun w hw => ?_
  have hw0 : |w 0| ≤ 1 / 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans (mem_closedBall_zero_iff.mp hw)
  have hinner : inner ℝ (-(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) -
      -(1 / 2 : ℝ) • EuclideanSpace.single 0 1)
      (w - -(1 / 2 : ℝ) • EuclideanSpace.single 0 1) = -(1 / 2) * w 0 - 1 / 4 := by
    simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_smul_left,
      inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      PiLp.single_apply]
    simp
    ring
  rw [hinner]
  linarith [abs_le.mp hw0]

/-! ## The iterates stay in the shrunken set, and the law is a probability measure -/

example (s : ℕ → UnitSphere 1) (t : ℕ) :
    twoPointIterate ball1 1 (1 / 2) 1 coord s t ∈ (1 - 1 / 2 / 1 : ℝ) • ball1 :=
  twoPointIterate_mem Metric.isClosed_closedBall (convex_closedBall 0 1) zero_mem_ball1 s t

private theorem measurable_coord (t : ℕ) : Measurable (coord t) :=
  (PiLp.continuous_apply 2 _ 0).measurable

example : Measurable (twoPointPlayed ball1 1 (1 / 2) 1 coord) :=
  measurable_twoPointPlayed Metric.isClosed_closedBall (convex_closedBall 0 1) ⟨0, zero_mem_ball1⟩
    measurable_coord

example : IsProbabilityMeasure (twoPointGradientDescent le_rfl ball1 Metric.isClosed_closedBall
    (convex_closedBall 0 1) one_pos le_rfl subset_rfl subset_rfl (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) one_pos coord) :=
  isProbabilityMeasure_twoPointGradientDescent le_rfl Metric.isClosed_closedBall
    (convex_closedBall 0 1) one_pos le_rfl subset_rfl subset_rfl (by norm_num) (by norm_num)
    one_pos coord

end Cslib.MachineLearning.Bandit.ConvexOptimization
