/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.ScalarAutonomous
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic

/-!
# Tests for scalar autonomous equations

The logistic field `F(x) = x (1 - x)`: a solution from `1/2` exists in `[0, 1]` and increases to
`1`; it is the only solution from `1/2`; the constant solution `1` sits at a zero of `F`; `1` is
stable and attracts every solution starting in `(0, 2)`. The reversed field `-x (1 - x)` makes `1`
unstable. The field `(1 - x)²`, positive on both sides of `1`, still makes `1` stable for the
solutions starting in `[0, 1]`, and no solution on `[0, ∞)` of it starts above `1`.
-/

open Set Filter Topology MathlibExt.Dynamics.EquilibriumStability

namespace MathlibExtTest.Analysis.ODE.ScalarAutonomous

open MathlibExt.Analysis.ODE

-- The logistic field `x (1 - x)` and its reversal.
def logistic (x : ℝ) : ℝ := x * (1 - x)

def reversed (x : ℝ) : ℝ := -(x * (1 - x))

theorem locallyLipschitz_logistic : LocallyLipschitz logistic := by
  have h : ContDiff ℝ 1 logistic := by unfold logistic; fun_prop
  exact h.locallyLipschitz

theorem locallyLipschitz_reversed : LocallyLipschitz reversed := by
  have h : ContDiff ℝ 1 reversed := by unfold reversed; fun_prop
  exact h.locallyLipschitz

-- A logistic solution from `1/2` exists on `[0, ∞)` and stays in `[0, 1]`.
theorem exists_logistic_solution :
    ∃ x : ℝ → ℝ, x 0 = 1 / 2 ∧ (∀ t ∈ Ici (0 : ℝ), x t ∈ Icc 0 1) ∧
      IsIntegralCurveOn x (fun _ => logistic) (Ici 0) := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
    (locallyLipschitz_logistic.locallyLipschitzOn (s := Icc (0 : ℝ) 1))
  obtain ⟨x, hx0, hxbox, hx⟩ := exists_forall_hasDerivAt_mem_Icc zero_le_one hK
    (by norm_num [logistic]) (by norm_num [logistic]) 0 (x₀ := 1 / 2) (by norm_num)
  exact ⟨x, hx0, hxbox, fun t ht => (hx t ht).hasDerivWithinAt⟩

-- Every logistic solution from `1/2` is monotone and tends to `1`.
example (x : ℝ → ℝ) (hx : IsIntegralCurveOn x (fun _ => logistic) (Ici 0)) (hx0 : x 0 = 1 / 2) :
    MonotoneOn x (Ici 0) ∧ Tendsto x atTop (𝓝 1) := by
  obtain ⟨hm, -, ht⟩ := tendsto_of_forall_mem_Ico_pos locallyLipschitz_logistic hx (a := 1)
    (by rw [hx0]; norm_num) (by norm_num [logistic])
    (fun y hy => by rw [hx0] at hy; unfold logistic; nlinarith [hy.1, hy.2])
  exact ⟨hm, ht⟩

-- A solution from `1/2` of the reversed field decreases to `0`.
example (x : ℝ → ℝ) (hx : IsIntegralCurveOn x (fun _ => reversed) (Ici 0)) (hx0 : x 0 = 1 / 2) :
    AntitoneOn x (Ici 0) ∧ Tendsto x atTop (𝓝 0) := by
  obtain ⟨hm, -, ht⟩ := tendsto_of_forall_mem_Ioc_neg locallyLipschitz_reversed hx (a := 0)
    (by rw [hx0]; norm_num) (by norm_num [reversed])
    (fun y hy => by rw [hx0] at hy; unfold reversed; nlinarith [hy.1, hy.2])
  exact ⟨hm, ht⟩

-- Two logistic solutions from `1/2` agree on `[0, ∞)`.
example (x z : ℝ → ℝ) (hx : IsIntegralCurveOn x (fun _ => logistic) (Ici 0))
    (hz : IsIntegralCurveOn z (fun _ => logistic) (Ici 0)) (hx0 : x 0 = 1 / 2)
    (hz0 : z 0 = 1 / 2) : EqOn x z (Ici 0) :=
  eqOn_Ici_of_isIntegralCurveOn locallyLipschitz_logistic hx hz (hx0.trans hz0.symm)

-- The constant solution `1` converges, and its limit is a zero of `F`.
example : logistic 1 = 0 :=
  apply_eq_zero_of_tendsto (x := fun _ => 1)
    (fun t _ => by simpa [logistic] using hasDerivWithinAt_const t (Ici (0 : ℝ)) (1 : ℝ))
    locallyLipschitz_logistic.continuous.continuousAt tendsto_const_nhds

-- `1` is stable for the logistic field and attracts every solution from `(0, 2)`.
example : IsLyapunovStable (fun x => IsIntegralCurveOn x (fun _ => logistic) (Ici 0)) 1 univ ∧
    IsGloballyAttracting (fun x => IsIntegralCurveOn x (fun _ => logistic) (Ici 0)) 1
      (univ ∩ Ioo 0 2) :=
  isLyapunovStable_of_pos_of_neg locallyLipschitz_logistic zero_lt_one one_lt_two
    (by norm_num [logistic]) (fun y hy => by unfold logistic; nlinarith [hy.1, hy.2])
    (fun y hy => by unfold logistic; nlinarith [hy.1, hy.2]) univ

-- `1` is unstable for the reversed field.
example : ¬ IsLyapunovStable (fun x => IsIntegralCurveOn x (fun _ => reversed) (Ici 0)) 1 univ :=
  not_isLyapunovStable_of_neg locallyLipschitz_reversed zero_lt_one (by norm_num [reversed])
    (by norm_num [reversed]) (fun y hy => by unfold reversed; nlinarith [hy.1, hy.2])
    (subset_univ _)

-- For `(1 - x)²`, positive on both sides of `1`, the zero `1` is stable for the solutions
-- starting in `[0, 1]`.
example : IsLyapunovStable (fun x => IsIntegralCurveOn x (fun _ y => (1 - y) ^ 2) (Ici 0)) 1
      (Icc 0 1) ∧
    IsGloballyAttracting (fun x => IsIntegralCurveOn x (fun _ y => (1 - y) ^ 2) (Ici 0)) 1
      (Icc 0 1 ∩ Ioi (-1)) := by
  have h : ContDiff ℝ 1 fun y : ℝ => (1 - y) ^ 2 := by fun_prop
  exact isLyapunovStable_of_pos_of_subset_Iic h.locallyLipschitz (by norm_num) (by norm_num)
    (fun y hy => by nlinarith [hy.2]) (fun y hy => hy.2)

-- No solution on `[0, ∞)` of `x' = (1 - x)²` starts above `1`.
example (x : ℝ → ℝ) (hx : IsIntegralCurveOn x (fun _ y => (1 - y) ^ 2) (Ici 0)) : x 0 ≤ 1 :=
  apply_zero_le_of_mul_sq_le one_pos (fun y _ => by nlinarith) hx

end MathlibExtTest.Analysis.ODE.ScalarAutonomous
