/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.PDE.RankineHugoniot

/-!
# A stationary discontinuity has the same flux on both sides

The multiplicative jump condition gives equality of the fluxes without division by a jump.
-/

open Set MeasureTheory
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.ScalarConservationLawWanted (IsIntegralWeakSolution)
open MathlibExt.Analysis.RankineHugoniotWanted

example {u : E 1 → ℝ → ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {l r : ℝ}
    (hl : ∀ x t, t ∈ Ico (0 : ℝ) 1 → x 0 < 0 → u x t = l)
    (hr : ∀ x t, t ∈ Ico (0 : ℝ) 1 → 0 < x 0 → u x t = r)
    (hw : IsIntegralWeakSolution 1 (fun s => EuclideanSpace.single 0 (f s)) (fun x => u x 0) u) :
    f r = f l := by
  have h := (integral_weak_solution_iff_rankine_hugoniot (T := 1) zero_lt_one hf
    (γ := fun _ => 0) contDiffOn_const (uMinus := fun _ _ => l) (uPlus := fun _ _ => r)
    hw.2.2.1 hw.2.1 contDiffOn_const contDiffOn_const hl hr).mp hw
  have hj := h.2 (1 / 2) (by constructor <;> norm_num)
  have he : 0 = f r - f l := by simpa using hj
  exact sub_eq_zero.mp he.symm
