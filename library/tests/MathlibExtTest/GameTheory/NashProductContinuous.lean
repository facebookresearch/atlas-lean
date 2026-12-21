/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NashProductContinuous
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.NashProductContinuous

open MathlibExt.GameTheory.NashBargainingSolution Set

-- The unit square with the origin as disagreement point: the Nash product is `s₁ * s₂`.
example : Continuous fun s : ℝ × ℝ ↦ (s.1 - 0) * (s.2 - 0) :=
  continuous_nashProduct (S := Icc (0, 0) (1, 1)) (d := (0, 0)) isCompact_Icc
    (by rw [Icc_prod_eq]; exact (convex_Icc _ _).prod (convex_Icc _ _))
    ⟨le_rfl, by norm_num [Prod.le_def]⟩
    ⟨(1, 1), ⟨by norm_num [Prod.le_def], le_rfl⟩, by norm_num, by norm_num⟩

-- The general form needs no hypothesis on the disagreement point.
example : Continuous fun s : ℝ × ℝ ↦ (s.1 - 5) * (s.2 + 2) := by
  simpa using continuous_sub_mul_sub (5, -2)

-- Continuity gives the limit of the Nash product along a convergent sequence of pairs.
example (x : ℕ → ℝ × ℝ) (hx : Filter.Tendsto x Filter.atTop (nhds (1, 2))) :
    Filter.Tendsto (fun n ↦ ((x n).1 - 0) * ((x n).2 - 0)) Filter.atTop (nhds 2) := by
  simpa [Function.comp_def] using ((continuous_sub_mul_sub (0, 0)).tendsto (1, 2)).comp hx

end MathlibExtTest.GameTheory.NashProductContinuous
