/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranPlanarOpen
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # A segment and its arbitrarily thin open neighbourhoods -/

open MetaMathlibExt Asymptotics Set Filter

-- The unit segment has a linear extremal function, but thickening it by any fixed
-- positive amount in both coordinates gives a pattern with a quadratic extremal function.
example {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℝ ↦ opx n (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ))) =o[atTop]
      (fun n : ℝ ↦ opx n (Ioo (-ε) (1 + ε) ×ˢ Ioo (-ε) ε)) := by
  have hseg : (fun n : ℝ ↦ opx n (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ))) =ᶠ[atTop]
      (fun n : ℝ ↦ n ^ 1) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with n hn
    simpa using opx_horizontal_segment (a := 0) (b := 0) (by norm_num : (0 : ℝ) ≤ 1) hn
  have hpoint : (0, 0) ∈ Ioo (-ε) (1 + ε) ×ˢ Ioo (-ε) ε :=
    ⟨⟨neg_lt_zero.mpr hε, by linarith⟩, ⟨neg_lt_zero.mpr hε, hε⟩⟩
  have hrect := opx_open_isTheta (isOpen_Ioo.prod isOpen_Ioo) ⟨_, hpoint⟩
  exact (hseg.trans_isLittleO (isLittleO_pow_pow_atTop_of_lt (by decide : 1 < 2))).trans_isBigO
    hrect.isBigO_symm
