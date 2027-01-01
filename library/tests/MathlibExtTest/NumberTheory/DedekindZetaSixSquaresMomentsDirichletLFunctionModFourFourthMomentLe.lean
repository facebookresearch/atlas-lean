/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import MathlibExt.NumberTheory.DedekindZetaSixSquaresMomentsDirichletLFunctionModFourFourthMomentLe

/-!
# Fourth moment on subintervals for the quadratic character modulo four
-/

namespace MathlibExtTest.NumberTheory
namespace DedekindZetaSixSquaresMomentsDirichletLFunctionModFourFourthMomentLe

open Complex

-- The same constant works for every lower endpoint between 1 and T.
example :
    let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    ∃ C : ℝ, ∀ a T : ℝ, 1 ≤ a → a ≤ T →
      (∫ t in a..T, ‖χ.LFunction (1 / 2 + t * I)‖ ^ 4) ≤ C * T ^ (3 / 2 : ℝ) := by
  intro χ
  have hχ : χ ≠ 1 := by
    intro h
    have he := DFunLike.congr_fun h (-1 : ZMod 4)
    rw [MulChar.one_apply isUnit_neg_one] at he
    change (Int.castRingHom ℂ) (ZMod.χ₄ (-1)) = 1 at he
    rw [show ZMod.χ₄ (-1) = -1 by decide, map_neg, map_one] at he
    norm_num at he
  obtain ⟨C, hC⟩ := MetaMathlibExt.dirichletLFunction_mod_four_fourth_moment_le
    (ε := 1 / 2) (by norm_num) χ hχ
  refine ⟨C, fun a T ha haT => ?_⟩
  have h := hC T (ha.trans haT)
  rw [show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num] at h
  have hline : Continuous (fun t : ℝ => (1 / 2 + t * I : ℂ)) := by fun_prop
  have hc := (χ.differentiable_LFunction hχ).continuous.comp hline
  exact (intervalIntegral.integral_mono_interval ha haT le_rfl
    (Filter.Eventually.of_forall fun t => pow_nonneg (norm_nonneg _) 4)
    ((hc.norm.pow 4).intervalIntegrable _ _)).trans h

end DedekindZetaSixSquaresMomentsDirichletLFunctionModFourFourthMomentLe
end MathlibExtTest.NumberTheory
