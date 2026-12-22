/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.HalfPlaneWinding
import Batteries.Tactic.Lint

-- A closed path of constant nonzero velocity has zero winding, not minus one.
example : Complex.directionWinding (Path.refl (1 : ℂ)) (fun _ => one_ne_zero) = 0 := by
  let _twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let path := Complex.directionLoop (Path.refl (1 : ℂ)) (fun _ => one_ne_zero)
  have h := AddCircle.windingNumber_eq_div (p := 2 * Real.pi) path
    (ContinuousMap.const _ (Complex.arg 1)) rfl
  change AddCircle.windingNumber (p := 2 * Real.pi) (.of (.mk path)) = 0
  have hz : (AddCircle.windingNumber (p := 2 * Real.pi) (.of (.mk path)) : ℝ) = 0 :=
    h.trans (by simp)
  exact_mod_cast hz

#print axioms Complex.windingNumber_directionLoop_eq_neg_one
#lint only unusedArguments in MathlibExt.Analysis.Complex.HalfPlaneWinding
