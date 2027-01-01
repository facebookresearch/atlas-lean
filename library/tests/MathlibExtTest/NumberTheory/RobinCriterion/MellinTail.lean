/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.MellinTail

/-! # A derivative of the tail integral of the constant function -/

namespace MetaMathlibExt.Robin

example {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (tailMellin (fun _ => 1)) (tailMellin (fun x => -Real.log x) s) s := by
  obtain ⟨a, ha, has⟩ := exists_between hs
  have h : MeasureTheory.IntegrableOn (fun x : ℝ => 1 * x ^ (-a)) (Set.Ioi 1) := by
    simp only [one_mul]
    exact integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  simpa using hasDerivAt_tailMellin (f := fun _ => 1) measurable_const h has

end MetaMathlibExt.Robin
