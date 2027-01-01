/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MiddleReplyShareReflection
import Mathlib.Tactic

open InformationTheory Set

-- At this external audit the two factors are 1/7 and 5/21. Both are physical and distinct.
example : let P := fun t : ℝ => 1/(1+4*(1-2*t)/(1-t)+(1-2*t)/(1-3*t))
    ∀ t∈Ioo (0:ℝ) (1/3),t≠1/7 → (P t=P (1/7) ↔ t=5/21) := by
  intro P t ti ne
  have test := (middle_reply_share_reflection 1 2 3 4 1 (by norm_num) (by norm_num) (1/7)
    (by constructor <;> norm_num)).2 t ti ne
  simp only [one_mul] at test; rw [test]
  have den : 0<1-3*t := by linarith [ti.2]
  have rhs : (4:ℝ)*(2-1)/(3-2)/((1-1/7)/(1-3*(1/7)))=8/3 := by norm_num
  rw [rhs,div_eq_iff den.ne']; constructor
  · intro h; linarith only [h]
  · rintro rfl; norm_num
