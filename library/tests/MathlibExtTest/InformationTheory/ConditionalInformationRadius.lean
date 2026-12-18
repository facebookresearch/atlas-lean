/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ConditionalInformationRadius

open InformationTheory Finset Real Set

-- With just one input the induced conditional output is already a center of radius zero.
example := by
  let W := fun (_ : Unit) (b c : Bool) => if b = c then (3 : ℝ) / 8 else 1 / 8
  have h := conditional_information_radius W
    (by intros; dsimp [W]; split <;> norm_num) (by intro i; norm_num [W])
    (fun _ => (1 : ℝ)) (by norm_num) (by simp)
  have z := h (by
    intro u _ un
    have one : u = fun _ => 1 := by funext i; cases i; simpa using un
    rw [one])
  exact z.2.2.2
