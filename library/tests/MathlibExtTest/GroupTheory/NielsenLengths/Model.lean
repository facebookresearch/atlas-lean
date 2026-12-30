/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import MathlibExt.GroupTheory.NielsenLengths.Model

/-!
# Checking label positions and the two length equations at zero cost
-/

namespace MathlibExt.NielsenLengths

example : Sequence.first 0 2 ≠ Sequence.second 0 0 := by decide +kernel

example : Sequence.Equations (fun _ => 0) := by
  constructor
  · intro i _
    simp [starValue, cost]
  · intros
    simp [cost]

end MathlibExt.NielsenLengths
