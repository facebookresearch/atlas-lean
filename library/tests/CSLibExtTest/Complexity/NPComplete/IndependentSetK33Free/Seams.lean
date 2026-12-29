/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Seams

open MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

open Drawing

example : Horizontal 4 312 := by unfold Horizontal; decide
example : Vertical 1 true 317 629 := ⟨1, by decide⟩
example : wire true 317 629 315 = 0 ∧ wire true 317 629 624 = 0 := by decide
