/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.LocalDrawing

open MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

open Cell

example : pos false 18 = 0 ∧ pos true 18 = 4 := by decide
example : pos false 40 = 6 ∧ pos true 40 = 2 := by decide
example : pos false 203 = 5 ∧ pos true 203 = 1 := by decide

example : ∃ f, Certified false (pos false 0) (pos false 1) f ∧ f 7 = 0 := by
  obtain ⟨f, hf⟩ := certified_of_edge false (a := 0) (b := 1) (by decide +kernel)
  exact ⟨f, hf, hf.zero (by decide)⟩
