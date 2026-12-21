/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.PalindromeTableColoringRealization
public meta import MathlibExt.Combinatorics.Words.PalindromeTableColoringRealization

open PalReport
private def w : Fin 3 → Bool := fun i => i.val=1
example : Pal w 0 3 (by decide) := by exact ⟨rfl,trivial⟩
example : ¬Pal w 0 2 (by decide) := by intro h; exact Bool.noConfusion h.1
