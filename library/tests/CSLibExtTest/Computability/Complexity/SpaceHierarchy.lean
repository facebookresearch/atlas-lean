/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.SpaceHierarchy

namespace MetaMathlibExt.Complexity.KeyTheorems.SpaceHierarchy.Test

open Cslib.Turing.MultiTapeTM

-- The inclusion is strict in this direction, not just a difference between the two classes.
example : DSPACE (fun n => n) ⊂ DSPACE (fun n => n ^ 2) := by
  obtain ⟨L, h₂, h₁⟩ := space_hierarchy
  refine ⟨DSPACE_mono 1 0 (fun n => ?_), fun h => h₁ (h h₂)⟩
  cases n <;> simp [pow_two, Nat.succ_mul]

-- Changing the constants of the smaller bound cannot rescue the putative linear decider.
example (a b : ℕ) : ∃ L ∈ DSPACE (fun n => n ^ 2), L ∉ DSPACE (fun n => a * n + b) := by
  obtain ⟨L, h₂, h₁⟩ := space_hierarchy
  exact ⟨L, h₂, fun h => h₁ (DSPACE_mono a b (fun _ => le_rfl) h)⟩

end MetaMathlibExt.Complexity.KeyTheorems.SpaceHierarchy.Test
