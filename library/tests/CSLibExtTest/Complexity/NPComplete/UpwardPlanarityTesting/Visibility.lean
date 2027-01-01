/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Visibility

open MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting

-- The bound allows only the frame when the input has no arcs, even with isolated vertices.
example (n : ℕ) : Extension (n, []) := by
  apply extension_of_feasible
  · refine ⟨by simp, by simp, fun v path => ?_⟩
    obtain ⟨_, _, edge⟩ := Relation.TransGen.tail'_iff.mp path
    exact List.not_mem_nil edge
  · refine ⟨fun i => ((i.val : ℝ), 0), fun i j eq => ?_, ?_, ?_, ?_⟩
    · exact Fin.ext (Nat.cast_injective (congrArg Prod.fst eq))
    · exact fun _ _ e => (List.not_mem_nil e).elim
    · exact fun _ _ _ _ e => (List.not_mem_nil e).elim
    · exact fun _ _ _ e => (List.not_mem_nil e).elim
