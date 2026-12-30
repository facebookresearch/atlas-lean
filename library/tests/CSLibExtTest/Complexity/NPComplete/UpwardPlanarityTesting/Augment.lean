/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Augment

open MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting
open SimpleGraph.UpwardFaces Grid.Patch

-- The smallest permitted square can be drawn without any ladder vertices.
example (exactness : ∀ {V : Type} [Fintype V] {F : V → V → V → Prop} {D : V → V → Prop}
    {a c : V}, Cover F D a c → ∀ l, Flat F l →
      ∃ p : V → Prop, ∀ ⦃x y⦄, Edge F x y → (l x y ↔ (p x ↔ p y))) :
    UpwardPlanarityTestingFeasible (Grid.emit (List.replicate 8 false, [])) := by
  apply Grid.draw_of_exactness exactness
  · simp [Grid.Valid]
  · exact ⟨fun _ _ _ => 0, by simp, by simp, by simp⟩
