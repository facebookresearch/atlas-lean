/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.UpwardFaces.Circuits

/-!
# The two sides of a triangular circuit

For a facial cycle, capping one side retains the original face and capping the other
introduces a new copy of it. The two orientations of a boundary dart have opposite labels.
-/

namespace SimpleGraph.UpwardFaces

example {V : Type*} {F : V → V → V → Prop} (S : Sphere F) {a b c : V} (f : F a b c) :
    ∃ q, Cut F a b c q ∧ Cap F a b c q a b c ∧
      Cap F a c b (fun x y => ¬ q x y) a b c ∧ ¬ q b a := by
  have t : Triangle F a b c := ⟨⟨c, f⟩, ⟨a, S.rot f⟩, ⟨b, S.rot (S.rot f)⟩⟩
  obtain ⟨q, h⟩ := S.cut t
  have eq := (h.cross t.ab).mpr (.inl ⟨rfl, rfl⟩)
  exact ⟨q, h, .inl ⟨f, eq.1⟩, .inr (.inl ⟨rfl, rfl, rfl⟩), eq.2⟩

end SimpleGraph.UpwardFaces
