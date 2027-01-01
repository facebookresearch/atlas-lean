/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.UpwardFaces.Straight

/-!
# A single interior vertex

Use the four faces of a tetrahedron with vertices ordered by index. The prescribed
outside face skips the second vertex, so its only lower neighbor is the first corner.
-/

namespace SimpleGraph.UpwardFaces

open Cslib.Algorithms.Lean.Geometry

private def tetra (x y z : Fin 4) : Prop :=
  Cyc 0 2 3 x y z ∨ Cyc 0 3 1 x y z ∨ Cyc 3 2 1 x y z ∨ Cyc 2 0 1 x y z

private instance instDecidableTetra (x y z : Fin 4) : Decidable (tetra x y z) := by
  unfold tetra Cyc
  infer_instance

private theorem ordered : Ordered tetra 0 2 3 := by
  have all {x y : Fin 4} (h : x ≠ y) : Edge tetra x y := by
    have f : ∀ i j : Fin 4, i ≠ j → ∃ k : Fin 4, tetra i j k := by
      decide
    exact f x y h
  have ne {x y : Fin 4} (e : Edge tetra x y) : x ≠ y := by
    obtain ⟨z, h⟩ := e
    grind only [tetra, Cyc]
  refine ⟨⟨?_, fun _ _ _ f => ne ⟨_, f⟩, ?_, fun _ _ e => all (ne e).symm, ?_, ?_⟩,
    by decide, ?_⟩
  · decide
  · decide
  · intro x y z e f
    have path : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b = c ∨ tetra a b c ∨
        ∃ i, tetra a b i ∧ tetra a i c := by decide
    rcases path x y z (ne e) (ne f) with rfl | g | ⟨i, g, h⟩
    · exact .refl
    · exact .single g
    · exact (Relation.ReflTransGen.single g).tail h
  · intro l h
    refine ⟨fun i => i = 0 ∨ l 0 i, ?_⟩
    intro x y e
    have n := ne e
    have s := h.1 e
    by_cases a : x = 0
    · grind
    by_cases b : y = 0
    · grind
    have f : ∀ i j : Fin 4, i ≠ j → i ≠ 0 → j ≠ 0 → tetra 0 i j ∨ tetra 0 j i := by
      decide
    have := h.1 (all a)
    have := h.1 (all b)
    rcases f x y n a b with g | g <;> have := h.2 g <;> grind
  · intro x _ hx
    have eq : x = 1 := by unfold Corner at hx; omega
    subst x
    exact ⟨⟨0, all (by decide), by decide⟩, 3, all (by decide), by decide⟩

example : ∃ f : Fin 4 → ℝ × ℝ, (f 0).2 < (f 1).2 ∧ (f 1).2 < (f 2).2 ∧
    0 < planarTurn (f 2) (f 0) (f 1) := by
  let g (i : Fin 4) : ℝ × ℝ := (if i = 0 then 1 else 0, i.val)
  have frame : Frame 0 2 3 g := by
    refine ⟨?_, fun _ _ _ _ h => Nat.cast_lt.mpr h⟩
    norm_num [g, turn_eq]
  obtain ⟨f, D⟩ := ordered.straighten frame
  have face : tetra 2 0 1 := by decide
  exact ⟨f, D.up ⟨2, ordered.rot face⟩ (by decide),
    D.up ⟨0, ordered.rot (ordered.rot face)⟩ (by decide), D.pos face (by unfold Cyc; decide)⟩

end SimpleGraph.UpwardFaces
