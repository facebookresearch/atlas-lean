/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.StaticAnalysis.PointerGraphProduct

/-! # Products of constraints on graphs with partial pointer relations -/

open Cslib.StaticAnalysis

namespace CSLibExtTest.Languages.StaticAnalysis.PointerGraphProduct

-- Vertex 2 is ordinary and has no outgoing edge of the first label.
private abbrev G : PointerGraph where
  V := Fin 3
  root := 0
  null := 1
  root_ne_null := by decide
  s₁ x y := (x = 1 ∧ y = 1) ∨ (x = 0 ∧ y = 2)
  s₂ x y := (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 0)
  s₁_null_iff y := by simp
  s₂_null_iff y := by simp

example : ¬ G.IsHeap := by
  intro h
  obtain ⟨y, hy, _⟩ := h.s₁_total 2
  simp at hy

example : (0, 1) ∉ G.prodVertices G ∧ (0, 2) ∉ G.prodVertices G ∧
    (2, 1) ∉ G.prodVertices G := by
  simp [PointerGraph.prodVertices, G]

private def ordinary : (G.prod G).V := ⟨(2, 2), by simp [PointerGraph.prodVertices, G]⟩

example : (G.prod G).s₁ (G.prod G).root ordinary ∧
    (G.prod G).s₂ ordinary (G.prod G).root ∧ ¬ (G.prod G).s₁ ordinary (G.prod G).root := by
  simp [G, ordinary]

private theorem self : G.Satisfies G :=
  ⟨id, fun _ _ h => h, fun _ _ h => h, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

example : G.Satisfies (G.prod G) := (G.satisfies_prod G G).mpr ⟨self, self⟩

-- Every edge out of the root is allowed, but there is no ordinary vertex.
private abbrev H : PointerGraph where
  V := Bool
  root := true
  null := false
  root_ne_null := by decide
  s₁ x y := x = true ∨ y = false
  s₂ x y := x = true ∨ y = false
  s₁_null_iff y := by simp
  s₂_null_iff y := by simp

example : ¬ (H.prod G).s₁ (H.prod G).root (H.prod G).null ∧
    ¬ (G.prod H).s₂ (G.prod H).root (G.prod H).null := by
  simp

example : ¬ G.Satisfies (G.prod H) := by
  intro h
  obtain ⟨f, hf⟩ := ((G.satisfies_prod G H).mp h).2
  cases e : f 2 with
  | false => exact (by decide : (2 : Fin 3) ≠ 1) ((hf.eq_null_iff 2).mp e)
  | true => exact (by decide : (2 : Fin 3) ≠ 0) ((hf.eq_root_iff 2).mp e)

end CSLibExtTest.Languages.StaticAnalysis.PointerGraphProduct
