/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GraphTheory.CycleTriangleColoring
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Two interlaced triangles on a six-cycle -/

namespace MathlibExtTest.CycleTriangle
open MathlibExt.GraphTheory.CyclePlusTrianglesErdosProblem842Wanted

private abbrev V := Fin 2 × Fin 3
private def triangles : SimpleGraph V where
  Adj a b := a ≠ b ∧ a.1 = b.1
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

-- The six-cycle visits (0,0), (1,0), (0,1), (1,1), (0,2), (1,2) in that order.
private def order : Fin 6 ≃ V :=
  (finProdFinEquiv (m := 3) (n := 2)).symm.trans (Equiv.prodComm _ _)

private def cycle : SimpleGraph V := (SimpleGraph.cycleGraph 6).map order.toEmbedding

private lemma separate : Disjoint triangles cycle := by
  apply SimpleGraph.disjoint_left.mpr
  intro x y h e
  obtain ⟨a, b, edge, rfl, rfl⟩ := (SimpleGraph.map_adj ..).mp e
  have parity : ∀ a b : Fin 6, (a - b).val = 1 ∨ (b - a).val = 1 → (order a).1 ≠ (order b).1 := by
    decide
  exact parity a b (SimpleGraph.cycleGraph_adj'.mp edge) h.2

example : (triangles ⊔ cycle).Colorable 3 ∧ ¬ (triangles ⊔ cycle).Colorable 2 := by
  refine ⟨cyclePlusTrianglesThreeColorable_holds 2 V triangles cycle
    ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩ ⟨order, rfl⟩ separate, ?_⟩
  rintro ⟨c⟩
  have injective : Function.Injective (fun j : Fin 3 => c ((0 : Fin 2), j)) := by
    intro i j eqn; by_contra ne
    have edge : triangles.Adj (0, i) (0, j) := ⟨fun e => ne (congrArg Prod.snd e), rfl⟩
    exact c.valid (v := (0, i)) (w := (0, j)) (Or.inl edge) eqn
  have := Fintype.card_le_of_injective _ injective
  simp at this

end MathlibExtTest.CycleTriangle
