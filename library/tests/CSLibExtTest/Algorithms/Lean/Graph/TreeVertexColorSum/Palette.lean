/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeVertexColorSum.Palette

/-! Pointwise lowering works even with very large labels and a zero objective. -/

namespace Cslib.Algorithms.Lean.TreeVertexColorSum.PaletteTests

open SimpleGraph

private def c : (⊥ : SimpleGraph (Fin 3)).Coloring ℕ+ := Coloring.mk (fun _ => 99) (by simp)

example : ∃ d : (⊥ : SimpleGraph (Fin 3)).Coloring ℕ+,
    (∀ v, (d v : ℕ) = 1) ∧ weightedSum ⊥ (fun _ => 0) d = 0 := by
  obtain ⟨d,_,h⟩ := lower_labels _ c
  refine ⟨d,?_,by simp [weightedSum]⟩; intro v
  have pos := (d v).property
  have le : (d v : ℕ) ≤ 1 := (h v).trans (by simp)
  exact le_antisymm le pos

end Cslib.Algorithms.Lean.TreeVertexColorSum.PaletteTests
