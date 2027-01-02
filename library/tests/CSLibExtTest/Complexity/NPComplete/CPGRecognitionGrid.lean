/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CPGRecognitionGrid

/-! # Tests for the small-grid theorem -/

open MetaMathlibExt.Complexity.NPComplete.CPGRecognition

-- No special lower bound on the vertex count is required.
example (G : SimpleGraph (Fin 0)) : ∃ (a b : Fin 0 → Fin 4 × Fin 4)
    (P : ∀ v, (grid 4).Walk (a v) (b v)), IsCPGRepresentation G 4 a b P := by
  let a : Fin 0 → Fin 0 × Fin 0 := Fin.elim0
  let p : ∀ v, (grid 0).Walk (a v) (a v) := fun v => Fin.elim0 v
  have h : IsCPGRepresentation G 0 a a p :=
    ⟨fun v => v.elim0, fun v => v.elim0, fun v => v.elim0⟩
  exact h.small (k := 0) (by simp)

-- The number of original grid points need not be bounded by the number of vertices.
example {G : SimpleGraph (Fin 2)} {a b : Fin 2 → Fin 1000 × Fin 1000}
    {p : ∀ v, (grid 1000).Walk (a v) (b v)} (h : IsCPGRepresentation G 1000 a b p) :
    ∃ (a b : Fin 2 → Fin (gridSide 2) × Fin (gridSide 2))
      (q : ∀ v, (grid (gridSide 2)).Walk (a v) (b v)), IsCPGRepresentation G (gridSide 2) a b q :=
  h.small (by simp)
