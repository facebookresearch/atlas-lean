/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.ComputerScience.DefectiveColouringDefs
import MathlibExt.ComputerScience.DefectiveColouring
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Tests for the defective colouring predicate
-/

namespace MathlibExtTest.ComputerScience.DefectiveColouringDefs

variable {V : Type*} {k : ℕ} (G : SimpleGraph V)

example (c : G.Coloring (Fin k)) : G.IsDefectiveColoring 0 c :=
  (G.isDefectiveColoring_zero_iff c).2 fun _ _ h => c.valid h

open Classical in
example [Fintype V] (d : ℕ) :
    ∃ c : V → Fin ((G.maxDegree + d + 1) / (d + 1)), G.IsDefectiveColoring d c := by
  obtain ⟨c, hc⟩ := SimpleGraph.exists_defectiveColoring V G d
  exact ⟨c, (G.isDefectiveColoring_iff d c).2 hc⟩

example (d : ℕ) : (⊤ : SimpleGraph (Fin 2)).IsDefectiveColoring d (fun _ => (0 : Fin 1)) ↔
    1 ≤ d := by
  simp [SimpleGraph.isDefectiveColoring_iff, Finset.card_compl]

example : (⊥ : SimpleGraph (Fin 0)).IsDefectiveColoring 0 (id : Fin 0 → Fin 0) :=
  (SimpleGraph.isDefectiveColoring_zero_iff _ _).2 fun v => Fin.elim0 v

end MathlibExtTest.ComputerScience.DefectiveColouringDefs
