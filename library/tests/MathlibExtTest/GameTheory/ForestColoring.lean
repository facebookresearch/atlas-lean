/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.ForestColoring
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fin.VecNotation

open MathlibExt.GameTheory.ForestColoring SimpleGraph

namespace MathlibExtTest.GameTheory.ForestColoring

-- Stars of arbitrary degree, including disconnected boards obtained by deleting spokes.
example (n : ℕ) (r : Fin (n + 1)) (removed : Set (Sym2 (Fin (n + 1)))) :
    CanFinish (k := 4) ((starGraph r).deleteEdges removed) (n + 1) true (fun _ => none) := by
  simpa using four_colors_suffice _ ((isAcyclic_starGraph r).anti (deleteEdges_le removed))

-- Empty board and empty palette; full proper coloring is already achieved.
example : CanFinish (k := 0) (⊥ : SimpleGraph (Fin 0)) 0 true (fun _ => none) :=
  ⟨fun v => Fin.elim0 v, fun v => Fin.elim0 v⟩

private abbrev hub := starGraph (0 : Fin 7)
private def partialBoard : Fin 7 → Option (Fin 4) :=
  ![none, some 2, some 0, some 3, none, none, none]
private def trapped := Function.update partialBoard 4 (some 1)

-- Three differently colored neighbors leave a unique choice at the hub, but a leaf can
-- still take that same color legally. The latter is an immediate winning move for Bob.
private theorem blockMove : Legal hub partialBoard 4 1 := by unfold Legal; decide
private theorem cannotPaint : ∀ c, ¬ Legal hub trapped 0 c := by unfold Legal; decide

example : (∀ c, Legal hub partialBoard 0 c ↔ c = 1) ∧ Legal hub trapped 6 2 := by
  unfold Legal; decide

-- The remaining leaves being playable does not save a position with a blocked vertex.
example : ¬ CanFinish hub 4 false partialBoard := by
  rintro (hd | ⟨_, _, next⟩)
  · exact hd.1 0 rfl
  · have h : CanFinish hub 3 true trapped := next 4 1 blockMove
    rcases h with hd | ⟨_, allLegal, _⟩
    · exact hd.1 0 rfl
    · obtain ⟨c, hc⟩ := allLegal 0 rfl
      exact cannotPaint c hc

#print axioms MathlibExt.GameTheory.ForestColoring.four_colors_suffice
#print axioms MathlibExt.GameTheory.ForestColoring.least_winning_palette_le_four

end MathlibExtTest.GameTheory.ForestColoring
