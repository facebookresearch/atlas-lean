/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.HamiltonianBook.Chords
import Mathlib.Data.Fintype.EquivFin

namespace MetaMathlibExt.FiveColor.HamiltonianBook

-- A circuit on four positions includes the edge from position three back to zero.
example {G : SimpleGraph (Fin 4)} (D : Drawing G)
    (h : ∀ i : Fin 4, G.Adj i (i + 1)) :
    MathlibExt.GraphTheory.BookThicknessOfSubdivisionsWanted.HasBookEmbedding G 2 := by
  let f := fun i : ℕ => (⟨i % 4, by omega⟩ : Fin 4)
  refine book_of_circuit D f (n := 4) Fin.val (fun _ => rfl) ?_ ?_ Fin.isLt ?_
  · intro i
    have he : f (i + 1) = f i + 1 := by
      apply Fin.ext
      exact (Nat.mod_add_mod i 4 1).symm
    rw [he]
    exact h _
  · intro i
    exact Fin.ext (Nat.add_mod_left 4 i)
  · intro i
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

end MetaMathlibExt.FiveColor.HamiltonianBook
