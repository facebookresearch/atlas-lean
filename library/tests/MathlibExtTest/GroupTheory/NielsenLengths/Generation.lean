/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.NielsenLengths.Generation

/-!
# Generation in ranks one and two

In rank one signed permutations alone suffice. In rank two the closure
of signed permutations and moves at distinct indices contains every
automorphism, including products involving inverses.
-/

namespace MathlibExt.NielsenLengths

example (H : Subgroup (MulAut (FreeGroup (Fin 1)))) (hs : ∀ g, Signed g → g ∈ H) :
    H = ⊤ :=
  eq_top_of_moves H hs fun _ _ ne => False.elim (ne (Subsingleton.elim _ _))

private def generators : Set (MulAut (FreeGroup (Fin 2))) :=
  {g | Signed g ∨ ∃ i j : Fin 2 × Bool, i.1 ≠ j.1 ∧ g = move i j}

example (g : MulAut (FreeGroup (Fin 2))) : g ∈ Subgroup.closure generators := by
  have h := eq_top_of_moves (Subgroup.closure generators)
    (fun _ hs => Subgroup.subset_closure (Or.inl hs))
    (fun i j ne => Subgroup.subset_closure (Or.inr ⟨i, j, ne, rfl⟩))
  rw [h]
  exact Subgroup.mem_top g

end MathlibExt.NielsenLengths
