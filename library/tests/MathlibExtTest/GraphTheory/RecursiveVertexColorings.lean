/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RecursiveVertexColorings

@[expose] public section

open MathlibExt.GraphTheory.RecursiveVertexColoringsWanted

namespace MathlibExtTest.GraphTheory.RecursiveVertexColorings

/-- The graph on all of `ℕ` with no edges is recursively `1`-colorable: the constant function
`1` is computable and colors every vertex with the color `1`. -/
theorem bot_recursivelyOneColorable :
    (recursivelyKColorable Set.univ (⊥ : SimpleGraph (Set.univ : Set ℕ)) 1 le_rfl).1 :=
  (recursivelyKColorable _ _ 1 le_rfl).2.2
    ⟨fun _ => 1, Computable.const 1, fun _ => ⟨le_rfl, le_rfl⟩, fun _ _ h => h.elim⟩

/-- The complete graph on all of `ℕ` is not recursively `1`-colorable: the vertices `0` and `1`
are adjacent but would both receive the color `1`. -/
theorem top_not_recursivelyOneColorable :
    ¬ (recursivelyKColorable Set.univ (⊤ : SimpleGraph (Set.univ : Set ℕ)) 1 le_rfl).1 := by
  rw [(recursivelyKColorable _ _ 1 le_rfl).2]
  rintro ⟨f, -, hrange, hadj⟩
  have h0 : 1 ≤ f 0 ∧ f 0 ≤ 1 := hrange ⟨0, Set.mem_univ 0⟩
  have h1 : 1 ≤ f 1 ∧ f 1 ≤ 1 := hrange ⟨1, Set.mem_univ 1⟩
  exact hadj ⟨0, Set.mem_univ 0⟩ ⟨1, Set.mem_univ 1⟩ (by simp) (show f 0 = f 1 by omega)

end MathlibExtTest.GraphTheory.RecursiveVertexColorings
