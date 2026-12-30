/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ScottishBook90

open MathlibExt.GroupTheory.ScottishBook90Wanted
open scoped Manifold

-- In dimension zero there are no atomic ideals. No distinctness of the pair is needed.
example (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) G]
    [LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ⊤ G] [ConnectedSpace G] :
    ∃ a b : G, Dense (Subgroup.closure {a, b} : Set G) := by
  let L := GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) G
  let : Subsingleton L := inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  have hn (I : LieIdeal ℝ L) : ¬ IsAtom I :=
    fun h => h.1 (Subsingleton.elim _ _)
  let : LieAlgebra.IsSemisimple ℝ L := {
    sSup_atoms_eq_top := Subsingleton.elim _ _
    sSupIndep_isAtom := by simp [hn]
    non_abelian_of_isAtom I h := (hn I h).elim }
  exact semisimpleLieGroup_twoGeneratorsDense 0 G
