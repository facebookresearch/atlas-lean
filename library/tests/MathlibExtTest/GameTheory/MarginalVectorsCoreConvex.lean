/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MarginalVectorsCoreConvex
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum

/-!
# Tests for convexity from marginal vectors in the core

The two-player game in which each player alone, and the two together, are worth `1` is not convex,
so some marginal vector of it is not a core allocation. The game whose worth is the number of
players in the coalition gives every player the marginal contribution `1` in every order; these
marginal vectors are core allocations, so the game is convex by
`MarginalVectorsCoreConvexWanted.convex_of_marginal_vectors_mem_core`. Every game with no players
is convex by `CoopGame.isConvex_of_forall_isCoreAllocation_marginalVector`, which, unlike
`convex_of_marginal_vectors_mem_core`, allows an empty set of players.
-/

open MathlibExt.GameTheory.ShapleyValue MathlibExt.GameTheory.BondarevaShapleyWanted

namespace MathlibExtTest.GameTheory.MarginalVectorsCoreConvex

open Classical in
/-- The two-player game in which every nonempty coalition is worth `1`. -/
private noncomputable def oneGame : CoopGame (Fin 2) where
  charFun S := if S.Nonempty then 1 else 0
  empty := by simp

/-- Some marginal vector of `oneGame` is not a core allocation, since `oneGame` is not convex. -/
example : ∃ e : Fin (Fintype.card (Fin 2)) ≃ Fin 2,
    ¬ IsCoreAllocation oneGame (marginalVector oneGame e) := by
  by_contra h
  push Not at h
  have hconv := CoopGame.isConvex_of_forall_isCoreAllocation_marginalVector h
    ({0} : Set (Fin 2)) {1}
  have hinter : ({0} : Set (Fin 2)) ∩ {1} = ∅ := Set.singleton_inter_eq_empty.mpr (by simp)
  simp only [oneGame, Set.singleton_nonempty, Set.singleton_union, Set.insert_nonempty, hinter,
    Set.not_nonempty_empty, ite_true, ite_false] at hconv
  norm_num at hconv

/-- The game whose worth is the number of players in the coalition. -/
private noncomputable def cardGame : CoopGame (Fin 3) where
  charFun S := (S.ncard : ℝ)
  empty := by simp

/-- In `cardGame` every marginal vector, written out as in
`MarginalVectorsCoreConvexWanted.convex_of_marginal_vectors_mem_core`, is a core allocation, so
that theorem gives that `cardGame` is convex. -/
example (S T : Set (Fin 3)) :
    cardGame.charFun S + cardGame.charFun T ≤
      cardGame.charFun (S ∪ T) + cardGame.charFun (S ∩ T) := by
  refine MathlibExt.GameTheory.MarginalVectorsCoreConvexWanted.convex_of_marginal_vectors_mem_core
    cardGame (fun σ => ?_) S T
  have hone : ∀ i, cardGame.charFun (insert i {j | σ.symm j < σ.symm i}) -
      cardGame.charFun {j | σ.symm j < σ.symm i} = 1 := by
    intro i
    have hi : i ∉ {j | σ.symm j < σ.symm i} := by simp
    simp only [cardGame]
    rw [Set.ncard_insert_of_notMem hi (Set.toFinite _)]
    push_cast
    ring
  simp only [hone]
  refine ⟨?_, fun S => ?_⟩
  · simp [cardGame, Set.ncard_univ]
  · simp [cardGame, Set.ncard_coe_finset]

/-- Every game with no players is convex: its marginal vectors are core allocations, and
`CoopGame.isConvex_of_forall_isCoreAllocation_marginalVector` applies, while
`MarginalVectorsCoreConvexWanted.convex_of_marginal_vectors_mem_core` needs a nonempty set of
players. -/
example (v : CoopGame Empty) : v.IsConvex :=
  CoopGame.isConvex_of_forall_isCoreAllocation_marginalVector fun e =>
    ⟨by simp [Set.univ_eq_empty_iff.mpr inferInstance, v.empty],
      fun S => by simp [Finset.eq_empty_of_isEmpty S, v.empty]⟩

end MathlibExtTest.GameTheory.MarginalVectorsCoreConvex
