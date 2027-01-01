/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMapWalk
public import MathlibExtTest.Combinatorics.RotationMap

@[expose] public section

open MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap
open MathlibExtTest.Combinatorics.RotationMap

namespace MathlibExtTest.Combinatorics.RotationMapWalk

/-- Walking forward three times on the `5`-cycle from `0` reaches `3`. -/
example : cycle5.walkEnd 0 [false, false, false] = 3 := by decide

/-- The reverse labels of that walk lead back from `3` to `0`. -/
example : cycle5.walkBack 0 [false, false, false] = [true, true, true] := by decide

example : cycle5.walkEnd 3 (cycle5.walkBack 0 [false, false, false]) = 0 := by
  have := cycle5.walkEnd_walkBack 0 [false, false, false]
  rwa [show cycle5.walkEnd 0 [false, false, false] = 3 by decide] at this

/-- Every vertex of the `5`-cycle is reachable from `0`, and reachability is symmetric. -/
example (v : Fin 5) : cycle5.Reachable v 0 :=
  Reachable.symm ⟨List.replicate v.val false, by revert v; decide⟩

/-- The whole vertex set is invariant, and the restriction to a reachability class is connected. -/
theorem cycle5_isInvariant_univ : cycle5.IsInvariant Set.univ := fun _ _ _ => trivial

example (a b : {v : Fin 5 | cycle5.Reachable 0 v}) :
    (cycle5.restrict _ (cycle5.isInvariant_setOf_reachable 0)).Reachable a b :=
  reachable_restrict_setOf_reachable _ _ a b

/-- A walk of length `2` in the square of the `5`-cycle projects to a walk of length `4`. -/
example : ∃ ms : List Bool, ms.length = 4 ∧
    cycle5.walkEnd 0 ms = cycle5.square.walkEnd 0 [(false, false), (false, false)] := by
  obtain ⟨ms, h1, h2⟩ :=
    cycle5.exists_walkEnd_of_square (u := 0) (ls := [(false, false), (false, false)]) rfl
  exact ⟨ms, h1, h2⟩

/-- The `(N, D, λ)` property transports along a renaming of the vertices. -/
example : (cycle5.mapVertices (Equiv.swap 0 1)).IsNDLambdaGraph 1 :=
  (isNDLambdaGraph_one cycle5).mapVertices _

/-- Renaming the vertices of the `5`-cycle by the transposition of `0` and `1`: from `1` (the old
`0`), label `false` steps to the old `1`, which is now called `0`. -/
example : (cycle5.mapVertices (Equiv.swap 0 1)).rot (1, false) = (0, true) := by decide

/-- Two forward steps from the renamed `1` (the old `0`) reach the old `2`, still called `2`. -/
example : (cycle5.mapVertices (Equiv.swap 0 1)).walkEnd 1 [false, false] = 2 := by
  rw [walkEnd_mapVertices]
  decide

/-- Reachability after the renaming is reachability between the old names. -/
example : (cycle5.mapVertices (Equiv.swap 0 1)).Reachable 1 0 :=
  (reachable_mapVertices_iff _ _ _ _).2 ⟨[false], by decide⟩

/-- Squaring the restriction to the whole vertex set. -/
example :
    (cycle5.square.restrict Set.univ cycle5_isInvariant_univ.square).IsNDLambdaGraph (1 ^ 2) :=
  IsNDLambdaGraph.restrict_square (hS := cycle5_isInvariant_univ) (isNDLambdaGraph_one _)

/-- Walks in a relabelling are walks in `G` with the labels renamed back. -/
example : (cycle5.relabel (Equiv.swap true false)).walkEnd 0 [true, true] =
    cycle5.walkEnd 0 [false, false] := by
  rw [walkEnd_relabel]
  decide

/-- A walk in the zig-zag product projects to a walk of the same length in the big graph. -/
example : ∃ ms : List Bool, ms.length = 1 ∧
    cycle5.walkEnd 0 ms = ((cycle5.zigzag swap2).walkEnd (0, false) [((), ())]).1 :=
  cycle5.exists_walkEnd_fst_of_zigzag swap2 (0, false) [((), ())]

open scoped Classical in
/-- The zig-zag bound for the restriction to the clouds over an invariant set. -/
example : ((cycle5.zigzag swap2).restrict {p | p.1 ∈ (Set.univ : Set (Fin 5))}
    (cycle5_isInvariant_univ.zigzag swap2)).IsNDLambdaGraph (1 + 1 + 1 ^ 2) :=
  IsNDLambdaGraph.restrict_zigzag (hS := cycle5_isInvariant_univ) (isNDLambdaGraph_one _)
    (isNDLambdaGraph_one swap2)

open scoped Classical in
/-- The spectral-gap form of the zig-zag bound for the same restriction. -/
example : ((cycle5.zigzag swap2).restrict {p | p.1 ∈ (Set.univ : Set (Fin 5))}
    (cycle5_isInvariant_univ.zigzag swap2)).IsNDLambdaGraph (1 - (1 - 1) * (1 - 1) ^ 2) :=
  IsNDLambdaGraph.restrict_zigzag_gap (hS := cycle5_isInvariant_univ) (isNDLambdaGraph_one _)
    (isNDLambdaGraph_one swap2) le_rfl

end MathlibExtTest.Combinatorics.RotationMapWalk
