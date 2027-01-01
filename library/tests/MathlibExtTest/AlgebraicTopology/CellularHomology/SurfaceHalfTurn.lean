/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.CellularHomology.SurfaceHalfTurnTrace

open SurfaceHalfTurn HomologicalComplex
open scoped unitInterval

-- The reversed crossing rim starts at the opposite vertex, even after the sectors have been glued.
example : pt 1 (sector 1 false 0 2 0 1) = pt 1 (vtx 1 true) := by
  refine (Quot.sound (Glue.rim false (0 : Handle 1) 2 0)).trans ?_
  simpa [edgeSheet, letter, parameter, positive, target] using
    Quot.sound (Glue.finish false (0 : Handle 1) false)

-- A point on this seam and its image are different lifts of the same base point.
example (r : I) : let x := pt 1 (sector 1 true 0 3 1 r)
    projection 1 x = projection 1 (rotation 1 x) ∧ x ≠ rotation 1 x := by
  intro x; exact ⟨(fiber ..).mpr (Or.inr rfl), (free_involution 1 x).2.symm⟩

-- A quotient with two points in each fiber can still be connected upstairs.
example (b : Base 1) : Nat.card {p : Space 1 // projection 1 p = b} = 2 ∧
    PathConnectedSpace (Space 1) := ⟨fiber_card 1 b, inferInstance⟩

-- Traversing the false-sheet polygon leaves the other belt minus the original, not their sum.
example : faceWord 1 false (0,true,true) = 1 ∧ faceWord 1 false (0,true,false) = -1 := by
  simp [faceWord_eq, oneEdge]

-- A lone crossing edge is not a cycle. The other endpoint contributes with the opposite sign.
example : edgeBoundary 1 (oneEdge 1 0 false true) false = 1 ∧
    edgeBoundary 1 (oneEdge 1 0 false true) true = -1 := by
  simp [edgeBoundary_single, target]

-- The two belt representatives give the same actual homology class, not just the same trace.
example (g : ℕ) :
    let b (s : Bool) := (chains g).homologyπ 1 ((chains g).moduleCatCyclesMk _ 0
      (ChainComplex.next_nat_succ 0) (belt_cycle g s))
    b false = b true := by
  intro b; apply (middleIso g).injective
  dsimp only [b]; rw [middleIso_cycle, middleIso_cycle]
  funext i; rcases i with (_ | ⟨k,e,s⟩)
  · rename_i b; cases b <;> simp [readMiddle, oneEdge]
  · simp [readMiddle, oneEdge]

-- The genus-three action is not the identity: a marked off-center class changes sheet.
example : let i : Mark 1 := .inr (0,false,true)
    let z := (middleIso 1).symm (Pi.single i 7)
    middleIso 1 (induced 1 1 z) (.inr (0,false,false)) = 7 ∧ induced 1 1 z ≠ z := by
  intro i z
  have h : middleIso 1 (induced 1 1 z) = middleAction 1 (Pi.single i 7) := by
    rw [middle_action]; exact congrArg _ ((middleIso 1).apply_symm_apply _)
  constructor
  · rw [h]; simp [i, middleAction, swapMark]
  · intro e; rw [e] at h
    have hv := congrFun h (.inr (0,false,false))
    change middleIso 1 ((middleIso 1).symm _) _ = _ at hv
    simp [i, middleAction, swapMark] at hv

-- Both oriented faces occur with the same signed coefficient in a top cycle.
example : let z : Pair := fun _ => -4
    ∃ hz : (chains 1).d 2 1 z = 0,
      (endIsos 1).2 ((chains 1).homologyπ 2 ((chains 1).moduleCatCyclesMk z 1
        (ChainComplex.next_nat_succ 1) hz)) = -4 := by
  intro z; refine ⟨?_, end_volume 1 z _⟩
  rw [chains_d]; apply funext; rintro ⟨k,e,s⟩
  change faceBoundary 1 z _ = 0; simp [faceBoundary_apply, z]

-- The rank depends on the number of handle pairs; the Lefschetz number does not.
example : Module.finrank ℤ ((chains 0).homology 1) = 2 ∧
    Module.finrank ℤ ((chains 1).homology 1) = 6 ∧
    Module.finrank ℤ ((chains 3).homology 1) = 14 ∧ lefschetz 3 = 0 := by
  simp [first_rank, (fixedPointFree_lefschetz_zero 3).2]
