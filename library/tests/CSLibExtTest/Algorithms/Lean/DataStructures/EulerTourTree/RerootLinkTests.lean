/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.EulerTourTree.RerootLink

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.EulerTourTreeTests

open EulerTourTree
open EulerTourTree.Tree

#check rotateTour
#check rotateTour_of_head_eq
#check rotateTour_head
#check rotateTour_getLast
#check rotateTour_length
#check mem_rotateTour
#check List.consecutivePairs
#check perm_consecutivePairs_rotateTour
#check ettLink
#check ettLink_length
#check ettLink_head

private def path : Tree Nat :=
  node 1 [node 2 [node 3 []]]

private def star : Tree Nat :=
  node 1 [node 2 [], node 3 []]

private theorem tour_path : tour path = [1, 2, 3, 2, 1] := by
  simp [path, Tree.tour_node]

private theorem tour_star : tour star = [1, 2, 1, 3, 1] := by
  simp [star, Tree.tour_node]

private def linkA : Tree Nat :=
  node 1 [node 2 []]

private def linkB : Tree Nat :=
  node 3 [node 4 []]

private theorem tour_linkA : tour linkA = [1, 2, 1] := by
  simp [linkA, Tree.tour_node]

private theorem tour_linkB : tour linkB = [3, 4, 3] := by
  simp [linkB, Tree.tour_node]

example : rotateTour (tour path) 3 = [3, 2, 1, 2, 3] := by
  rw [tour_path]
  simp [rotateTour]

example : rotateTour (tour path) 2 = [2, 3, 2, 1, 2] := by
  rw [tour_path]
  simp [rotateTour]

example : rotateTour (tour path) 1 = tour path := by
  rw [tour_path]
  simp [rotateTour]

example : rotateTour (tour star) 1 = tour star := by
  rw [tour_star]
  simp [rotateTour]

example : rotateTour (tour star) 2 = [2, 1, 3, 1, 2] := by
  rw [tour_star]
  simp [rotateTour]

-- The naive rotation keeps the old root at the seam.
example : (tour path).drop 2 ++ (tour path).take 2 ≠
    rotateTour (tour path) 3 := by
  have h1 : (tour path).drop 2 ++ (tour path).take 2 = [3, 2, 1, 1, 2] := by
    rw [tour_path]
    decide
  have h2 : rotateTour (tour path) 3 = [3, 2, 1, 2, 3] := by
    rw [tour_path]
    simp [rotateTour]
  rw [h1, h2]
  decide

example : (rotateTour (tour path) 3).consecutivePairs =
    [(3, 2), (2, 1), (1, 2), (2, 3)] := by
  rw [tour_path]
  decide

example : ((rotateTour (tour path) 3).consecutivePairs).Perm (arcTour path) :=
  perm_consecutivePairs_rotateTour (by rw [tour_path]; decide)
    (by rw [tour_path]; decide)

example : ettLink (tour linkA) 2 (tour linkB) 4 =
    [2, 1, 2, 4, 3, 4, 2] := by
  rw [tour_linkA, tour_linkB]
  decide

-- An absent vertex: the rotation is `l.tail ++ [x]` and does not start at `x`.
example : rotateTour [1, 2, 1] 3 = [2, 1, 3] := by
  decide

example : (rotateTour [1, 2, 1] 3).head? ≠ some 3 := by
  decide

-- Absent attach vertices: the link of two empty tours has length 3, not 0 + 0 + 1.
example : ettLink ([] : List Nat) 5 [] 6 = [5, 6, 5] := by
  decide

-- One-sided membership: `x` occurs in the first tour, `y` does not occur in the second.
example : ettLink [1, 2, 1] 2 [3, 4, 3] 5 = [2, 1, 2, 4, 3, 5, 2] := by
  decide

end Cslib.Algorithms.Lean.EulerTourTreeTests
