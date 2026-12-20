/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.BetaSplittingTree
import Mathlib.Probability.Distributions.Beta
import Mathlib.Tactic.NormNum

/-! # Tests for the organizing map of the Beta-splitting model, ranked trees and subtree sizes -/

open Domains.Biology.Phylogenetics.BetaSplittingTree

namespace DomainsTest.Biology.Phylogenetics.BetaSplittingTree

-- Halving splits, with every `u_i = 1/4`: steps 2 and 3 both split the leftmost leaf. At step 3,
-- `1/4` is the endpoint shared by the two leaves below node 2, and the tie goes to the left one.
example : organize (fun _ => 1 / 4) (fun _ => 1 / 2) 3 =
    .node 1 (.node 2 (.node 3 .nil .nil) .nil) .nil := by
  norm_num [organize, splitLeafAt]

-- A point to the right of the first split point makes node 2 the right child of the root.
example : organize (fun _ => 3 / 4) (fun _ => 1 / 2) 2 = .node 1 .nil (.node 2 .nil .nil) := by
  norm_num [organize, splitLeafAt]

-- The split point of node 1 is `b_1`: with `b_1 = 1/10`, the point `1/2` lies in the right leaf
-- `[1/10, 1]`, whose own split point is `1/10 + (9/10) b_2 = 11/20 > 1/2` for `b_2 = 1/2`.
example : organize (fun _ => 1 / 2) (fun i => if i = 1 then 1 / 10 else 1 / 2) 3 =
    .node 1 .nil (.node 2 (.node 3 .nil .nil) .nil) := by
  norm_num [organize, splitLeafAt]

-- A point beyond `1` is not in any interval; the descent then goes right at every node.
example : organize (fun _ => 2) (fun _ => 1 / 2) 2 = .node 1 .nil (.node 2 .nil .nil) := by
  norm_num [organize, splitLeafAt]

-- `u_1` is never used: the first step splits the root whatever it is.
example (u b : ℕ → ℝ) : organize u b 1 = .node 1 .nil .nil := by
  simp [organize, splitLeafAt]

-- Counts after five steps, for arbitrary sequences.
example (u b : ℕ → ℝ) : (organize u b 5).numNodes = 5 ∧ (organize u b 5).numLeaves = 6 :=
  ⟨numNodes_organize u b 5, numLeaves_organize u b 5⟩

-- The leaves of the first tree above carry `[0, 1/8]`, `[1/8, 1/4]`, `[1/4, 1/2]` and `[1/2, 1]`,
-- from left to right.
example : leafIntervals (fun _ => 1 / 2) (.node 1 (.node 2 (.node 3 .nil .nil) .nil) .nil) 0 1 =
    [(0, 1 / 8), (1 / 8, 1 / 4), (1 / 4, 1 / 2), (1 / 2, 1)] := by
  norm_num [leafIntervals]

-- Splitting with `u = 3/4` cuts the right leaf `[1/2, 1]`, which contains `3/4`, in halves.
example : leafIntervals (fun _ => 1 / 2)
    (splitLeafAt (fun _ => 1 / 2) (3 / 4) 2 (.node 1 .nil .nil) 0 1) 0 1 =
    [(0, 1 / 2), (1 / 2, 3 / 4), (3 / 4, 1)] := by
  norm_num [splitLeafAt, leafIntervals]

-- A ranked tree with four leaves, whose root has internal nodes on both sides.
example : IsRanked (.node 1 (.node 3 .nil .nil) (.node 2 .nil .nil)) := by
  refine ⟨by decide, ?_⟩
  simp [Cslib.Algorithms.Lean.CartesianTree.HeapOrdered, Cslib.Algorithms.Lean.BinarySearchTree.All]

-- A child labelled below its parent is not ranked, although its labels are `1, 2`.
example : ¬ IsRanked (.node 2 (.node 1 .nil .nil) .nil) := by
  rintro ⟨-, h⟩
  simp [Cslib.Algorithms.Lean.CartesianTree.HeapOrdered,
    Cslib.Algorithms.Lean.BinarySearchTree.All] at h

-- Labels that skip a rank are not a ranking, although they increase.
example : ¬ IsRanked (.node 1 .nil (.node 3 .nil .nil)) := by
  rintro ⟨h, -⟩
  exact absurd h (by decide)

-- A repeated label is min-heap ordered but not a ranking.
example : Cslib.Algorithms.Lean.CartesianTree.HeapOrdered (.node 1 (.node 1 .nil .nil) .nil) ∧
    ¬ IsRanked (.node 1 (.node 1 .nil .nil) .nil) := by
  refine ⟨by simp [Cslib.Algorithms.Lean.CartesianTree.HeapOrdered,
    Cslib.Algorithms.Lean.BinarySearchTree.All], ?_⟩
  rintro ⟨h, -⟩
  exact absurd h (by decide)

-- The pairs `(n^L, n^R)` of a four-leaf tree, in preorder; a cherry gives `(0, 0)`.
example : subtreeSizes (.node 1 (.node 2 .nil .nil) (.node 3 .nil (.node 4 .nil .nil)) :
    BinaryTree ℕ) = [(1, 2), (0, 0), (0, 1), (0, 0)] := by
  decide

-- The same pairs for the unlabelled shape.
example : subtreeSizes ((.node 1 (.node 2 .nil .nil) .nil : BinaryTree ℕ).map fun _ => ()) =
    [(1, 0), (0, 0)] := by
  rw [subtreeSizes_map]
  decide

-- With `α = β = 0`, the ranked tree whose node 2 is the left child of the root gets the product
-- `B(2, 1) / B(1, 1) · B(1, 1) / B(1, 1) = 1/2`.
example : ((subtreeSizes (.node 1 (.node 2 .nil .nil) .nil : BinaryTree ℕ)).map fun p =>
    ProbabilityTheory.beta (p.1 + 0 + 1) (p.2 + 0 + 1) /
      ProbabilityTheory.beta (0 + 1) (0 + 1)).prod = 1 / 2 := by
  have h3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]
    norm_num
  norm_num [subtreeSizes, ProbabilityTheory.beta, Real.Gamma_two, h3]

end DomainsTest.Biology.Phylogenetics.BetaSplittingTree
