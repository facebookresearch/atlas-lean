/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Greedy.IdealCache
public import Mathlib.Data.Tree.Basic

@[expose] public section

namespace Cslib.Algorithms.Lean.VanEmdeBoasLayout

/-- A complete binary tree has every level full; height counts node levels. -/
def IsComplete {α : Type*} : BinaryTree α → Prop
  | .nil => True
  | .node _ l r => IsComplete l ∧ IsComplete r ∧ l.height = r.height

/-- Node occurrences in preorder, identified by root-to-node paths.
`false` takes a left edge and `true` a right edge; the root has path `[]`. -/
def nodePaths {α : Type*} : BinaryTree α → List (List Bool)
  | .nil => []
  | .node _ l r =>
      [] :: ((nodePaths l).map (false :: ·) ++ (nodePaths r).map (true :: ·))

/-- The first `d` levels of a tree, retaining the original node labels. -/
def topTree {α : Type*} : ℕ → BinaryTree α → BinaryTree α
  | 0, _ => .nil
  | _ + 1, .nil => .nil
  | d + 1, .node a l r => .node a (topTree d l) (topTree d r)

/-- Subtrees rooted at depth `d`, paired with their root paths, in left-to-right order. -/
def bottomTrees {α : Type*} : ℕ → BinaryTree α → List (List Bool × BinaryTree α)
  | 0, .nil => []
  | 0, t@(.node _ _ _) => [([], t)]
  | _ + 1, .nil => []
  | d + 1, .node _ l r =>
      (bottomTrees d l).map (fun b => (false :: b.1, b.2)) ++
        (bottomTrees d r).map (fun b => (true :: b.1, b.2))

/-- **Prokop's recursive van Emde Boas layout of a complete binary tree.**
For arbitrary node labels, construct a layout whose contiguous array positions contain
each node occurrence exactly once, represented by its root-to-node path. A height-one tree
is stored as its single root. For height `h ≥ 2`, cut at depth `d = ⌊h/2⌋`: the top tree
has exactly `d` levels, and there are exactly `2^d` bottom trees, each complete and of height
`h - d = ⌈h/2⌉`. Store the recursively laid-out top tree first, followed by the recursively
laid-out bottom trees in left-to-right order, translating their paths back into the original
tree. Here complete means all levels are full, and `BinaryTree.height` counts node levels.

Sources: Harald Prokop, *Cache-Oblivious Algorithms*, S.M. thesis, MIT (1999), §10.2,
`L(T) = L(T₀) ‖ L(T₁) ‖ ⋯ ‖ L(Tₖ)`; Michael A. Bender, Erik D. Demaine, and
Martín Farach-Colton, *Cache-Oblivious B-Trees*, SIAM Journal on Computing 35(2) (2005). -/
def_wanted vanEmdeBoasLayout (α : Type*) :
    { layout : BinaryTree α → Array (List Bool) //
      (∀ t : BinaryTree α, IsComplete t → (layout t).toList.Perm (nodePaths t)) ∧
      (∀ a : α, layout (.node a .nil .nil) = #[[]]) ∧
      (∀ t : BinaryTree α, IsComplete t → 2 ≤ t.height →
        let h := t.height
        let d := h / 2
        let bottoms := bottomTrees d t
        (topTree d t).height = d ∧
        IsComplete (topTree d t) ∧
        bottoms.length = 2 ^ d ∧
        h - d = (h + 1) / 2 ∧
        (∀ b ∈ bottoms, b.1.length = d ∧ IsComplete b.2 ∧ b.2.height = h - d) ∧
        (layout t).toList = (layout (topTree d t)).toList ++
          bottoms.flatMap (fun b => (layout b.2).toList.map (b.1 ++ ·))) }

end Cslib.Algorithms.Lean.VanEmdeBoasLayout
