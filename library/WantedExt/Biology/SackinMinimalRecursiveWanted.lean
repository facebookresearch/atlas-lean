/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.SackinIndex
public import Mathlib.Data.Nat.Log

/-!
# Recursive characterization of Sackin-minimal binary trees: wanted statement

A binary rooted tree `T` with `n ≥ 2` leaves splits at its root into two maximal pending
subtrees `T_a` and `T_b`, with `n_a ≥ n_b` leaves. Put `k = ⌈log₂ n⌉`. Among binary trees with
`n` leaves, `T` minimizes the Sackin index exactly when the Sackin indices of `T_a` and `T_b`
are minimal among binary trees with `n_a` and `n_b` leaves and
`n_a - n_b ≤ min (n - 2^(k-1)) (2^k - n)`. This file states that result as a wanted statement,
for main's rooted trees and Sackin index.

## Main statements

* `sackinIndex_minimal_iff_pending_subtrees`: the wanted statement.

## Implementation notes

* Binary means that every vertex has at most two children, as in
  `Domains.Biology.Phylogenetics.SackinMinimum`, since `RootedTreeRep` has no unary vertices.
* The pending subtree `T_a` at a child `a` of the root is not built as a tree: it is given inside
  `T` by its leaves, the leaves `x` of `T` below `a`, those with `dist a x + 1 = depth T x`, whose
  depth in `T_a` is their depth in `T` minus one. Its number of leaves is `n_a`, its Sackin index is
  the sum of these depths, and its minimality is its comparison with every binary tree with
  `n_a` leaves.

## References

* [M. Fischer, *Extremal values of the Sackin tree balance index*][fischer2020sackin]
-/

public section

namespace WantedExt.Biology.SackinMinimalRecursiveWanted

open WantedExt.Biology.SackinIndexWanted

/-- **Recursive characterization of Sackin-minimal binary trees (wanted).** For a binary rooted
tree `T` whose number `n` of leaves is at least `2`, write `a` and `b` for the two children of
the root and `T_a`, `T_b` for the maximal pending subtrees rooted there, given by the leaves of
`T` below `a` and below `b`, with `n_a ≥ n_b` leaves, and put `k = ⌈log₂ n⌉`. Among binary
trees with `n` leaves, `T` minimizes the Sackin index exactly when the Sackin index of `T_a` is
minimal among binary trees with `n_a` leaves, that of `T_b` is minimal among binary trees with
`n_b` leaves, and `n_a - n_b ≤ min (n - 2^(k-1)) (2^k - n)`. Here the Sackin index of `T_a` is
the sum, over the leaves `x` of `T` below `a`, of the depth of `x` below `a`, which is its depth
in `T` minus one.

Source: [M. Fischer, *Extremal values of the Sackin tree balance index* (§3.1.2, Corollary 2,
p. 16)][fischer2020sackin]. -/
theorem_wanted sackinIndex_minimal_iff_pending_subtrees (T : RootedTreeRep)
    (hT : ∀ v, (children T.graph T.root v).card ≤ 2) (hn : 2 ≤ (leaves T).card)
    (a b : Fin T.vertexCount) (ha : a ∈ children T.graph T.root T.root)
    (hb : b ∈ children T.graph T.root T.root) (hab : a ≠ b) :
    let n := (leaves T).card
    let La := (leaves T).filter fun x => T.graph.dist a x + 1 = depth T x
    let Lb := (leaves T).filter fun x => T.graph.dist b x + 1 = depth T x
    let k := Nat.clog 2 n
    Lb.card ≤ La.card →
      ((∀ U : RootedTreeRep, (leaves U).card = n → (∀ v, (children U.graph U.root v).card ≤ 2) →
          sackinIndex.1 (Quotient.mk rootedTreeSetoid T) ≤
            sackinIndex.1 (Quotient.mk rootedTreeSetoid U)) ↔
        (∀ U : RootedTreeRep, (leaves U).card = La.card →
            (∀ v, (children U.graph U.root v).card ≤ 2) →
            ∑ x ∈ La, (depth T x - 1) ≤ sackinIndex.1 (Quotient.mk rootedTreeSetoid U)) ∧
          (∀ U : RootedTreeRep, (leaves U).card = Lb.card →
            (∀ v, (children U.graph U.root v).card ≤ 2) →
            ∑ x ∈ Lb, (depth T x - 1) ≤ sackinIndex.1 (Quotient.mk rootedTreeSetoid U)) ∧
          La.card - Lb.card ≤ min (n - 2 ^ (k - 1)) (2 ^ k - n))

end WantedExt.Biology.SackinMinimalRecursiveWanted
