/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Unrooted subtree prune and regraft

`UnrootedBinaryTree.IsSPRStep` relates two trees on the same taxa by one unrooted SPR move,
up to label-preserving isomorphism.
-/

@[expose] public section

namespace MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.UnrootedBinaryTree

/-- `T'` is obtained from `T` by one unrooted subtree prune and regraft (SPR) move if `T'`
is label-preservingly isomorphic to a tree obtained as follows. Cut an edge `uv` of `T`,
subdivide an edge `ab` in the component of `u` with a fresh vertex, and join that vertex to `v`.
Then suppress `u` by deleting it and joining its two neighbors. The surviving leaves keep their
labels. Either endpoint of the cut edge can serve as `u`, but a leaf `u` leaves no edge to
subdivide. The fresh vertex is `none` in `Option T.V`, and the original vertices are `some z`. -/
def IsSPRStep {X : Type} (T T' : UnrootedBinaryTree X) : Prop :=
  ∃ u v a b : T.V, T.G.Adj u v ∧
    let cut := T.G.deleteEdges {s(u, v)}
    cut.Adj a b ∧ cut.Reachable u a ∧
      let regrafted := (cut.deleteEdges {s(a, b)}).map Function.Embedding.some ⊔
        SimpleGraph.fromEdgeSet {s(some a, none), s(some b, none), s(some v, none)}
      ∃ c d : Option T.V, c ≠ d ∧ regrafted.neighborSet (some u) = {c, d} ∧
        ∃ (S : UnrootedBinaryTree X) (e : S.V ≃ {z : Option T.V // z ≠ some u}),
          S.G = ((regrafted ⊔ SimpleGraph.edge c d).induce {z | z ≠ some u}).comap e ∧
          (∀ x, (e (S.label x)).val = some (T.label x : T.V)) ∧ T'.Iso S

end MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.UnrootedBinaryTree
