/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Covering space actions

An action of a group `G` by homeomorphisms on a topological space `Y` is a covering space action,
in Hatcher's terminology, if every point of `Y` has an open neighbourhood whose translates by
distinct elements of `G` are pairwise disjoint.

Mathlib's `ProperlyDiscontinuousSMul` is a different notion, stated with compact sets. Mathlib's
`IsQuotientCoveringMap` asks the same disjointness, with any neighbourhood, of a map together
with a group action, among other conditions on the map.

## Main definitions

* `MulAction.IsCoveringSpaceAction`: covering space actions.

## References

* [A. Hatcher, *Algebraic Topology* (§1.3, pp. 71–72)][hatcher2022online]
-/

@[expose] public section

namespace MulAction

/-- **Covering space action.** Let a group $G$ act on a topological space $Y$ by homeomorphisms:
each $g \in G$ acts by the continuous map $y \mapsto g \cdot y$ (`ContinuousConstSMul`), which is
a homeomorphism with inverse $y \mapsto g^{-1} \cdot y$. The action is a covering space action if
each $y \in Y$ has an open neighbourhood $U$ such that $gU$ and $hU$ are disjoint whenever
$g, h \in G$ are distinct. Here $gU = \{g \cdot u : u \in U\}$. That $G$ acts by homeomorphisms
is the source's hypothesis; the condition does not use it, so it is named `_hcont`.

Source: [A. Hatcher, *Algebraic Topology* (§1.3, pp. 71–72)][hatcher2022online]: actions of a
group by homeomorphisms on p. 71; condition $(*)$ on p. 72, "Each y ∈ Y has a neighborhood U such
that all the images g(U) for varying g ∈ G are disjoint", and the name covering space action for
an action satisfying it, after Proposition 1.40 on p. 72. The source's neighbourhood need not be
open; that an open one may be taken, the interior of any such neighbourhood, is derived here. -/
def IsCoveringSpaceAction (G Y : Type*) [Group G] [TopologicalSpace Y] [MulAction G Y]
    [_hcont : ContinuousConstSMul G Y] : Prop :=
  ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
    Pairwise fun g h : G ↦ Disjoint ((g • ·) '' U) ((h • ·) '' U)

end MulAction
