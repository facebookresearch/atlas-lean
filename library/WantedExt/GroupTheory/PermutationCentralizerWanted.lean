/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SemidirectProduct

/-! # The structure of permutation centralizers -/

namespace Equiv.Perm

/-- **Structure of a permutation centralizer by cycle length.** Let $g$ be a permutation of a
finite set $X$ with $n$ elements. If $a_j$ counts its cycles of length $j$, including one
$1$-cycle for each fixed point, then the centralizer of $g$ is isomorphic to
$\prod_{j:\,a_j>0}((\mathbb Z/j\mathbb Z)^{a_j}\rtimes S_{a_j})$.
In the $j$th factor, $\sigma$ acts on a tuple $r$ of rotations by
$(\sigma\cdot r)_i = r_{\sigma^{-1}(i)}$. The outer product has componentwise multiplication;
when $X$ is empty it is the trivial group.

Source: [R. M. Adin, P. Hegedüs and Y. Roichman, *Higher Lie characters and cyclic descent
extension on conjugacy classes* (§1.2.1, Definition 1.6, p. 1559)][adin2023higherlie]. -/
public theorem_wanted centralizer_mulEquiv_cycleWreathProducts {α : Type*} [Fintype α]
    [DecidableEq α] (g : Perm α) :
    let μ := g.partition.parts
    Nonempty (Subgroup.centralizer ({g} : Set (Perm α)) ≃*
      ((j : μ.toFinset) →
        (Fin (μ.count j.val) → Multiplicative (ZMod j.val)) ⋊[mulAutArrow]
          Perm (Fin (μ.count j.val))))

end Equiv.Perm
