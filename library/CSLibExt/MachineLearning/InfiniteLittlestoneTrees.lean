/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.MachineLearning.PACLearning.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.List.TakeDrop

/-! # Infinite Littlestone trees -/

@[expose] public section

namespace Cslib.MachineLearning.Littlestone

open Cslib.MachineLearning.PACLearning

/-- A depth-`d` binary tree whose every path of length at most `d` is realized by a concept
in `H`. Nodes are indexed by binary words shorter than `d`. -/
def IsLittlestoneTree {X : Type*} (H : ConceptClass X Bool) (d : ℕ∞)
    (x : {u : List Bool // (u.length : ℕ∞) < d} → X) : Prop :=
  ∀ (y : List Bool) (hy : (y.length : ℕ∞) ≤ d), ∃ h ∈ H, ∀ i : Fin y.length,
    h (x ⟨y.take i.val, by
      rw [List.length_take_of_le (Nat.le_of_lt i.isLt)]
      exact lt_of_lt_of_le (by exact_mod_cast i.isLt) hy⟩) = y[i.val]

/-- The class `H` admits a Littlestone tree of depth `d`, including `d = ⊤`. -/
def HasLittlestoneTree {X : Type*} (H : ConceptClass X Bool) (d : ℕ∞) : Prop :=
  ∃ x, IsLittlestoneTree H d x

/-- The supremum, in the extended natural numbers, of the finite Littlestone tree depths. -/
noncomputable def littlestoneDimension {X : Type*} (H : ConceptClass X Bool) : ℕ∞ :=
  sSup {d : ℕ∞ | ∃ n : ℕ, d = (n : ℕ∞) ∧ HasLittlestoneTree H n}

/-- **Infinite Littlestone trees.** The class `H` admits an infinite Littlestone tree: the
depth-`⊤` case of `HasLittlestoneTree`. One labelling of the nodes of an infinite complete binary
tree, indexed by all finite binary words, realizes every finite binary path `y` by a concept
`h ∈ H`: at position `i`, `h` assigns the label `y[i]` to the node indexed by the preceding
prefix `y.take i`. The realizing concept may depend on the finite path; no concept realizing an
entire infinite branch is required. No finiteness or measurability assumptions are imposed.

This is Definition 1.7 of O. Bousquet, S. Hanneke, S. Moran, R. van Handel and
A. Yehudayoff, *A Theory of Universal Learning*, STOC (2021), arXiv:2011.04483. -/
def hasInfiniteLittlestoneTree {X : Type*} (H : ConceptClass X Bool) : Prop :=
  HasLittlestoneTree H ⊤

end Cslib.MachineLearning.Littlestone
