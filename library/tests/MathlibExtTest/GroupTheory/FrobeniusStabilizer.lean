/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FrobeniusStabilizer

/-!
# Tests for the Frobenius action on cosets

Every point stabilizer gives another Frobenius action on its cosets. The stabilizer cannot be
normal. A normal subgroup disjoint from it acts freely on the original set.
-/

open MulAction

variable {G X : Type*} [Group G] [MulAction G X] (h : IsFrobenius G X) (x : X)

include h

example : IsFrobenius G (G ⧸ stabilizer G x) := by
  obtain ⟨-, fwd, rev⟩ := isFrobenius_iff_exists_complement G
  exact (rev _ (fwd X h x)).1

example : ¬(stabilizer G x).Normal := by
  intro hn
  have he := h.normalizer_stabilizer x
  rw [Subgroup.normalizer_eq_top] at he
  exact (isFrobenius_iff_exists_complement G).2.1 X h x |>.2.1 he.symm

example (L : Subgroup G) [L.Normal] (hL : L ⊓ stabilizer G x = ⊥) (l : L) (y : X)
    (hy : l • y = y) : l = 1 := by
  rcases h.subset_kernel_of_disjoint_stabilizer x L hL l.2 with h1 | hfree
  · exact Subtype.ext h1
  · exact (hfree y hy).elim

-- The left regular action has trivial stabilizers, so transitivity alone does not suffice.
omit h in
example (K : Type*) [Group K] : ¬IsFrobenius K K := by
  intro hf
  exact hf.2.2.1 1 (by ext g; simp)
