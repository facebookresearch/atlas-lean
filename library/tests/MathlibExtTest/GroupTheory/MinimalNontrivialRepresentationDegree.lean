/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MinimalNontrivialRepresentationDegree

/-!
# Tests for the minimal nontrivial representation degree

A nontrivial representation is nonzero, so the minimal nontrivial degree is positive, and
every finite group of order at least two is `1`-quasirandom. The order-two group exercises
the hypothesis `2 ≤ |G|`.
-/

namespace MathlibExtTest.GroupTheory.MinimalNontrivialRepresentationDegree

open MathlibExt.GroupTheory.MinimalNontrivialRepresentationDegreeWanted

private theorem one_le_degree {G : Type} [Group G] [Finite G] (hG : 2 ≤ Nat.card G) :
    1 ≤ (minimalNontrivialRepresentationDegree G hG).1 := by
  obtain ⟨V, hV, hdim⟩ := (minimalNontrivialRepresentationDegree G hG).2.1
  rw [← hdim, Nat.one_le_iff_ne_zero]
  intro h0
  apply hV
  have : Subsingleton V := Module.finrank_zero_iff.1 h0
  exact ⟨fun g => LinearMap.ext fun v => Subsingleton.elim _ _⟩

example {G : Type} [Group G] [Finite G] (hG : 2 ≤ Nat.card G) : IsQuasirandom G 1 :=
  ((minimalNontrivialRepresentationDegree G hG).2.2.2.2 1 le_rfl).2
    (by exact_mod_cast one_le_degree hG)

example : 1 ≤ (minimalNontrivialRepresentationDegree (Multiplicative (ZMod 2))
    (by simp [Nat.card_eq_fintype_card])).1 :=
  one_le_degree _

end MathlibExtTest.GroupTheory.MinimalNontrivialRepresentationDegree
