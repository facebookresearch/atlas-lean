/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.MedianAndIrredundant
import MathlibExt.Order.ForbiddenSublattices

/-!
# Tests for the median identity and irredundant join decompositions
-/

open MathlibExt.Order MathlibExt.Order.ForbiddenSublattices

-- The median identity fails on the pentagon.
example : ¬ ∀ x y z : N₅, x ⊓ y ⊔ y ⊓ z ⊔ z ⊓ x = (x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x) := by
  intro h
  have he := (distrib_iff_median_identity N₅).mpr h .b .a .c
  revert he
  decide

variable {L : Type*} [DistribLattice L]

example (x y z : L) : x ⊓ y ⊔ y ⊓ z ⊔ z ⊓ x = (x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x) :=
  (distrib_iff_median_identity L).mp inf_sup_left x y z

variable [OrderBot L] [Finite L]

-- The empty join is allowed, even in a one-element lattice.
example (s : Finset L) (hs : s.sup id = ⊥) (hi : ∀ p ∈ s, SupIrred p)
    (hm : ∀ t ⊂ s, t.sup id ≠ ⊥) : s = ∅ :=
  (existsUnique_irredundant_supIrred_decomposition (⊥ : L)).unique ⟨hs, hi, hm⟩ (by simp)

-- A join-irreducible element has just its singleton as an irredundant decomposition.
example {p : L} (hp : SupIrred p) (s : Finset L) (hs : s.sup id = p)
    (hi : ∀ q ∈ s, SupIrred q) (hm : ∀ t ⊂ s, t.sup id ≠ p) : s = {p} := by
  refine (existsUnique_irredundant_supIrred_decomposition p).unique ⟨hs, hi, hm⟩
    ⟨by simp, by simpa using hp, ?_⟩
  intro t ht he
  obtain ⟨q, hq, heq⟩ := hp.finset_sup_eq he
  exact ht.2 (Finset.singleton_subset_iff.mpr (heq ▸ hq))
