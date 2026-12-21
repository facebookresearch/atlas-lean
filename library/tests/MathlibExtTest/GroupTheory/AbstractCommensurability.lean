/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AbstractCommensurability
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Regression tests for abstract commensurability -/

open MetaMathlibExt

private abbrev C₂ := Multiplicative (ZMod 2)
private abbrev C₃ := Multiplicative (ZMod 3)

-- The groups have different orders. Their trivial subgroups are isomorphic and have index 2 and 3.
private theorem cyclic_commensurable : GroupCommensurable C₂ C₃ := by
  have h2 : (⊥ : Subgroup C₂).index = 2 := by
    rw [Subgroup.index_bot, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have h3 : (⊥ : Subgroup C₃).index = 3 := by
    rw [Subgroup.index_bot, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  let _ : (⊥ : Subgroup C₂).FiniteIndex := Subgroup.finiteIndex_iff.mpr (by rw [h2]; decide)
  let _ : (⊥ : Subgroup C₃).FiniteIndex := Subgroup.finiteIndex_iff.mpr (by rw [h3]; decide)
  exact groupCommensurable_of_finiteIndex (A := (⊥ : Subgroup C₂)) (B := (⊥ : Subgroup C₃))
    MulEquiv.ofUnique

-- Independently witness the weak relation using the whole groups as finite normal kernels.
example : GroupWeaklyCommensurable C₂ C₃ := by
  let A : Subgroup C₂ := ⊤
  let B : Subgroup C₃ := ⊤
  let _ := QuotientGroup.subsingleton_quotient_top (G := A)
  let _ := QuotientGroup.subsingleton_quotient_top (G := B)
  let _ : Unique (A ⧸ (⊤ : Subgroup A)) := uniqueOfSubsingleton 1
  let _ : Unique (B ⧸ (⊤ : Subgroup B)) := uniqueOfSubsingleton 1
  exact groupWeaklyCommensurable_of_finiteIndex (N := (⊤ : Subgroup A)) (M := (⊤ : Subgroup B))
    MulEquiv.ofUnique

-- Client: pass from the ordinary relation to the weak one using trivial kernels instead.
example : GroupWeaklyCommensurable C₂ C₃ := cyclic_commensurable.weaklyCommensurable
