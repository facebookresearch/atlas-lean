/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import MathlibExt.GroupTheory.CoprimeActionDecomposition

/-! # Tests for the fixed-point and commutator decomposition -/

open MathlibExt.GroupTheory.CoprimeAction

private abbrev A := Multiplicative (ZMod 2)
private abbrev V := A → Multiplicative (ZMod 3)

-- The involution swaps the two cyclic factors of order three.
private local instance swapAction : MulDistribMulAction A V := arrowMulDistribMulAction

private abbrev C := FixedPoints.subgroup A V
private abbrev D := Subgroup.closure {x : V | ∃ (v : V) (a : A), v⁻¹ * (a • v) = x}

private theorem coprime_orders : Nat.Coprime (Nat.card A) (Nat.card V) := by
  rw [Nat.card_fun, Nat.card_congr (Multiplicative.toAdd (α := ZMod 2)),
    Nat.card_congr (Multiplicative.toAdd (α := ZMod 3)), Nat.card_zmod, Nat.card_zmod]
  decide

example (v : V) : ∃! p : C × D, (p.1 : V) * (p.2 : V) = v := by
  obtain ⟨e, he⟩ := fixedPoints_mulEquiv A V coprime_orders
  refine ⟨e.symm v, (he _ _).symm.trans (e.apply_symm_apply v), ?_⟩
  rintro ⟨c, d⟩ hcd
  exact e.injective ((he c d).trans (hcd.trans (e.apply_symm_apply v).symm))

-- A displacement fixed by the swap must be the identity.
example (v : V) (a : A) (hv : v⁻¹ * (a • v) ∈ C) : v⁻¹ * (a • v) = 1 := by
  obtain ⟨e, he⟩ := fixedPoints_mulEquiv A V coprime_orders
  let c : C := ⟨_, hv⟩
  let d : D := ⟨v⁻¹ * (a • v), Subgroup.subset_closure ⟨v, a, rfl⟩⟩
  have heq : e (c, 1) = e (1, d) := by rw [he, he]; simp [c, d]
  exact congrArg (fun p : C × D => (p.1 : V)) (e.injective heq)
