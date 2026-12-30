/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.DilworthGluing
import Mathlib.Data.Int.Order.Basic

/-! # Tests for gluing modular lattices -/

open Order Relation ModularGlue

-- Glue the top of one two-element chain to the bottom of the other. The two outside
-- points remain distinct and are connected by a chain in only one direction.
example : ∃ (G : Type) (l : Lattice G), letI := l
    ∃ (a b : Bool ↪o G), IsModularLattice G ∧ a true = b false ∧ a false ≠ b true ∧
      TransGen (step a b) (a false) (b true) ∧ ¬TransGen (step a b) (b true) (a false) := by
  let _ : Unique ↥(PFilter.principal true) :=
    ⟨⟨⟨true, PFilter.mem_principal.mpr le_rfl⟩⟩,
      fun t ↦ Subtype.ext (le_antisymm le_top (PFilter.mem_principal.mp t.property))⟩
  let _ : Unique ↥(Ideal.principal false) :=
    ⟨⟨⟨false, Ideal.mem_principal.mpr le_rfl⟩⟩,
      fun t ↦ Subtype.ext (le_antisymm (Ideal.mem_principal.mp t.property) bot_le)⟩
  let h : PFilter.principal true ≃o Ideal.principal false := OrderIso.ofUnique _ _
  obtain ⟨G, l, a, b, _, overlap, chain, modular⟩ := glue h
  let _ := l
  have mid : a true = b false := by
    let t : PFilter.principal true := ⟨true, PFilter.mem_principal.mpr le_rfl⟩
    exact (overlap _ _).mpr ⟨t, rfl, le_antisymm (Ideal.mem_principal.mp (h t).property) bot_le⟩
  have edge : a false < b true :=
    (a.lt_iff_lt.mpr (by decide : false < true)).trans_le (mid.le.trans (b.monotone bot_le))
  exact ⟨G, l, a, b, modular, mid, edge.ne, (chain _ _).mp edge.le,
    fun p ↦ edge.not_ge ((chain _ _).mpr p)⟩

-- The full filter and ideal of the integers have no least and greatest element,
-- respectively. Identifying them pointwise leaves only one copy.
example : ∃ (G : Type) (l : Lattice G), letI := l
    ∃ (a b : ℤ ↪o G), IsModularLattice G ∧ Function.Surjective a ∧
      ∀ x y, a x = b y ↔ x = y := by
  let h : (⟨⊤⟩ : PFilter ℤ) ≃o (⊤ : Ideal ℤ) := OrderIso.refl _
  obtain ⟨G, l, a, b, cv, overlap, _, modular⟩ := glue h
  have eq (x : ℤ) : a x = b x := (overlap _ _).mpr ⟨⟨x, Set.mem_univ _⟩, rfl, rfl⟩
  refine ⟨G, l, a, b, modular, ?_, ?_⟩
  · intro x
    rcases cv x with hx | ⟨y, rfl⟩
    · exact hx
    · exact ⟨y, eq y⟩
  · intro x y
    rw [← eq y, a.injective.eq_iff]
