/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.IncidenceAlgebra.AtomsDistributive
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

open Finset IncidenceAlgebra MathlibExt.Order.IncidenceAlgebra.Lattice

namespace MathlibExtTest.Order.IncidenceAlgebra.AtomsDistributive

/-- In the three-element chain the middle element prevents the top from being an atom. -/
example : mu ℤ (⊥ : Fin 3) ⊤ = 0 := by
  classical
  apply mu_bot_top_eq_zero_of_not_join_atoms
  intro h
  obtain ⟨a, ha, hat⟩ := Finset.sup_eq_top_iff.mp h
  change a = ⊤ at hat
  subst a
  exact (by decide : (1 : Fin 3) ≠ ⊥) ((mem_filter.mp ha).2.2 1 (by decide))

variable {L : Type*} [DistribLattice L] [LocallyFiniteOrder L] [DecidableEq L]

/-- The only atom of a two-element interval is its top. -/
example {x y : L} (h : x ⋖ y) : mu ℤ x y = -1 := by
  classical
  let : Fact (x ≤ y) := ⟨h.le⟩
  have ends (a : Set.Icc x y) : a = ⊥ ∨ a = ⊤ :=
    (h.eq_or_eq a.2.1 a.2.2).imp Subtype.ext Subtype.ext
  have atoms : univ.filter (IsAtom (α := Set.Icc x y)) = {⊤} := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun ha => (ends a).resolve_left ha.ne_bot, ?_⟩
    rintro rfl
    exact ⟨fun e => h.lt.ne' (congrArg Subtype.val e), fun b hb => (ends b).resolve_right hb.ne⟩
  rw [mu_of_finite_distributive_lattice ℤ h.le]
  simp [atoms]

/-- The interval with equal endpoints contributes the empty join. -/
example (x : L) : mu ℤ x x = 1 := by
  classical
  let : Fact (x ≤ x) := ⟨le_rfl⟩
  have bot (a : Set.Icc x x) : a = ⊥ := Subtype.ext (le_antisymm a.2.2 a.2.1)
  have atoms : univ.filter (IsAtom (α := Set.Icc x x)) = ∅ :=
    filter_eq_empty_iff.mpr fun a _ ha => ha.ne_bot (bot a)
  rw [mu_of_finite_distributive_lattice ℤ (le_refl x)]
  simp only [atoms, sup_empty, bot ⊤, ↓reduceIte, card_empty, pow_zero]

end MathlibExtTest.Order.IncidenceAlgebra.AtomsDistributive
