/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.InformationTheory.HEDSchema
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-! # HED taxonomy schema examples -/

open InformationTheory.HED

/-- `Fin n` is finite, witnessed by the identity equivalence. -/
private instance finiteFin (n : ℕ) : Finite (Fin n) := Finite.intro (Equiv.refl _)

/-- A three-node tree: the root `0` specializes to `1` and `2`. -/
private def treeData : TaxonomyData (Fin 3) (Fin 1) where
  edge p c := p = 0 ∧ c ≠ 0
  root := 0
  shortName := ![ "Event", "Agent", "Action" ]
  attributes _ := ∅
  unit _ := 0

private theorem treeData_transGen {a b : Fin 3} (h : Relation.TransGen treeData.edge a b) :
    a = 0 ∧ b ≠ 0 := by
  induction h with
  | single h => exact h
  | tail _ hbc ih => exact ⟨ih.1, hbc.2⟩

/-- The three-node tree is a standard HED tree schema. -/
example : formalHEDTaxonomySchema (Fin 3) (Fin 1) true :=
  ⟨treeData, fun v h => (treeData_transGen h).2 (treeData_transGen h).1,
    fun _ h => h.2 rfl,
    fun v => by
      by_cases hv : v = 0
      · subst hv; exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨rfl, hv⟩,
    by show Function.Injective ![ "Event", "Agent", "Action" ]; decide,
    fun _ v hv => ⟨0, ⟨rfl, hv⟩, fun _ hp => hp.1⟩⟩

/-- A two-node cycle: each node specializes to the other. -/
private def cycleData : TaxonomyData (Fin 2) (Fin 1) where
  edge p c := p ≠ c
  root := 0
  shortName := ![ "Event", "Agent" ]
  attributes _ := ∅
  unit _ := 0

/-- The two-node cycle is not a HED taxonomy schema: it has a nonempty directed cycle. -/
example : ¬ ∃ S : formalHEDTaxonomySchema (Fin 2) (Fin 1) false, S.val = cycleData := by
  rintro ⟨⟨S, hS⟩, rfl⟩
  have h01 : cycleData.edge 0 1 := show (0 : Fin 2) ≠ 1 by decide
  have h10 : cycleData.edge 1 0 := show (1 : Fin 2) ≠ 0 by decide
  exact hS.1 0 (.tail (.single h01) h10)
