/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.InformationTheory.HEDSchema
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Chain
import Mathlib.SetTheory.Cardinal.Finite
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

/-- The three-node tree as a standard HED tree schema. -/
private def treeSchema : formalHEDTaxonomySchema (Fin 3) (Fin 1) true :=
  ⟨treeData, fun v h => (treeData_transGen h).2 (treeData_transGen h).1,
    fun _ h => h.2 rfl,
    fun v => by
      by_cases hv : v = 0
      · subst hv; exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨rfl, hv⟩,
    by show Function.Injective ![ "Event", "Agent", "Action" ]; decide,
    fun _ v hv => ⟨0, ⟨rfl, hv⟩, fun _ hp => hp.1⟩⟩

/-- In the three-node tree, the canonical long-form path of `Agent` is `Event/Agent`: every root
path ending at node `1` is `[0, 1]`. -/
example (π : List (Fin 3)) (h : π.head? = some treeSchema.1.root ∧ π.IsChain treeSchema.1.edge ∧
    π.Nodup ∧ π.getLast? = some 1) : π = [0, 1] := by
  have h01 : ([0, 1] : List (Fin 3)).head? = some treeSchema.1.root ∧
      ([0, 1] : List (Fin 3)).IsChain treeSchema.1.edge ∧ ([0, 1] : List (Fin 3)).Nodup ∧
      ([0, 1] : List (Fin 3)).getLast? = some 1 :=
    ⟨rfl, List.isChain_pair.2 ⟨rfl, by decide⟩, by decide, rfl⟩
  exact ((exists_unique_canonicalPath treeSchema).1 1).unique h h01

/-- Taking terminal nodes, the root paths of the three-node tree are in bijection with its three
nodes. -/
example : Nat.card {π : List (Fin 3) // π.head? = some treeSchema.1.root ∧
    π.IsChain treeSchema.1.edge ∧ π.Nodup} = 3 := by
  obtain ⟨e, -⟩ := (exists_unique_canonicalPath treeSchema).2
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A diamond: the root `0` specializes to `1` and `2`, and both specialize to `3`. -/
private def diamondData : TaxonomyData (Fin 4) (Fin 1) where
  edge p c := (p = 0 ∧ (c = 1 ∨ c = 2)) ∨ ((p = 1 ∨ p = 2) ∧ c = 3)
  root := 0
  shortName := ![ "Event", "Agent", "Action", "Item" ]
  attributes _ := ∅
  unit _ := 0

/-- Without unique parents the canonical path fails to be unique: in the diamond, node `3` ends
the two distinct root paths `[0, 1, 3]` and `[0, 2, 3]`. -/
example : ∃ π₁ π₂ : List (Fin 4), π₁ ≠ π₂ ∧
    (∀ π ∈ [π₁, π₂], π.head? = some diamondData.root ∧ π.IsChain diamondData.edge ∧ π.Nodup ∧
      π.getLast? = some 3) := by
  refine ⟨[0, 1, 3], [0, 2, 3], by decide, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨⟨rfl, ?_, by decide, rfl⟩, ⟨rfl, ?_, by decide, rfl⟩⟩ <;>
    simp [List.isChain_cons_cons, diamondData]
