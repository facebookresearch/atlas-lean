/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.ZFWellOrdering
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.ZFC.Basic

/-! # Tests for the well-ordering sentence -/

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

section Sets

local instance instSetMembership : Language.graph.Structure ZFSet where
  RelMap | .adj => fun v ↦ v 0 ∈ v 1

private theorem mem_iff (x y : ZFSet) : Structure.RelMap Language.adj ![x, y] ↔ x ∈ y :=
  Iff.rfl

private theorem pair_iff (p a b : ZFSet) :
    (∀ z, z ∈ p ↔ z = a ∨ z = b) ↔ p = ({a, b} : ZFSet) := by
  simp only [ZFSet.ext_iff, ZFSet.mem_pair]

private theorem orderedPair_eq (a b : ZFSet) : ({{a, a}, {a, b}} : ZFSet) = ZFSet.pair a b := by
  have h : ({a, a} : ZFSet) = {a} := by ext; simp
  rw [h]
  rfl

-- Restrict an ambient well-order to X, using separation to build its graph as a set.
example : ZFSet ⊨ wellOrderingPrinciple := by
  rw [realize_wellOrderingPrinciple]
  simp only [mem_iff, pair_iff, exists_eq_left, exists_eq_right, orderedPair_eq]
  intro X
  let R := ZFSet.pairSep (fun a b ↦ embeddingToCardinal a ≤ embeddingToCardinal b) X X
  have edge (a b : ZFSet) (ha : a ∈ X) (hb : b ∈ X) :
      ZFSet.pair a b ∈ R ↔ embeddingToCardinal a ≤ embeddingToCardinal b := by
    simp [R, ha, hb]
  refine ⟨R, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨a, ha, b, hb, h, -⟩ := ZFSet.mem_pairSep.mp hp
    exact ⟨a, ha, b, hb, h⟩
  · intro a b ha hb
    rw [edge a b ha hb, edge b a hb ha]
    exact le_total _ _
  · intro a b ha hb hab hba
    exact embeddingToCardinal.injective
      (le_antisymm ((edge a b ha hb).mp hab) ((edge b a hb ha).mp hba))
  · intro a b c ha hb hc hab hbc
    exact (edge a c ha hc).mpr (le_trans ((edge a b ha hb).mp hab) ((edge b c hb hc).mp hbc))
  · intro S hSX hS
    obtain ⟨m, hm, hmin⟩ := WellOrderingRel.isWellOrder.wf.has_min {t | t ∈ S} hS
    exact ⟨m, hm, fun t ht ↦ (edge m t (hSX m hm) (hSX t ht)).mpr (le_of_not_gt (hmin t ht))⟩

end Sets

-- The structure consisting of ∅ and {∅} has no set coding even the reflexive edge on {∅}.
local instance instOneEdge : Language.graph.Structure Bool where
  RelMap | .adj => fun v ↦ v 0 = false ∧ v 1 = true

example : ¬ (Bool ⊨ wellOrderingPrinciple) := by
  intro h
  obtain ⟨R, -, total, -⟩ := realize_wellOrderingPrinciple.mp h true
  obtain ⟨p, hp, s, -, t, -, hpair⟩ := (total false false ⟨rfl, rfl⟩ ⟨rfl, rfl⟩).elim id id
  have ht := (hpair t).mpr (Or.inr rfl)
  exact Bool.noConfusion ((show p = false from hp.1).symm.trans ht.2)

end Cslib.Logic.FOL
