/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.Consistency
import CSLibExt.Logics.FirstOrder.ZFAxioms
import Mathlib.Tactic.FinCases

/-! # Regression tests for the first-order axioms of ZF -/

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

local notation:50 x:51 " ∈ₛ " y:51 => Structure.RelMap Language.adj ![x, y]

section EmptyRelation

local instance : Language.graph.Structure Bool where
  RelMap | .adj => fun _ ↦ False

-- Distinct elements have exactly the same members (none).
example : ¬ (Bool ⊨ ZFTheory) := by
  intro h
  have hext := (model_zfTheory_iff.mp h).1
  cases hext false true (fun _ ↦ Iff.rfl)

-- Neither element can contain an empty set, the first requirement on an inductive set.
example : ¬ (Bool ⊨ ZFTheory) := by
  intro h
  obtain ⟨_, ⟨_, hmem, _⟩, _⟩ := (model_zfTheory_iff.mp h).2.2.2.2.1
  exact hmem

end EmptyRelation

section FullRelation

local instance : Language.graph.Structure Bool where
  RelMap | .adj => fun _ ↦ True

-- Every member of either set has a common member with that set, violating Foundation.
example : ¬ (Bool ⊨ ZFTheory) := by
  intro h
  have hfound := (model_zfTheory_iff.mp h).2.2.2.2.2.1
  obtain ⟨_, _, hdisjoint⟩ := hfound false ⟨false, trivial⟩
  exact hdisjoint false trivial trivial

end FullRelation

section MissingUnion

-- Member sets are {0, 2}, {1}, and {0, 1}. The union of the members of set 2 is
-- {0, 1, 2}, which is not the member set of any of the three objects.
private def toyMembership (x y : Fin 3) : Prop :=
  (y = 0 ∧ (x = 0 ∨ x = 2)) ∨ (y = 1 ∧ x = 1) ∨ (y = 2 ∧ (x = 0 ∨ x = 1))

local instance : Language.graph.Structure (Fin 3) where
  RelMap | .adj => fun xs ↦ toyMembership (xs 0) (xs 1)

local instance (x y : Fin 3) : Decidable (x ∈ₛ y) := by
  change Decidable (toyMembership x y)
  unfold toyMembership
  infer_instance

example : ¬ (Fin 3 ⊨ ZFTheory) := by
  intro h
  obtain ⟨z, hz⟩ := (model_zfTheory_iff.mp h).2.2.1 2
  have h₀ := (hz 0).mpr ⟨0, by decide, by decide⟩
  have h₁ := (hz 1).mpr ⟨1, by decide, by decide⟩
  have h₂ := (hz 2).mpr ⟨0, by decide, by decide⟩
  fin_cases z
  · exact absurd h₁ (by decide)
  · exact absurd h₀ (by decide)
  · exact absurd h₂ (by decide)

end MissingUnion

section OneEdge

-- `false` represents ∅ and `true` represents {∅}. There is no set containing `true`.
local instance : Language.graph.Structure Bool where
  RelMap | .adj => fun xs ↦ xs 0 = false ∧ xs 1 = true

-- The pair of `true` with itself would have to contain `true`.
example : ¬ (Bool ⊨ ZFTheory) := by
  intro h
  obtain ⟨z, hz⟩ := (model_zfTheory_iff.mp h).2.1 true true
  have hmem := (hz true).mpr (Or.inl rfl)
  exact Bool.noConfusion (show true = false from hmem.1)

-- The singleton {∅} is a subset of itself, but no powerset candidate contains it.
example : ¬ (Bool ⊨ ZFTheory) := by
  intro h
  obtain ⟨z, hz⟩ := (model_zfTheory_iff.mp h).2.2.2.1 true
  have hmem := (hz true).mpr (fun _ hv ↦ hv)
  exact Bool.noConfusion (show true = false from hmem.1)

-- Although {∅} contains ∅, it does not also contain the successor of ∅.
example : ¬ (Bool ⊨ ZFTheory) := by
  intro h
  obtain ⟨z, ⟨x, hx, _⟩, hsucc⟩ := (model_zfTheory_iff.mp h).2.2.2.2.1
  obtain ⟨v, hv, hmembers⟩ := hsucc x hx
  have hv₀ : v = false := hv.1
  have hmem := (hmembers x).mpr (Or.inr rfl)
  exact Bool.noConfusion (hv₀.symm.trans hmem.2)

private def filterBody : Language.graph.Formula (Fin 1 ⊕ Fin 1) :=
  let t : Language.graph.Term ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let u : Language.graph.Term ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inr 0))
  let p : Language.graph.Term ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inl 0))
  (t.bdEqual u ⊓ t.bdEqual p).ex

private theorem filter_support (i : Fin 1) : Sum.inl i ∈ filterBody.freeVarFinset := by
  fin_cases i
  decide

private theorem realize_filterBody (p u : Bool) :
    filterBody.Realize (Sum.elim ![p] ![u]) ↔ u = p := by
  cases p <;> cases u <;> simp [filterBody, Formula.Realize, Fin.snoc_zero]

-- Independently compute the two possible subsets: retain the unique member only when the
-- parameter is false. The parameter must not be captured by the domain or subset binder.
example (p : Bool) : ∃ z : Bool, ∀ u : Bool,
    u ∈ₛ z ↔ u ∈ₛ true ∧ filterBody.Realize (Sum.elim ![p] ![u]) := by
  refine ⟨!p, fun u ↦ ?_⟩
  rw [realize_filterBody]
  change (u = false ∧ (!p) = true) ↔ (u = false ∧ true = true) ∧ u = p
  cases p <;> cases u <;> decide

-- In any ZF model on this signature the separation clause applies to this same body.
example (h : Bool ⊨ ZFTheory) (p : Bool) : ∃ z : Bool, ∀ u : Bool,
    u ∈ₛ z ↔ u ∈ₛ true ∧ u = p := by
  obtain ⟨z, hz⟩ := (model_zfTheory_iff.mp h).2.2.2.2.2.2.1 1 filterBody filter_support ![p] true
  exact ⟨z, fun u ↦ (hz u).trans (and_congr_right fun _ ↦ realize_filterBody p u)⟩

private def mapBody : Language.graph.Formula (Fin 2 ⊕ Fin 2) :=
  let x : Language.graph.Term (Fin 2 ⊕ Fin 2) := Term.var (Sum.inr 0)
  let y : Language.graph.Term (Fin 2 ⊕ Fin 2) := Term.var (Sum.inr 1)
  x.equal (Term.var (Sum.inl 0)) ⊓ y.equal (Term.var (Sum.inl 1))

private theorem map_support (i : Fin 2) : Sum.inl i ∈ mapBody.freeVarFinset := by
  fin_cases i <;> decide

private theorem realize_mapBody (p q u v : Bool) :
    mapBody.Realize (Sum.elim ![p, q] ![u, v]) ↔ u = p ∧ v = q := by
  simp [mapBody]

-- The instance with parameters false, true is single-valued but is not total.
example : ¬ ∃ v : Bool, mapBody.Realize (Sum.elim ![false, true] ![true, v]) := by
  simp [realize_mapBody]

-- Replacement is not vacuous for that partial function. Its image of {∅} would contain
-- {∅}, which no set in the structure does. This probe uses the global at-most-one guard.
example : ¬ (Bool ⊨ ZFTheory) := by
  intro h
  have hfun (u v v' : Bool) (hv : mapBody.Realize (Sum.elim ![false, true] ![u, v]))
      (hv' : mapBody.Realize (Sum.elim ![false, true] ![u, v'])) : v = v' :=
    ((realize_mapBody _ _ _ _).mp hv).2.trans (((realize_mapBody _ _ _ _).mp hv').2.symm)
  obtain ⟨y, hy⟩ :=
    (model_zfTheory_iff.mp h).2.2.2.2.2.2.2 2 mapBody map_support ![false, true] hfun true
  have himage := (hy true).mpr ⟨false, ⟨rfl, rfl⟩, (realize_mapBody _ _ _ _).mpr ⟨rfl, rfl⟩⟩
  exact Bool.noConfusion (show true = false from himage.1)

private def nonemptyBody : Language.graph.Formula (Fin 0 ⊕ Fin 1) :=
  (Language.adj.boundedFormula₂ (Term.var (Sum.inr 0))
    (Term.var (Sum.inl (Sum.inr 0))) : Language.graph.BoundedFormula (Fin 0 ⊕ Fin 1) 1).ex

private theorem realize_nonemptyBody (u : Bool) :
    nonemptyBody.Realize (Sum.elim ![] ![u]) ↔ u = true := by
  simp only [nonemptyBody, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.snoc_zero,
    Matrix.cons_val_zero]
  change (∃ v : Bool, v = false ∧ u = true) ↔ u = true
  exact ⟨fun ⟨_, _, hu⟩ ↦ hu, fun hu ↦ ⟨false, rfl, hu⟩⟩

-- Parameter-free Separation by nonemptiness deletes the sole member ∅ of {∅}.
example (u : Bool) :
    u ∈ₛ false ↔ u ∈ₛ true ∧ nonemptyBody.Realize (Sum.elim ![] ![u]) := by
  rw [realize_nonemptyBody]
  change (u = false ∧ false = true) ↔ (u = false ∧ true = true) ∧ u = true
  cases u <;> decide

example (h : Bool ⊨ ZFTheory) : ∃ z : Bool, ∀ u : Bool, ¬ u ∈ₛ z := by
  obtain ⟨z, hz⟩ :=
    (model_zfTheory_iff.mp h).2.2.2.2.2.2.1 0 nonemptyBody (fun i ↦ i.elim0) ![] true
  refine ⟨z, ?_⟩
  intro u hu
  obtain ⟨hm, hφ⟩ := (hz u).mp hu
  exact Bool.noConfusion (hm.1.symm.trans ((realize_nonemptyBody u).mp hφ))

private def membershipBody : Language.graph.Formula (Fin 0 ⊕ Fin 2) :=
  Language.adj.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))

private theorem realize_membershipBody (u v : Bool) :
    membershipBody.Realize (Sum.elim ![] ![u, v]) ↔ u = false ∧ v = true := by
  rw [membershipBody, Formula.realize_rel₂]
  rfl

-- With no parameters, u ∈ v sends ∅ to {∅} and is undefined at {∅}. Its exact
-- image on {∅} therefore contains just {∅}, rather than being empty.
private theorem membership_image (v : Bool) :
    (∃ u : Bool, u ∈ₛ true ∧ membershipBody.Realize (Sum.elim ![] ![u, v])) ↔ v = true := by
  simp only [realize_membershipBody]
  exact ⟨fun ⟨_, _, _, hv⟩ ↦ hv, fun hv ↦ ⟨false, ⟨rfl, rfl⟩, rfl, hv⟩⟩

example : ¬ (Bool ⊨ ZFTheory) := by
  intro h
  have hfun (u v v' : Bool) (hv : membershipBody.Realize (Sum.elim ![] ![u, v]))
      (hv' : membershipBody.Realize (Sum.elim ![] ![u, v'])) : v = v' :=
    ((realize_membershipBody u v).mp hv).2.trans
      (((realize_membershipBody u v').mp hv').2.symm)
  obtain ⟨y, hy⟩ :=
    (model_zfTheory_iff.mp h).2.2.2.2.2.2.2 0 membershipBody (fun i ↦ i.elim0) ![] hfun true
  have hm := (hy true).mpr ((membership_image true).mpr rfl)
  exact Bool.noConfusion (show true = false from hm.1)

end OneEdge

-- A syntactic client can use the axioms through `Provable.of_mem`, without unfolding `ZFTheory`.
example : Provable ZFTheory ZFAxiom.extensionality ∧ Provable ZFTheory ZFAxiom.pairing ∧
    Provable ZFTheory ZFAxiom.union ∧ Provable ZFTheory ZFAxiom.powerSet ∧
    Provable ZFTheory ZFAxiom.infinity ∧ Provable ZFTheory ZFAxiom.foundation :=
  ⟨Provable.of_mem ZFAxiom.extensionality_mem, Provable.of_mem ZFAxiom.pairing_mem,
    Provable.of_mem ZFAxiom.union_mem, Provable.of_mem ZFAxiom.powerSet_mem,
    Provable.of_mem ZFAxiom.infinity_mem, Provable.of_mem ZFAxiom.foundation_mem⟩

example : Provable ZFTheory (ZFAxiom.separation filterBody) :=
  Provable.of_mem (ZFAxiom.separation_mem _ filter_support)

example : Provable ZFTheory (ZFAxiom.replacement mapBody) :=
  Provable.of_mem (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨_, ⟨⟨mapBody, map_support⟩, rfl⟩⟩))

end Cslib.Logic.FOL
