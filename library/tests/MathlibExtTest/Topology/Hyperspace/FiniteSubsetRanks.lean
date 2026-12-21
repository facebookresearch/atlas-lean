/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Hyperspace.ConvergentSequenceRanks
import Mathlib.Tactic

open Set Filter Topology TopologicalSpace Function FiniteSubsetRank
open scoped CantorBendixson OnePoint

namespace FiniteSubsetRankTest

universe u

local notation "S" => OnePoint ℕ

-- The first stage need not pull back pointwise: the extra isolated source point and the
-- nonisolated source limit have the same image. Omitting the latter breaks the RELATIVE
-- stage identity, although the continuous closed map has at most two points per fiber.
example : ∃ (f : (S ⊕ Unit) → S) (A : Set (S ⊕ Unit)), Continuous f ∧ IsClosedMap f ∧
    (∀ y, (f ⁻¹' {y}).Finite) ∧ ¬ IsClosed A ∧ f '' A = univ ∧ relDerivedSet A = ∅ ∧
    (∞ : S) ∈ relDerivedSet (f '' A) := by
  let f : S ⊕ Unit → S := Sum.elim id (fun _ ↦ ∞)
  let A : Set (S ⊕ Unit) := {Sum.inl (∞ : S)}ᶜ
  have hc : Continuous f := continuous_sum_dom.mpr ⟨continuous_id,continuous_const⟩
  have hf := hc.isClosedMap
  have fin (y : S) : (f ⁻¹' {y}).Finite := by
    apply ((finite_singleton (.inr () : S ⊕ Unit)).insert (.inl y)).subset
    rintro (z | ⟨⟩) h; · exact Or.inl (congrArg Sum.inl (show z = y from h))
    · exact Or.inr rfl
  have onto : f '' A = univ := by
    apply eq_univ_of_forall; intro y; induction y using OnePoint.rec with
    | infty => exact ⟨Sum.inr (),by simp [A],rfl⟩
    | coe n => exact ⟨.inl (n : S),by simp [A],rfl⟩
  have empty : relDerivedSet A = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr; intro z h
    have op : IsOpen ({z} : Set (S ⊕ Unit)) := by
      cases z with
      | inr v => simpa only [image_singleton] using isOpenMap_inr _ (isOpen_discrete {v})
      | inl x =>
        induction x using OnePoint.rec with
        | infty => exact (h.2 rfl).elim
        | coe n =>
          have h0 := OnePoint.isOpenMap_coe _ (isOpen_discrete ({n} : Set ℕ))
          simpa only [image_singleton] using isOpenMap_inl (Y := Unit) _ h0
    obtain ⟨a,⟨ha,_⟩,hne⟩ := accPt_iff_nhds.mp h.1 _ (op.mem_nhds (mem_singleton z))
    exact hne ha
  have limit : (∞ : S) ∈ relDerivedSet (f '' A) := by
    rw [onto,isClosed_univ.relDerivedSet_eq,mem_derivedSet]; simp only [AccPt,principal_univ,inf_top_eq]
    infer_instance
  refine ⟨f,A,hc,hf,fin,?_,onto,empty,limit⟩
  intro hA; rw [(hf _ hA).relDerivedSet_eq,derived_image f hc hf fin,← hA.relDerivedSet_eq,empty,
    image_empty] at limit; exact limit

-- The transfinite statement also identifies the perfect kernels, not just their heights.
example {X Y : Type u} [TopologicalSpace X] [T1Space X] [TopologicalSpace Y]
    (f : X → Y) (hc : Continuous f) (hf : IsClosedMap f) (fin : ∀ y, (f ⁻¹' {y}).Finite)
    {C : Set X} (hC : IsClosed C) : perfectKernel (f '' C) = f '' perfectKernel C := by
  obtain ⟨a,ha⟩ := iteratedDerivedSet_mem_fixedPoints C
  have fixed : (f '' C)ᵈ[a+1] = (f '' C)ᵈ[a] := by
    rw [stages_image f hc hf fin hC,stages_image f hc hf fin hC,iteratedDerivedSet_succ]
    rw [show relDerivedSet Cᵈ[a] = Cᵈ[a] from ha]
  rw [perfectKernel_eq_iteratedDerivedSet_of_mem_fixedPoints
    (mem_fixedPoints_of_iteratedDerivedSet_succ_eq fixed),stages_image f hc hf fin hC,
    perfectKernel_eq_iteratedDerivedSet_of_mem_fixedPoints ha]

-- A mixed support of ranks one and two, capacity four: the two spare places belong
-- at rank two, giving seven rather than three or six.
example {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [DecidableEq X]
    (a b : X) (ne : a ≠ b) (r : X → ℕ) (ha : r a = 1) (hb : r b = 2)
    (hr : ∀ z ∈ ({a,b} : Finset X), ∀ k : ℕ, z ∈ (univ : Set X)ᵈ[(k : Ordinal)] ↔ k ≤ r z)
    (k : ℕ) : let A : Finset X := {a,b}
      (⟨⟨(A : Set X),A.finite_toSet.isCompact⟩,by simp [A]⟩ : NonemptyCompacts X) ∈
        {L : NonemptyCompacts X | (L : Set X).Finite ∧ (L : Set X).ncard ≤ 4}ᵈ[(k : Ordinal)] ↔
        k ≤ 7 := by
  dsimp only
  simpa [ne,ha,hb] using collision (n := 4) ({a,b} : Finset X) (by simp) (by simp [ne]) r hr k

-- Last point and exact disappearance on a nontrivial capacity; finite subsets missing ∞
-- never reach the first derivative, however many isolated points they contain.
example : let E := {L : NonemptyCompacts S | (L : Set S).Finite ∧ (L : Set S).ncard ≤ 4}
    Eᵈ[4] = {({∞} : NonemptyCompacts S)} ∧ Eᵈ[5] = ∅ :=
  (convergent_layers 4).2

end FiniteSubsetRankTest
