/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestSupport
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.Data.Finset.Sort

/-! # Closest Ordered Pattern -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm

lemma moveCount_viaEmbedding {α β : Type*} [Fintype α] [Fintype β]
    (p : Perm α) (e : α ↪ β) :
    moveCount (p.viaEmbedding e) = moveCount p := by
  classical
  simp only [moveCount_eq_cycleType, viaEmbedding, cycleType_extendDomain]

-- The order is the reference order for swaps. For cyclic successors use the
-- order induced by reading the first input from its anchor.
lemma ordered_support_pattern {α : Type*} [Fintype α] [LinearOrder α] (p : Perm α) :
    ∃ (k : ℕ) (a : Perm (Fin k)) (e : Fin k ↪o α),
      k = p.support.card ∧ (∀ i, a i ≠ i) ∧
      a.viaEmbedding e.toEmbedding = p ∧ moveCount a = moveCount p := by
  classical
  let k := p.support.card
  let f : Fin k ≃o p.support := p.support.orderIsoOfFin rfl
  let a : Perm (Fin k) := f.toEquiv.trans (p.subtypePermOfSupport.trans f.toEquiv.symm)
  let e : Fin k ↪o α := p.support.orderEmbOfFin rfl
  have he (i : Fin k) : e i = (f i).val := rfl
  have hstep (i : Fin k) : e (a i) = p (e i) := by
    rw [he, he]
    change (f (f.symm (p.subtypePermOfSupport (f i)))).val = p ((f i).val)
    exact congrArg Subtype.val (f.apply_symm_apply (p.subtypePermOfSupport (f i)))
  have hn (i : Fin k) : a i ≠ i := by
    intro h
    have hmem : e i ∈ p.support := (f i).property
    exact (mem_support.mp hmem) (by rw [← hstep,h])
  have hp : a.viaEmbedding e.toEmbedding = p := by
    ext x
    by_cases hmem : x ∈ Set.range e.toEmbedding
    · obtain ⟨i,rfl⟩ := hmem
      rw [viaEmbedding_apply]
      exact hstep i
    · rw [viaEmbedding_apply_of_notMem _ _ _ hmem]
      apply Eq.symm
      by_contra hn
      apply hmem
      change x ∈ Set.range (p.support.orderEmbOfFin (rfl : p.support.card = k))
      rw [Finset.range_orderEmbOfFin]
      exact mem_support.mpr hn
  exact ⟨k,a,e,rfl,hn,hp,(moveCount_viaEmbedding a e.toEmbedding).symm.trans (congrArg moveCount
    hp)⟩

lemma ordered_support_pattern_of_radius {α : Type*} [Fintype α] [LinearOrder α] (p : Perm α)
    {r : ℕ} (h : moveCount p ≤ r) :
    ∃ (k : ℕ) (a : Perm (Fin k)) (e : Fin k ↪o α),
      k ≤ 2*r ∧ (∀ i, a i ≠ i) ∧ a.viaEmbedding e.toEmbedding = p ∧ moveCount a ≤ r := by
  obtain ⟨k,a,e,hk,hn,hp,hcost⟩ := ordered_support_pattern p
  exact ⟨k,a,e,by rw [hk]; exact (support_card_le_twice_moveCount p).trans (Nat.mul_le_mul_left 2
    h),
    hn,hp,by rw [hcost]; exact h⟩

end Cslib.Complexity.PermutationConsensus.ClosestSearch
