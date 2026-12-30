/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Absorb

import MathlibExt.GraphTheory.HamiltonCyclePacking.CloseUp
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic

/-!
# Turning a permutation into one cycle with few changes: permutations
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem formPerm_of_infix {C : List V} (hC : C.Nodup) {x y : V} (h : [x, y] <:+: C) :
    C.formPerm x = y := by
  obtain ⟨s, t, h⟩ := h
  have h1 : C = s ++ x :: y :: t := by rw [← h]; simp
  have hl : s.length + 1 < C.length := by rw [h1]; simp
  have h2 := List.formPerm_apply_lt_getElem C hC s.length hl
  have h3 : C[s.length] = x := by simp [h1]
  have h4 : C[s.length + 1] = y := by simp [h1]
  rwa [h3, h4] at h2

open Classical in
/- The number of vertices followed by a pair outside `R`. -/
private theorem card_bad_le (R : V → V → Prop) (l : List V) :
    #{x | ∃ y, [x, y] <:+: l ∧ ¬ R x y} ≤ badCount R l := by
  induction l with
  | nil => simp [badCount]
  | cons a l ih =>
    cases l with
    | nil =>
      refine le_of_eq_of_le (card_eq_zero.mpr ?_) (Nat.zero_le _)
      refine filter_eq_empty_iff.mpr fun x _ => ?_
      rintro ⟨y, h, -⟩
      have := h.length_le
      simp at this
    | cons b l =>
      have h1 : ({x | ∃ y, [x, y] <:+: a :: b :: l ∧ ¬ R x y} : Finset V) ⊆
          (if R a b then ∅ else {a}) ∪ ({x | ∃ y, [x, y] <:+: b :: l ∧ ¬ R x y} : Finset V) := by
        intro x hx
        obtain ⟨y, ⟨s, t, h⟩, hR⟩ := (mem_filter.mp hx).2
        rw [mem_union]
        cases s with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          rw [ite_eq_right hR]
          exact .inl (mem_singleton_self x)
        | cons c s =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact .inr (mem_filter.mpr ⟨mem_univ _, y, ⟨s, t, h.2⟩, hR⟩)
      refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
      simp only [badCount]
      refine Nat.add_le_add ?_ ih
      split_ifs <;> simp

variable {σ : Equiv.Perm V} {Q Qc : V → V → Prop} {A : Set V} {U Ds : Finset V}

open Classical in
/-- A spanning cycle path with joined endpoints for the given permutation yields a full cycle using
allowed pairs, preserving the protected arcs up to reversal and respecting the bound on nonfree
pairs. -/
theorem CyclePath.exists_perm (hσ : ∀ x, σ x ≠ x) {C : List V} (h : CyclePath σ Q Qc A U Ds C)
    (hall : ∀ v, v ∈ C) (hcl : ∀ a b, C.head? = some a → C.getLast? = some b → Qc a b) :
    ∃ τ : Equiv.Perm V, τ.IsCycle ∧ (∀ x, τ x ≠ x) ∧ (∀ x, UsePair σ Q Qc A x (τ x)) ∧
      (∀ x, x ∉ U → σ x ∉ U → x ∉ Ds → τ x = σ x ∨ τ (σ x) = x) ∧
      #{x | ¬ FreePair σ Q A x (τ x)} ≤ #Ds := by
  have hlen : 2 ≤ C.length := by
    obtain ⟨x⟩ : Nonempty V := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h.ne
      exact ⟨x⟩
    by_contra hno
    have h1 : C.length ≤ 1 := by omega
    match C, h1, hall with
    | [], _, hall => simpa using hall x
    | [c], _, hall =>
      have h2 := hall x
      have h3 := hall (σ x)
      rw [List.mem_singleton] at h2 h3
      exact hσ x (h3.trans h2.symm)
  -- the successor of a vertex
  have hsucc : ∀ x, [x, C.formPerm x] <:+: C ∨
      (C.getLast? = some x ∧ C.head? = some (C.formPerm x)) := by
    intro x
    obtain ⟨s, t, hst⟩ := List.append_of_mem (hall x)
    cases t with
    | nil =>
      right
      have h1 : C.getLast? = some x := by rw [hst]; simp
      obtain ⟨a, l, hal⟩ : ∃ a l, C = a :: l := by
        cases C with
        | nil => simp at hlen
        | cons a l => exact ⟨a, l, rfl⟩
      refine ⟨h1, ?_⟩
      have h2 : C.formPerm x = a := by
        have h3 : (a :: l).getLast (by simp) = x := by
          refine Option.some.inj ?_
          rw [← List.getLast?_eq_some_getLast (List.cons_ne_nil a l), ← hal]
          exact h1
        have h4 := List.formPerm_apply_getLast a l
        rw [hal]
        exact (congrArg _ h3.symm).trans h4
      rw [h2, hal]; rfl
    | cons y t =>
      left
      have h1 : [x, y] <:+: C := ⟨s, t, by rw [hst]; simp⟩
      rw [formPerm_of_infix h.nodup h1]
      exact h1
  have hsupp : ∀ x, C.formPerm x ≠ x := by
    intro x
    have h1 := List.support_formPerm_of_nodup C h.nodup
      (fun y hy => by rw [hy] at hlen; simp at hlen)
    have h2 : x ∈ C.formPerm.support := by rw [h1]; simpa using hall x
    exact Equiv.Perm.mem_support.mp h2
  refine ⟨C.formPerm, List.isCycle_formPerm h.nodup hlen, hsupp, fun x => ?_,
    fun x h1 h2 h3 => ?_, ?_⟩
  · rcases hsucc x with h1 | ⟨h1, h2⟩
    · exact Consec.of_isChain (fun _ _ h => h.symm) h.chain (.inl h1)
    · exact .inr ⟨h.last x h1, h.head _ h2, .inr (hcl _ _ h2 h1)⟩
  · rcases h.keep x (hall x) h1 h2 h3 with h4 | h4
    · exact .inl (formPerm_of_infix h.nodup h4)
    · exact .inr (formPerm_of_infix h.nodup h4)
  · have h1 : ({x | ¬ FreePair σ Q A x (C.formPerm x)} : Finset V) ⊆
        ({x | C.getLast? = some x} : Finset V) ∪
          ({x | ∃ y, [x, y] <:+: C ∧ ¬ FreePair σ Q A x y} : Finset V) := by
      intro x hx
      have h2 := (mem_filter.mp hx).2
      rw [mem_union, mem_filter, mem_filter]
      rcases hsucc x with h3 | h3
      · exact .inr ⟨mem_univ _, _, h3, h2⟩
      · exact .inl ⟨mem_univ _, h3.1⟩
    have h2 : #{x | C.getLast? = some x} ≤ 1 := by
      rw [card_le_one]
      intro x hx y hy
      exact Option.some.inj ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
    have h3 := (card_le_card h1).trans (card_union_le _ _)
    have h4 := card_bad_le (FreePair σ Q A) C
    have h5 := h.count
    have h6 : #{x ∈ Ds | x ∈ C} ≤ #Ds := card_filter_le _ _
    omega

end MathlibExt.GraphTheory.HamiltonCyclePacking
