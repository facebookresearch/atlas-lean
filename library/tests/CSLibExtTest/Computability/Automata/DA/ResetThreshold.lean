/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.DA.ResetThreshold

/-! # Consumers and boundary cases for reset thresholds -/

open Cslib FLTS

namespace ResetThresholdTest

private def singletonMachine : FLTS Unit Bool := ⟨fun q _ ↦ q⟩
private def constantMachine : FLTS Bool Unit := ⟨fun _ _ ↦ false⟩
private def duplicateMachine : FLTS Bool Bool := ⟨fun _ _ ↦ false⟩
private def swapMachine : FLTS Bool Unit := ⟨fun q _ ↦ !q⟩

-- These use the ordinary decision procedure, not a classical local instance.
example : singletonMachine.IsSyncTrace [] := by decide
example : ¬constantMachine.IsSyncTrace [] := by decide
example : constantMachine.IsSyncTrace [()] := by decide

private theorem singleton_sync : singletonMachine.HasSyncTrace := ⟨[], by decide⟩

example : singletonMachine.resetThreshold singleton_sync = 0 :=
  resetThreshold_eq_zero_of_subsingleton _ _

private theorem constant_sync : constantMachine.HasSyncTrace := ⟨[()], by decide⟩

private theorem constant_threshold : constantMachine.resetThreshold constant_sync = 1 := by
  have h := constantMachine.isLeast_resetThreshold constant_sync
  apply h.unique
  refine ⟨⟨[()], by decide, rfl⟩, ?_⟩
  rintro k ⟨w, hw, rfl⟩
  cases w with
  | nil => exact False.elim ((by decide : ¬constantMachine.IsSyncTrace []) hw)
  | cons a w => exact Nat.succ_le_succ (Nat.zero_le _)

-- Both copies of the letter survive as choices in words; identifying them changes no length.
private theorem duplicate_lengths : duplicateMachine.resetLengths = constantMachine.resetLengths :=
  resetLengths_eq_of_relabel (Equiv.refl Bool) (fun _ : Bool ↦ ())
    (fun _ ↦ ⟨false, rfl⟩) (fun _ _ ↦ rfl)

example : duplicateMachine.resetThreshold (show duplicateMachine.HasSyncTrace from
    ⟨[true], by decide⟩) = 1 := by
  have hd := duplicateMachine.isLeast_resetThreshold (show duplicateMachine.HasSyncTrace from
    ⟨[true], by decide⟩)
  rw [duplicate_lengths] at hd
  exact (hd.unique (constantMachine.isLeast_resetThreshold constant_sync)).trans constant_threshold

-- A swap preserves distinct initial states for every word, not just up to some length cutoff.
example : ¬swapMachine.HasSyncTrace := by
  have inj (w : List Unit) : Function.Injective (fun q ↦ swapMachine.mtr q w) := by
    induction w with
    | nil => exact fun _ _ h ↦ h
    | cons a w ih =>
      apply ih.comp
      intro x y h
      cases x <;> cases y <;> simp_all [swapMachine]
  rintro ⟨w, hs⟩
  exact Bool.false_ne_true (inj w (hs false true))

-- Order really matters: false is the constant-false action and true is the swap.
private def ordered : FLTS Bool Bool := ⟨fun q a ↦ if a then !q else false⟩

example : (∀ q, ordered.mtr q [false, true] = true) ∧ (∀ q, ordered.mtr q [true, false] = false) :=
  by decide

-- Project the unannotated result before supplying a machine or an expected type.
#check (cernyFunction 2 (by decide)).attained

example (n : ℕ) (hn : 0 < n) {Q L : Type} [Fintype Q] [Nonempty Q] [Finite L] [Nonempty L]
    (A : FLTS Q L) (card : Fintype.card Q = n) (h : A.HasSyncTrace) :
    ∃ w : List L, (∃ s, ∀ q, A.mtr q w = s) ∧ w.length ≤ (cernyFunction n hn).value ∧
      ∀ v : List L, A.IsSyncTrace v → w.length ≤ v.length := by
  let M := cernyFunction n hn
  obtain ⟨least, bound⟩ := M.bound A card h
  obtain ⟨w, hw, length⟩ := least.1
  exact ⟨w, (A.isSyncTrace_iff_exists_forall_mtr_eq w).mp hw, length ▸ bound,
    fun v hv ↦ length ▸ least.2 ⟨v, hv, rfl⟩⟩

example (n : ℕ) (hn : 0 < n) : ∃ (L : Type) (A : FLTS (Fin n) L) (w : List L),
    Nonempty L ∧ Finite L ∧ A.IsSyncTrace w ∧ w.length = (cernyFunction n hn).value ∧
      ∀ v, A.IsSyncTrace v → w.length ≤ v.length := by
  obtain ⟨L, A, hL, fin, least⟩ := (cernyFunction n hn).attained
  obtain ⟨w, hw, length⟩ := least.1
  exact ⟨L, A, w, hL, fin, hw, length, fun v hv ↦ length ▸ least.2 ⟨v, hv, rfl⟩⟩

example {Q L : Type*} [Fintype Q] [Finite L] [Nonempty L] (A : FLTS Q L) (h : A.HasSyncTrace)
    (hn : 0 < Fintype.card Q) : A.resetThreshold h ≤ (cernyFunction (Fintype.card Q) hn).value :=
  ((cernyFunction _ hn).bound_of_card A rfl h).2

example : (cernyFunction 1 (by decide)).value = 0 := cernyFunction_one

example : 1 ≤ (cernyFunction 2 (by decide)).value := by
  have h := ((cernyFunction 2 (by decide)).bound constantMachine (by decide) constant_sync).2
  rwa [constant_threshold] at h

-- Read a synchronizing trace as a common target and back, without a distinguished start state.
example {Q L : Type*} [Nonempty Q] (A : FLTS Q L) (w : List L) (h : A.IsSyncTrace w) :
    ∃ s, ∀ q, A.mtr q w = s := (A.isSyncTrace_iff_exists_forall_mtr_eq w).mp h

example {Q L : Type*} [Nonempty Q] (A : FLTS Q L) (w : List L) (h : ∃ s, ∀ q, A.mtr q w = s) :
    A.IsSyncTrace w := (A.isSyncTrace_iff_exists_forall_mtr_eq w).mpr h

private theorem shortest_of_hasSyncTrace {Q L : Type*} [Fintype Q] [Nonempty Q] [Finite L]
    [Nonempty L] (A : FLTS Q L) (hs : A.HasSyncTrace) (n : ℕ) (hn : 0 < n)
    (card : Fintype.card Q = n) :
    ∃ w, A.IsSyncTrace w ∧ IsLeast A.resetLengths w.length ∧
      w.length ≤ (cernyFunction n hn).value := by
  obtain ⟨least, bound⟩ := (cernyFunction n hn).bound_of_card A card hs
  obtain ⟨w, hw, length⟩ := least.1
  exact ⟨w, hw, length ▸ least, length ▸ bound⟩

-- The word merging two states in the hypothesis is allowed to depend on the pair.
example {Q L : Type*} [Fintype Q] [Nonempty Q] [Finite L] [Nonempty L] (A : FLTS Q L)
    (hp : A.PairwiseHasSyncTrace) (n : ℕ) (hn : 0 < n) (card : Fintype.card Q = n) :
    ∃ w, A.IsSyncTrace w ∧ IsLeast A.resetLengths w.length ∧
      w.length ≤ (cernyFunction n hn).value :=
  shortest_of_hasSyncTrace A (A.hasSyncTrace_iff_pairwiseHasSyncTrace.mpr hp) n hn card

-- With no states every word is a synchronizing trace and the threshold is zero, but no word
-- has a common target.
private def emptyMachine : FLTS Empty Unit := ⟨fun q ↦ nomatch q⟩

example : (∀ w, emptyMachine.IsSyncTrace w ∧ ¬∃ s, ∀ q, emptyMachine.mtr q w = s) ∧
    emptyMachine.resetThreshold ⟨[], fun q ↦ q.elim⟩ = 0 :=
  ⟨fun _ ↦ ⟨fun q ↦ q.elim, fun ⟨s, _⟩ ↦ s.elim⟩, resetThreshold_eq_zero_of_subsingleton _ _⟩

end ResetThresholdTest
