/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.DehnPresentation
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Regression tests for Dehn presentations -/

open MetaMathlibExt PresentedGroup

local notation "rels(" u "," v ")" =>
  Set.range (fun j ↦ FreeGroup.mk (u j) * (FreeGroup.mk (v j))⁻¹)

private def cancelWord (j : Bool × Bool) : List (Bool × Bool) := [j, (j.1, !j.2)]
private def emptyWord (_ : Bool × Bool) : List (Bool × Bool) := []

private theorem cancelWord_eq_one (j : Bool × Bool) : FreeGroup.mk (cancelWord j) = 1 := by
  rw [FreeGroup.one_eq_mk]
  exact Quot.sound (FreeGroup.Red.Step.cons_not (L := []))

private theorem cancellationClosure : Subgroup.normalClosure rels(cancelWord, emptyWord) = ⊥ := by
  apply Subgroup.normalClosure_eq_bot_iff.mpr
  rintro _ ⟨j, rfl⟩
  simp only [cancelWord_eq_one, emptyWord, ← FreeGroup.one_eq_mk, inv_one, mul_one, Set.mem_singleton_iff]

-- The four cancellation rules impose no relation in the free group on two letters.
example : PresentedGroup rels(cancelWord, emptyWord) ≃* FreeGroup Bool :=
  (QuotientGroup.quotientMulEquivOfEq cancellationClosure).trans QuotientGroup.quotientBot

-- An irreducible word without a cancellation block cannot be a nonempty identity word.
example : IsDehnPresentation cancelWord emptyWord := by
  apply isDehnPresentation_iff.mpr
  refine ⟨⟨(false, false)⟩, fun _ ↦ Nat.zero_lt_succ 1, ?_⟩
  intro w hw hnone h1
  have hreduced : FreeGroup.IsReduced w := by
    apply FreeGroup.IsReduced.of_forall_not_step
    intro _ hs
    cases hs with
    | @not l r x b => exact hnone (x, b) l r (by rw [List.append_assoc]; rfl)
  rw [mk_eq_one_iff, cancellationClosure, Subgroup.mem_bot] at h1
  have hreduce := FreeGroup.reduce.sound (h1.trans FreeGroup.one_eq_mk)
  rw [hreduced.reduce_eq, FreeGroup.reduce_nil] at hreduce
  exact hw hreduce

private def commWord (_ : Unit) : List (Bool × Bool) :=
  [(false, true), (true, true), (false, false), (true, false)]
private def reverseComm : List (Bool × Bool) :=
  [(true, true), (false, true), (true, false), (false, false)]

-- The inverse of the sole relator is also trivial but has no matching left side.
example : ¬ IsDehnPresentation commWord (fun _ ↦ []) := by
  intro h
  have h1 : mk rels(commWord, fun _ ↦ []) (FreeGroup.mk (commWord ())) = 1 := by
    apply one_of_mem
    exact ⟨(), by simp only [← FreeGroup.one_eq_mk, inv_one, mul_one]⟩
  have hinv : FreeGroup.mk reverseComm = (FreeGroup.mk (commWord ()))⁻¹ := by
    rw [FreeGroup.inv_mk]
    rfl
  have hnone (j : Unit) (l r : List (Bool × Bool)) : reverseComm ≠ l ++ commWord j ++ r := by
    intro he
    cases j
    have hlen := congrArg List.length he
    simp only [List.length_append] at hlen
    change 4 = l.length + 4 + r.length at hlen
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    have hr : r = [] := List.length_eq_zero_iff.mp (by omega)
    exact (by decide : reverseComm ≠ commWord ()) (by simpa [hl, hr] using he)
  exact (isDehnPresentation_iff.mp h).2.2 reverseComm (by decide) hnone
    (by rw [hinv, map_inv, h1, inv_one])

-- The empty family is not allowed, and an identity rule does not strictly shorten.
example : ¬ IsDehnPresentation (fun (_ : Empty) ↦ ([] : List (Bool × Bool))) (fun _ ↦ []) := by
  intro h
  obtain ⟨j⟩ := (isDehnPresentation_iff.mp h).1
  exact j.elim

example : ¬ IsDehnPresentation commWord commWord := by
  intro h
  exact (Nat.lt_irrefl _) ((isDehnPresentation_iff.mp h).2.1 ())
