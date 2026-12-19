/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.O2UnitChainsNoWaitLateJobsO2UnitChainsNoWaitLateJobsMemNP
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.SplitIfs

/-!
# Tests for `O2|p_ij=1;chains;no-wait|ΣU_i` belonging to NP

The examples restate the membership, and read it on a one-job yes-instance (some short
certificate is accepted), on a one-job no-instance (no short certificate is accepted), and on
two-job instances where a chain makes a job late: the chain turns a yes-instance with bound `0`
into a no-instance, and the bound `1` makes it a yes-instance again.
-/

namespace MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitLateJobs

open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance WellFormed)
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The membership as stated. -/
example : o2UnitChainsNoWaitLateJobsDec ∈ Cslib.Complexity.NP :=
  o2UnitChainsNoWaitLateJobs_mem_NP

/-- A job's two unit operations start at different times, so it completes at `2` or later. -/
private theorem two_le {n : ℕ} (σ : Fin 2 → Fin n → ℕ) (j : Fin n)
    (hj : Function.Injective fun k => σ k j) : 2 ≤ max (σ 0 j) (σ 1 j) + 1 := by
  have h01 : σ 0 j ≠ σ 1 j := hj.ne (show (0 : Fin 2) ≠ 1 by decide)
  have h0 := le_max_left (σ 0 j) (σ 1 j)
  have h1 := le_max_right (σ 0 j) (σ 1 j)
  omega

/-- With no late job allowed, no job is late. -/
private theorem not_late {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (h : (Finset.univ.filter p).card ≤ 0) (j : Fin n) : ¬ p j :=
  Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp h)) (Finset.mem_univ j)

/-- Arcs that all go from a smaller to a larger job form no cycle. -/
private theorem acyclic_of_increasing (chains : List (ℕ × ℕ)) (h : ∀ a ∈ chains, a.1 < a.2)
    (i : ℕ) : ¬ Relation.TransGen (fun i j => (i, j) ∈ chains) i i := by
  intro hc
  have key : ∀ a b, Relation.TransGen (fun i j => (i, j) ∈ chains) a b → a < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact lt_irrefl _ (key _ _ hc)

/-- One job due at `2` is on time when it runs its operations back to back from time `0`. -/
private theorem yes_instance : o2UnitChainsNoWaitLateJobsDec
    (bitEncode (([2], [], 0) : F3UnitChainsLateJobsInstance)) = true := by
  have hw : WellFormed (([2], [], 0) : F3UnitChainsLateJobsInstance) :=
    ⟨List.nodup_nil, by simp, by simp, by simp, acyclic_of_increasing _ (by simp)⟩
  have hf : O2UnitChainsNoWaitLateJobsFeasible ([2], [], 0) := by
    refine ⟨![![0], ![1]], ?_, by decide, by decide⟩
    unfold UnitOpenShopOutTreeMaxLateness.IsUnitOpenShopSchedule
      UnitFlowShopPrecedenceMakespan.Prec
    decide
  simp [o2UnitChainsNoWaitLateJobsDec, bitDecode_bitEncode, hw, hf]

/-- One job due at `1` completes at time `2` at the earliest, so it is late. -/
private theorem no_instance : o2UnitChainsNoWaitLateJobsDec
    (bitEncode (([1], [], 0) : F3UnitChainsLateJobsInstance)) = false := by
  have hf : ¬ O2UnitChainsNoWaitLateJobsFeasible ([1], [], 0) := by
    rintro ⟨σ, hS, -, hc⟩
    have hb := two_le σ ⟨0, by decide⟩ (hS.2.1 ⟨0, by decide⟩)
    have h := not_late _ hc ⟨0, by decide⟩
    change ¬ 1 < max (σ 0 ⟨0, by decide⟩) (σ 1 ⟨0, by decide⟩) + 1 at h
    omega
  simp [o2UnitChainsNoWaitLateJobsDec, bitDecode_bitEncode, hf]

/-- If job `i` precedes job `j`, then `j` completes at least two units after `i`. -/
private theorem chain_lower {n : ℕ} {A : List (ℕ × ℕ)} (σ : Fin 2 → Fin n → ℕ)
    (hS : IsUnitOpenShopSchedule 2 n A σ) (i j : Fin n)
    (hij : UnitFlowShopPrecedenceMakespan.Prec A i j) :
    max (σ 0 i) (σ 1 i) + 1 + 2 ≤ max (σ 0 j) (σ 1 j) + 1 := by
  have h00 := hS.2.2 i j hij 0 0
  have h01 := hS.2.2 i j hij 0 1
  have h10 := hS.2.2 i j hij 1 0
  have h11 := hS.2.2 i j hij 1 1
  have hne : σ 0 j ≠ σ 1 j := (hS.2.1 j).ne (show (0 : Fin 2) ≠ 1 by decide)
  rw [Nat.max_def, Nat.max_def]
  split_ifs <;> omega

/-- Without the chain, the jobs due at `2` and `3` both complete at time `2`. -/
private theorem unchained_instance : o2UnitChainsNoWaitLateJobsDec
    (bitEncode (([2, 3], [], 0) : F3UnitChainsLateJobsInstance)) = true := by
  have hw : WellFormed (([2, 3], [], 0) : F3UnitChainsLateJobsInstance) :=
    ⟨List.nodup_nil, by simp, by simp, by simp, acyclic_of_increasing _ (by simp)⟩
  have hf : O2UnitChainsNoWaitLateJobsFeasible ([2, 3], [], 0) := by
    refine ⟨![![0, 1], ![1, 0]], ?_, by decide, by decide⟩
    unfold UnitOpenShopOutTreeMaxLateness.IsUnitOpenShopSchedule
      UnitFlowShopPrecedenceMakespan.Prec
    decide
  simp [o2UnitChainsNoWaitLateJobsDec, bitDecode_bitEncode, hw, hf]

/-- With the chain `0 → 1`, job `1` completes at time `4` at the earliest, after its due date
`3`, so the bound `0` fails. -/
private theorem chain_instance : o2UnitChainsNoWaitLateJobsDec
    (bitEncode (([2, 3], [(0, 1)], 0) : F3UnitChainsLateJobsInstance)) = false := by
  have hf : ¬ O2UnitChainsNoWaitLateJobsFeasible ([2, 3], [(0, 1)], 0) := by
    rintro ⟨σ, hS, -, hc⟩
    have h := not_late _ hc ⟨1, by decide⟩
    change ¬ 3 < max (σ 0 ⟨1, by decide⟩) (σ 1 ⟨1, by decide⟩) + 1 at h
    have hb := chain_lower σ hS ⟨0, by decide⟩ ⟨1, by decide⟩
      (by simp [UnitFlowShopPrecedenceMakespan.Prec])
    have h0 := two_le σ ⟨0, by decide⟩ (hS.2.1 ⟨0, by decide⟩)
    omega
  simp [o2UnitChainsNoWaitLateJobsDec, bitDecode_bitEncode, hf]

/-- With the chain `0 → 1` and the bound `1`, running job `1` right after job `0` makes only
job `1` late. -/
private theorem chain_bound_instance : o2UnitChainsNoWaitLateJobsDec
    (bitEncode (([2, 3], [(0, 1)], 1) : F3UnitChainsLateJobsInstance)) = true := by
  have hw : WellFormed (([2, 3], [(0, 1)], 1) : F3UnitChainsLateJobsInstance) :=
    ⟨by simp, by simp, by simp, by simp, acyclic_of_increasing _ (by simp)⟩
  have hf : O2UnitChainsNoWaitLateJobsFeasible ([2, 3], [(0, 1)], 1) := by
    refine ⟨![![0, 2], ![1, 3]], ?_, by decide, by decide⟩
    unfold UnitOpenShopOutTreeMaxLateness.IsUnitOpenShopSchedule
      UnitFlowShopPrecedenceMakespan.Prec
    decide
  simp [o2UnitChainsNoWaitLateJobsDec, bitDecode_bitEncode, hw, hf]

/-- The verifier given by the membership accepts some short certificate for each yes-instance,
and no short certificate for either no-instance. -/
example : ∃ p : Polynomial ℕ, ∃ R : List Bool × List Bool → Bool,
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval
      (bitEncode (([2], [], 0) : F3UnitChainsLateJobsInstance)).length ∧
      R (bitEncode (([2], [], 0) : F3UnitChainsLateJobsInstance), w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval
      (bitEncode (([2, 3], [(0, 1)], 1) : F3UnitChainsLateJobsInstance)).length ∧
      R (bitEncode (([2, 3], [(0, 1)], 1) : F3UnitChainsLateJobsInstance), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval
      (bitEncode (([1], [], 0) : F3UnitChainsLateJobsInstance)).length →
      R (bitEncode (([1], [], 0) : F3UnitChainsLateJobsInstance), w) = false) ∧
    ∀ w : List Bool, w.length ≤ p.eval
      (bitEncode (([2, 3], [(0, 1)], 0) : F3UnitChainsLateJobsInstance)).length →
      R (bitEncode (([2, 3], [(0, 1)], 0) : F3UnitChainsLateJobsInstance), w) = false := by
  obtain ⟨p, R, hR, hiff⟩ := o2UnitChainsNoWaitLateJobs_mem_NP
  refine ⟨p, R, hR, (hiff _).mp yes_instance, (hiff _).mp chain_bound_instance,
    fun w hw => ?_, fun w hw => ?_⟩
  · cases hv : R (bitEncode (([1], [], 0) : F3UnitChainsLateJobsInstance), w)
    · rfl
    · have h := (hiff _).mpr ⟨w, hw, hv⟩
      rw [no_instance] at h
      exact absurd h (by decide)
  · cases hv : R (bitEncode (([2, 3], [(0, 1)], 0) : F3UnitChainsLateJobsInstance), w)
    · rfl
    · have h := (hiff _).mpr ⟨w, hw, hv⟩
      rw [chain_instance] at h
      exact absurd h (by decide)

/-- The unchained two-job instance is a yes-instance. -/
example : o2UnitChainsNoWaitLateJobsDec
    (bitEncode (([2, 3], [], 0) : F3UnitChainsLateJobsInstance)) = true :=
  unchained_instance

end MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitLateJobs
