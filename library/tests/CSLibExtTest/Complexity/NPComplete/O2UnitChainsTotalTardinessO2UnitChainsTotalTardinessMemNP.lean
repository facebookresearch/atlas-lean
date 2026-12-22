/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.O2UnitChainsTotalTardinessO2UnitChainsTotalTardinessMemNP
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for two-machine open-shop total tardiness

The examples exercise a precedence chain, both machine and job separation, positive tardiness,
a tight due date, an infeasible bound, malformed arcs, and failed decoding.
-/

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.O2UnitChainsTotalTardiness
open MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs
open MetaMathlibExt.Complexity.NPComplete.UnitOpenShopOutTreeMaxLateness
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan (Prec)

private def chainSchedule (k : Fin 2) (j : Fin 2) : ℕ := 2 * j.val + k.val

private lemma chain_schedule : IsUnitOpenShopSchedule 2 2 [(0, 1)] chainSchedule := by
  refine ⟨?_, ?_, ?_⟩
  · intro k j j' h
    apply Fin.ext
    dsimp [chainSchedule] at h
    omega
  · intro j k k' h
    apply Fin.ext
    dsimp [chainSchedule] at h
    omega
  · intro i j hij k k'
    simp only [Prec, List.mem_singleton, Prod.mk.injEq] at hij
    dsimp [chainSchedule]
    have hk := k.isLt
    have hk' := k'.isLt
    omega

private lemma chain_wellFormed (d₀ d₁ K : ℕ) : WellFormed ([d₀, d₁], [(0, 1)], K) := by
  refine ⟨by simp, by simp, by simp, by simp, ?_⟩
  intro i hi
  have increasing {a b : ℕ}
      (h : Relation.TransGen (fun a b => (a, b) ∈ [(0, 1)]) a b) : a < b := by
    induction h with
    | single h => simp only [List.mem_singleton, Prod.mk.injEq] at h; omega
    | tail _ h ih => simp only [List.mem_singleton, Prod.mk.injEq] at h; omega
  exact (lt_irrefl i) (increasing hi)

private lemma positive_tardiness :
    o2UnitChainsTotalTardinessDec (bitEncode (([1, 3], [(0, 1)], 2) :
      F3UnitChainsLateJobsInstance)) = true := by
  classical
  simp only [o2UnitChainsTotalTardinessDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨chain_wellFormed 1 3 2, chainSchedule, chain_schedule, ?_⟩
  decide

example :
    o2UnitChainsTotalTardinessDec (bitEncode (([2, 4], [(0, 1)], 0) :
      F3UnitChainsLateJobsInstance)) = true := by
  classical
  simp only [o2UnitChainsTotalTardinessDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨chain_wellFormed 2 4 0, chainSchedule, chain_schedule, ?_⟩
  decide

example :
    o2UnitChainsTotalTardinessDec (bitEncode (([0], [], 1) :
      F3UnitChainsLateJobsInstance)) = false := by
  classical
  simp only [o2UnitChainsTotalTardinessDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, σ, hs, ht⟩
  have hn : σ 0 0 ≠ σ 1 0 := fun he => by
    have h := hs.2.1 0 he
    have : (0 : Fin 2) ≠ 1 := by decide
    exact this h
  have hmax : 1 ≤ max (σ 0 0) (σ 1 0) := by omega
  simp at ht
  omega

example :
    o2UnitChainsTotalTardinessDec (bitEncode (([2, 4], [(0, 2)], 10) :
      F3UnitChainsLateJobsInstance)) = false := by
  classical
  simp only [o2UnitChainsTotalTardinessDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  intro h
  have hb := h.1.2.1 (0, 2) (by simp)
  simp at hb

example : o2UnitChainsTotalTardinessDec [] = false := by
  classical
  rfl

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode (([1, 3], [(0, 1)], 2) :
      F3UnitChainsLateJobsInstance)).length ∧
      R (bitEncode (([1, 3], [(0, 1)], 2) : F3UnitChainsLateJobsInstance), w) = true) ∧
    ∀ w, w.length ≤ p.eval 0 → R ([], w) = false := by
  obtain ⟨p, R, hR, hspec⟩ := o2UnitChainsTotalTardiness_mem_NP
  refine ⟨p, R, hR, (hspec _).mp positive_tardiness, ?_⟩
  intro w hw
  cases hr : R ([], w) with
  | false => rfl
  | true =>
    have h := (hspec []).mpr ⟨w, hw, hr⟩
    have hn : o2UnitChainsTotalTardinessDec [] = false := rfl
    rw [hn] at h
    contradiction
