/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsTotalTardinessMpmOpenShopTwoMachinesUnitChainsTotalTardinessMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Tests for membership in NP of the two-machine unit-chain total-tardiness problem
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsTotalTardiness

open MetaMathlibExt.BitstringEncoding
open MPMOpenShopTwoMachinesUnitChainsLateJobs (MPMOpenShopTwoMachinesUnitChainsLateJobsInstance)

private def chainInstance : MPMOpenShopTwoMachinesUnitChainsLateJobsInstance :=
  ([[0], [1]], [1, 3], [(0, 1)], 2)

open MultipurposeFlowShopPrecedenceMakespan (completionTime Prec)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule IsMPMOpenShopPrecedenceSchedule)
open MPMOpenShopTwoMachinesUnitChainsLateJobs (WellFormed)

private lemma edge_lt {j k : ℕ} (h : (j, k) ∈ chainInstance.2.2.1) : j < k := by
  have he : (j, k) = (0, 1) := by simpa [chainInstance] using h
  rw [Prod.mk.injEq] at he
  omega

private lemma chain_wellFormed : WellFormed chainInstance := by
  refine ⟨⟨by decide, ?_, by decide⟩, ?_, ⟨by decide, ?_, ?_, ?_, ?_⟩⟩
  · intro l hl k hk
    simp [chainInstance] at hl
    rcases hl with rfl | rfl <;> simp_all
  · intro l hl
    simp [chainInstance] at hl
    rcases hl with rfl | rfl <;> decide
  · intro a ha
    have he : a = (0, 1) := by simpa [chainInstance] using ha
    subst a
    decide
  · intro a ha b hb _
    have he : a = (0, 1) := by simpa [chainInstance] using ha
    have hf : b = (0, 1) := by simpa [chainInstance] using hb
    exact he.trans hf.symm
  · intro a ha b hb _
    have he : a = (0, 1) := by simpa [chainInstance] using ha
    have hf : b = (0, 1) := by simpa [chainInstance] using hb
    exact he.trans hf.symm
  · intro j h
    have hlt {u v : ℕ} (h : Relation.TransGen (fun a b => (a, b) ∈ chainInstance.2.2.1) u v) :
        u < v := by
      induction h with
      | single h => exact edge_lt h
      | tail _ h ih => exact ih.trans (edge_lt h)
    exact (Nat.lt_irrefl _) (hlt h)

private lemma chain_accepted :
    mpmOpenShopTwoMachinesUnitChainsTotalTardinessDec (bitEncode chainInstance) = true := by
  classical
  simp only [mpmOpenShopTwoMachinesUnitChainsTotalTardinessDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  refine ⟨chain_wellFormed, ?_⟩
  let σ (j : Fin chainInstance.2.1.length) (s : Fin chainInstance.1.length) := 2 * j.val + s.val
  let a (_ : Fin chainInstance.2.1.length) (s : Fin chainInstance.1.length) : Fin 2 := s
  refine ⟨σ, a, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro j s
    fin_cases j <;> fin_cases s <;> decide
  · intro j s t
    fin_cases j <;> fin_cases s <;> fin_cases t <;> decide
  · intro j s k t hne _
    have htime : σ j s ≠ σ k t := by
      intro he
      change 2 * j.val + s.val = 2 * k.val + t.val at he
      have hs : s.val < 2 := s.isLt
      have ht : t.val < 2 := t.isLt
      have hj : j.val = k.val := by omega
      have hst : s.val = t.val := by omega
      exact hne (Prod.ext (Fin.ext hj) (Fin.ext hst))
    simp [Nat.Ico_succ_singleton, htime]
  · intro j k h s
    fin_cases j <;> fin_cases k <;> fin_cases s <;>
      simp [Prec, chainInstance] at h <;> decide
  · decide +revert

private abbrev tightBudget : MPMOpenShopTwoMachinesUnitChainsLateJobsInstance :=
  ([[0], [1]], [1, 3], [(0, 1)], 1)

private lemma tight_budget_rejected :
    mpmOpenShopTwoMachinesUnitChainsTotalTardinessDec (bitEncode tightBudget) = false := by
  classical
  simp only [mpmOpenShopTwoMachinesUnitChainsTotalTardinessDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨_, σ, _, ⟨⟨_, hjob, _⟩, harc⟩, hbudget⟩
  have hne (j : Fin tightBudget.2.1.length) : σ j 0 ≠ σ j 1 := by
    simpa [Nat.Ico_succ_singleton] using hjob j 0 1 (by decide)
  let C := completionTime (fun _ _ => 1) σ
  have hC (j : Fin tightBudget.2.1.length) (s : Fin tightBudget.1.length) :
      σ j s + 1 ≤ C j := Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s)
  have h₀ : 2 ≤ C 0 := by have := hne 0; have := hC 0 0; have := hC 0 1; omega
  have hp₀ : C 0 ≤ σ 1 0 := harc 0 1 (by unfold Prec; decide) 0
  have hp₁ : C 0 ≤ σ 1 1 := harc 0 1 (by unfold Prec; decide) 1
  have h₁ : 4 ≤ C 1 := by have := hne 1; have := hC 1 0; have := hC 1 1; omega
  change (∑ j : Fin 2, (C j - tightBudget.2.1.get j)) ≤ 1 at hbudget
  rw [Fin.sum_univ_two] at hbudget
  change (C 0 - 1) + (C 1 - 3) ≤ 1 at hbudget
  omega

private def invalidStage : MPMOpenShopTwoMachinesUnitChainsLateJobsInstance :=
  ([[0], [0]], [1, 3], [(0, 1)], 2)

private lemma invalid_stage_rejected :
    mpmOpenShopTwoMachinesUnitChainsTotalTardinessDec (bitEncode invalidStage) = false := by
  classical
  simp only [mpmOpenShopTwoMachinesUnitChainsTotalTardinessDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  exact fun h => (by decide : ¬ (invalidStage.1.map List.toFinset).Nodup) h.1.1.2.2

example :
    ∃ p : Polynomial ℕ, ∃ verify : (List Bool × List Bool) → Bool,
      Cslib.Complexity.IsPolyTime verify ∧
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode chainInstance).length ∧
        verify (bitEncode chainInstance, w)) ∧
      (∀ w : List Bool, w.length ≤ p.eval (bitEncode tightBudget).length →
        verify (bitEncode tightBudget, w) = false) ∧
      (∀ w : List Bool, w.length ≤ p.eval (bitEncode invalidStage).length →
        verify (bitEncode invalidStage, w) = false) ∧
      (∀ w : List Bool, w.length ≤ p.eval 0 → verify ([], w) = false) := by
  obtain ⟨p, verify, hp, hv⟩ := mpmOpenShopTwoMachinesUnitChainsTotalTardiness_mem_NP
  have hno {x : List Bool} (hx : mpmOpenShopTwoMachinesUnitChainsTotalTardinessDec x = false)
      (w : List Bool) (hw : w.length ≤ p.eval x.length) : verify (x, w) = false := by
    cases he : verify (x, w) with
    | false => rfl
    | true => simpa [hx] using (hv x).mpr ⟨w, hw, he⟩
  exact ⟨p, verify, hp, (hv _).mp chain_accepted, hno tight_budget_rejected,
    hno invalid_stage_rejected, hno (x := []) rfl⟩

end MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsTotalTardiness
