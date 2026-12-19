/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChainsUnitReleaseWeightedCompletionChainsUnitReleaseWeightedCompletionMemNP
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for NP membership of weighted completion time with chains
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitReleaseWeightedCompletion

open BitstringEncoding ComplexityTheory
open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)

private abbrev chain (K : ℕ) : ChainsUnitReleaseWeightedCompletionInstance :=
  ([(2, 2), (4, 3)], [(0, 1)], K)

private theorem chain_path (K : ℕ) (j k : Job (chain K)) (h : Precedes (chain K) j k) :
    j.val = 0 ∧ k.val = 1 := by
  have edge (a b : Job (chain K)) (he : Arc (chain K) a b) : a.val = 0 ∧ b.val = 1 := by
    simpa [Arc, chain] using he
  induction h with
  | single he => exact edge _ _ he
  | tail _ he ih => exact ⟨ih.1, (edge _ _ he).2⟩

private theorem chain_formed (K : ℕ) : WellFormed (chain K) := by
  refine ⟨by simp, by simp, by simp, fun j h => ?_⟩
  have := chain_path K j j h
  omega

private theorem chain_yes :
    chainsUnitReleaseWeightedCompletionDec (bitEncode (chain 21)) = true := by
  have hf : ChainsUnitReleaseWeightedCompletionFeasible (chain 21) := by
    refine ⟨fun j => 2 + 2 * j.val, ?_, by decide, ?_, by decide⟩
    · unfold IsOneProcessorSchedule
      decide
    · intro j k h
      obtain ⟨hj, hk⟩ := chain_path 21 j k h
      simp [hj, hk]
  simp [chainsUnitReleaseWeightedCompletionDec, chain_formed, hf]

private theorem chain_no :
    chainsUnitReleaseWeightedCompletionDec (bitEncode (chain 20)) = false := by
  have hf : ¬ ChainsUnitReleaseWeightedCompletionFeasible (chain 20) := by
    rintro ⟨σ, -, hr, -, hc⟩
    have h₀ : 2 ≤ σ 0 := hr 0
    have h₁ : 4 ≤ σ 1 := hr 1
    change (∑ j : Fin 2, weight (chain 20) j * (σ j + 1)) ≤ 20 at hc
    rw [Fin.sum_univ_two] at hc
    change 2 * (σ 0 + 1) + 3 * (σ 1 + 1) ≤ 20 at hc
    omega
  simp [chainsUnitReleaseWeightedCompletionDec, hf]

private abbrev cycle : ChainsUnitReleaseWeightedCompletionInstance :=
  ([(2, 2), (4, 3)], [(0, 1), (1, 0)], 100)

private theorem cycle_no :
    chainsUnitReleaseWeightedCompletionDec (bitEncode cycle) = false := by
  have h : ¬ WellFormed cycle := by
    intro hw
    exact hw.2.2.2 0 (.tail (b := 1) (.single (by unfold Arc; decide)) (by unfold Arc; decide))
  simp [chainsUnitReleaseWeightedCompletionDec, h]

/-- The same polynomial verifier has a bounded witness for the tight feasible chain and none
for the smaller budget, the cyclic instance, or the truncated encoding. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode (chain 21)).length ∧ R (bitEncode (chain 21), w)) ∧
    (¬ ∃ w, w.length ≤ p.eval (bitEncode (chain 20)).length ∧ R (bitEncode (chain 20), w)) ∧
    (¬ ∃ w, w.length ≤ p.eval (bitEncode cycle).length ∧ R (bitEncode cycle, w)) ∧
    (¬ ∃ w, w.length ≤ p.eval 1 ∧ R ([true], w)) := by
  obtain ⟨p, R, hR, h⟩ := chainsUnitReleaseWeightedCompletion_mem_NP
  have ht : chainsUnitReleaseWeightedCompletionDec [true] = false := by
    have hd : bitDecode (α := ChainsUnitReleaseWeightedCompletionInstance) [true] = none := rfl
    simp [chainsUnitReleaseWeightedCompletionDec, hd]
  refine ⟨p, R, hR, (h _).mp chain_yes, ?_, ?_, ?_⟩
  · rw [← h, chain_no]
    decide
  · rw [← h, cycle_no]
    decide
  · change ¬ ∃ w, w.length ≤ p.eval ([true] : List Bool).length ∧ R ([true], w)
    rw [← h, ht]
    decide

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitReleaseWeightedCompletion
