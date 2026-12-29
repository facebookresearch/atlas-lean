/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ClassConstrainedKnapsackMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Splitting a class between two knapsacks

Each knapsack has volume one. To pack both units, both need a compartment. Encode the
supply of two by the noncanonical payload `[false]`, so the verifier must handle more
than the image of the encoder.
-/

namespace CSLibExtTest.Complexity.NPComplete.ClassConstrainedKnapsackMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ClassConstrainedKnapsack

private def splitInput (c : ℕ) : List Bool :=
  delimit (delimit [false]) ++ bitEncode (([(1, 1), (1, c)], 2) : List (ℕ × ℕ) × ℕ)

private theorem splitDecision (c : ℕ) : classConstrainedKnapsackDec (splitInput c) ↔ 0 < c := by
  have hd : bitDecode (α := ClassConstrainedKnapsackInstance) (splitInput c) =
      some ([2], [(1, 1), (1, c)], 2) := by
    rw [splitInput, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some]
    simp only [bitDecode_bitEncode]
    rfl
  simp only [classConstrainedKnapsackDec, hd, decide_eq_true_eq]
  simp only [ClassConstrainedKnapsackFeasible, WellFormed, List.length_cons, List.length_nil]
  constructor
  · rintro ⟨-, I, Q, hv, hc, -, hz, ht⟩
    have h : ∑ k : Fin 1, Q k 0 ≤ 1 := hv 0
    have h' : ∑ k : Fin 1, (I k 1).toNat ≤ c := hc 1
    change 2 ≤ ∑ k : Fin 1, ∑ j : Fin 2, Q k j at ht
    rw [Fin.sum_univ_one] at h h' ht
    rw [Fin.sum_univ_two] at ht
    have used : I 0 1 = true := by
      by_contra hn
      have := hz 0 1 (by simpa using hn)
      omega
    rw [used] at h'
    exact h'
  · intro hc
    refine ⟨by simp, fun _ _ => true, fun _ _ => 1, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp
    · intro j; fin_cases j <;> simp [Nat.one_le_iff_ne_zero, hc.ne']
    · intro k; fin_cases k; simp
    · simp
    · simp

private theorem splitVerifier : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∀ c : ℕ,
      (∃ w : List Bool, w.length ≤ p.eval (splitInput c).length ∧ R (splitInput c, w)) ↔
        0 < c := by
  obtain ⟨p, R, hr, spec⟩ := classConstrainedKnapsack_mem_NP
  exact ⟨p, R, hr, fun c => (spec _).symm.trans (splitDecision c)⟩

end CSLibExtTest.Complexity.NPComplete.ClassConstrainedKnapsackMemNP
