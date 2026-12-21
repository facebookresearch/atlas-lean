/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardinessMemNP

/-! # Boundary cases for the two-processor tardiness verifier -/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardinessMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open TwoProcessorUnitChainsTotalTardiness
open PrecedenceUnitTaskTardiness (PrecedenceUnitTaskTardinessInstance Prec)
open ChainsUnitTaskTardiness (IsChainLike ImmediatePredecessor)

private abbrev emptyJobs : PrecedenceUnitTaskTardinessInstance := (([], 0), [])

-- A strict partial order, but job zero has two immediate successors.
private abbrev fork : PrecedenceUnitTaskTardinessInstance :=
  (([(1, 1, 3), (1, 1, 3), (1, 1, 3)], 0), [(0, 1), (0, 2)])

-- The same polynomial-time verifier admits a short witness for zero jobs but no short
-- witness for the fork, even though all three jobs can meet their deadlines.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode emptyJobs).length ∧
      R (bitEncode emptyJobs, w) = true) ∧
    ∀ w : List Bool, w.length ≤ p.eval (bitEncode fork).length → R (bitEncode fork, w) = false := by
  have hy : twoProcessorUnitChainsTotalTardinessDec (bitEncode emptyJobs) = true := by
    simp only [twoProcessorUnitChainsTotalTardinessDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨⟨by simp, by simp,
      { irrefl := by simp [Prec, emptyJobs], trans := by simp [Prec, emptyJobs] },
      by simp [IsChainLike, ImmediatePredecessor, Prec, emptyJobs]⟩, fun _ => 0, ?_, ?_, ?_⟩
    · intro u
      exact (Finset.card_filter_le _ _).trans (by decide)
    · simp [Prec, emptyJobs]
    · decide
  have hn : ¬ IsChainLike fork := by
    intro hc
    have h₁ : ImmediatePredecessor fork (0 : Fin 3) (1 : Fin 3) := by
      unfold ImmediatePredecessor Prec
      decide
    have h₂ : ImmediatePredecessor fork (0 : Fin 3) (2 : Fin 3) := by
      unfold ImmediatePredecessor Prec
      decide
    exact absurd (hc.2 _ _ _ h₁ h₂) (by decide)
  obtain ⟨p, R, hR, he⟩ := twoProcessorUnitChainsTotalTardiness_mem_NP
  refine ⟨p, R, hR, (he _).mp hy, fun w hw => ?_⟩
  by_contra! h
  have hyes := (he (bitEncode fork)).mpr ⟨w, hw, by simpa using h⟩
  simp [twoProcessorUnitChainsTotalTardinessDec, bitDecode_bitEncode, WellFormed, hn] at hyes

end CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardinessMemNP
