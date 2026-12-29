/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DiscreteTimeCostTradeoffMemNP

/-!
# DISCRETE TIME-COST TRADEOFF NP membership tests

For every budget `b`, the tests decide a project of two activities in a chain with due date `4`,
which is a yes-instance exactly when `5 ≤ b`, and read the same answer off the verifier that
`discreteTimeCostTradeoff_mem_NP` provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.DiscreteTimeCostTradeoffMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DiscreteTimeCostTradeoff

-- Activity `0`, with the single alternative `(2, 1)`, precedes activity `1`, with the
-- alternatives `(1, 4)` and `(3, 0)`; the due date is `4` and the budget `b`.
private def lineTwo (b : ℕ) : DiscreteTimeCostTradeoffInstance :=
  (2, [(0, 1)], [[(2, 1)], [(1, 4), (3, 0)]], 4, b)

-- Activity `1` starts at time `2` at the earliest, so only its alternative `(1, 4)` meets the
-- due date, and the chosen costs add up to `1 + 4 = 5`.
private theorem lineTwo_iff (b : ℕ) :
    discreteTimeCostTradeoffDec (bitEncode (lineTwo b)) = true ↔ 5 ≤ b := by
  classical
  simp only [discreteTimeCostTradeoffDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro ⟨-, σ, hσ, ⟨S, hS, hd⟩, hb⟩
    have h₀ := hσ 0 (by simp [lineTwo])
    have h₁ := hσ 1 (by simp [lineTwo])
    have harc := hS (0, 1) (by simp [lineTwo])
    have hdue := hd 1 (by simp [lineTwo])
    simp only [lineTwo, alternatives, List.getD_cons_zero, List.getD_cons_succ,
      List.length_cons, List.length_nil] at h₀ h₁
    obtain h₀' : σ 0 = 0 := by omega
    rcases (by omega : σ 1 = 0 ∨ σ 1 = 1) with h₁' | h₁'
    · simpa [lineTwo, cost, alternatives, Finset.sum_range_succ, h₀', h₁'] using hb
    · simp [lineTwo, time, alternatives, h₀', h₁'] at harc hdue
      omega
  · intro hb
    refine ⟨?_, fun _ => 0, fun v hv => ?_, ⟨fun v => if v = 0 then 0 else 2, fun a ha => ?_,
      fun v hv => ?_⟩, ?_⟩
    · simp [WellFormed, lineTwo]
    · simp only [lineTwo] at hv
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> simp [lineTwo, alternatives]
    · simp only [lineTwo, List.mem_singleton] at ha
      subst ha
      simp [lineTwo, time, alternatives]
    · simp only [lineTwo] at hv
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> simp [lineTwo, time, alternatives]
    · simpa [lineTwo, cost, alternatives, Finset.sum_range_succ] using hb

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∀ b : ℕ,
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode (lineTwo b)).length ∧
        R (bitEncode (lineTwo b), w) = true) ↔ 5 ≤ b := by
  obtain ⟨p, R, hR, h⟩ := discreteTimeCostTradeoff_mem_NP
  exact ⟨p, R, hR, fun b => (h _).symm.trans (lineTwo_iff b)⟩

end CSLibExtTest.Complexity.NPComplete.DiscreteTimeCostTradeoffMemNP
