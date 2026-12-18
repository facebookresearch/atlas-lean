/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.AlternatingDonationGame
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the alternating donation game

Check entries of the alternating matrix (and where it differs from the simultaneous one), the
error map, stationary distributions and payoffs of unconditional strategies, the reactive
marginalization of the source's non-uniqueness example, and use the Nash criterion to show that
ALLD is a Nash equilibrium.
-/

namespace DomainsTest.Biology.Ecology.AlternatingDonationGame

open Matrix Set WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
open Domains.Biology.Ecology.AlternatingDonationGame

/- Row `CD` of `M_A` uses `q_DC` and `q_DD`: after `(C, D)` player 2's own last move is `D`. -/
example (p q : Fin 4 → ℝ) :
    alternatingMatrix p q 1 0 = p 1 * q 2 ∧ alternatingMatrix p q 1 3 = (1 - p 1) * (1 - q 3) := by
  simp [alternatingMatrix]

/- Row `DC` of `M_A` uses `q_CC` and `q_CD`, unlike the simultaneous matrix, where player 2
reacts to the same previous pair as player 1. -/
example (p q : Fin 4 → ℝ) :
    alternatingMatrix p q 2 0 = p 2 * q 0 ∧ alternatingMatrix p q 2 2 = (1 - p 2) * q 1 := by
  simp [alternatingMatrix]

/- Each row of `M_A` sums to one, for any real vectors. -/
example (p q : Fin 4 → ℝ) (i : Fin 4) : ∑ j, alternatingMatrix p q i j = 1 := by
  fin_cases i <;> simp [alternatingMatrix, Fin.sum_univ_four] <;> ring

/- With error rate `1/10`, Tit-for-Tat becomes `(9/10, 1/10, 9/10, 1/10)`. -/
example : withErrors (1 / 10) ![1, 0, 1, 0] = ![9 / 10, 1 / 10, 9 / 10, 1 / 10] := by
  ext i
  fin_cases i <;> norm_num [withErrors]

private theorem isStrategy_allD : IsStrategy ![0, 0, 0, 0] := by
  intro i; fin_cases i <;> norm_num

/- ALLD against ALLD: mutual defection is stationary, with payoff `0`. -/
example (b c : ℝ) :
    IsStationary (alternatingMatrix ![0, 0, 0, 0] ![0, 0, 0, 0]) ![0, 0, 0, 1] ∧
      (![0, 0, 0, 1] : Fin 4 → ℝ) ⬝ᵥ payoffX (b - c) (-c) b 0 = 0 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [vecMul_alternatingMatrix]; ext j; fin_cases j <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_four]
  · simp [payoffX, dotProduct, Fin.sum_univ_four]

/- ALLC against ALLC: mutual cooperation is stationary, with payoff `b - c` to each player. -/
example (b c : ℝ) :
    IsStationary (alternatingMatrix ![1, 1, 1, 1] ![1, 1, 1, 1]) ![1, 0, 0, 0] ∧
      (![1, 0, 0, 0] : Fin 4 → ℝ) ⬝ᵥ payoffX (b - c) (-c) b 0 = b - c ∧
      (![1, 0, 0, 0] : Fin 4 → ℝ) ⬝ᵥ payoffY (b - c) (-c) b 0 = b - c := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [vecMul_alternatingMatrix]; ext j; fin_cases j <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_four]
  · simp [payoffX, dotProduct, Fin.sum_univ_four]
  · simp [payoffY, dotProduct, Fin.sum_univ_four]

/- The source's example of a non-unique reactive marginalization: `p = (0, 0, 1, 0)` against
GRIM `(1, 0, 0, 0)` has the stationary distribution `(0, 0, 0, 1)`, which is also one of a
reactive memory-one strategy. -/
example : ∃ p', IsStrategy p' ∧ IsReactive p' ∧
    IsStationary (alternatingMatrix p' ![1, 0, 0, 0]) ![0, 0, 0, 1] := by
  have hp : IsStrategy ![0, 0, 1, 0] := by intro i; fin_cases i <;> norm_num
  have hv : IsStationary (alternatingMatrix ![0, 0, 1, 0] ![1, 0, 0, 0]) ![0, 0, 0, 1] := by
    refine ⟨?_, ?_, ?_⟩
    · rw [vecMul_alternatingMatrix]; ext j; fin_cases j <;> norm_num
    · intro i; fin_cases i <;> norm_num
    · simp [Fin.sum_univ_four]
  obtain ⟨p', hp', hr', hv', -⟩ := exists_reactive_isStationary hp hv
  exact ⟨p', hp', hr', hv'⟩

/- Against ALLD, player 2 never cooperates in a stationary distribution, whatever player 1
does. -/
private theorem coop_zero_vs_allD {p v : Fin 4 → ℝ}
    (hv : IsStationary (alternatingMatrix p ![0, 0, 0, 0]) v) : v 0 = 0 ∧ v 2 = 0 := by
  have h := hv.1
  rw [vecMul_alternatingMatrix] at h
  have h0 := congrFun h 0
  have h2 := congrFun h 2
  simp at h0 h2
  exact ⟨h0.symm, h2.symm⟩

/- ALLD is a Nash equilibrium, checked with the four deterministic reactive deviations. -/
example {b c : ℝ} (hc : 0 < c) :
    ∀ p, IsStrategy p → ∀ v, IsStationary (alternatingMatrix p ![0, 0, 0, 0]) v →
      v ⬝ᵥ payoffX (b - c) (-c) b 0 ≤ (![0, 0, 0, 1] : Fin 4 → ℝ) ⬝ᵥ payoffX (b - c) (-c) b 0 := by
  rw [forall_payoff_le_iff hc.le isStrategy_allD]
  intro d _ v hv
  obtain ⟨h0, h2⟩ := coop_zero_vs_allD hv
  rw [dotProduct_payoffX_donation, dotProduct_payoffX_donation, h0, h2]
  norm_num
  exact mul_nonneg (hv.2.1 1) hc.le

end DomainsTest.Biology.Ecology.AlternatingDonationGame
