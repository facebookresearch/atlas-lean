/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitJobShopReleaseWeightedUnitJobShopReleaseWeightedMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! # Certificate tests for two-machine unit-time job shop -/

namespace MetaMathlibExt.Complexity.NPComplete.UnitJobShopReleaseWeighted

open BitstringEncoding JobShopScheduling

private def instanceWithBound (K : ℕ) : UnitJobShopReleaseWeightedInstance :=
  ((2, [[(1, 1), (1, 2)], [(1, 2)]], K), [(2, 3), (3, 0)])

private theorem small_wellFormed (K : ℕ) : WellFormed (instanceWithBound K) := by
  have h : ∀ (a b : ℕ), (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) →
      a = 1 ∧ 1 ≤ b ∧ b ≤ 2 := by
    intro a b hab
    omega
  simpa [WellFormed, instanceWithBound, List.isChain_cons_cons] using h

private theorem small_feasible : UnitJobShopReleaseWeightedFeasible (instanceWithBound 12) := by
  let i := (instanceWithBound 12).1
  let σ (t : Task i) : ℕ := if t.1.val = 0 then t.2.val + 2 else 4
  let C (j : Fin i.2.1.length) : ℕ := if j.val = 0 then 4 else 5
  refine ⟨σ, ?_, ?_, ?_, ?_, C, ?_, ?_⟩
  · rintro ⟨j, k⟩ ⟨j', k'⟩
    fin_cases j <;> fin_cases j' <;> fin_cases k <;> fin_cases k' <;> decide
  · rintro ⟨j, k⟩ ⟨j', k'⟩
    fin_cases j <;> fin_cases j' <;> fin_cases k <;> fin_cases k' <;> decide
  · intro j k k'
    fin_cases j <;> fin_cases k <;> fin_cases k' <;> decide
  · intro j k
    fin_cases j <;> fin_cases k <;> decide
  · intro j k
    fin_cases j <;> fin_cases k <;> decide
  · change (∑ j : Fin 2, (([(2, 3), (3, 0)] : List (ℕ × ℕ)).getD j (0, 0)).2 * C j) ≤ 12
    rw [Fin.sum_univ_two]
    decide

private theorem tightBound_infeasible :
    ¬ UnitJobShopReleaseWeightedFeasible (instanceWithBound 11) := by
  rintro ⟨σ, _, _, hstep, hrelease, C, hC, hsum⟩
  have hr := hrelease (0 : Fin 2) (0 : Fin 2) rfl
  have hp := hstep (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) rfl
  change 2 ≤ σ ⟨(0 : Fin 2), (0 : Fin 2)⟩ at hr
  change σ ⟨(0 : Fin 2), (0 : Fin 2)⟩ + 1 ≤ σ ⟨(0 : Fin 2), (1 : Fin 2)⟩ at hp
  have hc := hC (0 : Fin 2) (1 : Fin 2) rfl
  change C (0 : Fin 2) = σ ⟨(0 : Fin 2), (1 : Fin 2)⟩ + 1 at hc
  change (∑ j : Fin 2, (([(2, 3), (3, 0)] : List (ℕ × ℕ)).getD j (0, 0)).2 * C j) ≤ 11
    at hsum
  rw [Fin.sum_univ_two] at hsum
  change 3 * C (0 : Fin 2) + 0 * C (1 : Fin 2) ≤ 11 at hsum
  omega

private def malformed : UnitJobShopReleaseWeightedInstance :=
  ((2, [[(1, 1), (1, 1)]], 12), [(2, 3)])

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (instanceWithBound 12)).length ∧
      R (bitEncode (instanceWithBound 12), w)) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (instanceWithBound 11)).length →
      R (bitEncode (instanceWithBound 11), w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode malformed).length →
      R (bitEncode malformed, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval 1 → R ([true], w) = false) := by
  obtain ⟨p, R, hpoly, hspec⟩ := unitJobShopReleaseWeighted_mem_NP
  refine ⟨p, R, hpoly, ?_, ?_, ?_, ?_⟩
  · apply (hspec _).mp
    simp [unitJobShopReleaseWeightedDec, bitDecode_bitEncode, small_wellFormed, small_feasible]
  · intro w hw
    cases h : R (bitEncode (instanceWithBound 11), w)
    · rfl
    · have ha := (hspec _).mpr ⟨w, hw, h⟩
      simp [unitJobShopReleaseWeightedDec, bitDecode_bitEncode, tightBound_infeasible] at ha
  · intro w hw
    cases h : R (bitEncode malformed, w)
    · rfl
    · have ha := (hspec _).mpr ⟨w, hw, h⟩
      simp [unitJobShopReleaseWeightedDec, bitDecode_bitEncode, WellFormed, malformed,
        List.isChain_cons_cons] at ha
  · intro w hw
    cases h : R ([true], w)
    · rfl
    · have ha := (hspec [true]).mpr ⟨w, hw, h⟩
      exact Bool.noConfusion ha

end MetaMathlibExt.Complexity.NPComplete.UnitJobShopReleaseWeighted
