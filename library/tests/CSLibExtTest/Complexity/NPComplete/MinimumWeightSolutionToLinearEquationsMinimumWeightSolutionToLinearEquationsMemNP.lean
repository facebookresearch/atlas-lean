/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import
  CSLibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquationsMinimumWeightSolutionToLinearEquationsMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Certificates for minimum weight solutions to linear equations

The same polynomial-time verifier accepts a sparse nonintegral solution and an empty system,
and rejects a system requiring too many nonzero coordinates, a malformed system, and a
truncated encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace MinimumWeightSolutionToLinearEquationsMinimumWeightSolutionToLinearEquationsMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations
open scoped BigOperators

private abbrev system (rhs : ℕ) : MinimumWeightSolutionToLinearEquationsInstance :=
  (2, [([(0, 2), (0, 0)], (0, 1)), ([(0, 0), (2, 0)], (rhs, 0))], 1)

private theorem sparse :
    minimumWeightSolutionToLinearEquationsDec (bitEncode (system 0)) = true := by
  have hw : WellFormed (system 0) := by unfold WellFormed; decide
  have hs : MinimumWeightSolutionToLinearEquationsFeasible (system 0) := by
    let y (j : Fin 2) : ℚ := if j = 0 then 1 / 2 else 0
    refine ⟨y, ?_, fun e he => ?_⟩
    · have hsub : (Finset.univ.filter fun j => y j ≠ 0) ⊆ ({0} : Finset (Fin 2)) := by
        intro j hj
        have hn := (Finset.mem_filter.mp hj).2
        by_cases h : j = 0
        · simp [h]
        · exact (hn (by simp [y, h])).elim
      simpa [system] using Finset.card_le_card hsub
    · change ∑ j : Fin 2, (intOf (e.1.getD j (0, 0)) : ℚ) * y j = intOf e.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> norm_num [Fin.sum_univ_two, y, intOf]
  simp [minimumWeightSolutionToLinearEquationsDec, bitDecode_bitEncode, hw, hs]

private theorem tooHeavy :
    minimumWeightSolutionToLinearEquationsDec (bitEncode (system 1)) = false := by
  have hs : ¬MinimumWeightSolutionToLinearEquationsFeasible (system 1) := by
    rintro ⟨y, hc, he⟩
    have h₀ := he _ (List.mem_cons_self ..)
    have h₁ := he _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    change ∑ j : Fin 2, (intOf (([(0, 2), (0, 0)] : List (ℕ × ℕ)).getD j (0, 0)) : ℚ) * y j =
      intOf (0, 1) at h₀
    change ∑ j : Fin 2, (intOf (([(0, 0), (2, 0)] : List (ℕ × ℕ)).getD j (0, 0)) : ℚ) * y j =
      intOf (1, 0) at h₁
    have hy₀ : y 0 ≠ 0 := by
      intro hy
      norm_num [Fin.sum_univ_two, intOf, hy] at h₀
    have hy₁ : y 1 ≠ 0 := by
      intro hy
      norm_num [Fin.sum_univ_two, intOf, hy] at h₁
    have hall : (Finset.univ.filter fun j => y j ≠ 0) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ => by fin_cases j <;> assumption
    rw [hall] at hc
    exact (by decide : ¬(2 ≤ 1)) hc
  simp [minimumWeightSolutionToLinearEquationsDec, bitDecode_bitEncode, hs]

private abbrev emptySystem : MinimumWeightSolutionToLinearEquationsInstance := (1024, [], 2)

private theorem emptyAccepts :
    minimumWeightSolutionToLinearEquationsDec (bitEncode emptySystem) = true := by
  have hw : WellFormed emptySystem := by unfold WellFormed; decide
  have hs : MinimumWeightSolutionToLinearEquationsFeasible emptySystem :=
    ⟨fun _ => 0, by simp, by simp⟩
  simp [minimumWeightSolutionToLinearEquationsDec, bitDecode_bitEncode, hw, hs]

private abbrev malformed : MinimumWeightSolutionToLinearEquationsInstance :=
  (2, [([(0, 2)], (0, 1))], 1)

private theorem malformedRejects :
    minimumWeightSolutionToLinearEquationsDec (bitEncode malformed) = false := by
  have hw : ¬WellFormed malformed := by unfold WellFormed; decide
  simp [minimumWeightSolutionToLinearEquationsDec, bitDecode_bitEncode, hw]

private theorem truncatedRejects : minimumWeightSolutionToLinearEquationsDec [true] = false := by
  have h : bitDecode (α := MinimumWeightSolutionToLinearEquationsInstance) [true] = none := rfl
  simp [minimumWeightSolutionToLinearEquationsDec, h]

example : ∃ (p : Polynomial ℕ) (v : (List Bool × List Bool) → Bool),
    IsPolyTime v ∧
    (∃ w, w.length ≤ p.eval (bitEncode (system 0)).length ∧ v (bitEncode (system 0), w)) ∧
    (∃ w, w.length ≤ p.eval (bitEncode emptySystem).length ∧ v (bitEncode emptySystem, w)) ∧
    (∀ w, w.length ≤ p.eval (bitEncode (system 1)).length → v (bitEncode (system 1), w) = false) ∧
    (∀ w, w.length ≤ p.eval (bitEncode malformed).length → v (bitEncode malformed, w) = false) ∧
    (∀ w, w.length ≤ p.eval 1 → v ([true], w) = false) := by
  obtain ⟨p, v, hv, h⟩ := minimumWeightSolutionToLinearEquations_mem_NP
  refine ⟨p, v, hv, (h _).mp sparse, (h _).mp emptyAccepts, ?_, ?_, ?_⟩
  · intro w hw
    exact Bool.eq_false_iff.mpr fun ha => Bool.false_ne_true (tooHeavy.symm.trans
      ((h _).mpr ⟨w, hw, ha⟩))
  · intro w hw
    exact Bool.eq_false_iff.mpr fun ha => Bool.false_ne_true (malformedRejects.symm.trans
      ((h _).mpr ⟨w, hw, ha⟩))
  · intro w hw
    exact Bool.eq_false_iff.mpr fun ha => Bool.false_ne_true (truncatedRejects.symm.trans
      ((h _).mpr ⟨w, hw, ha⟩))

end MinimumWeightSolutionToLinearEquationsMinimumWeightSolutionToLinearEquationsMemNP
end CSLibExtTest.Complexity.NPComplete
