/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquationsNonnegativeIntegerSolutionLinearEquationsMemNP

/-! # Tests for NP membership of non-negative integer linear equations -/

namespace CSLibExtTest.Complexity.NPComplete
namespace NonnegativeIntegerSolutionLinearEquationsNonnegativeIntegerSolutionLinearEquationsMemNP

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open MetaMathlibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquations
open MetaMathlibExt.Complexity.NPComplete.IntegerProgramming (dot toInt)

private def feasibleSystem : NonnegativeIntegerSolutionLinearEquationsInstance :=
  (2, [([(2, 0), (0, 1)], (1, 0)), ([(0, 1), (2, 0)], (1, 0))])

private def infeasibleSystem : NonnegativeIntegerSolutionLinearEquationsInstance :=
  (2, [([(2, 0), (0, 2)], (1, 0))])

private def malformedSystem : NonnegativeIntegerSolutionLinearEquationsInstance :=
  (1, feasibleSystem.2)

private def emptySystem : NonnegativeIntegerSolutionLinearEquationsInstance :=
  (2 ^ 20, [])

private theorem feasible_accepts :
    nonnegativeIntegerSolutionLinearEquationsDec (bitEncode feasibleSystem) = true := by
  have hw : WellFormed feasibleSystem := by simp [WellFormed, feasibleSystem]
  have hf : NonnegativeIntegerSolutionLinearEquationsFeasible feasibleSystem := by
    refine ⟨[1, 1], rfl, ?_⟩
    intro p hp
    simp [feasibleSystem] at hp
    rcases hp with rfl | rfl <;> decide
  simp [nonnegativeIntegerSolutionLinearEquationsDec, hw, hf, bitDecode_bitEncode]

private theorem infeasible_rejects :
    nonnegativeIntegerSolutionLinearEquationsDec (bitEncode infeasibleSystem) = false := by
  have hf : ¬ NonnegativeIntegerSolutionLinearEquationsFeasible infeasibleSystem := by
    rintro ⟨y, hlen, heq⟩
    rcases y with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [infeasibleSystem] at hlen
    · simp [infeasibleSystem] at hlen
    · have hn : rest = [] := List.eq_nil_of_length_eq_zero (by
        change rest.length + 1 + 1 = 2 at hlen
        omega)
      subst rest
      have h := heq _ (List.mem_singleton_self _)
      change dot [(2, 0), (0, 2)] ([a, b].map fun n : ℕ => (n : ℤ)) = toInt (1, 0) at h
      simp [dot, toInt] at h
      omega
  simp [nonnegativeIntegerSolutionLinearEquationsDec, hf, bitDecode_bitEncode]

private theorem malformed_rejects :
    nonnegativeIntegerSolutionLinearEquationsDec (bitEncode malformedSystem) = false := by
  have hw : ¬ WellFormed malformedSystem := by simp [WellFormed, malformedSystem, feasibleSystem]
  simp [nonnegativeIntegerSolutionLinearEquationsDec, hw, bitDecode_bitEncode]

private theorem empty_accepts :
    nonnegativeIntegerSolutionLinearEquationsDec (bitEncode emptySystem) = true := by
  have hf : NonnegativeIntegerSolutionLinearEquationsFeasible emptySystem :=
    ⟨List.replicate emptySystem.1 0, List.length_replicate, fun _ hp => (List.not_mem_nil hp).elim⟩
  have hw : WellFormed emptySystem := by simp [WellFormed, emptySystem]
  simp [nonnegativeIntegerSolutionLinearEquationsDec, bitDecode_bitEncode, hw, hf]

/-- One polynomial verifier gives certificates for both yes-instances and rejects every bounded
certificate on the infeasible system, the malformed instance and the truncated encoding. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∀ x ∈ [bitEncode feasibleSystem, bitEncode emptySystem],
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) ∧
    ∀ x ∈ [bitEncode infeasibleSystem, bitEncode malformedSystem, [true]],
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hR, hspec⟩ := nonnegativeIntegerSolutionLinearEquations_mem_NP
  have htrunc : nonnegativeIntegerSolutionLinearEquationsDec [true] = false := by
    have h : bitDecode (α := NonnegativeIntegerSolutionLinearEquationsInstance) [true] =
        none := rfl
    simp [nonnegativeIntegerSolutionLinearEquationsDec, h]
  refine ⟨p, R, hR, ?_, ?_⟩
  · intro x hx
    apply (hspec x).mp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact feasible_accepts
    · exact empty_accepts
  · intro x hx w hw
    cases h : R (x, w)
    · rfl
    · have ht := (hspec x).mpr ⟨w, hw, h⟩
      have hf : nonnegativeIntegerSolutionLinearEquationsDec x = false := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact infeasible_rejects
        · exact malformed_rejects
        · exact htrunc
      simp [hf] at ht

end NonnegativeIntegerSolutionLinearEquationsNonnegativeIntegerSolutionLinearEquationsMemNP
end CSLibExtTest.Complexity.NPComplete
