/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.NumericalMatchingWithTargetSums
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Tactic.FinCases

namespace CSLibExtTest.Complexity.NPComplete.NumericalMatchingWithTargetSums

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.NumericalMatchingWithTargetSums

private abbrev yesInstance : NumericalMatchingWithTargetSumsInstance :=
  ([1, 4], [2, 7], [11, 3])

private abbrev noInstance : NumericalMatchingWithTargetSumsInstance :=
  ([1, 4], [2, 7], [11, 4])

private abbrev malformedInstance : NumericalMatchingWithTargetSumsInstance :=
  ([1, 4], [2], [3, 4])

private theorem accepts :
    numericalMatchingWithTargetSumsDec (bitEncode yesInstance) = true := by
  have hw : WellFormed yesInstance := by unfold WellFormed; decide
  have hf : NumericalMatchingWithTargetSumsFeasible yesInstance :=
    ⟨Equiv.swap 0 1, Equiv.swap 0 1, by decide⟩
  simp [numericalMatchingWithTargetSumsDec, hw, hf]

private theorem rejects :
    numericalMatchingWithTargetSumsDec (bitEncode noInstance) = false := by
  have hf : ¬ NumericalMatchingWithTargetSumsFeasible noInstance := by
    rintro ⟨σ, τ, h⟩
    have he := h (1 : Fin 2)
    generalize σ (1 : Fin 2) = j at he
    generalize τ (1 : Fin 2) = k at he
    fin_cases j <;> fin_cases k <;> contradiction
  simp [numericalMatchingWithTargetSumsDec, hf]

private theorem rejects_malformed :
    numericalMatchingWithTargetSumsDec (bitEncode malformedInstance) = false := by
  have hw : ¬ WellFormed malformedInstance := by unfold WellFormed; decide
  simp [numericalMatchingWithTargetSumsDec, hw]

example : ∃ (p : Polynomial ℕ) (verify : List Bool × List Bool → Bool),
    IsPolyTime verify ∧
    (∃ w, w.length ≤ p.eval (bitEncode yesInstance).length ∧
      verify (bitEncode yesInstance, w) = true) ∧
    (∀ w, w.length ≤ p.eval (bitEncode noInstance).length →
      verify (bitEncode noInstance, w) = false) ∧
    (∀ w, w.length ≤ p.eval (bitEncode malformedInstance).length →
      verify (bitEncode malformedInstance, w) = false) := by
  obtain ⟨p, verify, hpoly, hverify⟩ := numericalMatchingWithTargetSums_npComplete.1
  refine ⟨p, verify, hpoly, (hverify _).1 accepts, ?_, ?_⟩
  · intro w hw
    cases h : verify (bitEncode noInstance, w)
    · rfl
    · have he := (hverify _).2 ⟨w, hw, h⟩
      rw [rejects] at he
      contradiction
  · intro w hw
    cases h : verify (bitEncode malformedInstance, w)
    · rfl
    · have he := (hverify _).2 ⟨w, hw, h⟩
      rw [rejects_malformed] at he
      contradiction

open Cslib.CookLevin (encodeCNF satDec)
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF)

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    numericalMatchingWithTargetSumsDec (f (encodeCNF [[(0, true)]])) = true ∧
    numericalMatchingWithTargetSumsDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false := by
  obtain ⟨f, hf, h⟩ := numericalMatchingWithTargetSums_npComplete.2 satDec
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h]
    apply Bool.eq_false_iff.mpr
    intro hfalse
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp hfalse
    have h₁ : v 0 = true := by simpa using hv [(0, true)] (by simp)
    have h₂ : v 0 = false := by simpa using hv [(0, false)] (by simp)
    exact Bool.noConfusion (h₁.symm.trans h₂)

end CSLibExtTest.Complexity.NPComplete.NumericalMatchingWithTargetSums
