/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PermutationGenerationMemNP
import Mathlib.Tactic.FinCases

/-!
# PERMUTATION GENERATION NP membership tests

The tests decide the swap of two elements, which the subset of both generates and the subset of
one does not, a list that is not a permutation, an element outside `{0, ..., N - 1}` in a subset,
no subsets and an undecodable bit string, and they extract the verifier that NP membership
provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.PermutationGenerationMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PermutationGeneration

-- `σ` swaps `0` and `1`, and the one subset is `{0, 1}`: `σ` itself is the factor.
private def swapBoth : PermutationGenerationInstance := ([1, 0], [[0, 1]])

private theorem swapBoth_accepted : permutationGenerationDec (bitEncode swapBoth) = true := by
  classical
  simp only [permutationGenerationDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed swapBoth; decide,
    fun _ => Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩, fun k x hx => ?_, fun x => ?_⟩
  · exfalso
    apply hx
    fin_cases k
    fin_cases x <;> simp [swapBoth]
  · fin_cases x <;> decide

-- `σ` swaps `0` and `1`, and the one subset is `{0}`: the factor fixes `1`, so it is the identity.
private def swapOne : PermutationGenerationInstance := ([1, 0], [[0]])

private theorem swapOne_rejected : permutationGenerationDec (bitEncode swapOne) = false := by
  classical
  simp only [permutationGenerationDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, τ, hfix, hprod⟩
  have h1 := hfix ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have h₁ : swapOne.2.length = 1 := rfl
  have hl : List.ofFn τ = [τ ⟨0, by decide⟩] := by
    apply List.ext_getElem (by simp only [List.length_ofFn, List.length_singleton, h₁])
    intro i hi _
    have : i = 0 := by rw [List.length_ofFn] at hi; omega
    subst this
    simp
  have := hprod ⟨1, by decide⟩
  rw [hl] at this
  simp only [List.foldl_cons, List.foldl_nil, h1] at this
  simp [swapOne] at this

-- `[0, 0]` is not a permutation.
example : permutationGenerationDec
    (bitEncode (([0, 0], [[0, 1]]) : PermutationGenerationInstance)) = false := by
  classical
  simp only [permutationGenerationDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd h.1 (by unfold WellFormed; decide)

-- A subset element outside `{0, 1}` is malformed.
example : permutationGenerationDec
    (bitEncode (([1, 0], [[0, 2]]) : PermutationGenerationInstance)) = false := by
  classical
  simp only [permutationGenerationDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd h.1 (by unfold WellFormed; decide)

-- At least one subset is required.
example : permutationGenerationDec
    (bitEncode (([0], []) : PermutationGenerationInstance)) = false := by
  classical
  simp only [permutationGenerationDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd h.1 (by unfold WellFormed; decide)

example : permutationGenerationDec [true] = false := by
  have hd : bitDecode (α := PermutationGenerationInstance) [true] = none := rfl
  simp [permutationGenerationDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode swapBoth).length ∧
      R (bitEncode swapBoth, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode swapOne).length →
      R (bitEncode swapOne, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := permutationGeneration_mem_NP
  refine ⟨p, R, hR, (h _).mp swapBoth_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode swapOne, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [swapOne_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.PermutationGenerationMemNP
