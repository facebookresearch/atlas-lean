/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.QuadraticCongruencesFactoredMemNP
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the verifier with a factored modulus

Modulo 16 the roots of 4 are two opposite pairs. A list containing just one pair is
closed under negation and contains a feasible root, but is not complete. Use a noncanonical
payload for 4 so the verifier must also handle the original framing of the input.
-/

namespace CSLibExtTest.Complexity.NPComplete.QuadraticCongruencesFactoredMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete QuadraticCongruencesFactored

private def bits (roots : List ℕ) : List Bool :=
  delimit (delimit [false, false] ++ bitEncode ((16, 3) : ℕ × ℕ)) ++
    bitEncode ([(2, 4, roots)] : List (ℕ × ℕ × List ℕ))

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime V ∧
    (∃ w, w.length ≤ p.eval (bits [14, 6, 2, 10]).length ∧ V (bits [14, 6, 2, 10], w)) ∧
    ∀ s ∈ [bits [2, 14], [true]], ¬∃ w, w.length ≤ p.eval s.length ∧ V (s, w) := by
  obtain ⟨p, V, hV, h⟩ := quadraticCongruencesFactored_mem_NP
  refine ⟨p, V, hV, (h _).mp ?_, fun s hs => mt (h s).mpr ?_⟩
  · have hd : bitDecode (α := QuadraticCongruencesFactoredInstance) (bits [14, 6, 2, 10]) =
        some ((4, 16, 3), [(2, 4, [14, 6, 2, 10])]) := by decide
    simp only [quadraticCongruencesFactoredDec, hd, decide_eq_true_eq]
    refine ⟨⟨by unfold QuadraticCongruences.WellFormed; decide, ?_, by decide, by decide⟩,
      2, by decide, by decide, by decide⟩
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨Nat.prime_two, by decide, by decide, by decide, by decide⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · have hd : bitDecode (α := QuadraticCongruencesFactoredInstance) (bits [2, 14]) =
          some ((4, 16, 3), [(2, 4, [2, 14])]) := by decide
      simp only [quadraticCongruencesFactoredDec, hd, decide_eq_true_eq]
      rintro ⟨⟨-, hf, -⟩, -⟩
      exact absurd ((hf _ (List.mem_singleton_self _)).2.2.2.2 6 (by decide) (by decide))
        (by decide)
    · have hd : bitDecode (α := QuadraticCongruencesFactoredInstance) [true] = none := rfl
      simp [quadraticCongruencesFactoredDec, hd]

-- The empty product is a valid factorization of one.
example : quadraticCongruencesFactoredDec
    (bitEncode (((1, 1, 2), []) : QuadraticCongruencesFactoredInstance)) = true := by
  simp only [quadraticCongruencesFactoredDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨⟨by unfold QuadraticCongruences.WellFormed; decide, by simp, by decide, rfl⟩,
    1, by decide, by decide, by decide⟩

-- Even a complete list of roots cannot make a composite base into a prime.
example : quadraticCongruencesFactoredDec (bitEncode
    (((1, 4, 2), [(4, 1, [1, 3])]) : QuadraticCongruencesFactoredInstance)) = false := by
  simp only [quadraticCongruencesFactoredDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, hf, -⟩, -⟩
  exact absurd (hf _ (List.mem_singleton_self _)).1 (by norm_num)

end CSLibExtTest.Complexity.NPComplete.QuadraticCongruencesFactoredMemNP
