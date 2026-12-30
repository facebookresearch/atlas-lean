/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.RegexSquaringEXPSPACEComplete
import CSLibExt.Computability.Complexity.Consequences
import CSLibExt.Computability.Complexity.NEXPSubsetEXPSPACE

/-!
# Tests for universality of regular expressions with squaring

The first tests evaluate concrete token lists: two universal expressions, one of which uses
squaring, two expressions with squaring that are not universal, token lists with a missing operand,
with two languages left at the end and with an unknown token, and a bitstring that encodes no token
list. The last tests derive consequences of the two halves of
`regex_squaring_expspace_complete`, from the namespace
`MetaMathlibExt.Complexity.KeyTheorems.RegexSquaringEXPSPACEComplete`.
-/

public section

namespace CSLibExtTest.Complexity.KeyTheorems.RegexSquaringEXPSPACEComplete

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.RegexSquaringEXPSPACEComplete

private theorem regexUnivDec_encode (toks : List ℕ) :
    regexUnivDec (MetaMathlibExt.BitstringEncoding.bitEncode toks) = true ↔
      evalPostfix toks [] = some Set.univ := by
  simp [regexUnivDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]

private theorem mem_starLang_letters (w : List Bool) :
    w ∈ starLang (Set.union {[false]} {[true]}) := by
  refine ⟨w.map fun b => [b], ?_, fun u hu => ?_⟩
  · induction w with
    | nil => rfl
    | cons b w ih => exact congrArg (b :: ·) ih
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hu
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The square of `(0 ∪ 1)*` is universal. -/
example : regexUnivDec (MetaMathlibExt.BitstringEncoding.bitEncode [2, 3, 5, 6, 7]) = true := by
  rw [regexUnivDec_encode]
  simp only [evalPostfix, Option.some.injEq]
  exact Set.eq_univ_of_forall fun w =>
    ⟨[], w, rfl, mem_starLang_letters [], mem_starLang_letters w⟩

/-- The expression `(0 ∪ 1)* ε ∪ ∅` is universal. -/
example :
    regexUnivDec (MetaMathlibExt.BitstringEncoding.bitEncode [2, 3, 5, 6, 1, 4, 0, 5]) = true := by
  rw [regexUnivDec_encode]
  simp only [evalPostfix, Option.some.injEq]
  exact Set.eq_univ_of_forall fun w =>
    Or.inl ⟨w, [], (List.append_nil w).symm, mem_starLang_letters w, rfl⟩

/-- The square of `ε ∪ 0 ∪ 1` holds the words of length at most two, so it is not universal. -/
example : regexUnivDec (MetaMathlibExt.BitstringEncoding.bitEncode [1, 2, 5, 3, 5, 7]) ≠ true := by
  rw [Ne, regexUnivDec_encode]
  simp only [evalPostfix, Option.some.injEq]
  intro h
  have hs : ∀ u ∈ Set.union (Set.union {[]} {[false]}) {[true]}, u.length ≤ 1 := by
    rintro u ((rfl | rfl) | rfl) <;> simp
  obtain ⟨u, v, huv, hu, hv⟩ := h ▸ Set.mem_univ [true, true, true]
  have h1 := congrArg List.length huv
  have h2 := hs u hu
  have h3 := hs v hv
  rw [List.length_append, List.length_cons, List.length_cons, List.length_cons,
    List.length_nil] at h1
  omega

/-- The expression `(00)*` with the square of `0` misses the word `1`. -/
example : regexUnivDec (MetaMathlibExt.BitstringEncoding.bitEncode [2, 7, 6]) ≠ true := by
  rw [Ne, regexUnivDec_encode]
  simp only [evalPostfix, Option.some.injEq]
  intro h
  obtain ⟨l, hl, hs⟩ := h ▸ Set.mem_univ [true]
  have h1 : true ∈ l.flatten := hl ▸ List.mem_singleton_self true
  obtain ⟨u, hu, hb⟩ := List.mem_flatten.mp h1
  obtain ⟨a, b, rfl, rfl, rfl⟩ := hs u hu
  simp at hb

/-- A concatenation token with one operand makes the evaluation fail. -/
example : regexUnivDec (MetaMathlibExt.BitstringEncoding.bitEncode [2, 4]) ≠ true := by
  rw [Ne, regexUnivDec_encode]
  simp [evalPostfix]

/-- Two languages left on the stack make the evaluation fail, even if one is universal. -/
example : regexUnivDec (MetaMathlibExt.BitstringEncoding.bitEncode [2, 3, 5, 6, 2]) ≠ true := by
  rw [Ne, regexUnivDec_encode]
  simp [evalPostfix]

/-- A token larger than `7` makes the evaluation fail, even after a universal expression. -/
example : regexUnivDec (MetaMathlibExt.BitstringEncoding.bitEncode [2, 3, 5, 6, 8]) ≠ true := by
  rw [Ne, regexUnivDec_encode]
  simp [evalPostfix]

/-- A bitstring that encodes no token list is rejected. -/
example : regexUnivDec [true] = false := rfl

/-- Every problem in nondeterministic exponential time reduces to universality. -/
example (L : DecisionProblem) (hL : L ∈ NEXP) : Cslib.CookLevin.PolyManyOneRed L regexUnivDec :=
  regex_squaring_expspace_complete.2 L
    (MetaMathlibExt.Complexity.KeyTheorems.NEXPSubsetEXPSPACE.nexp_subset_expspace hL)

/-- A polynomial-time algorithm for universality would decide exponential space in polynomial
time. -/
example (h : regexUnivDec ∈ P) : EXPSPACE ⊆ P := fun L hL =>
  (regex_squaring_expspace_complete.2 L hL).mem_P h

/-- If exponential space differs from polynomial time, then universality witnesses it. -/
example (h : ¬ EXPSPACE ⊆ P) : regexUnivDec ∈ EXPSPACE \ P :=
  ⟨regex_squaring_expspace_complete.1, fun hP =>
    h fun L hL => (regex_squaring_expspace_complete.2 L hL).mem_P hP⟩

end CSLibExtTest.Complexity.KeyTheorems.RegexSquaringEXPSPACEComplete
