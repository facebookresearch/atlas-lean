/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumInferredRegularExpressionDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumInferredRegularExpression

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumInferredRegularExpressionInstance) :
    minimumInferredRegularExpressionDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumInferredRegularExpressionFeasible i := by
  simp [minimumInferredRegularExpressionDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := MinimumInferredRegularExpressionInstance

/-- The letter `0` matches the word `0`: accepted with `K = 1`. -/
example :
    minimumInferredRegularExpressionDec (bitEncode ((1, [[0]], [], 1) : Inst)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide,
    .char 0, by simp [Cslib.Language.KleeneConverse.regexLetters],
    by simp [symbolOccurrences], by simp <;> rfl, by simp⟩

/-- No expression both matches and rejects the word `0`. -/
private theorem both_infeasible :
    ¬ MinimumInferredRegularExpressionFeasible ((1, [[0]], [[0]], 1)) := by
  rintro ⟨E, -, -, hs, ht⟩
  exact ht _ (List.mem_singleton_self _) (hs _ (List.mem_singleton_self _))

/-- The decision problem rejects the well-formed instance with the word `0` on both sides. -/
example : WellFormed ((1, [[0]], [[0]], 1) : Inst) ∧
    minimumInferredRegularExpressionDec
      (bitEncode ((1, [[0]], [[0]], 1) : Inst)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  cases h : minimumInferredRegularExpressionDec (bitEncode ((1, [[0]], [[0]], 1) : Inst))
  · rfl
  · exact absurd ((dec_bitEncode _).1 h).2 both_infeasible

/-- Symbol occurrences count letters only: `(0 1)* + ε` has two. -/
example : symbolOccurrences ((RegularExpression.char 0 * .char 1).star + 1 :
    RegularExpression ℕ) = 2 := rfl

/-- The bound must be positive, although `ε` matches the empty word with no letter. -/
example : MinimumInferredRegularExpressionFeasible ((1, [[]], [], 0)) ∧
    ¬ WellFormed ((1, [[]], [], 0) : Inst) :=
  ⟨⟨.epsilon, by simp [Cslib.Language.KleeneConverse.regexLetters],
    by simp [symbolOccurrences], by simp, by simp⟩,
    by unfold WellFormed; decide⟩

/-- A word over a letter outside the alphabet is malformed. -/
example : ¬ WellFormed ((1, [[1]], [], 1) : Inst) := by
  unfold WellFormed; decide

/-- `0*` matches every word over `0`, and has one letter. -/
example : MinimumInferredRegularExpressionFeasible ((1, [[], [0], [0, 0]], [], 1)) := by
  refine ⟨(RegularExpression.char 0).star, by simp [Cslib.Language.KleeneConverse.regexLetters],
    by simp [symbolOccurrences], fun s hs => ?_, by simp⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rw [RegularExpression.matches'_star, RegularExpression.matches'_char, Language.mem_kstar]
  rcases hs with rfl | rfl | rfl
  · exact ⟨[], rfl, by simp⟩
  · exact ⟨[[0]], rfl, by simp <;> rfl⟩
  · exact ⟨[[0], [0]], rfl, by simp <;> rfl⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumInferredRegularExpressionDec [true] = false := by
  have h : bitDecode (α := MinimumInferredRegularExpressionInstance) [true] = none := rfl
  simp [minimumInferredRegularExpressionDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumInferredRegularExpression
