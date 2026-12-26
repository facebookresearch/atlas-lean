/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumInferredRegularExpressionUnionFreeDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumInferredRegularExpressionUnionFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MinimumInferredRegularExpression
  (MinimumInferredRegularExpressionInstance symbolOccurrences)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumInferredRegularExpressionInstance) :
    minimumInferredRegularExpressionUnionFreeDec (bitEncode i) = true ↔
      MinimumInferredRegularExpression.WellFormed i ∧
        MinimumInferredRegularExpressionUnionFreeFeasible i := by
  simp [minimumInferredRegularExpressionUnionFreeDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := MinimumInferredRegularExpressionInstance

/-- The letter `0` matches the word `0`: accepted with `K = 1`. -/
example :
    minimumInferredRegularExpressionUnionFreeDec (bitEncode ((1, [[0]], [], 1) : Inst)) = true :=
  (dec_bitEncode _).2 ⟨by unfold MinimumInferredRegularExpression.WellFormed; decide,
    .char 0, trivial, by simp [Cslib.Language.KleeneConverse.regexLetters],
    by simp [symbolOccurrences], by simp <;> rfl, by simp⟩

/-- No expression both matches and rejects the word `0`. -/
private theorem both_infeasible :
    ¬ MinimumInferredRegularExpressionUnionFreeFeasible ((1, [[0]], [[0]], 1)) := by
  rintro ⟨E, -, -, -, hs, ht⟩
  exact ht _ (List.mem_singleton_self _) (hs _ (List.mem_singleton_self _))

/-- The decision problem rejects the well-formed instance with the word `0` on both sides. -/
example : MinimumInferredRegularExpression.WellFormed ((1, [[0]], [[0]], 1) : Inst) ∧
    minimumInferredRegularExpressionUnionFreeDec
      (bitEncode ((1, [[0]], [[0]], 1) : Inst)) = false := by
  refine ⟨by unfold MinimumInferredRegularExpression.WellFormed; decide, ?_⟩
  cases h : minimumInferredRegularExpressionUnionFreeDec (bitEncode ((1, [[0]], [[0]], 1) : Inst))
  · rfl
  · exact absurd ((dec_bitEncode _).1 h).2 both_infeasible

/-- Symbol occurrences count letters only: `(0 1)* + ε` has two. -/
example : symbolOccurrences ((RegularExpression.char 0 * .char 1).star + 1 :
    RegularExpression ℕ) = 2 := rfl

/-- The bound must be positive, although `ε` matches the empty word with no letter. -/
example : MinimumInferredRegularExpressionUnionFreeFeasible ((1, [[]], [], 0)) ∧
    ¬ MinimumInferredRegularExpression.WellFormed ((1, [[]], [], 0) : Inst) :=
  ⟨⟨.epsilon, trivial, by simp [Cslib.Language.KleeneConverse.regexLetters],
    by simp [symbolOccurrences], by simp, by simp⟩,
    by unfold MinimumInferredRegularExpression.WellFormed; decide⟩

/-- A word over a letter outside the alphabet is malformed. -/
example : ¬ MinimumInferredRegularExpression.WellFormed ((1, [[1]], [], 1) : Inst) := by
  unfold MinimumInferredRegularExpression.WellFormed; decide

/-- `0 + 1` uses `∪`, so it is not union-free; `(0 1)*` is. -/
example : ¬ UnionFree (RegularExpression.char 0 + .char 1 : RegularExpression ℕ) ∧
    UnionFree ((RegularExpression.char 0 * .char 1).star : RegularExpression ℕ) :=
  ⟨id, ⟨trivial, trivial⟩⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumInferredRegularExpressionUnionFreeDec [true] = false := by
  have h : bitDecode (α := MinimumInferredRegularExpressionInstance) [true] = none := rfl
  simp [minimumInferredRegularExpressionUnionFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumInferredRegularExpressionUnionFree
