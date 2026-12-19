/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.BinaryNonpalindrome

/-! # Tests for the binary nonpalindrome grammar -/

open Cslib.Language

namespace CSLibExtTest.BinaryNonpalindrome

private theorem seven_productions : binaryNonpalindromeGrammar.rules.card = 7 := by decide

private theorem empty_rejected : [] ∉ binaryNonpalindromeGrammar.language := by
  rw [mem_binaryNonpalindromeGrammar_language]
  decide

private theorem singleton_rejected (a : Bool) : [a] ∉ binaryNonpalindromeGrammar.language := by
  rw [mem_binaryNonpalindromeGrammar_language]
  simp

private theorem even_palindrome_rejected (u : List Bool) :
    u ++ u.reverse ∉ binaryNonpalindromeGrammar.language := by
  rw [mem_binaryNonpalindromeGrammar_language]
  simp

private theorem mismatch_empty_middle : [false, true] ∈ binaryNonpalindromeGrammar.language := by
  rw [mem_binaryNonpalindromeGrammar_language]
  decide

private theorem mismatch_inside_matching_ends :
    [false, true, true, false, false] ∈ binaryNonpalindromeGrammar.language := by
  rw [mem_binaryNonpalindromeGrammar_language]
  decide

end CSLibExtTest.BinaryNonpalindrome
