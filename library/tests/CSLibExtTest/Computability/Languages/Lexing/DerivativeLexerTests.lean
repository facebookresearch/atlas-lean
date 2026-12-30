/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.Lexing.DerivativeLexer

/-! # Regression tests for lexing with a remainder -/

namespace Cslib.Language.Lexing

open RegularExpression (char)

private def rules : List (RegularExpression Char × ℕ) :=
  [(1, 0), (char 'a', 4), (char 'a' * char 'b', 9), (char 'a' * (char 'b' + 0), 2)]

private theorem labels_functional : ∀ l r s, (r, l) ∈ rules → (s, l) ∈ rules → r = s := by
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  grind

-- Repeating an identical rule still assigns a single expression to its label.
example : IsLexing [(char 'a', 4), (char 'a', 4)] ['a', '?'] [(['a'], 4)] ['?'] := by
  apply (lex_eq_iff_isLexing ?_).mp
  · decide +kernel
  · simp
    grind

-- Length beats the earlier short rule. Among equivalent expressions the earlier
-- rule wins even when its label is larger.
example : maxPref rules ['a', 'b', '?'] = some ((['a', 'b'], 9), ['?']) := by decide

-- A nullable expression can also match several positive lengths.
example : maxPref [((char 'a').star, 5)] ['a', 'a', 'b'] =
    some ((['a', 'a'], 5), ['b']) := by decide

-- Empty match and failure are different results. Neither can consume input.
example : maxPref rules ['?'] = some (([], 0), ['?']) := by decide

example : maxPref [(char 'a', 4)] ['?'] = none := by decide

example : lex rules [] = ([], []) := by decide +kernel

example : lex ([] : List (RegularExpression Char × ℕ)) ['a'] = ([], ['a']) := by
  decide +kernel

-- A later 'a' remains unprocessed because lexing stops at '?'.
private theorem partial_result :
    lex rules ['a', 'b', 'a', '?', 'a'] = ([(['a', 'b'], 9), (['a'], 4)], ['?', 'a']) := by
  decide +kernel

example {ts rest} (h : IsLexing rules ['a', 'b', 'a', '?', 'a'] ts rest) :
    (ts, rest) = ([(['a', 'b'], 9), (['a'], 4)], ['?', 'a']) :=
  isLexing_unique labels_functional h ((lex_eq_iff_isLexing labels_functional).mp partial_result)

example : lex rules ['a', 'b'] = ([(['a', 'b'], 9)], []) := by
  rw [lex_eq_iff_isLexing labels_functional, isLexing_nil_remainder_iff,
    isMaximalMunchTokenization_cons_iff, isMaximalMunchTokenization_nil_iff,
    isMaximalMunchToken_iff]
  decide

end Cslib.Language.Lexing
