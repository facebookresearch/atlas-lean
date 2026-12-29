/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.Parsing.StratifiedExpressionGrammar

/-! # Stratified expression grammar regression tests -/

namespace Cslib.Language.Parsing.StratifiedExpression

open Token

/-! ### Printing with minimal parentheses -/

-- A product is not parenthesized as the right operand of a sum.
example : (AST.add (.num 2) (.mul (.num 3) (.num 4))).print = [num 2, plus, num 3, times, num 4] :=
  rfl

-- A sum is parenthesized as the left operand of a product.
example : (AST.mul (.add (.num 2) (.num 3)) (.num 4)).print =
    [lparen, num 2, plus, num 3, rparen, times, num 4] :=
  rfl

-- A sum is parenthesized as the right operand of a sum, not as the left one.
example : (AST.add (.num 1) (.add (.num 2) (.num 3))).print =
    [num 1, plus, lparen, num 2, plus, num 3, rparen] :=
  rfl

example : (AST.add (.add (.num 1) (.num 2)) (.num 3)).print = [num 1, plus, num 2, plus, num 3] :=
  rfl

-- A product is parenthesized as the right operand of a product, not as the left one.
example : (AST.mul (.num 1) (.mul (.num 2) (.num 3))).print =
    [num 1, times, lparen, num 2, times, num 3, rparen] :=
  rfl

example : (AST.mul (.mul (.num 1) (.num 2)) (.num 3)).print = [num 1, times, num 2, times, num 3] :=
  rfl

-- A sum is parenthesized as the right operand of a product.
example : (AST.mul (.num 1) (.add (.num 2) (.num 3))).print =
    [num 1, times, lparen, num 2, plus, num 3, rparen] :=
  rfl

/-! ### Yields and abstract syntax trees of explicit parse trees -/

private def numE (n : ℕ) : ParseTree .expr := .exprTerm (.termFactor (.factorNum n))

-- The parse tree of `2 + 3 * 4`.
private def twoPlusThreeTimesFour : ParseTree .expr :=
  .exprPlus (numE 2) (.termTimes (.termFactor (.factorNum 3)) (.factorNum 4))

example : twoPlusThreeTimesFour.yield = [num 2, plus, num 3, times, num 4] :=
  rfl

example : twoPlusThreeTimesFour.toAST = .add (.num 2) (.mul (.num 3) (.num 4)) :=
  rfl

-- Parentheses leave the abstract syntax tree of the enclosed expression.
example : (ParseTree.termTimes (.termFactor (.factorParen (.exprPlus (numE 2)
    (.termFactor (.factorNum 3))))) (.factorNum 4)).yield =
    [lparen, num 2, plus, num 3, rparen, times, num 4] :=
  rfl

example : (ParseTree.termTimes (.termFactor (.factorParen (.exprPlus (numE 2)
    (.termFactor (.factorNum 3))))) (.factorNum 4)).toAST =
    .mul (.add (.num 2) (.num 3)) (.num 4) :=
  rfl

/-! ### Parsing -/

-- The page's first example, and a tree it does not parse to.
example (a : AST) :
    ParsesTo [num 2, plus, num 3, times, num 4] a ↔ a = .add (.num 2) (.mul (.num 3) (.num 4)) :=
  unambiguous_precedence_parse_print.2.2.2.2.2.1.1 a

example :
    ¬ ParsesTo [num 2, plus, num 3, times, num 4] (.mul (.add (.num 2) (.num 3)) (.num 4)) := by
  rw [unambiguous_precedence_parse_print.2.2.2.2.2.1.1]
  decide

-- The page's second example, and the right-associated tree it does not parse to.
example :
    ¬ ParsesTo [num 2, plus, num 3, plus, num 4] (.add (.num 2) (.add (.num 3) (.num 4))) := by
  rw [unambiguous_precedence_parse_print.2.2.2.2.2.1.2]
  decide

-- `2 * 3 + 4`: the product binds first when it comes first.
example (a : AST) :
    ParsesTo [num 2, times, num 3, plus, num 4] a ↔ a = .add (.mul (.num 2) (.num 3)) (.num 4) :=
  unambiguous_precedence_parse_print.2.2.1 (.termFactor (.factorNum 2)) (.factorNum 3)
    (.termFactor (.factorNum 4)) a

-- `2 * 3 * 4` associates to the left.
example (a : AST) :
    ParsesTo [num 2, times, num 3, times, num 4] a ↔ a = .mul (.mul (.num 2) (.num 3)) (.num 4) :=
  unambiguous_precedence_parse_print.2.2.2.2.1 (.termFactor (.factorNum 2)) (.factorNum 3)
    (.factorNum 4) a

-- Explicit parentheses override precedence and associativity.
example (a : AST) :
    ParsesTo [lparen, num 2, plus, num 3, rparen, times, num 4] a ↔
      a = .mul (.add (.num 2) (.num 3)) (.num 4) :=
  parsesTo_print_iff (.mul (.add (.num 2) (.num 3)) (.num 4)) a

example (a : AST) :
    ParsesTo [num 2, plus, lparen, num 3, plus, num 4, rparen] a ↔
      a = .add (.num 2) (.add (.num 3) (.num 4)) :=
  parsesTo_print_iff (.add (.num 2) (.add (.num 3) (.num 4))) a

-- A longer word: `3 + 4 * 5 + 6`.
example (a : AST) :
    ParsesTo [num 3, plus, num 4, times, num 5, plus, num 6] a ↔
      a = .add (.add (.num 3) (.mul (.num 4) (.num 5))) (.num 6) :=
  parsesTo_print_iff (.add (.add (.num 3) (.mul (.num 4) (.num 5))) (.num 6)) a

-- The empty word is the yield of no parse tree, so it parses to nothing.
private theorem yield_ne_nil {X : Nonterminal} (p : ParseTree X) : p.yield ≠ [] := by
  induction p <;> simp_all [ParseTree.yield]

example (a : AST) : ¬ ParsesTo [] a := fun ⟨p, hp, _⟩ => yield_ne_nil p hp

-- Unambiguity for terms: two parse trees from `T` with the same yield are equal.
example (p q : ParseTree .term) (h : p.yield = q.yield) : p = q :=
  ParseTree.yield_injective .term h

end Cslib.Language.Parsing.StratifiedExpression
