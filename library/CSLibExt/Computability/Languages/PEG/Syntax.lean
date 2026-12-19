/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs

/-!
# Parsing expression syntax

Parsing expressions distinguish terminals from nonterminals by their constructors.
A grammar over a finite terminal alphabet gives one right-hand side per symbol of
its finite nonterminal alphabet and specifies a start expression. Either alphabet
may be empty. The syntax does not restrict recursive references.

## References

* Bryan Ford, *Parsing Expression Grammars: A Recognition-Based Syntactic Foundation*,
  Proceedings of POPL 2004, pp. 111–122, §§3.1–3.2,
  <https://bford.info/pub/lang/peg.pdf>.
-/

public section

namespace Cslib.PEG

/-- **Parsing expression.** Over terminal type `T` and nonterminal type `N`, a parsing expression
is empty (`ε`), a terminal, a nonterminal, a sequence, a prioritized choice, a zero-or-more
repetition, or a not-predicate. The two symbol sorts are disjoint by construction even when
`T` and `N` are the same type. This syntax alone does not require the alphabets to be finite.
Source: Bryan Ford, POPL 2004, §3.1, expression forms 1–7. -/
inductive Expr (T N : Type*) where
  /-- **Empty expression.** The expression `ε`. -/
  | epsilon : Expr T N
  /-- **Terminal expression.** A symbol of the terminal alphabet. -/
  | terminal : T → Expr T N
  /-- **Nonterminal expression.** A reference to a symbol of the nonterminal alphabet. -/
  | nonterminal : N → Expr T N
  /-- **Sequence.** The expression `e₁ e₂`, with the left operand first. -/
  | seq : Expr T N → Expr T N → Expr T N
  /-- **Prioritized choice.** The expression `e₁ / e₂`, with priority given to the left operand. -/
  | choice : Expr T N → Expr T N → Expr T N
  /-- **Repetition.** The expression `e*` for zero or more repetitions of `e`. -/
  | star : Expr T N → Expr T N
  /-- **Not-predicate.** The expression `!e`. -/
  | not : Expr T N → Expr T N

/-- **Parsing expression grammar.** Over a finite terminal type `T`, a grammar has a finite
nonterminal type `NT` in `Type`, a total function assigning a parsing expression to each
nonterminal, and a start parsing expression. The terminal and nonterminal tags distinguish the
alphabets; both may be empty. No termination or well-formedness condition is imposed.
Source: Bryan Ford, POPL 2004, §3.1, definition of a PEG. -/
structure Grammar (T : Type*) [Finite T] where
  /-- **Nonterminal alphabet.** The type of nonterminal symbols. -/
  NT : Type
  /-- **Finiteness of the nonterminal alphabet.** The type `NT` has finitely many elements. -/
  [finiteNT : Finite NT]
  /-- **Production rules.** The right-hand side of the unique rule for each nonterminal. -/
  rules : NT → Expr T NT
  /-- **Start expression.** The expression at which recognition begins. -/
  start : Expr T NT

-- The following scoped syntax expands to core constructors (Ford, §3.2).
scoped notation "pegAnd(" e ")" => Expr.not (Expr.not e)
scoped notation "pegOptional(" e ")" => Expr.choice e Expr.epsilon
scoped notation "pegPlus(" e ")" => Expr.seq e (Expr.star e)

end Cslib.PEG
