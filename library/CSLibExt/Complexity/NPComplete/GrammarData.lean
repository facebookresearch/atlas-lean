/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Encoded

/-!
# Grammar data for language membership problems

The quasi-real-time and single-letter membership problems use the same representation of
context-free grammars with natural-number symbols.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.QuasiRealTimeLanguageMembership

/-- A context-free grammar as data: the number `n` of nonterminals (they are
`0, ..., n - 1`), the initial nonterminal, and the productions. A production `(A, w)` has
left-hand side `A` and right-hand side `w`, in which `(false, B)` is nonterminal `B` and
`(true, a)` is terminal `a`. -/
abbrev GrammarData := ℕ × ℕ × List (ℕ × List (Bool × ℕ))

/-- A right-hand side symbol as a symbol of `Cslib.Language.EncodedCFG`: `Sum.inl B` is
nonterminal `B` and `Sum.inr a` is terminal `a`. -/
def toSum : Bool × ℕ → ℕ ⊕ ℕ
  | (false, B) => .inl B
  | (true, a) => .inr a

/-- The grammar a `GrammarData` denotes, as a `Cslib.Language.EncodedCFG` over the terminals
`ℕ`. -/
def toEncodedCFG (g : GrammarData) : Cslib.Language.EncodedCFG ℕ :=
  ⟨g.2.1, g.2.2.map fun p => (p.1, p.2.map toSum)⟩

/-- A grammar is well-formed over `k` terminals when its initial symbol is one of its `n`
nonterminals and every production has its left-hand side among the nonterminals, and every
right-hand side symbol is a nonterminal below `n` or a terminal below `k`. -/
def GrammarWellFormed (k : ℕ) (g : GrammarData) : Prop :=
  g.2.1 < g.1 ∧ ∀ p ∈ g.2.2, p.1 < g.1 ∧ ∀ x ∈ p.2, if x.1 then x.2 < k else x.2 < g.1

end MetaMathlibExt.Complexity.NPComplete.QuasiRealTimeLanguageMembership
