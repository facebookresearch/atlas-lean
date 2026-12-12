/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.ContextFree.Ambiguity

/-!
# Parsers and recognizers

A parser for words over `T` either rejects or returns a semantic value in `V`. Its soundness and
completeness are expressed against a relation saying which values a word may derive. For a sound and
complete parser, erasing the returned value gives a Boolean recognizer for the grammar language when
every word with a related value belongs to that language.

For parse results represented by leftmost derivation traces, an unambiguous grammar has at most one
valid trace for each word. Thus a sound and complete parser must return that trace. The erased
recognizer has only a Boolean result; on a language containing two distinct words it cannot by
itself determine a valid parse trace for every word.

The three bridge results are registered here as `theorem_wanted`s.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.ParsersAndRecognizersWanted

open Cslib.Language

variable {T V : Type*}

/-- A parser either rejects an input word or returns a semantic value.
Source: J.-H. Jourdan, F. Pottier and X. Leroy, "Validating LR(1) parsers", ESOP 2012,
Sections 2.1--2.3 and 3. -/
public abbrev Parser (T V : Type*) := List T → Option V

/-- A parser is sound for a semantic relation when every value it returns is related to its input.
Source: J.-H. Jourdan, F. Pottier and X. Leroy, "Validating LR(1) parsers", ESOP 2012,
Theorem 1. -/
public def ParserSound (p : Parser T V) (derivesValue : List T → V → Prop) : Prop :=
  ∀ w v, p w = some v → derivesValue w v

/-- A parser is complete for a language when it returns some value for every word in that
language. This is the page's weaker completeness notion. Jourdan, Pottier and Leroy's Theorem 3
also fixes which semantic value is returned (or permits an internal error).
Source: J.-H. Jourdan, F. Pottier and X. Leroy, "Validating LR(1) parsers", ESOP 2012,
Theorem 3. -/
public def ParserComplete (p : Parser T V) (L : Language T) : Prop :=
  ∀ w, w ∈ L → ∃ v, p w = some v

/-- Erase the semantic value returned by a parser, accepting exactly when the parser returns one. -/
public def eraseParser (p : Parser T V) (w : List T) : Bool :=
  (p w).isSome

/-- A Boolean procedure recognizes a language when it returns `true` exactly on its words. -/
public def Recognizes (recognizer : List T → Bool) (L : Language T) : Prop :=
  ∀ w, recognizer w = true ↔ w ∈ L

/-- **Erasing a sound and complete parser gives a recognizer.** Let `g` be a context-free grammar
and let `derivesValue` be any relation between words and semantic values. Suppose every word related
to some value belongs to `g.language`. Then erasing the result of any sound and complete parser
recognizes `g.language`.

Source: J.-H. Jourdan, F. Pottier and X. Leroy, "Validating LR(1) parsers", ESOP 2012,
Section 2.3 (the relation $S \xrightarrow{v} w$) and Section 3 (Theorems 1 and 3). The source does
not prove this erasure result. -/
public theorem_wanted recognizes_eraseParser {g : ContextFreeGrammar T}
    (derivesValue : List T → V → Prop) (p : Parser T V)
    (hderives : ∀ w v, derivesValue w v → w ∈ g.language)
    (hsound : ParserSound p derivesValue) (hcomplete : ParserComplete p g.language) :
    Recognizes (eraseParser p) g.language

/-- A parse trace is a leftmost derivation from the initial nonterminal. Such traces are the
formal parse witnesses used by `Cslib.Language.IsAmbiguous`. -/
public def IsParseTrace (g : ContextFreeGrammar T) (w : List T)
    (rules : List (ContextFreeRule T g.NT)) : Prop :=
  LeftDerivation g [Symbol.nonterminal g.initial] w rules

/-- **A parser for an unambiguous grammar returns the unique parse.** If a context-free grammar is
unambiguous and a parser is sound and complete for its leftmost derivation traces, then on every
valid trace the parser returns that same trace. Thus, on every generated word, the parser's output
is determined by the grammar alone.

Source: J.-H. Jourdan, F. Pottier and X. Leroy, "Validating LR(1) parsers", ESOP 2012,
Section 1 (unambiguity) and Section 2.3. The source does not prove this result; its Theorem 4
(Section 3.4) proves a different implication. -/
public theorem_wanted parser_returns_unique_trace {g : ContextFreeGrammar T}
    (p : Parser T (List (ContextFreeRule T g.NT)))
    (hsound : ParserSound p (IsParseTrace g))
    (hcomplete : ParserComplete p g.language)
    (hunambiguous : ¬ IsAmbiguous g) {w : List T}
    {rules : List (ContextFreeRule T g.NT)} (hrules : IsParseTrace g w rules) :
    p w = some rules

/-- **A recognizer's Boolean answer does not determine parse traces for two distinct valid inputs.**
If a context-free grammar generates two different words, then no function of a recognizer's Boolean
answer alone can choose a valid leftmost derivation trace for every generated word: both words are
recognized with the same answer `true`, but one trace cannot derive two different words. The
two-word hypothesis is necessary; for a singleton language, one Boolean value suffices to choose a
valid trace.

Source: J.-H. Jourdan, F. Pottier and X. Leroy, "Validating LR(1) parsers", ESOP 2012,
Section 2.3 distinguishes parsing from recognition. The source does not prove this Boolean-erasure
result. -/
public theorem_wanted not_exists_trace_of_recognizer_answer {g : ContextFreeGrammar T}
    (recognizer : List T → Bool) (hrec : Recognizes recognizer g.language)
    {w₁ w₂ : List T} (h₁ : w₁ ∈ g.language) (h₂ : w₂ ∈ g.language) (hne : w₁ ≠ w₂) :
    ¬ ∃ f : Bool → List (ContextFreeRule T g.NT),
      ∀ w ∈ g.language, IsParseTrace g w (f (recognizer w))

end Cslib.ParsersAndRecognizersWanted
