/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Fintype.Defs
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Context-free hypergrammars and hyperlanguages

A context-free hypergrammar couples a context-free grammar over tuple letters
with a quantifier prefix over word variables; its hyperlanguage is the set of
nonempty languages it derives. This module defines the model (`CFHG`,
`padInsert`, `wordAssignment`, `sat`, `derives`, `hyperlanguage`,
`IsExistsStar`), an encoding of hypergrammars over `ℕ` with its decoder and
well-formedness condition, and the encoded nonemptiness problem `cfhgNonempty`
for hypergrammars whose quantification condition is purely existential.

## References

* H. Frenkel and S. Sheinvald, "Realizable and Context-Free Hyperlanguages", in
  P. Ganty and D. Della Monica (eds.), Proceedings of the 13th International
  Symposium on Games, Automata, Logics and Formal Verification (GandALF 2022),
  EPTCS 370, 2022, pp. 114-130, doi:10.4204/EPTCS.370.8 (Definitions 1, 13 and
  14; numbering of arXiv:2209.10306v1).
-/

@[expose] public section

namespace Cslib.Language.ContextFreeHypergrammar

/-- A hyperlanguage over `T` is a set of languages over `T`. -/
public abbrev Hyperlanguage (T : Type*) := Set (Language T)

/-- A context-free hypergrammar (CFHG) over the alphabet `T`: a finite set of
word variables `Fin k`, a quantification condition `quants` (`true` reads
`∃`, `false` reads `∀`), and an underlying context-free grammar `hat` over
the tuple alphabet of assignments `Fin k → Option T` (a letter or padding for
each variable; `none` is the padding symbol `#`, hence not in `T`). -/
public structure CFHG (T : Type*) where
  /-- Number of word variables; the variables are `Fin k`. -/
  k : ℕ
  /-- Quantification condition over the `k` variables. -/
  quants : Fin k → Bool
  /-- Underlying context-free grammar over the tuple alphabet. -/
  hat : ContextFreeGrammar (Fin k → Option T)

/-- The language of the underlying grammar, which is context-free. -/
public def hatLanguage {T : Type*} (G : CFHG T) :
    { L : Language (Fin G.k → Option T) // L.IsContextFree } :=
  ⟨G.hat.language, G.hat, rfl⟩

/-- Padding insertions of a word: the words over `Option T` obtained from `w`
by inserting padding symbols (`none`) anywhere, i.e. those that project back
to `w` when padding is erased. -/
public def padInsert {T : Type*} (w : List T) : Set (List (Option T)) :=
  { wP | wP.filterMap id = w }

/-- The word assignment of the rows `u` to the `k` variables: the word over the
tuple alphabet whose length is the maximum length of every row of `u` (rows
with index `k` or more included; `0` when `u` is empty), and whose `i`-th
letter assigns to each variable `j` the `i`-th letter of row `j` when that row
exists and has one, and padding otherwise. So shorter rows are padded with `#`
at the end, a missing row reads as all padding, and a row with index `k` or
more contributes only to the length: with `k = 1` and rows `[[], [some a]]`
the result is one all-padding letter. -/
public def wordAssignment {T : Type*} (k : ℕ) (u : List (List (Option T))) :
    List (Fin k → Option T) :=
  let m := ((u.map List.length).max?.getD 0)
  (List.range m).map fun i =>
    fun j : Fin k => ((u[j.val]?.getD [])[i]?.getD none)

/-- Satisfaction `L ⊢_u (α, Ĝ)`: with the remaining quantifier prefix `qs`
(`true` for `∃`, `false` for `∀`) and the partial assignment `u` (the padded
words chosen so far, one row per quantified variable, in order), the empty
prefix holds when the word assignment of `u` to the `G.k` variables belongs to
the language of the underlying grammar; an existential quantifier holds when
some padded word of a word of `L`, appended to `u`, gives a satisfying
assignment for the rest of the prefix; a universal quantifier holds when every
word of `L` has such a padded word. -/
public def sat {T : Type*} (G : CFHG T) (L : Language T) :
    List Bool → List (List (Option T)) → Prop
  | [], u => wordAssignment G.k u ∈ (hatLanguage G).val
  | true :: qs, u => ∃ w ∈ L, ∃ wP ∈ padInsert w, sat G L qs (u ++ [wP])
  | false :: qs, u => ∀ w ∈ L, ∃ wP ∈ padInsert w, sat G L qs (u ++ [wP])

/-- A hypergrammar derives a language when the language satisfies the full
quantification condition, the quantifiers of the variables `0, …, k - 1` in
order, under the empty assignment. -/
public def derives {T : Type*} (G : CFHG T) (L : Language T) : Prop :=
  sat G L (List.ofFn G.quants) []

/-- **Hyperlanguage of a hypergrammar.**
The hyperlanguage of `G`: the set of nonempty languages that `G` derives.
The empty language is excluded, since a condition beginning with `∀` holds
for it vacuously. -/
public def hyperlanguage {T : Type*} (G : CFHG T) : Hyperlanguage T :=
  { L | L.Nonempty ∧ derives G L }

/-- An `∃*`-hypergrammar: every quantifier of the condition is existential. -/
public def IsExistsStar {T : Type*} (G : CFHG T) : Prop :=
  ∀ i, G.quants i = true

/-- An encoded tuple letter: a list of `(isLetter, value)` pairs, whose entry
`j` encodes the component of variable `j` (`(true, a)` is the letter `a`,
`(false, _)` is padding). It may have any length; `WellFormed` requires one
entry per variable for each terminal tuple of a grammar. -/
public abbrev EncTuple := List (Bool × ℕ)

/-- An encoded rule symbol: a tag and a payload. Tag `0` marks the terminal
tuple encoded by the payload; tag `A + 1` marks the nonterminal `A`, whose
payload `WellFormed` requires to be empty. -/
public abbrev EncSymbol := ℕ × EncTuple

/-- An encoded rule: a left-hand-side nonterminal and a right-hand side, a list
of encoded symbols in order. -/
public abbrev EncRule := ℕ × List EncSymbol

/-- An encoded hypergrammar: the quantifier prefix (`true` for `∃`), the number
of nonterminals, the start symbol, and the list of rules. The number of word
variables is the length of the quantifier prefix. -/
public abbrev EncCFHG := List Bool × ℕ × ℕ × List EncRule

/-- Decode an encoded tuple letter to an assignment of the `k` variables:
variable `j` gets the letter `a` when entry `j` is `(true, a)`, and padding
when that entry is `(false, _)` or missing. Entries at index `k` or more are
ignored. -/
public def decodeTuple (k : ℕ) (t : EncTuple) : Fin k → Option ℕ :=
  fun j => match t[j.val]? with
    | some (true, a) => some a
    | _ => none

/-- Decode an encoded rule symbol: tag `0` with payload `t` gives the terminal
`decodeTuple k t`, and tag `n + 1` gives the nonterminal `n`, whatever its
payload. -/
public def decodeSymbol (k : ℕ) : EncSymbol → Symbol (Fin k → Option ℕ) ℕ
  | (0, t) => Symbol.terminal (decodeTuple k t)
  | (n + 1, _) => Symbol.nonterminal n

/-- Decode an encoded rule: keep its left-hand-side nonterminal, and map
`decodeSymbol k` over its right-hand side, keeping the order of the symbols. -/
public def decodeRule (k : ℕ) : EncRule → ContextFreeRule (Fin k → Option ℕ) ℕ
  | (A, rhs) => ⟨A, rhs.map (decodeSymbol k)⟩

/-- Decode an encoded hypergrammar `(qs, n, s, rs)` to a hypergrammar over `ℕ`:
it has `qs.length` variables, variable `j` takes the quantifier given by entry
`j` of `qs` (`true` for `∃`), its nonterminals are all of `ℕ`, its start symbol
is `s`, and its rules are the finite set of the rules of `rs` decoded by
`decodeRule qs.length`. The declared number of nonterminals `n` is not used:
`WellFormed` checks the bounds, not `decode`. -/
public def decode (e : EncCFHG) : CFHG ℕ where
  k := e.1.length
  quants := fun j => (e.1[j.val]?).getD false
  hat :=
    { NT := ℕ
      initial := e.2.2.1
      rules := (e.2.2.2.map (decodeRule e.1.length)).toFinset }

/-- Well-formed encoded hypergrammars: the start symbol is below the number of
nonterminals, and so is every rule's left-hand side; every symbol of a
right-hand side either has tag `0` and a payload with one entry per variable,
or has tag `A + 1` with `A` below the number of nonterminals and an empty
payload. -/
public def WellFormed (e : EncCFHG) : Prop :=
  e.2.2.1 < e.2.1 ∧
    ∀ r ∈ e.2.2.2,
      r.1 < e.2.1 ∧
        ∀ s ∈ r.2,
          (s.1 = 0 ∧ s.2.length = e.1.length) ∨
            (∃ A, s.1 = A + 1 ∧ A < e.2.1 ∧ s.2 = [])

open Classical in
/-- The nonemptiness problem for `∃*` context-free hypergrammars: the decision
problem accepting exactly the bitstrings that `bitDecode` decodes to an encoded
hypergrammar `e` such that `e` is well-formed, `decode e` is an
`∃*`-hypergrammar, and the hyperlanguage of `decode e` is nonempty. It rejects
every bitstring that does not decode. -/
public noncomputable def cfhgNonempty :
    MetaMathlibExt.ComplexityTheory.DecisionProblem :=
  fun x => match MetaMathlibExt.BitstringEncoding.bitDecode (α := EncCFHG) x with
    | some e =>
      decide (WellFormed e ∧ IsExistsStar (decode e) ∧ (hyperlanguage (decode e)).Nonempty)
    | none => false

end Cslib.Language.ContextFreeHypergrammar
