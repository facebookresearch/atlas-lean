/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.StringConstraints.WordEquations
public import CSLibExt.Computability.Automata.Transducers.TapeAutomaton
public import Cslib.Logics.Propositional.Defs
public import Mathlib.Data.List.Cycle

/-!
# Chain-free string constraints

For a finite alphabet and any variable type, `Splitting.StringFormula` restricts negative
occurrences of relations to length-preserving automata. Equality uses the diagonal automaton.
`dnf_correct` proves that for admissible polarity and any assignment the prescribed expansion
preserves satisfaction at that polarity. Classification keeps occurrences distinct even in
repeated copies of the same atom. It tests all clauses, not just satisfiable ones.

Source: ATLAS, *Chain-free string constraints*, syntax, normalization and splitting graph.
The page cites P. A. Abdulla, M. F. Atig, B. P. Diep, L. Holík and P. Janků, *Chain-free string
constraints*, ATVA 2019, extended report arXiv:2307.03970v1, §§3–4 (not read; unverified).
-/

@[expose] public section

namespace Cslib.AutomatedReasoning.StringConstraints.Splitting

open Automata Logic.PL

variable {α X : Type*}

/-- Evaluate a variable list by ordinary word substitution with no constant letters.
In particular the empty list denotes the empty word. -/
def word (η : X → List α) (t : List X) : List α := evalWord η (t.map Sum.inr)

/-- Integer expressions over a variable type `X`: constants, lengths of variable lists
and addition, without multiplication or subtraction of arbitrary expressions.

Source: ATLAS, *Chain-free string constraints*, arithmetic terms. -/
inductive Arith (X : Type*) where
  | const (z : ℤ)
  | len (t : List X)
  | add (s t : Arith X)

/-- Evaluate an arithmetic expression under a word assignment, taking lengths in `ℤ`. -/
def Arith.eval (η : X → List α) : Arith X → ℤ
  | .const z => z
  | .len t => (word η t).length
  | .add s t => s.eval η + t.eval η

/-- A relational constraint over a finite alphabet, on two lists of variables. Equality
is represented by the diagonal two-tape automaton.

Source: ATLAS, *Chain-free string constraints*, relational constraints. -/
structure RelAtom (α X : Type*) [finiteAlphabet : Finite α] where
  /-- The relation is given by a finite two-tape automaton. -/
  transducer : TapeAutomaton α 2
  /-- Variables on the input tape, in order. -/
  left : List X
  /-- Variables on the output tape, in order. -/
  right : List X

/-- Over a finite alphabet, test a term with a finite automaton, relate two terms, or
compare arithmetic expressions. Each membership may use a different finite state type.

Source: ATLAS, *Chain-free string constraints*, atomic constraints. -/
inductive Test (α X : Type*) [finiteAlphabet : Finite α] where
  | mem {Q : Type} [finiteState : Finite Q] (A : NA.FinAcc Q α) (t : List X)
  | rel (r : RelAtom α X)
  | ge (s t : Arith X)

variable [finiteAlphabet : Finite α]

/-- Word equality on two variable lists over a finite alphabet. -/
def Test.equation (u v : List X) : Test α X := .rel ⟨.diagonal α, u, v⟩

/-- Over a finite alphabet, the given assignment must pass the indicated language test,
transduction, or integer comparison.

Source: ATLAS, *Chain-free string constraints*, assignment semantics. -/
def Test.Holds (η : X → List α) : Test α X → Prop
  | @Test.mem _ _ _ _ _ A t => word η t ∈ Acceptor.language A
  | .rel r => Transducer.Translates r.transducer.wordTransducer (word η r.left) (word η r.right)
  | .ge s t => s.eval η ≥ t.eval η

/-- On a finite alphabet, a word assignment satisfies the diagonal test exactly when the
substitutions of the two variable lists are equal. -/
theorem Test.holds_equation_iff (η : X → List α) (u v : List X) :
    (equation u v).Holds η ↔ word η u = word η v :=
  TapeAutomaton.translates_diagonal_iff _ _

/-- Over a finite alphabet, all nonrelational tests are invertible. A relational test is
invertible precisely when its automaton reads both tapes on every transition.

Source: ATLAS, *Chain-free string constraints*, invertible atoms. -/
def Test.Invertible : Test α X → Prop
  | .rel r => r.transducer.LengthPreserving
  | _ => True

/-- Check the polarity of every occurrence in a Boolean combination over a finite alphabet.
`neg = true` means negative polarity. Implication reverses polarity only on its left;
CSLib represents negation by implication to falsum.

Source: ATLAS, *Chain-free string constraints*, restriction on negation. -/
def Admissible : Bool → Proposition (Test α X) → Prop
  | neg, .atom a => neg = true → a.Invertible
  | _, .falsum => True
  | neg, .and f g | neg, .or f g => Admissible neg f ∧ Admissible neg g
  | neg, .imp f g => Admissible (!neg) f ∧ Admissible neg g

/-- A Boolean combination over a finite alphabet in which only invertible tests occur
negatively. The set of variables need not be finite. -/
abbrev StringFormula (α X : Type*) [finiteAlphabet : Finite α] :=
  {f : Proposition (Test α X) // Admissible false f}

/-- Classical satisfaction of a Boolean combination over a finite alphabet under a word
assignment. This interpretation also applies before checking the polarity restriction. -/
def Satisfies (η : X → List α) : Proposition (Test α X) → Prop
  | .atom a => a.Holds η
  | .falsum => False
  | .and f g => Satisfies η f ∧ Satisfies η g
  | .or f g => Satisfies η f ∨ Satisfies η g
  | .imp f g => Satisfies η f → Satisfies η g

/-- Encode strict comparison `s < t` over a finite alphabet as `t ≥ s + 1` over integers. -/
def Test.lt (s t : Arith X) : Test α X := .ge t (.add s (.const 1))

/-- Expand a negative test over a finite alphabet. For invertible tests this expresses
negation: complement the language, reverse the comparison strictly, or take the two unequal
length cases and the synchronous complement. No negation law is assumed for other tests.

Source: ATLAS, *Chain-free string constraints*, the three negative-atom rewrites. -/
def Test.negative : Test α X → List (List (Test α X))
  | @Test.mem _ _ _ _ _ A t => [[.mem A.complement t]]
  | .ge s t => [[.lt s t]]
  | .rel r => [[.lt (.len r.left) (.len r.right)], [.lt (.len r.right) (.len r.left)],
      [.rel { r with transducer := r.transducer.syncCompl }]]

/-- Over a finite alphabet, a word assignment satisfies a disjunction of conjunctions
if it satisfies all tests in some clause. The empty clause is true; no clauses means false. -/
def HoldsDNF (η : X → List α) (d : List (List (Test α X))) : Prop :=
  ∃ c ∈ d, ∀ a ∈ c, a.Holds η

/-- For any invertible test over a finite alphabet and any word assignment, expansion of
the negative test is true exactly when the test fails. Derived here. -/
theorem Test.holds_negative_iff (η : X → List α) {a : Test α X} (h : a.Invertible) :
    HoldsDNF η a.negative ↔ ¬ a.Holds η := by
  cases a with
  | mem A t => simp [HoldsDNF, negative, Holds, NA.FinAcc.accepts_complement_iff]
  | ge s t => simp [HoldsDNF, negative, lt, Holds, Arith.eval, Int.add_one_le_iff]
  | rel r =>
    have he := TapeAutomaton.LengthPreserving.translates_iff (T := r.transducer) h
      (word η r.left) (word η r.right)
    simp [HoldsDNF, negative, lt, Holds, Arith.eval,
      TapeAutomaton.translates_syncCompl_iff (T := r.transducer) h]
    by_cases hr : Transducer.Translates r.transducer.wordTransducer (word η r.left) (word η r.right)
    · simp [hr, (he.mp hr).1]
    · simp [hr]
      omega

/-- Distribute conjunction over two lists of clauses on a finite alphabet. Concatenating
clauses, rather than taking their set union, retains repeated occurrences. -/
def distribute (d e : List (List (Test α X))) : List (List (Test α X)) :=
  d.flatMap fun c => e.map (c ++ ·)

/-- For Boolean combinations over a finite alphabet, push the chosen polarity to the atoms
and distribute into clauses without simplifying them. `true` requests the negative form;
`dnf_correct` requires admissibility at the requested polarity.

Source: ATLAS, *Chain-free string constraints*, choice of disjunctive normal form. -/
def dnf : Bool → Proposition (Test α X) → List (List (Test α X))
  | neg, .atom a => if neg then a.negative else [[a]]
  | neg, .falsum => if neg then [[]] else []
  | neg, .and f g =>
    if neg then dnf true f ++ dnf true g else distribute (dnf false f) (dnf false g)
  | neg, .or f g =>
    if neg then distribute (dnf true f) (dnf true g) else dnf false f ++ dnf false g
  | neg, .imp f g =>
    if neg then distribute (dnf false f) (dnf true g) else dnf true f ++ dnf false g

/-- For any assignment over a finite alphabet, appending two clause lists represents
logical disjunction. -/
private theorem holds_append (η : X → List α) (d e : List (List (Test α X))) :
    HoldsDNF η (d ++ e) ↔ HoldsDNF η d ∨ HoldsDNF η e := by
  simp [HoldsDNF, or_and_right, exists_or]

/-- For any assignment over a finite alphabet, distributing two clause lists represents
logical conjunction. -/
private theorem holds_distribute (η : X → List α) (d e : List (List (Test α X))) :
    HoldsDNF η (distribute d e) ↔ HoldsDNF η d ∧ HoldsDNF η e := by
  simp only [HoldsDNF, distribute, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, hc, b, hb, rfl⟩, h⟩
    exact ⟨⟨c, hc, fun a ha => h a (List.mem_append_left _ ha)⟩,
      ⟨b, hb, fun a ha => h a (List.mem_append_right _ ha)⟩⟩
  · rintro ⟨⟨c, hc, h⟩, ⟨b, hb, k⟩⟩
    exact ⟨_, ⟨c, hc, b, hb, rfl⟩, fun a ha => (List.mem_append.mp ha).elim (h a) (k a)⟩

/-- Over a finite alphabet, for any assignment and any Boolean combination admissible at
polarity `neg`, the clauses express satisfaction if `neg = false` and its negation otherwise.
Derived here, including the unequal-length alternatives for relational tests. -/
theorem dnf_correct (η : X → List α) (neg : Bool) (f : Proposition (Test α X))
    (h : Admissible neg f) : HoldsDNF η (dnf neg f) ↔
      if neg then ¬ Satisfies η f else Satisfies η f := by
  induction f generalizing neg with
  | atom a =>
    cases neg with
    | false => simp [dnf, HoldsDNF, Satisfies]
    | true => exact Test.holds_negative_iff η (h rfl)
  | falsum => cases neg <;> simp [dnf, HoldsDNF, Satisfies]
  | and f g ih ik | or f g ih ik =>
    obtain ⟨hf, hg⟩ := h
    cases neg <;> simp [dnf, Satisfies, holds_append, holds_distribute, ih _ hf, ik _ hg,
      not_or, imp_iff_not_or]
  | imp f g ih ik =>
    obtain ⟨hf, hg⟩ := h
    cases neg <;> simp only [Bool.not_false, Bool.not_true] at hf <;>
      simp [dnf, Satisfies, holds_append, holds_distribute, ih _ hf, ik _ hg, imp_iff_not_or]

/-- Keep only the relational tests of a clause over a finite alphabet, in order and
with multiplicity. Neither membership nor arithmetic creates a position. -/
def relations (c : List (Test α X)) : List (RelAtom α X) :=
  c.filterMap fun | .rel r => some r | _ => none

/-- Select a term of a relational constraint over a finite alphabet; `true` means right. -/
def RelAtom.side (r : RelAtom α X) (right : Bool) : List X := if right then r.right else r.left

/-- A relation on variable lists over a finite alphabet is left-sided when its left term
has exactly one occurrence.

Source: ATLAS, *Chain-free string constraints*, left-sided constraints. -/
def RelAtom.LeftSided (r : RelAtom α X) : Prop := r.left.length = 1

/-- A position in a list of relational constraints over a finite alphabet. Both indices
are zero-based; an empty term has no positions. Equal variables need not be equal positions.

Source: ATLAS, *Chain-free string constraints*, positions of a clause. -/
structure Position (rs : List (RelAtom α X)) where
  /-- Index of the constraint, also the label of any edge out of this position. -/
  index : Fin rs.length
  /-- `false` for the left term, `true` for the right. -/
  right : Bool
  /-- Occurrence within that term. -/
  offset : Fin ((rs.get index).side right).length

variable {rs : List (RelAtom α X)}

/-- The variable at a position of a relational constraint list over a finite alphabet. -/
def Position.variableAt (p : Position rs) : X := ((rs.get p.index).side p.right).get p.offset

/-- Positions over a finite alphabet oppose one another when they are on different sides
of the very same constraint occurrence; offsets need not agree. -/
def Position.Opposes (p q : Position rs) : Prop := p.index = q.index ∧ p.right ≠ q.right

/-- In the splitting graph over a finite alphabet, the edge `p → q`, labelled by `p.index`,
requires a position opposing `p` distinct from `q` with the same variable as `q`. Self-loops
are allowed.

Source: ATLAS, *Chain-free string constraints*, splitting graph. -/
def Edge (p q : Position rs) : Prop :=
  ∃ r, p.Opposes r ∧ r ≠ q ∧ r.variableAt = q.variableAt

/-- A chain over a finite alphabet is a nonempty cycle of splitting edges, including the
closing edge. A singleton must have a loop. No simplicity restriction is imposed.

Source: ATLAS, *Chain-free string constraints*, chains. -/
def IsChain (c : Cycle (Position rs)) : Prop := c ≠ Cycle.nil ∧ c.Chain Edge

/-- A chain over a finite alphabet is benign if its positions are all on the same side and
every source constraint along it is left-sided with a length-preserving transducer.

Source: ATLAS, *Chain-free string constraints*, benign chains. -/
def Benign (c : Cycle (Position rs)) : Prop :=
  IsChain c ∧ ∃ side, ∀ p ∈ c, p.right = side ∧ (rs.get p.index).LeftSided ∧
    (rs.get p.index).transducer.LengthPreserving

/-- For a formula over a finite alphabet with only invertible tests occurring negatively,
chain-freeness means that **every** clause of its fixed disjunctive normal form has no cycle
of splitting edges between its relational positions, not even a self-loop.

Source: ATLAS, *Chain-free string constraints*, definition of chain-free formulas. -/
def ChainFree (f : StringFormula α X) : Prop :=
  ∀ c ∈ dnf false f.val, ∀ z : Cycle (Position (relations c)), ¬ IsChain z

/-- For a formula over a finite alphabet with only invertible tests occurring negatively,
weak chaining requires every cycle of splitting edges in every clause of the fixed disjunctive
normal form to stay on one side and use only left-sided, length-preserving constraints.

Source: ATLAS, *Chain-free string constraints*, definition of weakly chaining formulas. -/
def WeaklyChaining (f : StringFormula α X) : Prop :=
  ∀ c ∈ dnf false f.val, ∀ z : Cycle (Position (relations c)), IsChain z → Benign z

end Cslib.AutomatedReasoning.StringConstraints.Splitting
