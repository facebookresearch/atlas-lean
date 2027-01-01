/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.PEG.Interpretation
public import MathlibExt.Order.FixedPoints.Finset
public import Mathlib.Data.Fintype.Prod

/-!
# Well-formed parsing expression grammars are complete

With the rule $A \leftarrow A a / a$, evaluating the nonterminal $A$ on an input starts by
evaluating $A$ on the same input, so $A$ has no outcome in the interpretation
`Cslib.PEG.Evaluates`. Well-formedness is a condition on a parsing expression grammar that excludes
such left recursion and makes the grammar complete. It uses an abstract relation
$e \rightharpoonup o$ between an expression and one of the outcomes $0$ (success that consumes
nothing), $1$ (success that consumes something) and $f$ (failure), which does not refer to any
input.

## Main definitions

* `Cslib.PEG.Simulates`: the relation $e \rightharpoonup o$.
* `Cslib.PEG.WellFormed`: the least set of well-formed expressions.
* `Cslib.PEG.Grammar.WellFormed`: every expression occurring in the grammar is well-formed.
* `Cslib.PEG.LeftCalls`: the step from an expression to a constituent, or from a nonterminal to its
  rule, that does not pass a consuming part; its cycles are the left recursions.

## Main statements

* `Cslib.PEG.Grammar.wellFormed_complete`: the relation $\rightharpoonup$ summarizes the
  interpretation; each expression occurring in a well-formed grammar handles every input, so the
  grammar is complete; finite iteration computes both sets on the expressions occurring in the
  grammar; and a well-formed grammar has no direct or mutual left recursion.

## Implementation notes

The two sets are inductive predicates on all expressions. For the decision procedure they are
restricted to the finite set `Cslib.PEG.Grammar.expressions` of expressions occurring in the
grammar, and computed there by `Finset.lfpFin`, the finite iteration of a monotone map from the
empty set.

## References

* [B. Ford, *Parsing Expression Grammars: A Recognition-Based Syntactic Foundation*
  (§§3.5–3.6)][ford2004parsing] (not read; unverified).
-/

@[expose] public section

namespace Cslib.PEG

open Relation (TransGen)

deriving instance DecidableEq for Expr

/-- **Abstract outcome.** The three outcomes `zero`, `one` and `fail` of the abstract simulation of
a parsing expression, written $0$, $1$ and $f$. -/
inductive AbstractOutcome where
  /-- **Success without consumption.** The outcome $0$. -/
  | zero
  /-- **Success with consumption.** The outcome $1$. -/
  | one
  /-- **Failure.** The outcome $f$. -/
  | fail
  deriving DecidableEq

/-- **The abstract outcomes are finite.** The three abstract outcomes, listed. -/
instance instFintypeAbstractOutcome : Fintype AbstractOutcome :=
  ⟨{.zero, .one, .fail}, fun o => by cases o <;> simp⟩

variable {T N : Type*}

/-- **Abstract simulation of a parsing expression.** For a rule function `rules`,
`Simulates rules e o`, written $e \rightharpoonup o$, is the least relation between parsing
expressions and the outcomes $0$, $1$ and $f$ that is closed under the rules below, in which a
success $s \in \{0, 1\}$ is an outcome with `s ≠ .fail`. It refers to no input.

Source: [B. Ford, *Parsing Expression Grammars: A Recognition-Based Syntactic Foundation*
(§3.5)][ford2004parsing] (not read; unverified). -/
inductive Simulates (rules : N → Expr T N) : Expr T N → AbstractOutcome → Prop
  /-- $\varepsilon \rightharpoonup 0$. -/
  | epsilon : Simulates rules .epsilon .zero
  /-- $a \rightharpoonup 1$ for a terminal $a$. -/
  | terminalOne (a : T) : Simulates rules (.terminal a) .one
  /-- $a \rightharpoonup f$ for a terminal $a$. -/
  | terminalFail (a : T) : Simulates rules (.terminal a) .fail
  /-- $A \rightharpoonup o$ if the rule of the nonterminal $A$ has $R(A) \rightharpoonup o$. -/
  | nonterminal {A : N} {o : AbstractOutcome} (h : Simulates rules (rules A) o) :
      Simulates rules (.nonterminal A) o
  /-- $e_1 e_2 \rightharpoonup 0$ if $e_1 \rightharpoonup 0$ and $e_2 \rightharpoonup 0$. -/
  | seqZero {e₁ e₂ : Expr T N} (h₁ : Simulates rules e₁ .zero) (h₂ : Simulates rules e₂ .zero) :
      Simulates rules (.seq e₁ e₂) .zero
  /-- $e_1 e_2 \rightharpoonup 1$ if $e_1 \rightharpoonup 1$ and $e_2 \rightharpoonup s$, for
  $s \in \{0, 1\}$. -/
  | seqOneLeft {e₁ e₂ : Expr T N} {s : AbstractOutcome} (hs : s ≠ .fail)
      (h₁ : Simulates rules e₁ .one) (h₂ : Simulates rules e₂ s) : Simulates rules (.seq e₁ e₂) .one
  /-- $e_1 e_2 \rightharpoonup 1$ if $e_1 \rightharpoonup s$ and $e_2 \rightharpoonup 1$, for
  $s \in \{0, 1\}$. -/
  | seqOneRight {e₁ e₂ : Expr T N} {s : AbstractOutcome} (hs : s ≠ .fail)
      (h₁ : Simulates rules e₁ s) (h₂ : Simulates rules e₂ .one) : Simulates rules (.seq e₁ e₂) .one
  /-- $e_1 e_2 \rightharpoonup f$ if $e_1 \rightharpoonup f$. -/
  | seqFailLeft {e₁ e₂ : Expr T N} (h : Simulates rules e₁ .fail) :
      Simulates rules (.seq e₁ e₂) .fail
  /-- $e_1 e_2 \rightharpoonup f$ if $e_1 \rightharpoonup s$ and $e_2 \rightharpoonup f$, for
  $s \in \{0, 1\}$. -/
  | seqFailRight {e₁ e₂ : Expr T N} {s : AbstractOutcome} (hs : s ≠ .fail)
      (h₁ : Simulates rules e₁ s) (h₂ : Simulates rules e₂ .fail) :
      Simulates rules (.seq e₁ e₂) .fail
  /-- $e_1 / e_2 \rightharpoonup s$ if $e_1 \rightharpoonup s$, for $s \in \{0, 1\}$. -/
  | choiceLeft {e₁ e₂ : Expr T N} {s : AbstractOutcome} (hs : s ≠ .fail)
      (h : Simulates rules e₁ s) : Simulates rules (.choice e₁ e₂) s
  /-- $e_1 / e_2 \rightharpoonup o$ if $e_1 \rightharpoonup f$ and $e_2 \rightharpoonup o$. -/
  | choiceRight {e₁ e₂ : Expr T N} {o : AbstractOutcome} (h₁ : Simulates rules e₁ .fail)
      (h₂ : Simulates rules e₂ o) : Simulates rules (.choice e₁ e₂) o
  /-- $e^* \rightharpoonup 1$ if $e \rightharpoonup 1$. -/
  | starOne {e : Expr T N} (h : Simulates rules e .one) : Simulates rules (.star e) .one
  /-- $e^* \rightharpoonup 0$ if $e \rightharpoonup f$. -/
  | starZero {e : Expr T N} (h : Simulates rules e .fail) : Simulates rules (.star e) .zero
  /-- $!e \rightharpoonup f$ if $e \rightharpoonup s$, for $s \in \{0, 1\}$. -/
  | notFail {e : Expr T N} {s : AbstractOutcome} (hs : s ≠ .fail) (h : Simulates rules e s) :
      Simulates rules (.not e) .fail
  /-- $!e \rightharpoonup 0$ if $e \rightharpoonup f$. -/
  | notZero {e : Expr T N} (h : Simulates rules e .fail) : Simulates rules (.not e) .zero

/-- **Well-formed parsing expression.** For a rule function `rules`, `WellFormed rules` is the least
set of parsing expressions closed under the rules below, where $\rightharpoonup$ is the abstract
simulation `Simulates rules`.

Source: [B. Ford, *Parsing Expression Grammars: A Recognition-Based Syntactic Foundation*
(§3.6)][ford2004parsing] (not read; unverified). -/
inductive WellFormed (rules : N → Expr T N) : Expr T N → Prop
  /-- $\varepsilon$ is well-formed. -/
  | epsilon : WellFormed rules .epsilon
  /-- Each terminal is well-formed. -/
  | terminal (a : T) : WellFormed rules (.terminal a)
  /-- The nonterminal $A$ is well-formed if its rule $R(A)$ is. -/
  | nonterminal {A : N} (h : WellFormed rules (rules A)) : WellFormed rules (.nonterminal A)
  /-- $e_1 e_2$ is well-formed if $e_1$ is and, when $e_1 \rightharpoonup 0$, also $e_2$ is. -/
  | seq {e₁ e₂ : Expr T N} (h₁ : WellFormed rules e₁)
      (h₂ : Simulates rules e₁ .zero → WellFormed rules e₂) : WellFormed rules (.seq e₁ e₂)
  /-- $e_1 / e_2$ is well-formed if $e_1$ and $e_2$ are. -/
  | choice {e₁ e₂ : Expr T N} (h₁ : WellFormed rules e₁) (h₂ : WellFormed rules e₂) :
      WellFormed rules (.choice e₁ e₂)
  /-- $!e$ is well-formed if $e$ is. -/
  | not {e : Expr T N} (h : WellFormed rules e) : WellFormed rules (.not e)
  /-- $e^*$ is well-formed if $e$ is and $e \rightharpoonup 0$ does not hold. -/
  | star {e : Expr T N} (h : WellFormed rules e) (h₀ : ¬ Simulates rules e .zero) :
      WellFormed rules (.star e)

/-- **Subexpressions.** The list of all subexpressions of a parsing expression, itself included. The
rule of a nonterminal is not entered, and an expression occurring several times is listed as often
as it occurs. -/
def Expr.subexpressions : Expr T N → List (Expr T N)
  | .epsilon => [.epsilon]
  | .terminal a => [.terminal a]
  | .nonterminal A => [.nonterminal A]
  | .seq e₁ e₂ => .seq e₁ e₂ :: (e₁.subexpressions ++ e₂.subexpressions)
  | .choice e₁ e₂ => .choice e₁ e₂ :: (e₁.subexpressions ++ e₂.subexpressions)
  | .star e => .star e :: e.subexpressions
  | .not e => .not e :: e.subexpressions

/-- **Left calls of a parsing expression.** For a rule function `rules`, `LeftCalls rules e d`
holds when `d` is the rule of the nonterminal `e`, the first part of the sequence `e`, the second
part of the sequence `e` whose first part $e_1$ has $e_1 \rightharpoonup 0$, one of the two
alternatives of the choice `e`, or the body of the repetition or not-predicate `e`. A chain of such
steps from a nonterminal back to itself is a left recursion: a direct one if it uses only the rule
of that nonterminal, and a mutual one if it passes through the rules of others. -/
inductive LeftCalls (rules : N → Expr T N) : Expr T N → Expr T N → Prop
  /-- A nonterminal calls its rule. -/
  | nonterminal (A : N) : LeftCalls rules (.nonterminal A) (rules A)
  /-- A sequence calls its first part. -/
  | seqLeft (e₁ e₂ : Expr T N) : LeftCalls rules (.seq e₁ e₂) e₁
  /-- A sequence calls its second part if $e_1 \rightharpoonup 0$ for its first part $e_1$. -/
  | seqRight {e₁ e₂ : Expr T N} (h : Simulates rules e₁ .zero) : LeftCalls rules (.seq e₁ e₂) e₂
  /-- A choice calls its first alternative. -/
  | choiceLeft (e₁ e₂ : Expr T N) : LeftCalls rules (.choice e₁ e₂) e₁
  /-- A choice calls its second alternative. -/
  | choiceRight (e₁ e₂ : Expr T N) : LeftCalls rules (.choice e₁ e₂) e₂
  /-- A repetition calls its body. -/
  | star (e : Expr T N) : LeftCalls rules (.star e) e
  /-- A not-predicate calls its body. -/
  | not (e : Expr T N) : LeftCalls rules (.not e) e

/-- **One round of the rules for $\rightharpoonup$.** For a rule function `rules` and a test `S`
whose value `S d s = true` records that $d \rightharpoonup s$ has already been derived,
`simulationRule rules S e o` is `true` exactly when one application of a rule of `Simulates rules`
derives $e \rightharpoonup o$ from the recorded facts. -/
def simulationRule (rules : N → Expr T N) (S : Expr T N → AbstractOutcome → Bool) :
    Expr T N → AbstractOutcome → Bool
  | .epsilon, o => o == .zero
  | .terminal _, o => o != .zero
  | .nonterminal A, o => S (rules A) o
  | .seq e₁ e₂, .zero => S e₁ .zero && S e₂ .zero
  | .seq e₁ e₂, .one =>
    (S e₁ .one && (S e₂ .zero || S e₂ .one)) || ((S e₁ .zero || S e₁ .one) && S e₂ .one)
  | .seq e₁ e₂, .fail => S e₁ .fail || ((S e₁ .zero || S e₁ .one) && S e₂ .fail)
  | .choice e₁ e₂, .fail => S e₁ .fail && S e₂ .fail
  | .choice e₁ e₂, o => S e₁ o || (S e₁ .fail && S e₂ o)
  | .star e, .zero => S e .fail
  | .star e, .one => S e .one
  | .star _, .fail => false
  | .not e, .zero => S e .fail
  | .not _, .one => false
  | .not e, .fail => S e .zero || S e .one

/-- **One round of the rules for well-formedness.** For a rule function `rules`, a test `Z` for
$d \rightharpoonup 0$ and a test `W` whose value `W d = true` records that `d` has already been
derived to be well-formed, `wellFormedRule rules Z W e` is `true` exactly when one application of
a rule of `WellFormed rules`, with $d \rightharpoonup 0$ read as `Z d = true`, derives that `e` is
well-formed from the recorded facts. -/
def wellFormedRule (rules : N → Expr T N) (Z W : Expr T N → Bool) : Expr T N → Bool
  | .epsilon => true
  | .terminal _ => true
  | .nonterminal A => W (rules A)
  | .seq e₁ e₂ => W e₁ && (!Z e₁ || W e₂)
  | .choice e₁ e₂ => W e₁ && W e₂
  | .not e => W e
  | .star e => W e && !Z e

section Grammar

variable [Finite T]

/-- **Expression occurring in a grammar.** For a grammar `g` over a finite terminal alphabet,
`g.Occurs e` says that `e` is a subexpression of the start expression or of the rule of some
nonterminal. -/
def Grammar.Occurs (g : Grammar T) (e : Expr T g.NT) : Prop :=
  e ∈ g.start.subexpressions ∨ ∃ A, e ∈ (g.rules A).subexpressions

/-- **Well-formed grammar.** A parsing expression grammar over a finite terminal alphabet is
well-formed if every expression occurring in it, as a subexpression of the start expression or of a
rule, is well-formed.

Source: [B. Ford, *Parsing Expression Grammars: A Recognition-Based Syntactic Foundation*
(§3.6)][ford2004parsing] (not read; unverified). -/
def Grammar.WellFormed (g : Grammar T) : Prop :=
  ∀ e, g.Occurs e → PEG.WellFormed g.rules e

variable [DecidableEq T] (g : Grammar T) [Fintype g.NT] [DecidableEq g.NT]

/-- **The finite set of expressions occurring in a grammar.** For a grammar `g` over a finite
terminal alphabet with decidable equality, whose nonterminals are listed and have decidable
equality, `g.expressions` consists of the subexpressions of the start expression and of the
rules. -/
def Grammar.expressions : Finset (Expr T g.NT) :=
  g.start.subexpressions.toFinset ∪ Finset.univ.biUnion fun A => (g.rules A).subexpressions.toFinset

/-- **One round of the simulation on a grammar.** For a grammar `g` over a finite terminal alphabet
with decidable equality, whose nonterminals are listed and have decidable equality, and a set `S` of
pairs of an expression occurring in `g` and an abstract outcome, `g.simulationStep S` is the set of
those pairs $(e, o)$ for which one rule derives $e \rightharpoonup o$ from the pairs in `S`. -/
def Grammar.simulationStep (S : Finset (g.expressions × AbstractOutcome)) :
    Finset (g.expressions × AbstractOutcome) :=
  Finset.univ.filter fun p =>
    simulationRule g.rules (fun d s => decide (∃ h : d ∈ g.expressions, (⟨d, h⟩, s) ∈ S)) p.1 p.2

/-- **One round of the well-formedness rules on a grammar.** For a grammar `g` over a finite
terminal alphabet with decidable equality, whose nonterminals are listed and have decidable
equality, and a set `W` of expressions occurring in `g`, `g.wellFormedStep W` is the set of the
expressions occurring in `g` that one rule derives to be well-formed from the expressions in `W`,
where $d \rightharpoonup 0$ is looked up in the result `Finset.lfpFin g.simulationStep` of the
finite iteration. -/
def Grammar.wellFormedStep (W : Finset g.expressions) : Finset g.expressions :=
  Finset.univ.filter fun e =>
    wellFormedRule g.rules
      (fun d => decide (∃ h : d ∈ g.expressions, (⟨d, h⟩, .zero) ∈ Finset.lfpFin g.simulationStep))
      (fun d => decide (∃ h : d ∈ g.expressions, ⟨d, h⟩ ∈ W)) e

end Grammar

/-! ### The abstract simulation summarizes the interpretation -/

private theorem Expr.self_mem_subexpressions (e : Expr T N) : e ∈ e.subexpressions := by
  cases e <;> simp [Expr.subexpressions]

attribute [local simp] Expr.subexpressions Expr.self_mem_subexpressions

private theorem Expr.mem_subexpressions_trans {c d e : Expr T N} (hc : c ∈ d.subexpressions)
    (hd : d ∈ e.subexpressions) : c ∈ e.subexpressions := by
  induction e with
  | epsilon | terminal | nonterminal => simp_all
  | seq e₁ e₂ ih₁ ih₂ | choice e₁ e₂ ih₁ ih₂ =>
    simp only [Expr.subexpressions, List.mem_cons, List.mem_append] at hd
    rcases hd with rfl | hd | hd
    · exact hc
    · simp [ih₁ hd]
    · simp [ih₂ hd]
  | star e ih | not e ih =>
    simp only [Expr.subexpressions, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact hc
    · simp [ih hd]

-- The abstract outcome of a concrete outcome.
private def abstractOutcome : Option (List T) → AbstractOutcome
  | none => .fail
  | some [] => .zero
  | some (_ :: _) => .one

private theorem abstractOutcome_some_ne_fail (p : List T) : abstractOutcome (some p) ≠ .fail := by
  cases p <;> simp [abstractOutcome]

section Grammar

variable [Finite T] {g : Grammar T}

private theorem Grammar.Occurs.of_mem {d e : Expr T g.NT} (he : g.Occurs e)
    (hd : d ∈ e.subexpressions) : g.Occurs d :=
  he.imp (Expr.mem_subexpressions_trans hd) fun ⟨A, hA⟩ => ⟨A, Expr.mem_subexpressions_trans hd hA⟩

private theorem Grammar.occurs_rules (A : g.NT) : g.Occurs (g.rules A) :=
  .inr ⟨A, Expr.self_mem_subexpressions _⟩

private theorem simulates_of_evaluates {e : Expr T g.NT} {x : List T} {n : ℕ}
    {o : Option (List T)} (h : Evaluates g.rules e x n o) :
    Simulates g.rules e (abstractOutcome o) := by
  induction h with
  | epsilon => exact .epsilon
  | terminalSuccess => exact .terminalOne _
  | terminalFailure => exact .terminalFail _
  | nonterminal _ ih => exact .nonterminal ih
  | @seqSuccess _ _ p q _ _ _ _ _ ih₁ ih₂ =>
    cases p with
    | nil =>
      cases q with
      | nil => exact .seqZero ih₁ ih₂
      | cons => exact .seqOneRight (abstractOutcome_some_ne_fail _) ih₁ ih₂
    | cons => exact .seqOneLeft (abstractOutcome_some_ne_fail _) ih₁ ih₂
  | seqLeftFailure _ ih => exact .seqFailLeft ih
  | seqRightFailure _ _ ih₁ ih₂ =>
    exact .seqFailRight (abstractOutcome_some_ne_fail _) ih₁ ih₂
  | choiceLeft _ ih => exact .choiceLeft (abstractOutcome_some_ne_fail _) ih
  | choiceRight _ _ ih₁ ih₂ => exact .choiceRight ih₁ ih₂
  | @starContinue _ p q y _ _ h₁ h₂ ih₁ _ =>
    cases p with
    | nil => exact (g.interpretation_is_function.2.2 _ _ _ h₁ _ _ h₂).elim
    | cons => exact .starOne ih₁
  | starStop _ ih => exact .starZero ih
  | notFailure _ ih => exact .notFail (abstractOutcome_some_ne_fail _) ih
  | notSuccess _ ih => exact .notZero ih

/-! ### Well-formed grammars handle every input -/

-- Outer induction on the length of the input, inner induction on the derivation of
-- well-formedness. After a nonempty match the outer hypothesis applies to the shorter rest.
private theorem Grammar.WellFormed.exists_evaluates (hg : g.WellFormed) (x : List T)
    {e : Expr T g.NT} (he : g.Occurs e) : ∃ n o, Evaluates g.rules e x n o := by
  induction hk : x.length using Nat.strong_induction_on generalizing x e with
  | _ k ih =>
    subst hk
    have rest {d : Expr T g.NT} (hd : g.Occurs d) {a : T} {p y : List T} (hx : x = a :: p ++ y) :
        ∃ n o, Evaluates g.rules d y n o :=
      ih y.length (by simp only [hx, List.length_append, List.length_cons]; omega) y hd rfl
    have hw := hg e he
    induction hw with
    | epsilon => exact ⟨_, _, .epsilon x⟩
    | terminal a =>
      by_cases ha : x.head? = some a
      · obtain ⟨y, rfl⟩ := List.head?_eq_some_iff.mp ha
        exact ⟨_, _, .terminalSuccess a y⟩
      · exact ⟨_, _, .terminalFailure ha⟩
    | @nonterminal A _ ihA =>
      obtain ⟨n, o, h⟩ := ihA (occurs_rules A)
      exact ⟨_, _, .nonterminal h⟩
    | @seq e₁ e₂ _ _ ih₁ ih₂ =>
      have h₁ : g.Occurs e₁ := he.of_mem (by simp)
      have h₂ : g.Occurs e₂ := he.of_mem (by simp)
      obtain ⟨n₁, _ | p, hp⟩ := ih₁ h₁
      · exact ⟨_, _, .seqLeftFailure hp⟩
      obtain ⟨y, hx⟩ := g.interpretation_is_function.1 _ _ _ _ hp
      obtain ⟨n₂, o, ho⟩ : ∃ n o, Evaluates g.rules e₂ y n o := by
        cases p with
        | nil =>
          obtain rfl : x = y := hx
          exact ih₂ (simulates_of_evaluates hp) h₂
        | cons a p => exact rest h₂ hx
      subst hx
      cases o with
      | none => exact ⟨_, _, .seqRightFailure hp ho⟩
      | some q =>
        obtain ⟨z, rfl⟩ := g.interpretation_is_function.1 _ _ _ _ ho
        rw [← List.append_assoc] at hp ⊢
        exact ⟨_, _, .seqSuccess hp ho⟩
    | @choice e₁ e₂ _ _ ih₁ ih₂ =>
      obtain ⟨n₁, _ | p, hp⟩ := ih₁ (he.of_mem (by simp))
      · obtain ⟨n₂, o, ho⟩ := ih₂ (he.of_mem (by simp))
        exact ⟨_, _, .choiceRight hp ho⟩
      · obtain ⟨y, rfl⟩ := g.interpretation_is_function.1 _ _ _ _ hp
        exact ⟨_, _, .choiceLeft hp⟩
    | @not e _ ihe =>
      obtain ⟨n, _ | p, hp⟩ := ihe (he.of_mem (by simp))
      · exact ⟨_, _, .notSuccess hp⟩
      · obtain ⟨y, rfl⟩ := g.interpretation_is_function.1 _ _ _ _ hp
        exact ⟨_, _, .notFailure hp⟩
    | @star e _ h₀ ihe =>
      obtain ⟨n, _ | p, hp⟩ := ihe (he.of_mem (by simp))
      · exact ⟨_, _, .starStop hp⟩
      cases p with
      | nil => exact (h₀ (simulates_of_evaluates hp)).elim
      | cons a p =>
        obtain ⟨y, hx⟩ := g.interpretation_is_function.1 _ _ _ _ hp
        obtain ⟨n₂, o, ho⟩ := rest he hx
        subst hx
        cases o with
        | none => cases ho
        | some q =>
          obtain ⟨z, rfl⟩ := g.interpretation_is_function.1 _ _ _ _ ho
          rw [← List.append_assoc] at hp ⊢
          exact ⟨_, _, .starContinue hp ho⟩

end Grammar

/-! ### Computing the two sets by finite iteration -/

section Iteration

variable {rules : N → Expr T N} {S S' : Expr T N → AbstractOutcome → Bool}
  {Z W W' : Expr T N → Bool} {e : Expr T N} {o : AbstractOutcome}

private theorem simulationRule_mono (h : ∀ d s, S d s = true → S' d s = true)
    (he : simulationRule rules S e o = true) : simulationRule rules S' e o = true := by
  cases e <;> cases o <;> simp only [simulationRule, Bool.and_eq_true, Bool.or_eq_true] at he ⊢ <;>
    grind

private theorem simulates_of_rule (h : ∀ d s, S d s = true → Simulates rules d s)
    (he : simulationRule rules S e o = true) : Simulates rules e o := by
  have h₀ : AbstractOutcome.zero ≠ .fail := by simp
  have h₁ : AbstractOutcome.one ≠ .fail := by simp
  cases e with
  | epsilon => cases o <;> first | exact .epsilon | simp [simulationRule] at he
  | terminal a =>
    cases o <;> first | exact .terminalOne a | exact .terminalFail a | simp [simulationRule] at he
  | nonterminal A => exact .nonterminal (h _ _ he)
  | seq d₁ d₂ =>
    cases o <;> simp only [simulationRule, Bool.and_eq_true, Bool.or_eq_true] at he
    · exact .seqZero (h _ _ he.1) (h _ _ he.2)
    · rcases he with ⟨h', h'' | h''⟩ | ⟨h' | h', h''⟩
      · exact .seqOneLeft h₀ (h _ _ h') (h _ _ h'')
      · exact .seqOneLeft h₁ (h _ _ h') (h _ _ h'')
      · exact .seqOneRight h₀ (h _ _ h') (h _ _ h'')
      · exact .seqOneRight h₁ (h _ _ h') (h _ _ h'')
    · rcases he with h' | ⟨h' | h', h''⟩
      · exact .seqFailLeft (h _ _ h')
      · exact .seqFailRight h₀ (h _ _ h') (h _ _ h'')
      · exact .seqFailRight h₁ (h _ _ h') (h _ _ h'')
  | choice d₁ d₂ =>
    cases o <;> simp only [simulationRule, Bool.and_eq_true, Bool.or_eq_true] at he
    · exact he.elim (fun h' => .choiceLeft h₀ (h _ _ h'))
        fun h' => .choiceRight (h _ _ h'.1) (h _ _ h'.2)
    · exact he.elim (fun h' => .choiceLeft h₁ (h _ _ h'))
        fun h' => .choiceRight (h _ _ h'.1) (h _ _ h'.2)
    · exact .choiceRight (h _ _ he.1) (h _ _ he.2)
  | star d =>
    cases o
    · exact .starZero (h _ _ he)
    · exact .starOne (h _ _ he)
    · simp [simulationRule] at he
  | not d =>
    cases o <;> simp only [simulationRule, Bool.or_eq_true] at he
    · exact .notZero (h _ _ he)
    · simp at he
    · exact he.elim (fun h' => .notFail h₀ (h _ _ h')) fun h' => .notFail h₁ (h _ _ h')

private theorem AbstractOutcome.eq_zero_or_one (ho : o ≠ .fail) : o = .zero ∨ o = .one := by
  cases o <;> simp_all

private theorem wellFormed_of_rule (hW : ∀ d, W d = true → WellFormed rules d)
    (hZ : ∀ d ∈ e.subexpressions, Z d = true ↔ Simulates rules d .zero)
    (he : wellFormedRule rules Z W e = true) : WellFormed rules e := by
  cases e <;> simp only [wellFormedRule, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at he
  · exact .epsilon
  · exact .terminal _
  · exact .nonterminal (hW _ he)
  · exact .seq (hW _ he.1) fun h => hW _ (he.2.resolve_left (by simp [(hZ _ (by simp)).mpr h]))
  · exact .choice (hW _ he.1) (hW _ he.2)
  · exact .star (hW _ he.1) fun h => by simp [(hZ _ (by simp)).mpr h] at he
  · exact .not (hW _ he)

private theorem wellFormedRule_mono (h : ∀ d, W d = true → W' d = true)
    (he : wellFormedRule rules Z W e = true) : wellFormedRule rules Z W' e = true := by
  cases e <;> simp only [wellFormedRule, Bool.and_eq_true, Bool.or_eq_true] at he ⊢ <;> grind

section Grammar

variable [Finite T] [DecidableEq T] {g : Grammar T} [Fintype g.NT] [DecidableEq g.NT]

/-- **Membership in the finite set of expressions.** For a grammar `g` over a finite terminal
alphabet with decidable equality, whose nonterminals are listed and have decidable equality,
`g.expressions` contains an expression exactly when it occurs in `g`. -/
theorem Grammar.mem_expressions {e : Expr T g.NT} : e ∈ g.expressions ↔ g.Occurs e := by
  simp [Grammar.expressions, Grammar.Occurs]

private theorem Grammar.simulationStep_mono : Monotone g.simulationStep := by
  intro S S' h p hp
  simp only [Grammar.simulationStep, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  refine simulationRule_mono (fun d s hd => ?_) hp
  simp only [decide_eq_true_eq] at hd ⊢
  exact hd.imp fun _ hd => h hd

private theorem Grammar.wellFormedStep_mono : Monotone g.wellFormedStep := by
  intro W W' h e he
  simp only [Grammar.wellFormedStep, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  refine wellFormedRule_mono (fun d hd => ?_) he
  simp only [decide_eq_true_eq] at hd ⊢
  exact hd.imp fun _ hd => h hd

private theorem Grammar.mem_lfpFin_simulationStep (e : g.expressions) (o : AbstractOutcome) :
    (e, o) ∈ Finset.lfpFin g.simulationStep ↔ Simulates g.rules e o := by
  classical
  constructor
  · intro h
    have hle : Finset.lfpFin g.simulationStep ⊆
        Finset.univ.filter fun p => Simulates g.rules p.1 p.2 := by
      refine Finset.lfpFin_le simulationStep_mono fun p hp => ?_
      simp only [Grammar.simulationStep, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine simulates_of_rule (fun d s hd => ?_) hp
      simp only [decide_eq_true_eq] at hd
      exact hd.2
    exact (Finset.mem_filter.mp (hle h)).2
  · let S : Expr T g.NT → AbstractOutcome → Bool := fun d s =>
      decide (∃ h : d ∈ g.expressions, (⟨d, h⟩, s) ∈ Finset.lfpFin g.simulationStep)
    have step {d : Expr T g.NT} {s : AbstractOutcome} (hd : g.Occurs d)
        (hr : simulationRule g.rules S d s = true) : S d s = true := by
      refine decide_eq_true ⟨mem_expressions.mpr hd, ?_⟩
      rw [← Finset.lfpFin_fixed simulationStep_mono]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
    have key {d : Expr T g.NT} {s : AbstractOutcome} (h : Simulates g.rules d s)
        (hd : g.Occurs d) : S d s = true := by
      induction h with
      | epsilon | terminalOne | terminalFail => exact step hd rfl
      | nonterminal _ ih => exact step hd (ih (occurs_rules _))
      | seqZero _ _ ih₁ ih₂ =>
        have h₁ := ih₁ (hd.of_mem (by simp))
        exact step hd (by simp [simulationRule, h₁, ih₂ (hd.of_mem (by simp))])
      | seqOneLeft hs _ _ ih₁ ih₂ | seqOneRight hs _ _ ih₁ ih₂ | seqFailRight hs _ _ ih₁ ih₂ =>
        have h₁ := ih₁ (hd.of_mem (by simp))
        have h₂ := ih₂ (hd.of_mem (by simp))
        obtain rfl | rfl := AbstractOutcome.eq_zero_or_one hs <;>
          exact step hd (by simp [simulationRule, h₁, h₂])
      | seqFailLeft _ ih => exact step hd (by simp [simulationRule, ih (hd.of_mem (by simp))])
      | choiceLeft hs _ ih =>
        have h := ih (hd.of_mem (by simp))
        obtain rfl | rfl := AbstractOutcome.eq_zero_or_one hs <;>
          exact step hd (by simp [simulationRule, h])
      | @choiceRight _ _ o _ _ ih₁ ih₂ =>
        have h₁ := ih₁ (hd.of_mem (by simp))
        have h₂ := ih₂ (hd.of_mem (by simp))
        cases o <;> exact step hd (by simp [simulationRule, h₁, h₂])
      | starOne _ ih | starZero _ ih | notZero _ ih => exact step hd (ih (hd.of_mem (by simp)))
      | notFail hs _ ih =>
        have h := ih (hd.of_mem (by simp))
        obtain rfl | rfl := AbstractOutcome.eq_zero_or_one hs <;>
          exact step hd (by simp [simulationRule, h])
    exact fun h => (of_decide_eq_true (key h (mem_expressions.mp e.2))).2

private theorem Grammar.mem_lfpFin_wellFormedStep (e : g.expressions) :
    e ∈ Finset.lfpFin g.wellFormedStep ↔ PEG.WellFormed g.rules e := by
  classical
  let Z : Expr T g.NT → Bool := fun d =>
    decide (∃ h : d ∈ g.expressions, (⟨d, h⟩, .zero) ∈ Finset.lfpFin g.simulationStep)
  have hZ {d : Expr T g.NT} (hd : g.Occurs d) : Z d = true ↔ Simulates g.rules d .zero :=
    decide_eq_true_iff.trans ⟨fun ⟨_, h⟩ => (mem_lfpFin_simulationStep _ _).mp h,
      fun h => ⟨mem_expressions.mpr hd, (mem_lfpFin_simulationStep _ _).mpr h⟩⟩
  constructor
  · intro h
    have hle : Finset.lfpFin g.wellFormedStep ⊆
        Finset.univ.filter fun e => PEG.WellFormed g.rules e := by
      refine Finset.lfpFin_le wellFormedStep_mono fun d hd => ?_
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, wellFormed_of_rule (fun c hc => ?_)
        (fun c hc => hZ ((mem_expressions.mp d.2).of_mem hc)) (Finset.mem_filter.mp hd).2⟩
      exact (Finset.mem_filter.mp (of_decide_eq_true hc).2).2
    exact (Finset.mem_filter.mp (hle h)).2
  · let W : Expr T g.NT → Bool := fun d =>
      decide (∃ h : d ∈ g.expressions, ⟨d, h⟩ ∈ Finset.lfpFin g.wellFormedStep)
    have step {d : Expr T g.NT} (hd : g.Occurs d) (hr : wellFormedRule g.rules Z W d = true) :
        W d = true := by
      refine decide_eq_true ⟨mem_expressions.mpr hd, ?_⟩
      rw [← Finset.lfpFin_fixed wellFormedStep_mono]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
    have key {d : Expr T g.NT} (h : PEG.WellFormed g.rules d) (hd : g.Occurs d) : W d = true := by
      induction h with
      | epsilon | terminal => exact step hd rfl
      | nonterminal _ ih => exact step hd (ih (occurs_rules _))
      | @seq d₁ d₂ _ _ ih₁ ih₂ =>
        refine step hd ?_
        have h₁ := ih₁ (hd.of_mem (by simp))
        by_cases h₀ : Simulates g.rules d₁ .zero
        · simp [wellFormedRule, h₁, ih₂ h₀ (hd.of_mem (by simp))]
        · have hz : Z d₁ = false := Bool.eq_false_iff.mpr (mt (hZ (hd.of_mem (by simp))).mp h₀)
          simp [wellFormedRule, h₁, hz]
      | choice _ _ ih₁ ih₂ =>
        have h₁ := ih₁ (hd.of_mem (by simp))
        exact step hd (by simp [wellFormedRule, h₁, ih₂ (hd.of_mem (by simp))])
      | not _ ih => exact step hd (ih (hd.of_mem (by simp)))
      | @star d _ h₀ ih =>
        have hz : Z d = false := Bool.eq_false_iff.mpr (mt (hZ (hd.of_mem (by simp))).mp h₀)
        exact step hd (by simp [wellFormedRule, ih (hd.of_mem (by simp)), hz])
    exact fun h => (of_decide_eq_true (key h (mem_expressions.mp e.2))).2

private theorem Grammar.wellFormed_iff_lfpFin :
    g.WellFormed ↔ Finset.lfpFin g.wellFormedStep = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  exact ⟨fun h e => (mem_lfpFin_wellFormedStep e).mpr (h e (mem_expressions.mp e.2)),
    fun h e he => (mem_lfpFin_wellFormedStep ⟨e, mem_expressions.mpr he⟩).mp (h _)⟩

end Grammar

end Iteration

/-! ### Left recursion -/

private theorem acc_leftCalls {rules : N → Expr T N} {e : Expr T N} (h : WellFormed rules e) :
    Acc (fun d e => LeftCalls rules e d) e := by
  induction h with
  | epsilon | terminal => exact .intro _ fun _ h => by cases h
  | nonterminal _ ih => exact .intro _ fun _ h => by cases h; exact ih
  | seq _ _ ih₁ ih₂ =>
    refine .intro _ fun _ h => ?_
    cases h with
    | seqLeft => exact ih₁
    | seqRight h => exact ih₂ h
  | choice _ _ ih₁ ih₂ =>
    refine .intro _ fun _ h => ?_
    cases h with
    | choiceLeft => exact ih₁
    | choiceRight => exact ih₂
  | not _ ih | star _ _ ih => exact .intro _ fun _ h => by cases h; exact ih

private theorem not_transGen_leftCalls {rules : N → Expr T N} {e : Expr T N}
    (h : WellFormed rules e) : ¬ TransGen (LeftCalls rules) e e := by
  have irrefl {d : Expr T N} (hd : Acc (TransGen fun d e => LeftCalls rules e d) d) :
      ¬ TransGen (fun d e => LeftCalls rules e d) d d := by
    induction hd with
    | intro d _ ih => exact fun h => ih d h h
  exact fun he => irrefl (acc_leftCalls h).transGen (Relation.transGen_swap.mpr he)

/-- **Well-formed parsing expression grammars are complete.** Let `g` be a parsing expression
grammar over a finite terminal alphabet, with rules $R$. The relation $e \rightharpoonup o$ below is
the abstract simulation `Simulates g.rules`, for the outcomes $0$, $1$ and $f$, and well-formed
expressions are those of `WellFormed g.rules`; the grammar is well-formed if every expression
occurring in it, as a subexpression of the start expression or of a rule, is well-formed.

1. The simulation summarizes the interpretation, for every parsing expression $e$ of any `g`: if $e$
   succeeds on some input consuming nothing, then $e \rightharpoonup 0$; if $e$ succeeds on some
   input consuming a nonempty word, then $e \rightharpoonup 1$; and if $e$ fails on some input, then
   $e \rightharpoonup f$.
2. If `g` is well-formed, then each expression occurring in `g` handles every input word, by a match
   or by an explicit failure. In particular the start expression does, so `g` is complete.
3. Both sets are computed by iteration to a fixed point on the finite set `g.expressions` of the
   expressions occurring in `g`, given an enumeration of the nonterminals and decidable equality of
   terminals and of nonterminals. Starting from the empty set, apply `g.simulationStep` as many
   times as there are pairs of an occurring expression and an outcome: the result is a fixed point
   of `g.simulationStep`, and is the set of those pairs $(e, o)$ with $e \rightharpoonup o$. Then
   apply `g.wellFormedStep` to the empty set as many times as there are occurring expressions: the
   result is a fixed point of `g.wellFormedStep`, and is the set of the well-formed ones. So `g` is
   well-formed exactly when this second result contains every occurring expression, which is a
   decidable test (`Grammar.instDecidableWellFormed`).
4. If `g` is well-formed, then no nonterminal $A$ is left recursive, directly or mutually: no
   nonempty chain of `LeftCalls g.rules` steps leads from $A$ back to $A$.
5. In particular, `g` is not well-formed if some nonterminal $A$ has the rule
   $A \leftarrow A a / a$ for a terminal $a$.

Source: [B. Ford, *Parsing Expression Grammars: A Recognition-Based Syntactic Foundation*
(§§3.5–3.6)][ford2004parsing] (not read; unverified), for the simulation, its summary property, the
well-formed expressions and the completeness of well-formed grammars. The bounds on the number of
iterations and the form given here to the exclusion of left recursion are derived here. -/
theorem Grammar.wellFormed_complete [Finite T] (g : Grammar T) :
    (∀ e : Expr T g.NT,
      ((∃ x n, Evaluates g.rules e x n (some [])) → Simulates g.rules e .zero) ∧
      ((∃ x n p, p ≠ [] ∧ Evaluates g.rules e x n (some p)) → Simulates g.rules e .one) ∧
      ((∃ x, Fails g.rules e x) → Simulates g.rules e .fail)) ∧
    (g.WellFormed → (∀ e, g.Occurs e → ∀ x, Handles g.rules e x) ∧ g.Complete) ∧
    (∀ [DecidableEq T] [Fintype g.NT] [DecidableEq g.NT],
      (g.simulationStep (Finset.lfpFin g.simulationStep) = Finset.lfpFin g.simulationStep ∧
        ∀ (e : g.expressions) (o : AbstractOutcome),
          (e, o) ∈ Finset.lfpFin g.simulationStep ↔ Simulates g.rules e o) ∧
      (g.wellFormedStep (Finset.lfpFin g.wellFormedStep) = Finset.lfpFin g.wellFormedStep ∧
        ∀ e : g.expressions, e ∈ Finset.lfpFin g.wellFormedStep ↔ PEG.WellFormed g.rules e) ∧
      (g.WellFormed ↔ Finset.lfpFin g.wellFormedStep = Finset.univ)) ∧
    (g.WellFormed → ∀ A, ¬ TransGen (LeftCalls g.rules) (.nonterminal A) (.nonterminal A)) ∧
    ∀ (A : g.NT) (a : T),
      g.rules A = .choice (.seq (.nonterminal A) (.terminal a)) (.terminal a) → ¬ g.WellFormed := by
  have left (hg : g.WellFormed) (A : g.NT) :
      ¬ TransGen (LeftCalls g.rules) (.nonterminal A) (.nonterminal A) :=
    not_transGen_leftCalls (.nonterminal (hg _ (occurs_rules A)))
  have iff := parsingExpressionGrammars T g
  refine ⟨fun e => ⟨?_, ?_, ?_⟩, fun hg => ?_, ?_, left, fun A a hA hg => left hg A ?_⟩
  · rintro ⟨x, n, h⟩
    exact simulates_of_evaluates h
  · rintro ⟨x, n, _ | ⟨b, p⟩, hp, h⟩
    · exact (hp rfl).elim
    · exact simulates_of_evaluates h
  · rintro ⟨x, h⟩
    obtain ⟨n, h⟩ := (iff.2.2.2.1 e x).mp h
    exact simulates_of_evaluates h
  · refine ⟨fun e he x => ?_, Grammar.complete_iff.mpr fun x =>
      hg.exists_evaluates x (.inl (Expr.self_mem_subexpressions _))⟩
    refine (iff.2.2.2.2.1 e x).mpr ?_
    obtain ⟨n, _ | p, h⟩ := hg.exists_evaluates x he
    · exact .inr ((iff.2.2.2.1 e x).mpr ⟨n, h⟩)
    · exact .inl ((iff.2.2.1 e x).mpr ⟨n, p, h⟩)
  · intro _ _ _
    exact ⟨⟨Finset.lfpFin_fixed simulationStep_mono, mem_lfpFin_simulationStep⟩,
      ⟨Finset.lfpFin_fixed wellFormedStep_mono, mem_lfpFin_wellFormedStep⟩, wellFormed_iff_lfpFin⟩
  · have h : LeftCalls g.rules (.nonterminal A) _ := .nonterminal A
    rw [hA] at h
    exact .tail (.tail (.single h) (.choiceLeft _ _)) (.seqLeft _ _)

/-- **Well-formedness of a grammar is decidable.** For a grammar `g` over a finite terminal
alphabet with decidable equality, whose nonterminals are listed and have decidable equality, the
decision procedure computes the finite iteration `Finset.lfpFin g.wellFormedStep` and tests whether
it contains every expression occurring in `g`. -/
instance Grammar.instDecidableWellFormed [Finite T] [DecidableEq T] (g : Grammar T) [Fintype g.NT]
    [DecidableEq g.NT] : Decidable g.WellFormed :=
  decidable_of_iff _ g.wellFormed_complete.2.2.1.2.2.symm

end Cslib.PEG
