/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.InformationFlow.RobustDeclassification
public import Mathlib.Data.Set.NAry

/-!
# Qualified robustness

The language of `RobustDeclassification` is extended with endorsements `endorse(e, ℓ)`, which raise
the integrity of the value of `e` to `ℓ`. An endorsement is itself an arithmetic or a Boolean
expression, so it may be nested in other expressions and may stand in guards. `ofCommand` and
`ofContext` embed the commands and contexts of `RobustDeclassification`, whose memories, attacks,
transition labels and trace equivalence `∼_ℓ` are used unchanged.

An endorsement evaluates to any value, so a configuration has a set of traces: the executions that
reach `skip`, which are the terminating ones, and the infinite executions. `HasQualifiedRobustness`
is the condition of robust declassification for the relations that compare these sets.

## References

* [A. C. Myers, A. Sabelfeld and S. Zdancewic, *Enforcing robust declassification and qualified
  robustness* (Section 7.1, Definitions 11 and 12)][myers2006robust].
-/

@[expose] public section

namespace Cslib.Security.InformationFlow.QualifiedRobustness

open Cslib.IMP (Cmd State)
open RobustDeclassification (FairAttack Label ofAttack readLevel)

variable {L : Type*}

/-! ### The language with endorsements -/

-- IMP's arithmetic expressions, extended with endorsements `endorse(e, ℓ)`.
inductive AExp (L : Type*) where
  | const (value : Nat)
  | var (name : Nat)
  | add (left right : AExp L)
  | sub (left right : AExp L)
  | mul (left right : AExp L)
  | endorse (e : AExp L) (level : L)

-- IMP's Boolean expressions, extended with endorsements `endorse(b, ℓ)` of truth values.
inductive BExp (L : Type*) where
  | truth (value : Bool)
  | eq (left right : AExp L)
  | le (left right : AExp L)
  | not (body : BExp L)
  | and (left right : BExp L)
  | endorse (b : BExp L) (level : L)

-- The commands of robust declassification, over the extended expressions.
inductive Command (L : Type*) where
  | skip
  | assign (x : Nat) (e : AExp L)
  | declassify (x : Nat) (e : AExp L) (level : L)
  | seq (first second : Command L)
  | ite (guard : BExp L) (thenBranch elseBranch : Command L)
  | while (guard : BExp L) (body : Command L)

-- The high-integrity contexts of robust declassification with exactly `n` holes, over the
-- extended expressions.
inductive Context (L : Type*) : Nat → Type _ where
  | closed (c : Command L) : Context L 0
  | hole : Context L 1
  | seq {m n : Nat} (first : Context L m) (second : Context L n) : Context L (m + n)
  | ite {m n : Nat} (guard : BExp L) (thenBranch : Context L m) (elseBranch : Context L n) :
      Context L (m + n)
  | while {n : Nat} (guard : BExp L) (body : Context L n) : Context L n

-- The embedding of IMP's arithmetic expressions.
def ofAExp : IMP.AExp → AExp L
  | .const n => .const n
  | .var x => .var x
  | .add a b => .add (ofAExp a) (ofAExp b)
  | .sub a b => .sub (ofAExp a) (ofAExp b)
  | .mul a b => .mul (ofAExp a) (ofAExp b)

-- The embedding of IMP's Boolean expressions.
def ofBExp : IMP.BExp → BExp L
  | .truth v => .truth v
  | .eq a b => .eq (ofAExp a) (ofAExp b)
  | .le a b => .le (ofAExp a) (ofAExp b)
  | .not b => .not (ofBExp b)
  | .and a b => .and (ofBExp a) (ofBExp b)

-- The embedding of the commands of robust declassification.
def ofCommand : RobustDeclassification.Command L → Command L
  | .skip => .skip
  | .assign x e => .assign x (ofAExp e)
  | .declassify x e ℓ => .declassify x (ofAExp e) ℓ
  | .seq c d => .seq (ofCommand c) (ofCommand d)
  | .ite b c d => .ite (ofBExp b) (ofCommand c) (ofCommand d)
  | .while b c => .while (ofBExp b) (ofCommand c)

-- The embedding of the contexts of robust declassification.
def ofContext {n : Nat} : RobustDeclassification.Context L n → Context L n
  | .closed c => .closed (ofCommand c)
  | .hole => .hole
  | .seq c d => .seq (ofContext c) (ofContext d)
  | .ite b c d => .ite (ofBExp b) (ofContext c) (ofContext d)
  | .while b c => .while (ofBExp b) (ofContext c)

-- `c[a]`: the holes of `c`, from left to right, are filled with the attacks `a`, which are IMP
-- commands and so contain neither declassifications nor endorsements.
def fill {n : Nat} (c : Context L n) (a : Fin n → Cmd) : Command L :=
  match c with
  | .closed d => d
  | .hole => ofCommand (ofAttack (a 0))
  | .seq c d => .seq (fill c (fun i => a (Fin.castAdd _ i))) (fill d (fun i => a (Fin.natAdd _ i)))
  | .ite b c d =>
      .ite b (fill c (fun i => a (Fin.castAdd _ i))) (fill d (fun i => a (Fin.natAdd _ i)))
  | .while b c => .while b (fill c a)

/-! ### The nondeterministic semantics -/

-- `v ∈ e.values M` means `⟨M, e⟩ → v`. An endorsement evaluates to any value, and an operation to
-- its result on any values of its operands.
def AExp.values (M : State) : AExp L → Set Nat
  | .const n => {n}
  | .var x => {M x}
  | .add a b => Set.image2 (· + ·) (a.values M) (b.values M)
  | .sub a b => Set.image2 (· - ·) (a.values M) (b.values M)
  | .mul a b => Set.image2 (· * ·) (a.values M) (b.values M)
  | .endorse _ _ => Set.univ

-- `v ∈ b.values M` means `⟨M, b⟩ → v`, in the same way.
def BExp.values (M : State) : BExp L → Set Bool
  | .truth v => {v}
  | .eq a b => Set.image2 (fun m n => decide (m = n)) (a.values M) (b.values M)
  | .le a b => Set.image2 (fun m n => decide (m ≤ n)) (a.values M) (b.values M)
  | .not b => (fun v => !v) '' b.values M
  | .and a b => Set.image2 (fun v w => v && w) (a.values M) (b.values M)
  | .endorse _ _ => Set.univ

-- A residual command and its memory.
abbrev Configuration (L : Type*) := Command L × State

-- The labelled small steps of robust declassification, where an assignment, a declassification or
-- a conditional may use any value of its expression or guard.
inductive Step : Configuration L → Label L → Configuration L → Prop where
  | assign {M : State} {x : Nat} {e : AExp L} {v : Nat} (h : v ∈ e.values M) :
      Step (.assign x e, M) (.assign x) (.skip, Function.update M x v)
  | declassify {M : State} {x : Nat} {e : AExp L} {ℓ : L} {v : Nat} (h : v ∈ e.values M) :
      Step (.declassify x e ℓ, M) (.declassify x ℓ) (.skip, Function.update M x v)
  | seqSkip (d : Command L) (M : State) : Step (.seq .skip d, M) .internal (d, M)
  | seqStep {c c' d : Command L} {M M' : State} {label : Label L}
      (h : Step (c, M) label (c', M')) :
      Step (.seq c d, M) label (.seq c' d, M')
  | iteTrue {b : BExp L} {c d : Command L} {M : State} (h : true ∈ b.values M) :
      Step (.ite b c d, M) .internal (c, M)
  | iteFalse {b : BExp L} {c d : Command L} {M : State} (h : false ∈ b.values M) :
      Step (.ite b c d, M) .internal (d, M)
  | whileStep (b : BExp L) (c : Command L) (M : State) :
      Step (.while b c, M) .internal (.ite b (.seq c (.while b c)) .skip, M)

/-! ### Trace sets and their comparison -/

-- A trace: its first configuration and the steps after it, each given by its label and the
-- configuration it leads to. A terminating trace has finitely many steps.
inductive Trace (L : Type*) where
  | terminating (q : Configuration L) (t : List (Label L × Configuration L))
  | infinite (q : Configuration L) (t : Nat → Label L × Configuration L)

-- The trace is a terminating one.
def Trace.Terminates : Trace L → Prop
  | .terminating _ _ => True
  | .infinite _ _ => False

-- `t` lists the steps of an execution from `q` that reaches `skip`.
def TerminatingTrace : Configuration L → List (Label L × Configuration L) → Prop
  | q, [] => q.1 = .skip
  | q, e :: t => Step q e.1 e.2 ∧ TerminatingTrace e.2 t

-- `t` is the sequence of the steps of an infinite execution from `q`.
def InfiniteTrace (q : Configuration L) (t : Nat → Label L × Configuration L) : Prop :=
  Step q (t 0).1 (t 0).2 ∧ ∀ n, Step (t n).2 (t (n + 1)).1 (t (n + 1)).2

-- The set of all traces of `q`.
def traces (q : Configuration L) : Set (Trace L) :=
  {τ | match τ with
    | .terminating q' t => q' = q ∧ TerminatingTrace q t
    | .infinite q' t => q' = q ∧ InfiniteTrace q t}

variable [LE L]

-- `t₁ ∼_ℓ t₂` for terminating traces from `q₁` and `q₂`: the relation of robust declassification,
-- which depends only on their labels and memories, so that `skip` can stand for every command.
def HighStutterEquiv (Γ : Nat → L) (ℓ : L) (q₁ q₂ : Configuration L)
    (t₁ t₂ : List (Label L × Configuration L)) : Prop :=
  RobustDeclassification.HighStutterEquiv Γ ℓ (.skip, q₁.2) (.skip, q₂.2)
    (t₁.map fun e => (e.1, .skip, e.2.2)) (t₂.map fun e => (e.1, .skip, e.2.2))

-- `T₁` and `T₂` are indistinguishable up to `ℓ`: if both contain terminating traces, then every
-- terminating trace of each is `∼_ℓ`-equivalent to some terminating trace of the other.
def IndistinguishableTraces (Γ : Nat → L) (ℓ : L) (T₁ T₂ : Set (Trace L)) : Prop :=
  (∃ q t, Trace.terminating q t ∈ T₁) → (∃ q t, Trace.terminating q t ∈ T₂) →
    (∀ q₁ t₁, Trace.terminating q₁ t₁ ∈ T₁ →
      ∃ q₂ t₂, Trace.terminating q₂ t₂ ∈ T₂ ∧ HighStutterEquiv Γ ℓ q₁ q₂ t₁ t₂) ∧
    ∀ q₂ t₂, Trace.terminating q₂ t₂ ∈ T₂ →
      ∃ q₁ t₁, Trace.terminating q₁ t₁ ∈ T₁ ∧ HighStutterEquiv Γ ℓ q₁ q₂ t₁ t₂

-- The trace sets of `q₁` and `q₂` are indistinguishable up to `ℓ`.
def WeakIndistinguishable (Γ : Nat → L) (ℓ : L) (q₁ q₂ : Configuration L) : Prop :=
  IndistinguishableTraces Γ ℓ (traces q₁) (traces q₂)

-- `q₁` and `q₂` are weakly indistinguishable up to `ℓ`, and moreover all their traces terminate.
def StrongIndistinguishable (Γ : Nat → L) (ℓ : L) (q₁ q₂ : Configuration L) : Prop :=
  (∀ τ ∈ traces q₁, τ.Terminates) ∧ (∀ τ ∈ traces q₂, τ.Terminates) ∧
    WeakIndistinguishable Γ ℓ q₁ q₂

/-! ### Qualified robustness -/

/-- **Qualified robustness.** Let `C` and `I` be the confidentiality and the integrity levels, each
with a relation `≤` (a lattice order in the intended case, but no order axiom is needed), and let
`⊤` be the greatest integrity level. Let the policy `Γ` give each variable a level in `C × I`, and
let `A = (C(A), I(A))` be the level of the attacker.

Commands and high-integrity contexts are those of robust declassification, except that their
arithmetic and Boolean expressions, guards included, may contain endorsements `endorse(e, ℓ)`, which
raise the integrity of the value of `e` to `ℓ`. The level `ℓ` is an annotation, and evaluation is
nondeterministic: `⟨M, endorse(e, ℓ)⟩ → v` for every value `v`. A configuration therefore has a set
of traces: its executions that reach `skip`, which are the terminating ones, and its infinite
executions.

Two sets of traces are *indistinguishable up to* `ℓ` if, whenever both contain terminating traces,
every terminating trace of each is `∼_ℓ`-equivalent to some terminating trace of the other. Here
`∼_ℓ` is the high-stutter equivalence of robust declassification: the two sequences made of the
initial memory and of the memory after each assignment, plain or by declassification, to a variable
of level at most `ℓ` have the same length and agree entry by entry on all variables of level at most
`ℓ`. Two configurations are *weakly indistinguishable* up to `ℓ` if their sets of traces are
indistinguishable up to `ℓ`, and *strongly indistinguishable* up to `ℓ` if moreover all their traces
terminate.

A context `c` with `n` holes has *qualified robustness* if for all memories `M₁`, `M₂` and all
vectors `a`, `a'` of `n` fair attacks: if `⟨M₁, c[a]⟩` and `⟨M₂, c[a]⟩` are strongly
indistinguishable up to `(C(A), ⊤)`, then `⟨M₁, c[a']⟩` and `⟨M₂, c[a']⟩` are weakly
indistinguishable up to `(C(A), ⊤)`. Fair attacks are those of robust declassification: IMP
commands, so without declassifications or endorsements, each with one level `ℓ` common to all its
variables such that `C(ℓ) ≤ C(A)` and `I(A) ≤ I(ℓ)`.

Source: [A. C. Myers, A. Sabelfeld and S. Zdancewic, *Enforcing robust declassification and
qualified robustness* (Section 7.1, Definitions 11 and 12)][myers2006robust]. -/
def HasQualifiedRobustness {C I : Type*} [LE C] [LE I] [OrderTop I]
    (Γ : Nat → C × I) (A : C × I) {n : Nat} (c : Context (C × I) n) : Prop :=
  ∀ (M₁ M₂ : State) (a a' : Fin n → Cmd),
    (∀ i, FairAttack Γ A (a i)) → (∀ i, FairAttack Γ A (a' i)) →
      StrongIndistinguishable Γ (readLevel A) (fill c a, M₁) (fill c a, M₂) →
        WeakIndistinguishable Γ (readLevel A) (fill c a', M₁) (fill c a', M₂)

-- Comments, not docstrings, describe the auxiliary definitions, which state no result of their own.
attribute [nolint docBlame] AExp BExp Command Context ofAExp ofBExp ofCommand ofContext fill
  AExp.values BExp.values Configuration Step Trace Trace.Terminates TerminatingTrace InfiniteTrace
  traces HighStutterEquiv IndistinguishableTraces WeakIndistinguishable StrongIndistinguishable

end Cslib.Security.InformationFlow.QualifiedRobustness
