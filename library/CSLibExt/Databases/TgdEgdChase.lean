/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueriesConstants
public import CSLibExt.Databases.SafeConjunctiveQueries

/-!
# Tuple- and equality-generating dependencies and the chase

Tuple-generating and equality-generating dependencies over databases whose rows are lists of
constants and labelled nulls, and the restricted chase for them: triggers, active triggers,
chase steps, satisfaction, finite and infinite chase sequences, successful finite sequences and
fair infinite sequences.

## Main definitions

* `Cslib.Databases.TgdEgdChase.ChaseBundle`: a record of the twelve predicates of the chase.
* `Cslib.Databases.TgdEgdChase.chase`: the chase for given sets of tuple-generating and
  equality-generating dependencies, each predicate defined by the condition it names.

## Implementation notes

* Each predicate of `chase` is defined as the condition that its characterization gives, so the
  twelve characterizations hold by `Iff.rfl`; later predicates are defined through earlier ones,
  as their characterizations state them.
* Most declarations of this module have no docstrings; the documentation linter is off for
  them.
-/

@[expose] public section

namespace Cslib.Databases.TgdEgdChase

open Cslib.Databases.ConjunctiveQueries.WithConstants (Term)

abbrev Atom := ℕ × List Term

def atomVars (φ : List Atom) : List ℕ :=
  φ.flatMap fun a => a.2.flatMap Term.vars

structure TGD where
  body : List Atom
  head : List Atom

def TGD.univVars (T : TGD) : List ℕ := atomVars T.body

def TGD.exVars (T : TGD) : List ℕ :=
  (atomVars T.head).filter fun y => y ∉ atomVars T.body

structure EGD where
  body : List Atom
  lhs : ℕ
  rhs : ℕ
  lhs_mem : lhs ∈ atomVars body
  rhs_mem : rhs ∈ atomVars body

abbrev ChaseDB := ℕ → Finset (List Term)

abbrev Match := ℕ → Term

/-- A chase database is globally finite when the set of relation names with at least one row is
finite. -/
def FiniteDB (I : ChaseDB) : Prop :=
  { r | I r ≠ ∅ }.Finite

def occurs (t : Term) (I : ChaseDB) : Prop :=
  ∃ r row, row ∈ I r ∧ t ∈ row

def AgreesOn (σ τ : Match) (vs : List ℕ) : Prop :=
  ∀ v ∈ vs, σ v = τ v

def addFacts (I : ChaseDB) (facts : List (ℕ × List Term)) : ChaseDB :=
  fun r => I r ∪ (((facts.filter fun f => f.1 = r).map Prod.snd).toFinset)

def replaceVal (v t : Term) (I : ChaseDB) : ChaseDB :=
  fun r => (I r).image fun row => row.map fun s => if s = v then t else s

inductive StepApp where
  | tgd (T : TGD) (σ : Match)
  | egd (E : EGD) (σ : Match)

structure FinChaseData where
  length : ℕ
  sets : ℕ → ChaseDB
  outcome : Option ChaseDB

structure InfChaseData where
  sets : ℕ → ChaseDB
  apps : ℕ → StepApp

structure ChaseBundle (tgds : Set TGD) (egds : Set EGD) where
  tgdTrigger : TGD → Match → ChaseDB → Prop
  tgdActive : TGD → Match → ChaseDB → Prop
  tgdStep : TGD → Match → ChaseDB → ChaseDB → Prop
  egdTrigger : EGD → Match → ChaseDB → Prop
  egdActive : EGD → Match → ChaseDB → Prop
  egdStep : EGD → Match → ChaseDB → Option ChaseDB → Prop
  satTGD : TGD → ChaseDB → Prop
  satEGD : EGD → ChaseDB → Prop
  finSeq : ChaseDB → FinChaseData → Prop
  successful : ChaseDB → FinChaseData → Prop
  infSeq : ChaseDB → InfChaseData → Prop
  fair : ChaseDB → InfChaseData → Prop

-- These declarations have no docstrings; the documentation linter is off for them.
attribute [nolint docBlame] Atom atomVars TGD TGD.body TGD.head TGD.univVars TGD.exVars EGD
  EGD.body EGD.lhs EGD.rhs ChaseDB Match occurs AgreesOn addFacts replaceVal StepApp FinChaseData
  FinChaseData.length FinChaseData.sets FinChaseData.outcome InfChaseData InfChaseData.sets
  InfChaseData.apps ChaseBundle ChaseBundle.tgdTrigger ChaseBundle.tgdActive ChaseBundle.tgdStep
  ChaseBundle.egdTrigger ChaseBundle.egdActive ChaseBundle.egdStep ChaseBundle.satTGD
  ChaseBundle.satEGD ChaseBundle.finSeq ChaseBundle.successful ChaseBundle.infSeq ChaseBundle.fair

/-- **Tuple- and equality-generating dependencies and the chase.** For dependency sets `tgds`
and `egds`, the restricted chase: its triggers, active triggers, steps, satisfaction, finite and
infinite sequences, successful terminating sequences, and fairness.

A tuple-generating dependency is a pair of atom conjunctions `body` and `head`, read as the sentence
`∀ x̄ (φ (x̄) → ∃ ȳ ψ (x̄, ȳ))` with `x̄` the body variables and `ȳ` the head-only variables; an
equality-generating dependency is an atom conjunction `body` with equated body variables `lhs` and
`rhs`, read as `∀ x̄ (φ (x̄) → xᵢ = xⱼ)`. A database assigns each natural-number relation name a
finite set of rows of constants and labelled nulls. Atoms match whole rows; the encoding imposes no
fixed arity on a name. Every database state in a step or sequence must also be globally finite. A
trigger is a match of the body of a dependency in the selected set of tuple-generating or
equality-generating dependencies, respectively. A tuple-generating trigger is active when no
extension of the match satisfies the head; a restricted step applies one active trigger, adding the
head atoms with distinct fresh labelled nulls for `ȳ`. An equality-generating trigger is active when
the two terms it equates differ; an equality step replaces a null by the other term and fails when
both terms are distinct constants. A chase sequence is successful and terminating when it is finite,
never fails, and ends in an instance satisfying every dependency of `tgds` and `egds`. An infinite
sequence takes one nonfailing step at each stage. The separate condition on such a sequence is that
every rule and assignment active at a stage is inactive at some later stage. With tuple-generating
dependencies alone, this means that the head is eventually satisfied. When equality steps are
allowed, losing the original body match also counts; the condition does not require the head to
become true on that original tuple. Triggers range over the chase's own dependencies.

The body occurrence of the equated variables, the distinctness of a step's fresh nulls, and the
satisfaction readings follow the cited sources. The cited Fagin et al. definitions do not treat
infinite fair sequences.

Sources: R. Fagin, Ph. G. Kolaitis, R. J. Miller and L. Popa, _Data exchange: semantics and query
answering_, Theoret. Comput. Sci. 336 (2005) 89–124, Definitions 3.1 and 3.2,
https://www.cis.upenn.edu/~val/CIS650/DataX-tcs.pdf; Database Theory, Lecture 19: The Chase, TU
Dresden, slide 2 (Definition 18.7),
https://iccl.inf.tu-dresden.de/w/images/5/54/Lecture-19-chase-4.pdf; A. Deutsch, A. Nash and J.
Remmel, _The chase revisited_, PODS 2008, Appendix A, Definition 8(4); comparison for
tuple-generating dependencies alone, https://dbucsd.github.io/paperpdfs/2008_14.pdf. -/
def chase (tgds : Set TGD) (egds : Set EGD) :
  { C : ChaseBundle tgds egds //
    (∀ (T : TGD) (σ : Match) (I : ChaseDB), C.tgdTrigger T σ I ↔
      T ∈ tgds ∧ ∀ a ∈ T.body, a.2.map (Term.subst σ) ∈ I a.1) ∧
    (∀ (T : TGD) (σ : Match) (I : ChaseDB), C.tgdActive T σ I ↔
      C.tgdTrigger T σ I ∧
        ¬∃ τ : Match, AgreesOn σ τ T.univVars ∧
          ∀ b ∈ T.head, b.2.map (Term.subst τ) ∈ I b.1) ∧
    (∀ (T : TGD) (σ : Match) (I J : ChaseDB), C.tgdStep T σ I J ↔
      T ∈ tgds ∧ FiniteDB I ∧ FiniteDB J ∧
        C.tgdTrigger T σ I ∧ C.tgdActive T σ I ∧
        ∃ τ : Match, AgreesOn σ τ T.univVars ∧
          (∀ y ∈ T.exVars, ∃ n : ℕ, τ y = Term.var n ∧ ¬occurs (Term.var n) I) ∧
          (∀ y₁ ∈ T.exVars, ∀ y₂ ∈ T.exVars, y₁ ≠ y₂ → τ y₁ ≠ τ y₂) ∧
          J = addFacts I (T.head.map fun b => (b.1, b.2.map (Term.subst τ)))) ∧
    (∀ (E : EGD) (σ : Match) (I : ChaseDB), C.egdTrigger E σ I ↔
      E ∈ egds ∧ ∀ a ∈ E.body, a.2.map (Term.subst σ) ∈ I a.1) ∧
    (∀ (E : EGD) (σ : Match) (I : ChaseDB), C.egdActive E σ I ↔
      C.egdTrigger E σ I ∧ σ E.lhs ≠ σ E.rhs) ∧
    (∀ (E : EGD) (σ : Match) (I : ChaseDB) (out : Option ChaseDB),
      C.egdStep E σ I out ↔
        E ∈ egds ∧ FiniteDB I ∧ (∀ J, out = some J → FiniteDB J) ∧
          C.egdTrigger E σ I ∧ C.egdActive E σ I ∧
          ((∃ (n : ℕ) (t : Term),
            ((σ E.lhs = Term.var n ∧ t = σ E.rhs) ∨
              (σ E.rhs = Term.var n ∧ t = σ E.lhs)) ∧
            out = some (replaceVal (Term.var n) t I)) ∨
          (out = none ∧ ∃ (a b : ℕ), σ E.lhs = Term.const a ∧
            σ E.rhs = Term.const b ∧ a ≠ b))) ∧
    (∀ (T : TGD) (I : ChaseDB), C.satTGD T I ↔
      ∀ σ : Match, (∀ a ∈ T.body, a.2.map (Term.subst σ) ∈ I a.1) →
        ∃ τ : Match, AgreesOn σ τ T.univVars ∧
          ∀ b ∈ T.head, b.2.map (Term.subst τ) ∈ I b.1) ∧
    (∀ (E : EGD) (I : ChaseDB), C.satEGD E I ↔
      ∀ σ : Match, (∀ a ∈ E.body, a.2.map (Term.subst σ) ∈ I a.1) →
        σ E.lhs = σ E.rhs) ∧
    (∀ (I : ChaseDB) (s : FinChaseData), C.finSeq I s ↔
      s.sets 0 = I ∧ FiniteDB I ∧ (∀ i ≤ s.length, FiniteDB (s.sets i)) ∧
        (∀ i < s.length,
          (∃ (T : TGD) (σ : Match), C.tgdStep T σ (s.sets i) (s.sets (i + 1))) ∨
          (∃ (E : EGD) (σ : Match) (J : ChaseDB),
            C.egdStep E σ (s.sets i) (some J) ∧ s.sets (i + 1) = J)) ∧
        ((∃ J : ChaseDB, s.outcome = some J ∧ J = s.sets s.length) ∨
          (s.outcome = none ∧
            ∃ (E : EGD) (σ : Match), C.egdStep E σ (s.sets s.length) none))) ∧
    (∀ (I : ChaseDB) (s : FinChaseData), C.successful I s ↔
      C.finSeq I s ∧ ∃ J : ChaseDB, s.outcome = some J ∧
        (∀ T ∈ tgds, C.satTGD T J) ∧ ∀ E ∈ egds, C.satEGD E J) ∧
    (∀ (I : ChaseDB) (s : InfChaseData), C.infSeq I s ↔
      s.sets 0 = I ∧ FiniteDB I ∧ (∀ i, FiniteDB (s.sets i)) ∧
        ∀ i, (∃ (T : TGD) (σ : Match), s.apps i = StepApp.tgd T σ ∧
            C.tgdStep T σ (s.sets i) (s.sets (i + 1))) ∨
          (∃ (E : EGD) (σ : Match) (J : ChaseDB), s.apps i = StepApp.egd E σ ∧
            C.egdStep E σ (s.sets i) (some J) ∧ s.sets (i + 1) = J)) ∧
    (∀ (I : ChaseDB) (s : InfChaseData), C.fair I s ↔
      C.infSeq I s ∧
        (∀ (i : ℕ) (T : TGD) (σ : Match), C.tgdActive T σ (s.sets i) →
          ∃ j : ℕ, i ≤ j ∧ ¬ C.tgdActive T σ (s.sets j)) ∧
        ∀ (i : ℕ) (E : EGD) (σ : Match), C.egdActive E σ (s.sets i) →
          ∃ j : ℕ, i ≤ j ∧ ¬ C.egdActive E σ (s.sets j)) } :=
  let tgdTrigger : TGD → Match → ChaseDB → Prop := fun T σ I =>
    T ∈ tgds ∧ ∀ a ∈ T.body, a.2.map (Term.subst σ) ∈ I a.1
  let tgdActive : TGD → Match → ChaseDB → Prop := fun T σ I =>
    tgdTrigger T σ I ∧
      ¬∃ τ : Match, AgreesOn σ τ T.univVars ∧ ∀ b ∈ T.head, b.2.map (Term.subst τ) ∈ I b.1
  let tgdStep : TGD → Match → ChaseDB → ChaseDB → Prop := fun T σ I J =>
    T ∈ tgds ∧ FiniteDB I ∧ FiniteDB J ∧ tgdTrigger T σ I ∧ tgdActive T σ I ∧
      ∃ τ : Match, AgreesOn σ τ T.univVars ∧
        (∀ y ∈ T.exVars, ∃ n : ℕ, τ y = Term.var n ∧ ¬occurs (Term.var n) I) ∧
        (∀ y₁ ∈ T.exVars, ∀ y₂ ∈ T.exVars, y₁ ≠ y₂ → τ y₁ ≠ τ y₂) ∧
        J = addFacts I (T.head.map fun b => (b.1, b.2.map (Term.subst τ)))
  let egdTrigger : EGD → Match → ChaseDB → Prop := fun E σ I =>
    E ∈ egds ∧ ∀ a ∈ E.body, a.2.map (Term.subst σ) ∈ I a.1
  let egdActive : EGD → Match → ChaseDB → Prop := fun E σ I =>
    egdTrigger E σ I ∧ σ E.lhs ≠ σ E.rhs
  let egdStep : EGD → Match → ChaseDB → Option ChaseDB → Prop := fun E σ I out =>
    E ∈ egds ∧ FiniteDB I ∧ (∀ J, out = some J → FiniteDB J) ∧
      egdTrigger E σ I ∧ egdActive E σ I ∧
      ((∃ (n : ℕ) (t : Term),
        ((σ E.lhs = Term.var n ∧ t = σ E.rhs) ∨ (σ E.rhs = Term.var n ∧ t = σ E.lhs)) ∧
        out = some (replaceVal (Term.var n) t I)) ∨
      (out = none ∧ ∃ (a b : ℕ), σ E.lhs = Term.const a ∧ σ E.rhs = Term.const b ∧ a ≠ b))
  let satTGD : TGD → ChaseDB → Prop := fun T I =>
    ∀ σ : Match, (∀ a ∈ T.body, a.2.map (Term.subst σ) ∈ I a.1) →
      ∃ τ : Match, AgreesOn σ τ T.univVars ∧ ∀ b ∈ T.head, b.2.map (Term.subst τ) ∈ I b.1
  let satEGD : EGD → ChaseDB → Prop := fun E I =>
    ∀ σ : Match, (∀ a ∈ E.body, a.2.map (Term.subst σ) ∈ I a.1) → σ E.lhs = σ E.rhs
  let finSeq : ChaseDB → FinChaseData → Prop := fun I s =>
    s.sets 0 = I ∧ FiniteDB I ∧ (∀ i ≤ s.length, FiniteDB (s.sets i)) ∧
      (∀ i < s.length,
        (∃ (T : TGD) (σ : Match), tgdStep T σ (s.sets i) (s.sets (i + 1))) ∨
        (∃ (E : EGD) (σ : Match) (J : ChaseDB),
          egdStep E σ (s.sets i) (some J) ∧ s.sets (i + 1) = J)) ∧
      ((∃ J : ChaseDB, s.outcome = some J ∧ J = s.sets s.length) ∨
        (s.outcome = none ∧ ∃ (E : EGD) (σ : Match), egdStep E σ (s.sets s.length) none))
  let successful : ChaseDB → FinChaseData → Prop := fun I s =>
    finSeq I s ∧ ∃ J : ChaseDB, s.outcome = some J ∧
      (∀ T ∈ tgds, satTGD T J) ∧ ∀ E ∈ egds, satEGD E J
  let infSeq : ChaseDB → InfChaseData → Prop := fun I s =>
    s.sets 0 = I ∧ FiniteDB I ∧ (∀ i, FiniteDB (s.sets i)) ∧
      ∀ i, (∃ (T : TGD) (σ : Match), s.apps i = StepApp.tgd T σ ∧
          tgdStep T σ (s.sets i) (s.sets (i + 1))) ∨
        (∃ (E : EGD) (σ : Match) (J : ChaseDB), s.apps i = StepApp.egd E σ ∧
          egdStep E σ (s.sets i) (some J) ∧ s.sets (i + 1) = J)
  let fair : ChaseDB → InfChaseData → Prop := fun I s =>
    infSeq I s ∧
      (∀ (i : ℕ) (T : TGD) (σ : Match), tgdActive T σ (s.sets i) →
        ∃ j : ℕ, i ≤ j ∧ ¬ tgdActive T σ (s.sets j)) ∧
      ∀ (i : ℕ) (E : EGD) (σ : Match), egdActive E σ (s.sets i) →
        ∃ j : ℕ, i ≤ j ∧ ¬ egdActive E σ (s.sets j)
  ⟨{ tgdTrigger := tgdTrigger
     tgdActive := tgdActive
     tgdStep := tgdStep
     egdTrigger := egdTrigger
     egdActive := egdActive
     egdStep := egdStep
     satTGD := satTGD
     satEGD := satEGD
     finSeq := finSeq
     successful := successful
     infSeq := infSeq
     fair := fair },
    fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
    fun _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

end Cslib.Databases.TgdEgdChase
