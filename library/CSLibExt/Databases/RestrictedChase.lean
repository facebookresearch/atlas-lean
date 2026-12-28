/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.TgdEgdChase
public import Mathlib.Data.Seq.Defs

/-!
# Restricted chase sequences and their termination

Restricted chase derivations and chase sequences for knowledge bases of existential rules, and
their existential and universal termination, for knowledge bases and for rule sets.

## Main definitions

* `frontier`, `IsRule`, `IsDatabase`, `IsKB`: the frontier of a rule, existential rules (non-empty
  head), databases (finite and without nulls) and knowledge bases.
* `Loaded`, `Obsolete`: loaded and obsolete triggers.
* `IsChaseDerivation`, `IsFair`, `IsChaseSequence`: restricted chase derivations, fairness and
  restricted chase sequences.
* `ExistentiallyTerminates`, `UniversallyTerminates`, `RuleSetExistentiallyTerminates`,
  `RuleSetUniversallyTerminates`: termination of knowledge bases and of rule sets.
* `ctKBForall`, `ctRuleSetForall`: the classes of universally terminating knowledge bases and
  rule sets.
* `result`, `IsModel`, `IsUniversalModel`: the result of a sequence, models and universal models
  of a knowledge base.
* `brakeGrowRule`, `brakeRule`, `brakeDB`, `brakeRules`: a knowledge base with an emergency
  brake.

## Main results

* `IsChaseDerivation.get?_succ_eq_none`: If a derivation reaches a fact set at which every loaded
  trigger of a rule in `R` is obsolete, it ends there.
* `IsChaseDerivation.isFair_iff_of_terminatedAt`: a finite derivation is fair exactly when every
  trigger loaded for its last fact set is obsolete for it.
* `IsChaseSequence.isUniversalModel_result`: the result of a restricted chase sequence is a
  universal model of its knowledge base.
* `brake_mem_ctKBForall_and_exists_unfair_derivation`: the brake knowledge base universally
  terminates, yet it has an infinite derivation that starves a trigger, is not fair, and whose
  result is not a model.

## Implementation notes

Rules, fact sets, matches and the restricted chase step are those of
`Cslib.Databases.TgdEgdChase`, the chase there being taken with no equality-generating
dependency. A rule is a tuple-generating dependency: a body and a head, both lists of atoms
`(r, ts)` with a relation name `r : ℕ` and a list `ts` of terms; its universally quantified
variables are the variables of its body, and its existential variables those of its head that
do not occur in its body. Relation names have no fixed arity: an atom matches only rows of its
own length. A fact set assigns each relation name a finite set of rows of terms; in a fact set
the terms `Term.var n` are the labelled nulls. A trigger is a rule with a match `σ : ℕ → Term`
defined on every variable; whether it is loaded or obsolete depends only on the values of `σ` on
the body variables. Possibly infinite sequences are Mathlib's `Stream'.Seq`, and a sequence
terminates when it is finite (`Stream'.Seq.Terminates`).

## References

* [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You Want
  More than Fairness* (Section 1, Example 2; Section 2, Definition 3)][carral2025restrictedchase]
-/

@[expose] public section

namespace Cslib.Databases.RestrictedChase

open Cslib.Databases.TgdEgdChase
open Cslib.Databases.ConjunctiveQueries.WithConstants (Term)

/-!
## Rules, databases and knowledge bases
-/

/-- **Frontier of a rule.** For a tuple-generating dependency $\rho$ with body $B$ and head $H$,
both lists of atoms, the frontier of $\rho$ is the list of the variables of $B$, in the order of
$B$ and with repetitions, that also occur in $H$.

Source: introduced here, for the frontier of a rule of
[D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You Want
More than Fairness* (Section 2)][carral2025restrictedchase], which is defined there
for existential rules. -/
def frontier (T : TGD) : List ℕ :=
  (atomVars T.body).filter fun v => v ∈ atomVars T.head

/-- **Existential rule.** A tuple-generating dependency $\rho$ with body $B$ and head $H$, both
lists of atoms, is an existential rule when its head $H$ is non-empty. Its body may be empty.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 2)][carral2025restrictedchase]. -/
def IsRule (T : TGD) : Prop :=
  T.head ≠ []

/-- **Database.** A fact set $D$, which assigns each relation name a finite set of rows of
terms, is a database when only finitely many relation names carry a row and every term of every
row is a constant, so that $D$ contains no labelled null.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 2)][carral2025restrictedchase]. -/
def IsDatabase (D : ChaseDB) : Prop :=
  FiniteDB D ∧ ∀ r, ∀ row ∈ D r, ∀ t ∈ row, ∃ c, t = Term.const c

/-- **Knowledge base.** A finite set $R$ of tuple-generating dependencies and a fact set $D$ form
a knowledge base $\langle R, D \rangle$ when every member of $R$ is an existential rule (its
head is non-empty) and $D$ is a database: only finitely many relation names carry a row of $D$,
and every term of every row of $D$ is a constant.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 2)][carral2025restrictedchase]. -/
def IsKB (R : Finset TGD) (D : ChaseDB) : Prop :=
  (∀ T ∈ R, IsRule T) ∧ IsDatabase D

/-!
## Triggers
-/

/-- **Loaded trigger.** For a tuple-generating dependency $\rho$ with body $B$, a match $\sigma$
sending every variable to a term, and a fact set $F$, the trigger $\langle \rho, \sigma \rangle$
is loaded for $F$ when $\sigma(B) \subseteq F$: for every atom $P(\vec t)$ of $B$, the row
$\sigma(\vec t)$ belongs to the relation $P$ of $F$, where $\sigma$ fixes constants.

Source: introduced here, for the loaded triggers of
[D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You Want
More than Fairness* (Section 2)][carral2025restrictedchase], which are defined there
for existential rules and for substitutions defined exactly on the universally quantified
variables of the rule. -/
def Loaded (T : TGD) (σ : Match) (F : ChaseDB) : Prop :=
  ∀ a ∈ T.body, a.2.map (Term.subst σ) ∈ F a.1

/-- **Obsolete trigger.** For a tuple-generating dependency $\rho$ with body $B$ and head $H$, a
match $\sigma$ sending every variable to a term, and a fact set $F$, the trigger
$\langle \rho, \sigma \rangle$ is obsolete for $F$ when some match $\sigma'$ that agrees with
$\sigma$ on the variables of $B$ satisfies $\sigma'(H) \subseteq F$: for every atom $P(\vec t)$
of $H$, the row $\sigma'(\vec t)$ belongs to the relation $P$ of $F$, where $\sigma'$ fixes
constants.

Source: introduced here, for the obsolete triggers of
[D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You Want
More than Fairness* (Section 2)][carral2025restrictedchase], which are defined there
for existential rules and for substitutions defined exactly on the universally quantified
variables of the rule. -/
def Obsolete (T : TGD) (σ : Match) (F : ChaseDB) : Prop :=
  ∃ τ : Match, AgreesOn σ τ T.univVars ∧ ∀ b ∈ T.head, b.2.map (Term.subst τ) ∈ F b.1

/-!
## Chase derivations and chase sequences
-/

/-- **Restricted chase derivation.** For a set $R$ of tuple-generating dependencies and a fact
set $D$, a finite or infinite sequence $F_0, F_1, \dots$ of fact sets is a restricted chase
derivation for $\langle R, D \rangle$ when $F_0 = D$ and, for every index $i$ such that
$F_{i+1}$ is defined, $F_{i+1}$ is obtained from $F_i$ by one restricted chase step: there are a
rule $\rho \in R$ with body $B$ and head $H$ and a match $\sigma$ such that the trigger
$\langle \rho, \sigma \rangle$ is loaded and not obsolete for $F_i$, only finitely many relation
names carry a row of $F_i$ or of $F_{i+1}$, and $F_{i+1} = F_i \cup \sigma'(H)$ for a match
$\sigma'$ that agrees with $\sigma$ on the variables of $B$ and sends the variables of $H$ that do
not occur in $B$ to pairwise distinct labelled nulls occurring in no row of $F_i$.

Source: introduced here, for the restricted chase derivations of
[D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You Want
More than Fairness* (Section 2, Definition 3)][carral2025restrictedchase], which are
defined there for knowledge bases, made of a finite set of existential rules and a database. -/
def IsChaseDerivation (R : Set TGD) (D : ChaseDB) (s : Stream'.Seq ChaseDB) : Prop :=
  s.get? 0 = some D ∧
    ∀ i F F', s.get? i = some F → s.get? (i + 1) = some F' →
      ∃ T σ, (chase R ∅).1.tgdStep T σ F F'

/-- **Fairness.** For a set $R$ of tuple-generating dependencies, a finite or infinite sequence
$F_0, F_1, \dots$ of fact sets is fair when, for every rule $\rho \in R$, every match $\sigma$
and every index $i$ such that the trigger $\langle \rho, \sigma \rangle$ is loaded for $F_i$,
there is an index $j \ge i$ of the sequence such that $\langle \rho, \sigma \rangle$ is obsolete
for $F_j$.

Source: introduced here, for the fairness of chase derivations of
[D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You Want
More than Fairness* (Section 2, Definition 3)][carral2025restrictedchase], which is
defined there for the chase derivations of knowledge bases, made of a finite set of existential
rules and a database. -/
def IsFair (R : Set TGD) (s : Stream'.Seq ChaseDB) : Prop :=
  ∀ T ∈ R, ∀ σ i F, s.get? i = some F → Loaded T σ F →
    ∃ j, i ≤ j ∧ ∃ F', s.get? j = some F' ∧ Obsolete T σ F'

/-- **Restricted chase sequence.** For a set $R$ of tuple-generating dependencies and a fact set
$D$, a restricted chase sequence for $\langle R, D \rangle$ is a fair restricted chase
derivation: a finite or infinite sequence $F_0, F_1, \dots$ with $F_0 = D$ in which every
defined $F_{i+1}$ arises from $F_i$ by one restricted chase step with a rule of $R$, and in which
every trigger $\langle \rho, \sigma \rangle$ with $\rho \in R$ that is loaded for some $F_i$ is
obsolete for some $F_j$ with $j \ge i$.

Source: introduced here, for the restricted chase sequences of
[D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You Want
More than Fairness* (Section 2, Definition 3)][carral2025restrictedchase], which are
defined there for knowledge bases, made of a finite set of existential rules and a database. -/
def IsChaseSequence (R : Set TGD) (D : ChaseDB) (s : Stream'.Seq ChaseDB) : Prop :=
  IsChaseDerivation R D s ∧ IsFair R s

/-!
## Termination
-/

/-- **Existential termination of a knowledge base.** For a set $R$ of tuple-generating
dependencies and a fact set $D$, the pair $\langle R, D \rangle$ existentially terminates when
some restricted chase sequence for $\langle R, D \rangle$ terminates, that is, is finite.

Source: introduced here, for the existential termination of knowledge bases of
[D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You Want
More than Fairness* (Section 2)][carral2025restrictedchase], which is defined there
for knowledge bases, made of a finite set of existential rules and a database. -/
def ExistentiallyTerminates (R : Set TGD) (D : ChaseDB) : Prop :=
  ∃ s, IsChaseSequence R D s ∧ s.Terminates

/-- **Universal termination of a knowledge base.** For a set $R$ of tuple-generating
dependencies and a fact set $D$, the pair $\langle R, D \rangle$ universally terminates when every
restricted chase sequence for $\langle R, D \rangle$ terminates, that is, is finite.

Source: introduced here, for the universal termination of knowledge bases of
[D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You Want
More than Fairness* (Section 2)][carral2025restrictedchase], which is defined there
for knowledge bases, made of a finite set of existential rules and a database. -/
def UniversallyTerminates (R : Set TGD) (D : ChaseDB) : Prop :=
  ∀ s, IsChaseSequence R D s → s.Terminates

/-- **Existential termination of a rule set.** A set $R$ of tuple-generating dependencies
existentially terminates when, for every database $D$ (only finitely many relation names carry a
row of $D$, and every term of every row of $D$ is a constant), some restricted chase sequence for
$\langle R, D \rangle$ is finite.

Source: introduced here, for the existential termination of rule sets of
[D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You Want
More than Fairness* (Section 2)][carral2025restrictedchase], which is defined there
for finite sets of existential rules. -/
def RuleSetExistentiallyTerminates (R : Set TGD) : Prop :=
  ∀ D, IsDatabase D → ExistentiallyTerminates R D

/-- **Universal termination of a rule set.** A set $R$ of tuple-generating dependencies
universally terminates when, for every database $D$ (only finitely many relation names carry a
row of $D$, and every term of every row of $D$ is a constant), every restricted chase sequence
for $\langle R, D \rangle$ is finite.

Source: introduced here, for the universal termination of rule sets of
[D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You Want
More than Fairness* (Section 2)][carral2025restrictedchase], which is defined there
for finite sets of existential rules. -/
def RuleSetUniversallyTerminates (R : Set TGD) : Prop :=
  ∀ D, IsDatabase D → UniversallyTerminates R D

/-- **The class of universally terminating knowledge bases.** The class
$\mathsf{CT}^{\mathrm{rest}}_{\mathrm{KB}\,\forall}$ consists of the pairs $\langle R, D \rangle$
of a finite set $R$ of existential rules (tuple-generating dependencies with non-empty heads) and
a database $D$ (only finitely many relation names carry a row of $D$, and every term of every
row of $D$ is a constant) such that every restricted chase sequence for $\langle R, D \rangle$ is
finite.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 2)][carral2025restrictedchase]. -/
def ctKBForall : Set (Finset TGD × ChaseDB) :=
  {K | IsKB K.1 K.2 ∧ UniversallyTerminates K.1 K.2}

/-- **The class of universally terminating rule sets.** The class
$\mathsf{CT}^{\mathrm{rest}}_{R\,\forall}$ consists of the finite sets $R$ of existential rules
(tuple-generating dependencies with non-empty heads) such that, for every database $D$ (only
finitely many relation names carry a row of $D$, and every term of every row of $D$ is a
constant), every restricted chase sequence for $\langle R, D \rangle$ is finite.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You
Want More than Fairness* (Section 2)][carral2025restrictedchase]. -/
def ctRuleSetForall : Set (Finset TGD) :=
  {R | (∀ T ∈ R, IsRule T) ∧ RuleSetUniversallyTerminates R}

/-!
## Basic properties of derivations
-/

-- The facts below about the chase of `Cslib.Databases.TgdEgdChase` (`rc_tgdActive_iff`,
-- `rc_tgdStep_subset`, `rc_occurs_of_mem_univVars`, `rc_mem_univVars_of_mem_head`,
-- `rc_exists_hom_of_tgdStep` and `rc_mem_addFacts`) are private helpers of this file. A sibling
-- contribution states some of the same facts next to `chase`; once both are on `main`, these
-- copies can be folded into those.

-- A restricted chase step for `R` is a loaded, non-obsolete trigger of a rule of `R`.
private theorem rc_tgdActive_iff {R : Set TGD} {T : TGD} {σ : Match} {F : ChaseDB} :
    (chase R ∅).1.tgdActive T σ F ↔ T ∈ R ∧ Loaded T σ F ∧ ¬ Obsolete T σ F := by
  rw [(chase R ∅).2.2.1, (chase R ∅).2.1]
  exact and_assoc

-- A restricted chase step adds facts and removes none.
private theorem rc_tgdStep_subset {R : Set TGD} {T : TGD} {σ : Match} {F F' : ChaseDB}
    (h : (chase R ∅).1.tgdStep T σ F F') (r : ℕ) : F r ⊆ F' r := by
  rw [(chase R ∅).2.2.2.1] at h
  obtain ⟨-, -, -, -, -, τ, -, -, -, rfl⟩ := h
  exact Finset.subset_union_left

-- The fact sets of a restricted chase derivation grow along the sequence.
theorem IsChaseDerivation.subset {R : Set TGD} {D : ChaseDB} {s : Stream'.Seq ChaseDB}
    (h : IsChaseDerivation R D s) {i j : ℕ} (hij : i ≤ j) {F F' : ChaseDB}
    (hi : s.get? i = some F) (hj : s.get? j = some F') (r : ℕ) : F r ⊆ F' r := by
  induction hij generalizing F' with
  | refl =>
    rw [hi] at hj
    cases hj
    exact Finset.Subset.refl _
  | @step k _ ih =>
    obtain ⟨G, hG⟩ := s.ge_stable (Nat.le_succ k) hj
    obtain ⟨T, σ, hstep⟩ := h.2 k G F' hG hj
    exact (ih hG).trans (rc_tgdStep_subset hstep r)

/-- **A derivation ends where no trigger applies.** Let $R$ be a set of tuple-generating
dependencies, $D$ a fact set, and $F_0, F_1, \dots$ a restricted chase derivation for
$\langle R, D \rangle$: $F_0 = D$, and each defined $F_{i+1}$ arises from $F_i$ by one restricted
chase step with a rule of $R$. Suppose that every trigger $\langle \rho, \sigma \rangle$ with
$\rho \in R$ that is loaded for $F_i$ (the match $\sigma$ sends the body of $\rho$ into $F_i$) is
also obsolete for $F_i$ (some match that agrees with $\sigma$ on the body variables of $\rho$ sends
the head of $\rho$ into $F_i$). Then the sequence ends at $F_i$: $F_{i+1}$ is not defined.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You Want
More than Fairness* (Section 2)][carral2025restrictedchase], stated there for the chase
derivations of knowledge bases, made of a finite set of existential rules and a database. -/
theorem IsChaseDerivation.get?_succ_eq_none {R : Set TGD} {D : ChaseDB}
    {s : Stream'.Seq ChaseDB} (h : IsChaseDerivation R D s) {i : ℕ} {F : ChaseDB}
    (hi : s.get? i = some F) (hF : ∀ T ∈ R, ∀ σ, Loaded T σ F → Obsolete T σ F) :
    s.get? (i + 1) = none := by
  cases hs : s.get? (i + 1) with
  | none => rfl
  | some F' =>
    obtain ⟨T, σ, hstep⟩ := h.2 i F F' hi hs
    rw [(chase R ∅).2.2.2.1] at hstep
    obtain ⟨hT, -, -, -, hact, -⟩ := hstep
    obtain ⟨-, hload, hobs⟩ := rc_tgdActive_iff.1 hact
    exact absurd (hF T hT σ hload) hobs

/-- **Fairness of a finite derivation.** Let $R$ be a set of tuple-generating dependencies, $D$ a
fact set, and $F_0, \dots, F_n$ a restricted chase derivation for $\langle R, D \rangle$ that ends
at $F_n$: it is defined at the index $n$ and not at $n + 1$. The derivation is fair (every trigger
with a rule of $R$ that is loaded for some $F_i$ is obsolete for some $F_j$ with $j \ge i$) exactly
when every trigger $\langle \rho, \sigma \rangle$ with $\rho \in R$ that is loaded for $F_n$ (the
match $\sigma$ sends the body of $\rho$ into $F_n$) is obsolete for $F_n$ (some match that agrees
with $\sigma$ on the body variables of $\rho$ sends the head of $\rho$ into $F_n$).

Source: derived here. -/
theorem IsChaseDerivation.isFair_iff_of_terminatedAt {R : Set TGD} {D : ChaseDB}
    {s : Stream'.Seq ChaseDB} (h : IsChaseDerivation R D s) {n : ℕ} {F : ChaseDB}
    (hn : s.get? n = some F) (hn' : s.get? (n + 1) = none) :
    IsFair R s ↔ ∀ T ∈ R, ∀ σ, Loaded T σ F → Obsolete T σ F := by
  have hle : ∀ {k G}, s.get? k = some G → k ≤ n := fun {k G} hk => by
    by_contra hkn
    rw [s.le_stable (show n + 1 ≤ k by omega) hn'] at hk
    cases hk
  constructor
  · intro hfair T hT σ hload
    obtain ⟨j, hnj, F', hj, hobs⟩ := hfair T hT σ n F hn hload
    obtain rfl : j = n := le_antisymm (hle hj) hnj
    rw [hn] at hj
    cases hj
    exact hobs
  · intro hF T hT σ i G hi hload
    refine ⟨n, hle hi, F, hn, hF T hT σ fun a ha => ?_⟩
    exact h.subset (hle hi) hi hn a.1 (hload a ha)

/-!
## Results and universal models
-/

/-- **Result of a sequence.** For a finite or infinite sequence $F_0, F_1, \dots$ of fact sets,
its result is the union $\bigcup_i F_i$: a row belongs to the relation $P$ of the result when it
belongs to the relation $P$ of some $F_i$. The result may contain infinitely many rows.

Source: introduced here, for the result of a chase sequence of
[D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You Want
More than Fairness* (Section 2)][carral2025restrictedchase], which is defined there
for restricted chase sequences. -/
def result (s : Stream'.Seq ChaseDB) (r : ℕ) : Set (List Term) :=
  {row | ∃ i F, s.get? i = some F ∧ row ∈ F r}

/-- **Model of a knowledge base.** For a set $R$ of tuple-generating dependencies and a fact set
$D$, a possibly infinite fact set $M$, which assigns each relation name a set of rows of terms,
is a model of $\langle R, D \rangle$ when every row of each relation of $D$ belongs to the same
relation of $M$, and every rule $\rho \in R$ with body $B$ and head $H$ holds in $M$: for every
match $\sigma$ sending every variable to a term with $\sigma(B) \subseteq M$, some match
$\sigma'$ that agrees with $\sigma$ on the variables of $B$ satisfies $\sigma'(H) \subseteq M$;
matches fix constants.

Source: derived here. -/
def IsModel (R : Set TGD) (D : ChaseDB) (M : ℕ → Set (List Term)) : Prop :=
  (∀ r, ∀ row ∈ D r, row ∈ M r) ∧
    ∀ T ∈ R, ∀ σ : Match, (∀ a ∈ T.body, a.2.map (Term.subst σ) ∈ M a.1) →
      ∃ τ : Match, AgreesOn σ τ T.univVars ∧ ∀ b ∈ T.head, b.2.map (Term.subst τ) ∈ M b.1

/-- **Universal model.** For a set $R$ of tuple-generating dependencies and a fact set $D$, a
possibly infinite fact set $U$ is a universal model of $\langle R, D \rangle$ when it is a model
of $\langle R, D \rangle$ (it contains $D$ and every rule of $R$ holds in it) and, for every model
$M$ of $\langle R, D \rangle$, some map $h$ from terms to terms that fixes every constant sends
every row of each relation of $U$ to a row of the same relation of $M$.

Source: introduced here, for the universal models of
[D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You Want
More than Fairness* (Section 1)][carral2025restrictedchase], which are defined there
for knowledge bases, made of a finite set of existential rules and a database. -/
def IsUniversalModel (R : Set TGD) (D : ChaseDB) (U : ℕ → Set (List Term)) : Prop :=
  IsModel R D U ∧
    ∀ M, IsModel R D M → ∃ h : Term → Term, (∀ c, h (Term.const c) = Term.const c) ∧
      ∀ r, ∀ row ∈ U r, row.map h ∈ M r

-- Finitely many rows of the result of a derivation lie together in one of its fact sets.
theorem IsChaseDerivation.exists_get?_forall_mem {R : Set TGD} {D : ChaseDB}
    {s : Stream'.Seq ChaseDB} (h : IsChaseDerivation R D s) (L : List (ℕ × List Term))
    (hL : ∀ f ∈ L, f.2 ∈ result s f.1) :
    ∃ i F, s.get? i = some F ∧ ∀ f ∈ L, f.2 ∈ F f.1 := by
  induction L with
  | nil => exact ⟨0, D, h.1, by simp⟩
  | cons f L ih =>
    obtain ⟨i, F, hi, hF⟩ := ih fun g hg => hL g (List.mem_cons_of_mem f hg)
    obtain ⟨j, G, hj, hG⟩ := hL f List.mem_cons_self
    rcases le_total i j with hij | hji
    · refine ⟨j, G, hj, ?_⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hG, fun g hg => h.subset hij hi hj g.1 (hF g hg)⟩
    · refine ⟨i, F, hi, ?_⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨h.subset hji hj hi f.1 hG, hF⟩

-- A variable of the body of a loaded trigger is sent to a term occurring in the fact set.
private theorem rc_occurs_of_mem_univVars {T : TGD} {σ : Match} {F : ChaseDB} (hload : Loaded T σ F)
    {v : ℕ} (hv : v ∈ T.univVars) : occurs (σ v) F := by
  simp only [TGD.univVars, atomVars, List.mem_flatMap] at hv
  obtain ⟨a, ha, t, ht, hvt⟩ := hv
  cases t with
  | var w =>
    simp only [Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars,
      List.mem_singleton] at hvt
    subst hvt
    exact ⟨a.1, _, hload a ha, List.mem_map.2 ⟨_, ht, rfl⟩⟩
  | const c =>
    simp [Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars] at hvt

-- A variable of the head that is not existential is a variable of the body.
private theorem rc_mem_univVars_of_mem_head {T : TGD} {v : ℕ} (hv : v ∈ atomVars T.head)
    (hex : v ∉ T.exVars) : v ∈ T.univVars := by
  by_contra hb
  exact hex (List.mem_filter.2 ⟨hv, by simpa [TGD.univVars] using hb⟩)

-- One restricted chase step extends a constant-fixing map into a model of the rules.
private theorem rc_exists_hom_of_tgdStep {R : Set TGD} {D : ChaseDB} {M : ℕ → Set (List Term)}
    (hM : IsModel R D M) {T : TGD} {σ : Match} {F F' : ChaseDB}
    (hstep : (chase R ∅).1.tgdStep T σ F F') {g : Term → Term}
    (hc : ∀ c, g (Term.const c) = Term.const c) (hF : ∀ r, ∀ row ∈ F r, row.map g ∈ M r) :
    ∃ g' : Term → Term, (∀ c, g' (Term.const c) = Term.const c) ∧
      (∀ r, ∀ row ∈ F' r, row.map g' ∈ M r) ∧ ∀ t, occurs t F → g' t = g t := by
  classical
  rw [(chase R ∅).2.2.2.1] at hstep
  obtain ⟨hT, -, -, htrig, -, τ, hagree, hfresh, hdist, rfl⟩ := hstep
  rw [(chase R ∅).2.1] at htrig
  obtain ⟨-, hload⟩ := htrig
  have hsubst : ∀ t : Term, Term.subst (fun v => g (σ v)) t = g (Term.subst σ t) := by
    intro t
    cases t with
    | var v => rfl
    | const c => exact (hc c).symm
  obtain ⟨τ', hagree', hhead⟩ := hM.2 T hT (fun v => g (σ v)) fun a ha => by
    have hmem := hF a.1 _ (hload a ha)
    rwa [List.map_map, show g ∘ Term.subst σ = Term.subst (fun v => g (σ v)) from
      funext fun t => (hsubst t).symm] at hmem
  let g' : Term → Term := fun t =>
    match T.exVars.find? (fun y => decide (τ y = t)) with
    | some y => τ' y
    | none => g t
  have hnone : ∀ t, (∀ y ∈ T.exVars, τ y ≠ t) → g' t = g t := by
    intro t ht
    have : T.exVars.find? (fun y => decide (τ y = t)) = none :=
      List.find?_eq_none.2 fun y hy => by simpa using ht y hy
    simp only [g', this]
  have hex : ∀ y ∈ T.exVars, g' (τ y) = τ' y := by
    intro y hy
    cases hfind : T.exVars.find? (fun y' => decide (τ y' = τ y)) with
    | none =>
      exact absurd (List.find?_eq_none.1 hfind y hy) (by simp)
    | some y' =>
      have hy' := List.mem_of_find?_eq_some hfind
      have heq : τ y' = τ y := by simpa using List.find?_some hfind
      obtain rfl : y' = y := by
        by_contra hne
        exact hdist y' hy' y hy hne heq
      simp only [g', hfind]
  have hold : ∀ t, occurs t F → g' t = g t := by
    intro t ht
    refine hnone t fun y hy hyt => ?_
    obtain ⟨n, hn, hnF⟩ := hfresh y hy
    rw [← hyt, hn] at ht
    exact hnF ht
  refine ⟨g', fun c => ?_, fun r row hrow => ?_, hold⟩
  · rw [hnone _ fun y hy hyc => ?_, hc]
    obtain ⟨n, hn, -⟩ := hfresh y hy
    rw [hn] at hyc
    cases hyc
  · simp only [addFacts, Finset.mem_union, List.mem_toFinset, List.mem_map,
      List.mem_filter] at hrow
    rcases hrow with hrow | ⟨f, ⟨⟨b, hb, rfl⟩, hbr⟩, rfl⟩
    · rw [List.map_congr_left fun t ht => hold t ⟨r, row, hrow, ht⟩]
      exact hF r row hrow
    · have hr : b.1 = r := by simpa using hbr
      subst hr
      convert hhead b hb using 1
      rw [List.map_map]
      refine List.map_congr_left fun t ht => ?_
      cases t with
      | const c =>
        change g' (Term.const c) = Term.const c
        rw [hnone _ fun y hy hyc => ?_, hc]
        obtain ⟨n, hn, -⟩ := hfresh y hy
        rw [hn] at hyc
        cases hyc
      | var v =>
        have hvh : v ∈ atomVars T.head := by
          simp only [atomVars, List.mem_flatMap]
          exact ⟨b, hb, Term.var v, ht, by
            simp [Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars]⟩
        change g' (τ v) = τ' v
        by_cases hvex : v ∈ T.exVars
        · exact hex v hvex
        · have hvu := rc_mem_univVars_of_mem_head hvh hvex
          rw [← hagree v hvu, hold _ (rc_occurs_of_mem_univVars hload hvu)]
          exact hagree' v hvu

/-- **The result of a chase sequence is a universal model.** Let $R$ be a set of tuple-generating
dependencies, $D$ a fact set, and $F_0, F_1, \dots$ a restricted chase sequence for
$\langle R, D \rangle$: $F_0 = D$, each defined $F_{i+1}$ arises from $F_i$ by one restricted
chase step with a rule of $R$, and every trigger with a rule of $R$ whose match sends the rule's
body into some $F_i$ is obsolete for some $F_j$ with $j \ge i$. Then the result
$\bigcup_i F_i$ is a model of $\langle R, D \rangle$: it contains $D$, and every rule of $R$
holds in it. Moreover, for every model $M$ of $\langle R, D \rangle$, some map $h$ from terms to
terms that fixes every constant sends every row of each relation of the result to a row of the
same relation of $M$.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You Want
More than Fairness* (Section 2, with universal models as defined in
Section 1)][carral2025restrictedchase], stated there for the chase sequences of knowledge bases,
made of a finite set of existential rules and a database. -/
theorem IsChaseSequence.isUniversalModel_result {R : Set TGD} {D : ChaseDB}
    {s : Stream'.Seq ChaseDB} (hs : IsChaseSequence R D s) :
    IsUniversalModel R D (result s) := by
  classical
  obtain ⟨h, hfair⟩ := hs
  refine ⟨⟨fun r row hrow => ⟨0, D, h.1, hrow⟩, fun T hT σ hbody => ?_⟩, fun M hM => ?_⟩
  · -- a trigger loaded in the result is loaded in one fact set, and fairness makes it obsolete
    obtain ⟨i, F, hi, hF⟩ := h.exists_get?_forall_mem
      (T.body.map fun a => (a.1, a.2.map (Term.subst σ))) fun f hf => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hf
        exact hbody a ha
    have hload : Loaded T σ F := fun a ha => hF _ (List.mem_map_of_mem ha)
    obtain ⟨j, -, F', hj, τ, hagree, hhead⟩ := hfair T hT σ i F hi hload
    exact ⟨τ, hagree, fun b hb => ⟨j, F', hj, hhead b hb⟩⟩
  · -- build the maps along the sequence, each extending the previous one
    let Good : ℕ → (Term → Term) → Prop := fun k g =>
      (∀ c, g (Term.const c) = Term.const c) ∧
        ∀ F, s.get? k = some F → ∀ r, ∀ row ∈ F r, row.map g ∈ M r
    have hnext : ∀ k g, Good k g → ∃ g', Good (k + 1) g' ∧
        ∀ F, s.get? k = some F → ∀ t, occurs t F → g' t = g t := by
      intro k g hg
      cases hk : s.get? (k + 1) with
      | none =>
        refine ⟨g, ⟨hg.1, fun F hF => ?_⟩, fun _ _ _ _ => rfl⟩
        rw [hk] at hF
        cases hF
      | some F' =>
        obtain ⟨F, hF⟩ := s.ge_stable (Nat.le_succ k) hk
        obtain ⟨T, σ, hstep⟩ := h.2 k F F' hF hk
        obtain ⟨g', hc', hF', hagree⟩ := rc_exists_hom_of_tgdStep hM hstep hg.1 (hg.2 F hF)
        refine ⟨g', ⟨hc', fun G hG => ?_⟩, fun G hG => ?_⟩
        · rw [hk] at hG
          cases hG
          exact hF'
        · rw [hF] at hG
          cases hG
          exact hagree
    let G : (k : ℕ) → {g : Term → Term // Good k g} := fun k =>
      Nat.rec ⟨id, fun c => rfl, fun F hF r row hrow => by
          rw [h.1] at hF
          cases hF
          simpa using hM.1 r row hrow⟩
        (fun k p => ⟨Classical.choose (hnext k p.1 p.2),
          (Classical.choose_spec (hnext k p.1 p.2)).1⟩) k
    have hstep : ∀ k F, s.get? k = some F → ∀ t, occurs t F → (G (k + 1)).1 t = (G k).1 t :=
      fun k F hF t ht => (Classical.choose_spec (hnext k (G k).1 (G k).2)).2 F hF t ht
    -- the maps are stable on a term from any fact set where it occurs
    have hstable : ∀ m Fm, s.get? m = some Fm → ∀ t, occurs t Fm → ∀ j, m ≤ j →
        (∃ Fj, s.get? j = some Fj) → (G j).1 t = (G m).1 t := by
      intro m Fm hm t ht j hmj
      induction j, hmj using Nat.le_induction with
      | base => exact fun _ => rfl
      | succ j hmj ih =>
        intro ⟨Fj', hj'⟩
        obtain ⟨Fj, hj⟩ := s.ge_stable (Nat.le_succ j) hj'
        obtain ⟨r, row, hrow, htrow⟩ := ht
        rw [hstep j Fj hj t ⟨r, row, h.subset hmj hm hj r hrow, htrow⟩, ih ⟨Fj, hj⟩]
    let idx : Term → ℕ := fun t =>
      if ht : ∃ k F, s.get? k = some F ∧ occurs t F then Classical.choose ht else 0
    refine ⟨fun t => (G (idx t)).1 t, fun c => (G _).2.1 c, fun r row hrow => ?_⟩
    obtain ⟨k, F, hk, hrowF⟩ := hrow
    have hagree : row.map (fun t => (G (idx t)).1 t) = row.map (G k).1 := by
      refine List.map_congr_left fun t ht => ?_
      have hocc : occurs t F := ⟨r, row, hrowF, ht⟩
      have hex : ∃ k F, s.get? k = some F ∧ occurs t F := ⟨k, F, hk, hocc⟩
      obtain ⟨Fi, hi, hoi⟩ := Classical.choose_spec hex
      have hidx : idx t = Classical.choose hex := dite_eq_left hex
      rw [hidx]
      rcases le_total (Classical.choose hex) k with hle | hle
      · exact (hstable _ Fi hi t hoi k hle ⟨F, hk⟩).symm
      · exact hstable k F hk t hocc _ hle ⟨Fi, hi⟩
    rw [hagree]
    exact (G k).2.2 F hk r row hrowF

/-!
## Fairness matters for termination

A knowledge base built with an emergency brake: every restricted chase sequence is finite, but
an infinite derivation that never applies the brake is not fair.
-/

/-- **Growth rule of the brake example.** The existential rule
$\mathrm{Real}(y) \land \mathrm{Brake}(z) \to \exists v.\,E(y,v)\land E(v,z)\land\mathrm{Real}(v)$,
where $\mathrm{Real}$, $E$ and $\mathrm{Brake}$ are the relation names $0$, $1$ and $2$, and $y$,
$z$ and $v$ are the variables $0$, $1$ and $2$.

Source: derived here. -/
def brakeGrowRule : TGD :=
  ⟨[(0, [.var 0]), (2, [.var 1])], [(1, [.var 0, .var 2]), (1, [.var 2, .var 1]), (0, [.var 2])]⟩

/-- **Brake rule of the brake example.** The existential rule
$\mathrm{Brake}(x) \to \mathrm{Real}(x)$, where $\mathrm{Real}$ and $\mathrm{Brake}$ are the
relation names $0$ and $2$, and $x$ is the variable $0$.

Source: derived here. -/
def brakeRule : TGD :=
  ⟨[(2, [.var 0])], [(0, [.var 0])]⟩

/-- **Database of the brake example.** The database
$\{\mathrm{Real}(c), E(b, b), \mathrm{Brake}(b)\}$, where $c$ and $b$ are the constants $0$ and
$1$, and $\mathrm{Real}$, $E$ and $\mathrm{Brake}$ are the relation names $0$, $1$ and $2$; every
other relation name carries no row.

Source: derived here. -/
def brakeDB : ChaseDB := fun r =>
  if r = 0 then {[.const 0]} else if r = 1 then {[.const 1, .const 1]}
  else if r = 2 then {[.const 1]} else ∅

/-- **Rule set of the brake example.** The two existential rules
$\mathrm{Real}(y) \land \mathrm{Brake}(z) \to \exists v.\,E(y,v)\land E(v,z)\land\mathrm{Real}(v)$
and $\mathrm{Brake}(x) \to \mathrm{Real}(x)$, where $\mathrm{Real}$, $E$ and $\mathrm{Brake}$ are
the relation names $0$, $1$ and $2$.

Source: derived here. -/
noncomputable def brakeRules : Finset TGD := by
  classical exact {brakeGrowRule, brakeRule}

-- Membership in a fact set extended by a list of facts.
private theorem rc_mem_addFacts {F : ChaseDB} {facts : List (ℕ × List Term)} {r : ℕ}
    {row : List Term} :
    row ∈ addFacts F facts r ↔ row ∈ F r ∨ (r, row) ∈ facts := by
  simp only [addFacts, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro (h | ⟨f, ⟨hf, rfl⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr hf
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨(r, row), ⟨h, rfl⟩, rfl⟩

private theorem mem_brakeRules {T : TGD} : T ∈ (brakeRules : Set TGD) ↔
    T = brakeGrowRule ∨ T = brakeRule := by
  classical
  simp [brakeRules]

private theorem brakeDB_finite : FiniteDB brakeDB := by
  refine (Set.finite_le_nat 2).subset fun r hr => ?_
  by_contra h
  have h2 : 2 < r := by simpa using h
  exact hr (by simp [brakeDB, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega])

-- The invariant of the brake example along every derivation: the only brake fact is `Brake(b)`,
-- `E(b, b)` holds, and every real term other than `c` has an edge to `b`.
private def BrakeInv (F : ChaseDB) : Prop :=
  F 2 = {[.const 1]} ∧ [.const 1, .const 1] ∈ F 1 ∧
    ∀ y, [y] ∈ F 0 → y = .const 0 ∨ [y, .const 1] ∈ F 1

private theorem brakeInv_brakeDB : BrakeInv brakeDB := by
  refine ⟨by simp [brakeDB], by simp [brakeDB], fun y hy => Or.inl ?_⟩
  simpa [brakeDB] using hy

-- The growth trigger is obsolete once its frontier term has an edge to a real term with an edge
-- to `b`, and `E(b, b)` holds.
private theorem brakeGrow_obsolete {F : ChaseDB} {σ : Match} (h1 : σ 1 = .const 1) (w : Term)
    (hw₁ : [σ 0, w] ∈ F 1) (hw₂ : [w, .const 1] ∈ F 1) (hw₃ : [w] ∈ F 0) :
    Obsolete brakeGrowRule σ F := by
  refine ⟨fun v => if v = 2 then w else σ v, fun v hv => ?_, fun b hb => ?_⟩
  · have hv2 : v ≠ 2 := by
      simp only [TGD.univVars, atomVars, brakeGrowRule] at hv
      simp [Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars] at hv
      omega
    simp [hv2]
  · simp only [brakeGrowRule, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> simpa [Term.subst, h1] using ‹_›

private theorem brakeGrow_loaded {F : ChaseDB} {σ : Match} (hF : BrakeInv F)
    (hload : Loaded brakeGrowRule σ F) : [σ 0] ∈ F 0 ∧ σ 1 = .const 1 := by
  have h0 := hload (0, [.var 0]) (by simp [brakeGrowRule])
  have h2 := hload (2, [.var 1]) (by simp [brakeGrowRule])
  rw [hF.1] at h2
  simp only [List.map_cons, List.map_nil, Term.subst, Finset.mem_singleton,
    List.cons.injEq, and_true] at h0 h2
  exact ⟨h0, h2⟩

private theorem brake_loaded {F : ChaseDB} {σ : Match} (hF : BrakeInv F)
    (hload : Loaded brakeRule σ F) : σ 0 = .const 1 := by
  have h2 := hload (2, [.var 0]) (by simp [brakeRule])
  rw [hF.1] at h2
  simpa [Term.subst] using h2

private theorem brake_obsolete_of_real {F : ChaseDB} {σ : Match} (h0 : σ 0 = .const 1)
    (hb : [.const 1] ∈ F 0) : Obsolete brakeRule σ F :=
  ⟨σ, fun _ _ => rfl, fun b hb' => by
    simp only [brakeRule, List.mem_cons, List.not_mem_nil, or_false] at hb'
    subst hb'
    simpa [Term.subst, h0] using hb⟩

private theorem brakeInv_step {T : TGD} {σ : Match} {F F' : ChaseDB}
    (hstep : (chase (brakeRules : Set TGD) ∅).1.tgdStep T σ F F') (hF : BrakeInv F) :
    BrakeInv F' := by
  rw [(chase _ ∅).2.2.2.1] at hstep
  obtain ⟨hT, -, -, htrig, -, τ, hagree, -, -, rfl⟩ := hstep
  rw [(chase _ ∅).2.1] at htrig
  obtain ⟨-, hload⟩ := htrig
  rcases mem_brakeRules.1 hT with rfl | rfl
  · obtain ⟨-, h1⟩ := brakeGrow_loaded hF hload
    have hτ1 : τ 1 = .const 1 := by
      rw [← hagree 1 (by simp [TGD.univVars, atomVars, brakeGrowRule,
        Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars]), h1]
    refine ⟨?_, ?_, fun y hy => ?_⟩
    · ext row
      simp [rc_mem_addFacts, brakeGrowRule, hF.1]
    · exact rc_mem_addFacts.2 (Or.inl hF.2.1)
    · rcases rc_mem_addFacts.1 hy with hy | hy
      · rcases hF.2.2 y hy with h | h
        · exact Or.inl h
        · exact Or.inr (rc_mem_addFacts.2 (Or.inl h))
      · have hy' : y = τ 2 := by simpa [brakeGrowRule, Term.subst] using hy
        subst hy'
        exact Or.inr (rc_mem_addFacts.2 (Or.inr (by simp [brakeGrowRule, Term.subst, hτ1])))
  · have h0 := brake_loaded hF hload
    have hτ0 : τ 0 = .const 1 := by
      rw [← hagree 0 (by simp [TGD.univVars, atomVars, brakeRule,
        Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars]), h0]
    refine ⟨?_, ?_, fun y hy => ?_⟩
    · ext row
      simp [rc_mem_addFacts, brakeRule, hF.1]
    · exact rc_mem_addFacts.2 (Or.inl hF.2.1)
    · rcases rc_mem_addFacts.1 hy with hy | hy
      · rcases hF.2.2 y hy with h | h
        · exact Or.inl h
        · exact Or.inr (rc_mem_addFacts.2 (Or.inl h))
      · have hy' : y = τ 0 := by simpa [brakeRule, Term.subst] using hy
        subst hy'
        exact Or.inr (rc_mem_addFacts.2 (Or.inl (by rw [hτ0]; exact hF.2.1)))

private theorem brakeInv_of_derivation {s : Stream'.Seq ChaseDB}
    (h : IsChaseDerivation (brakeRules : Set TGD) brakeDB s) :
    ∀ k F, s.get? k = some F → BrakeInv F := by
  intro k
  induction k with
  | zero =>
    intro F hF
    rw [h.1] at hF
    cases hF
    exact brakeInv_brakeDB
  | succ k ih =>
    intro F' hF'
    obtain ⟨F, hF⟩ := s.ge_stable (Nat.le_succ k) hF'
    obtain ⟨T, σ, hstep⟩ := h.2 k F F' hF hF'
    exact brakeInv_step hstep (ih F hF)

-- Once `Real(b)` holds and `c` has a witness, every loaded trigger is obsolete.
private theorem brake_all_obsolete {F : ChaseDB} (hF : BrakeInv F) (hb : [.const 1] ∈ F 0)
    (hw : ∃ w, [.const 0, w] ∈ F 1 ∧ [w, .const 1] ∈ F 1 ∧ [w] ∈ F 0) :
    ∀ T ∈ (brakeRules : Set TGD), ∀ σ, Loaded T σ F → Obsolete T σ F := by
  intro T hT σ hload
  rcases mem_brakeRules.1 hT with rfl | rfl
  · obtain ⟨h0, h1⟩ := brakeGrow_loaded hF hload
    rcases hF.2.2 (σ 0) h0 with hc | he
    · obtain ⟨w, hw₁, hw₂, hw₃⟩ := hw
      exact brakeGrow_obsolete h1 w (by rwa [hc]) hw₂ hw₃
    · exact brakeGrow_obsolete h1 (.const 1) he hF.2.1 hb
  · exact brake_obsolete_of_real (brake_loaded hF hload) hb

-- After `Real(b)`, a step of the brake example gives `c` a witness.
private theorem brake_step_witness {T : TGD} {σ : Match} {F F' : ChaseDB}
    (hstep : (chase (brakeRules : Set TGD) ∅).1.tgdStep T σ F F') (hF : BrakeInv F)
    (hb : [.const 1] ∈ F 0) :
    ∃ w, [.const 0, w] ∈ F' 1 ∧ [w, .const 1] ∈ F' 1 ∧ [w] ∈ F' 0 := by
  rw [(chase _ ∅).2.2.2.1] at hstep
  obtain ⟨hT, -, -, -, hact, τ, hagree, -, -, rfl⟩ := hstep
  obtain ⟨-, hload, hobs⟩ := rc_tgdActive_iff.1 hact
  rcases mem_brakeRules.1 hT with rfl | rfl
  · obtain ⟨h0, h1⟩ := brakeGrow_loaded hF hload
    rcases hF.2.2 (σ 0) h0 with hc | he
    · have hu : ∀ v ∈ [0, 1], σ v = τ v := fun v hv => hagree v (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;>
          simp [TGD.univVars, atomVars, brakeGrowRule,
            Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars])
      have hτ0 : τ 0 = .const 0 := by rw [← hu 0 (by simp), hc]
      have hτ1 : τ 1 = .const 1 := by rw [← hu 1 (by simp), h1]
      refine ⟨τ 2, ?_, ?_, ?_⟩ <;>
        simp [rc_mem_addFacts, brakeGrowRule, Term.subst, hτ0, hτ1]
    · exact absurd (brakeGrow_obsolete h1 (.const 1) he hF.2.1 hb) hobs
  · exact absurd (brake_obsolete_of_real (brake_loaded hF hload) hb) hobs

-- Every restricted chase sequence of the brake example is finite.
private theorem brake_universallyTerminates :
    UniversallyTerminates (brakeRules : Set TGD) brakeDB := by
  intro s ⟨h, hfair⟩
  have hinv := brakeInv_of_derivation h
  have hload : Loaded brakeRule (fun _ => .const 1) brakeDB := fun a ha => by
    simp only [brakeRule, List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    simp [brakeDB, Term.subst]
  obtain ⟨j, -, Fj, hj, τ, hagree, hhead⟩ :=
    hfair brakeRule (mem_brakeRules.2 (Or.inr rfl)) _ 0 brakeDB h.1 hload
  have hb : [.const 1] ∈ Fj 0 := by
    have h0 := hhead (0, [.var 0]) (by simp [brakeRule])
    have hτ0 : τ 0 = .const 1 := (hagree 0 (by
      simp [TGD.univVars, atomVars, brakeRule,
        Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars])).symm
    simpa [Term.subst, hτ0] using h0
  cases hj1 : s.get? (j + 1) with
  | none => exact ⟨j + 1, hj1⟩
  | some F' =>
    obtain ⟨T, σ, hstep⟩ := h.2 j Fj F' hj hj1
    exact ⟨j + 2, h.get?_succ_eq_none hj1 (brake_all_obsolete (hinv _ _ hj1)
      (h.subset (Nat.le_succ j) hj hj1 0 hb) (brake_step_witness hstep (hinv j Fj hj) hb))⟩

-- The last term of the chain built by the unfair derivation: `c`, then the nulls `0, 1, …`.
private def brakeEnd : ℕ → Term
  | 0 => .const 0
  | k + 1 => .var k

-- The fact sets of the unfair derivation, which applies only the growth rule.
private def brakeChain : ℕ → ChaseDB
  | 0 => brakeDB
  | k + 1 => addFacts (brakeChain k)
      [(1, [brakeEnd k, .var k]), (1, [.var k, .const 1]), (0, [.var k])]

private theorem brakeChain_succ_eq (k : ℕ) (r : ℕ) (row : List Term) :
    row ∈ brakeChain (k + 1) r ↔ row ∈ brakeChain k r ∨
      (r, row) ∈ [(1, [brakeEnd k, .var k]), (1, [.var k, .const 1]), (0, [.var k])] :=
  rc_mem_addFacts

private theorem brakeChain_empty (k : ℕ) {r : ℕ} (hr : 3 ≤ r) : brakeChain k r = ∅ := by
  induction k with
  | zero =>
    simp [brakeChain, brakeDB, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
  | succ k ih =>
    ext row
    rw [brakeChain_succ_eq, ih]
    simp only [Finset.notMem_empty, false_or, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
      or_false, iff_false]
    omega

private theorem brakeChain_finite (k : ℕ) : FiniteDB (brakeChain k) := by
  refine (Set.finite_le_nat 2).subset fun r hr => ?_
  by_contra h
  have h2 : 2 < r := by simpa using h
  exact hr (brakeChain_empty k (by omega))

private theorem brakeChain_brake (k : ℕ) : [.const 1] ∈ brakeChain k 2 := by
  induction k with
  | zero => simp [brakeChain, brakeDB]
  | succ k ih => exact (brakeChain_succ_eq k 2 _).2 (Or.inl ih)

private theorem brakeChain_not_real_b (k : ℕ) : [.const 1] ∉ brakeChain k 0 := by
  induction k with
  | zero => simp [brakeChain, brakeDB]
  | succ k ih =>
    rw [brakeChain_succ_eq]
    simp [ih]

private theorem brakeChain_real_end (k : ℕ) : [brakeEnd k] ∈ brakeChain k 0 := by
  cases k with
  | zero => simp [brakeChain, brakeDB, brakeEnd]
  | succ k => exact (brakeChain_succ_eq k 0 _).2 (Or.inr (by simp [brakeEnd]))

private theorem brakeChain_fresh (k : ℕ) {m : ℕ} (hm : occurs (.var m) (brakeChain k)) :
    m < k := by
  induction k with
  | zero =>
    obtain ⟨r, row, hrow, hm⟩ := hm
    simp only [brakeChain, brakeDB] at hrow
    split_ifs at hrow <;> simp_all
  | succ k ih =>
    obtain ⟨r, row, hrow, hm⟩ := hm
    rcases (brakeChain_succ_eq k r row).1 hrow with hrow | hrow
    · exact Nat.lt_succ_of_lt (ih ⟨r, row, hrow, hm⟩)
    · simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hrow
      rcases hrow with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hm | hm
        · cases k with
          | zero => simp [brakeEnd] at hm
          | succ k =>
            simp only [brakeEnd, Term.var.injEq] at hm
            omega
        · simp only [Term.var.injEq] at hm
          omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hm | hm
        · simp only [Term.var.injEq] at hm
          omega
        · simp at hm
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Term.var.injEq] at hm
        omega

private theorem brakeChain_edge (k : ℕ) {w : Term} (hw : [brakeEnd k, w] ∈ brakeChain k 1) :
    w = .const 1 := by
  cases k with
  | zero => simp [brakeChain, brakeDB, brakeEnd] at hw
  | succ k =>
    rcases (brakeChain_succ_eq k 1 _).1 hw with hw | hw
    · exact absurd (brakeChain_fresh k ⟨1, _, hw, by simp [brakeEnd]⟩) (lt_irrefl k)
    · simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false,
        List.cons.injEq, and_true] at hw
      rcases hw with ⟨-, h, -⟩ | ⟨-, -, rfl⟩ | ⟨h, -⟩
      · cases k <;> simp [brakeEnd] at h
      · rfl
      · omega

private theorem brakeChain_step (k : ℕ) :
    (chase (brakeRules : Set TGD) ∅).1.tgdStep brakeGrowRule
      (fun v => if v = 0 then brakeEnd k else .const 1) (brakeChain k) (brakeChain (k + 1)) := by
  have hR : brakeGrowRule ∈ (brakeRules : Set TGD) := mem_brakeRules.2 (Or.inl rfl)
  have hu : TGD.univVars brakeGrowRule = [0, 1] := rfl
  have hex : ∀ y ∈ TGD.exVars brakeGrowRule, y = 2 := by
    intro y hy
    rw [show TGD.exVars brakeGrowRule = [2, 2, 2] from rfl] at hy
    simpa using hy
  have hload : Loaded brakeGrowRule (fun v => if v = 0 then brakeEnd k else .const 1)
      (brakeChain k) := by
    intro a ha
    simp only [brakeGrowRule, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · simpa [Term.subst] using brakeChain_real_end k
    · simpa [Term.subst] using brakeChain_brake k
  have htrig : (chase (brakeRules : Set TGD) ∅).1.tgdTrigger brakeGrowRule
      (fun v => if v = 0 then brakeEnd k else .const 1) (brakeChain k) := by
    rw [(chase _ ∅).2.1]
    exact ⟨hR, hload⟩
  rw [(chase _ ∅).2.2.2.1]
  refine ⟨hR, brakeChain_finite k, brakeChain_finite (k + 1), htrig, ?_,
    fun v => if v = 2 then .var k else if v = 0 then brakeEnd k else .const 1,
    fun v hv => ?_, fun y hy => ?_, fun y₁ hy₁ y₂ hy₂ hne => ?_, ?_⟩
  · rw [rc_tgdActive_iff]
    refine ⟨hR, hload, ?_⟩
    rintro ⟨τ, hagree, hhead⟩
    rw [hu] at hagree
    have hτ0 : τ 0 = brakeEnd k := by rw [← hagree 0 (by simp)]; simp
    have h₁ := hhead (1, [.var 0, .var 2]) (by simp [brakeGrowRule])
    have h₃ := hhead (0, [.var 2]) (by simp [brakeGrowRule])
    simp only [List.map_cons, List.map_nil, Term.subst, hτ0] at h₁ h₃
    rw [brakeChain_edge k h₁] at h₃
    exact brakeChain_not_real_b k h₃
  · rw [hu] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp
  · obtain rfl := hex y hy
    exact ⟨k, by simp, fun h => lt_irrefl k (brakeChain_fresh k h)⟩
  · exact absurd ((hex y₁ hy₁).trans (hex y₂ hy₂).symm) hne
  · rfl

/-- **Fairness matters for universal termination.** Let $c$ and $b$ be the constants $0$ and
$1$, and $\mathrm{Real}$, $E$ and $\mathrm{Brake}$ the relation names $0$, $1$ and $2$. Let $R$
consist of the two existential rules
$\mathrm{Real}(y) \land \mathrm{Brake}(z) \to \exists v.\,E(y,v)\land E(v,z)\land\mathrm{Real}(v)$
and $\mathrm{Brake}(x) \to \mathrm{Real}(x)$, and let $D$ be the database
$\{\mathrm{Real}(c), E(b, b), \mathrm{Brake}(b)\}$. Then $\langle R, D \rangle$ is a knowledge
base all of whose restricted chase sequences (fair restricted chase derivations) are finite: it
belongs to $\mathsf{CT}^{\mathrm{rest}}_{\mathrm{KB}\,\forall}$. Yet some infinite restricted
chase derivation for $\langle R, D \rangle$ starves a trigger: the trigger of the rule
$\mathrm{Brake}(x) \to \mathrm{Real}(x)$ with the match sending every variable to $b$ is loaded
($\mathrm{Brake}(b)$ holds) and not obsolete ($\mathrm{Real}(b)$ does not hold) for every fact set
of the derivation. That derivation is not fair, and its result, the union of its fact sets, is
not a model of $\langle R, D \rangle$.

Source: derived here; the knowledge base is a simpler use of the emergency-brake technique of
[D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination: You Want More
than Fairness* (Section 1, Example 2)][carral2025restrictedchase]. -/
theorem brake_mem_ctKBForall_and_exists_unfair_derivation :
    (brakeRules, brakeDB) ∈ ctKBForall ∧
      ∃ s, IsChaseDerivation (brakeRules : Set TGD) brakeDB s ∧ ¬ s.Terminates ∧
        (∀ i F, s.get? i = some F →
          Loaded brakeRule (fun _ => .const 1) F ∧ ¬ Obsolete brakeRule (fun _ => .const 1) F) ∧
        ¬ IsFair (brakeRules : Set TGD) s ∧
          ¬ IsModel (brakeRules : Set TGD) brakeDB (result s) := by
  have hkb : IsKB brakeRules brakeDB := by
    refine ⟨fun T hT => ?_, brakeDB_finite, fun r row hrow t ht => ?_⟩
    · rcases mem_brakeRules.1 hT with rfl | rfl <;> simp [IsRule, brakeGrowRule, brakeRule]
    · simp only [brakeDB] at hrow
      split_ifs at hrow <;> simp_all
  let s : Stream'.Seq ChaseDB := Stream'.Seq.ofStream brakeChain
  have hget : ∀ i, s.get? i = some (brakeChain i) := fun _ => rfl
  have hstarve : ∀ i F, s.get? i = some F →
      Loaded brakeRule (fun _ => .const 1) F ∧ ¬ Obsolete brakeRule (fun _ => .const 1) F := by
    intro i F hi
    rw [hget] at hi
    cases hi
    refine ⟨fun a ha => ?_, ?_⟩
    · simp only [brakeRule, List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      simpa [Term.subst] using brakeChain_brake i
    · rintro ⟨τ, hagree, hhead⟩
      have h0 := hhead (0, [.var 0]) (by simp [brakeRule])
      have hτ0 : τ 0 = .const 1 := (hagree 0 (by
        simp [TGD.univVars, atomVars, brakeRule,
          Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars])).symm
      simp only [List.map_cons, List.map_nil, Term.subst, hτ0] at h0
      exact brakeChain_not_real_b i h0
  refine ⟨⟨hkb, brake_universallyTerminates⟩, s, ⟨rfl, fun i F F' hi hi' => ?_⟩, ?_, hstarve,
    ?_, ?_⟩
  · rw [hget] at hi hi'
    cases hi
    cases hi'
    exact ⟨_, _, brakeChain_step i⟩
  · rintro ⟨n, hn⟩
    rw [Stream'.Seq.TerminatedAt, hget] at hn
    cases hn
  · intro hfair
    obtain ⟨j, -, F, hj, hobs⟩ := hfair brakeRule (mem_brakeRules.2 (Or.inr rfl)) _ 0 _ rfl
      (hstarve 0 _ rfl).1
    exact (hstarve j F hj).2 hobs
  · intro hM
    obtain ⟨τ, hagree, hhead⟩ := hM.2 brakeRule (mem_brakeRules.2 (Or.inr rfl))
      (fun _ => .const 1) fun a ha => by
        simp only [brakeRule, List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        exact ⟨0, brakeDB, rfl, by simp [brakeDB, Term.subst]⟩
    obtain ⟨i, F, hi, hF⟩ := hhead (0, [.var 0]) (by simp [brakeRule])
    have hτ0 : τ 0 = .const 1 := (hagree 0 (by
      simp [TGD.univVars, atomVars, brakeRule,
        Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars])).symm
    rw [hget] at hi
    cases hi
    simp only [List.map_cons, List.map_nil, Term.subst, hτ0] at hF
    exact brakeChain_not_real_b i hF

end Cslib.Databases.RestrictedChase
