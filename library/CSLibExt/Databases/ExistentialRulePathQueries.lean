/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.KleeneConverse
public import CSLibExt.Databases.GuardedTgds
public import CSLibExt.Databases.RestrictedChase

/-!
# Regular path query entailment under existential rules

Existential rules and rulesets over the tuple-generating dependencies of
`Cslib.Databases.TgdEgdChase` (`IsExistentialRule`, `IsRuleset`), entailment of a query over the
models of `Cslib.Databases.RestrictedChase.IsModel` (`Entails`), finite unification sets (`IsFus`),
sticky rulesets (`IsSticky`), and Boolean regular path queries (`RPQ`), with their path atoms
(`PathAtom`, `RPQ.Holds`) and their higher-arity reading (`HigherArityPathAtom`,
`RPQ.HoldsHigherArity`).

Instances, like the models of `Cslib.Databases.RestrictedChase.IsModel`, assign to each relation
name a possibly infinite set of rows of terms, constants and labelled nulls, so models may be
infinite. Relation names carry no fixed arity: an edge of a regular path query is a row of length
two, and an edge of a higher-arity query is a row of length at least two read through its first two
positions. The library's notions are reused where they fit: `IsExistentialRule` is
`RestrictedChase.IsRule` with at most one head atom (`isExistentialRule_iff_isRule`), since
`IsRule` allows several head atoms, and `IsTermOf` is `TgdEgdChase.occurs` read on a possibly
infinite instance (`isTermOf_iff_occurs`), since `occurs` is stated for fact sets with finite
relations. `HoldsAt` is new because `ConjunctiveQueries.WithConstants.Satisfies` and `answers`, and
`ConjunctiveQueryCores.uanswers` for unions, evaluate queries on databases of constants by
assignments to constants, while a query of a UCQ rewriting is evaluated here on instances with
labelled nulls by matches to terms. `LabelledPath` is new because `RegularPathQueries.Reach` is
stated for finite edge sets on natural-number nodes and `RegexWithBinding.LabeledPath` for walks
labelled by data words, pairs of a label and a data value, while a path here is labelled by a word
of relation names.

The variables of a Boolean regular path query range over the terms of the instance, the terms
occurring in its rows. If the language of the query contains the empty word, the query holds in
every instance that has a term (`RPQ.holds_of_nil_mem`); an instance whose rows are all empty has
no term, and the query fails in it.
-/

public section

namespace Cslib.Databases.ExistentialRulePathQueries

open Cslib.Databases.TgdEgdChase (Atom TGD ChaseDB Match AgreesOn atomVars occurs)
open Cslib.Databases.ConjunctiveQueries.WithConstants (Term Query)
open Cslib.Language.KleeneConverse (IsRegexDenoted)

/-- **Existential rules.** An atom is a relation name, a natural number, applied to a list of
variables and constants. A tuple-generating dependency with body $\alpha$ and head $\beta$, both
lists of atoms, is read as the sentence
$\forall \bar x \bar y\, (\alpha(\bar x, \bar y) \to \exists \bar z\, \beta(\bar y, \bar z))$,
where $\bar x \bar y$ are the variables of $\alpha$, $\bar y$ those of them that occur in $\beta$,
and $\bar z$ the variables of $\beta$ that do not occur in $\alpha$. It is an existential rule when
its head $\beta$ is a single atom. The definition does not require the body $\alpha$ to be
nonempty.

Source: as defined on the repository page
[Regular path query entailment under existential rules](https://github.com/facebookresearch/atlas-lean/blob/5bb0413ff5c4659cb8c3180ebdc4be76e82d3c6a/graph/roadmap/ComputerScience/databases/conjunctive-queries-and-join-processing/conjunctive-queries/conjunctive-regular-path-queries/regular-path-queries-under-existential-rules.md),
which credits [P. Ostropolski-Nalewaja and S. Rudolph, *The Sticky Path to Expressive Querying:
Decidability of Navigational Queries under Existential Rules* (Section 2 of
arXiv:2407.14384v1)][ostropolskinalewaja2407stickyv1] (not read; unverified). -/
def IsExistentialRule (T : TGD) : Prop :=
  ∃ b, T.head = [b]

/-- **Rulesets.** A set $\mathcal R$ of tuple-generating dependencies, each with a body and a head
that are lists of atoms, is a ruleset when it is finite and each of its members is an existential
rule, a tuple-generating dependency whose head is a single atom.

Source: as defined on the repository page
[Regular path query entailment under existential rules](https://github.com/facebookresearch/atlas-lean/blob/5bb0413ff5c4659cb8c3180ebdc4be76e82d3c6a/graph/roadmap/ComputerScience/databases/conjunctive-queries-and-join-processing/conjunctive-queries/conjunctive-regular-path-queries/regular-path-queries-under-existential-rules.md),
which credits [P. Ostropolski-Nalewaja and S. Rudolph, *The Sticky Path to Expressive Querying:
Decidability of Navigational Queries under Existential Rules* (Section 2 of
arXiv:2407.14384v1)][ostropolskinalewaja2407stickyv1] (not read; unverified). -/
def IsRuleset (R : Set TGD) : Prop :=
  R.Finite ∧ ∀ T ∈ R, IsExistentialRule T

/-- **Terms of an instance.** An instance $I$ assigns to each relation name, a natural number, a
possibly infinite set of rows, each a list of terms, constants and labelled nulls. A term $t$ is a
term of $I$ when it occurs in some row of $I$. This reading of the terms of an instance, as the
range of the variables of a query, is introduced here.

Source: as defined on the repository page
[Regular path query entailment under existential rules](https://github.com/facebookresearch/atlas-lean/blob/5bb0413ff5c4659cb8c3180ebdc4be76e82d3c6a/graph/roadmap/ComputerScience/databases/conjunctive-queries-and-join-processing/conjunctive-queries/conjunctive-regular-path-queries/regular-path-queries-under-existential-rules.md),
which credits [P. Ostropolski-Nalewaja and S. Rudolph, *The Sticky Path to Expressive Querying:
Decidability of Navigational Queries under Existential Rules* (Section 2 of
arXiv:2407.14384v1)][ostropolskinalewaja2407stickyv1] (not read; unverified). -/
def IsTermOf (t : Term) (I : ℕ → Set (List Term)) : Prop :=
  ∃ r, ∃ row ∈ I r, t ∈ row

/-- **Entailment of a query.** Let $\mathcal R$ be a set of tuple-generating dependencies and $D$
a fact set, which assigns to each relation name a finite set of rows of constants and labelled
nulls. A query $Q$, read as the property of instances of satisfying it, is entailed by
$(D, \mathcal R)$ when every model of $D$ and $\mathcal R$ satisfies $Q$. This reading of a query
as a property of instances is introduced here. A model of $D$ and $\mathcal R$ is an instance $I$,
which assigns to each relation name a possibly infinite set of rows, such that every row of $D$ is
a row of $I$ of the same relation and every member of $\mathcal R$ holds in $I$: every assignment
of terms to variables, fixing constants, that maps each body atom to a row of $I$ of the same
relation agrees on the body variables with an assignment that maps each head atom to a row of $I$
of the same relation. The definition does not require $\mathcal R$ to be a ruleset or $D$ to be a
database.

Source: as defined on the repository page
[Regular path query entailment under existential rules](https://github.com/facebookresearch/atlas-lean/blob/5bb0413ff5c4659cb8c3180ebdc4be76e82d3c6a/graph/roadmap/ComputerScience/databases/conjunctive-queries-and-join-processing/conjunctive-queries/conjunctive-regular-path-queries/regular-path-queries-under-existential-rules.md),
which credits [P. Ostropolski-Nalewaja and S. Rudolph, *The Sticky Path to Expressive Querying:
Decidability of Navigational Queries under Existential Rules* (Section 2 of
arXiv:2407.14384v1)][ostropolskinalewaja2407stickyv1] (not read; unverified). -/
def Entails (R : Set TGD) (D : ChaseDB) (Q : (ℕ → Set (List Term)) → Prop) : Prop :=
  ∀ I, RestrictedChase.IsModel R D I → Q I

/-- **A union of conjunctive queries at a tuple of constants.** A union of conjunctive queries $Q$
is a list of conjunctive queries, each a head tuple of variables and constants and a body list of
atoms. For an instance $I$ and a tuple $\bar a$ of constants, $Q(\bar a)$ holds in $I$ when, for
some member $q$ of $Q$, some assignment of terms to variables, fixing constants, maps the head of
$q$ to $\bar a$ and each body atom of $q$ to a row of $I$ of the same relation. This reading of
$Q(\bar a)$ is introduced here. The definition does not require the members of $Q$ to have heads
of the same length.

Source: as defined on the repository page
[Regular path query entailment under existential rules](https://github.com/facebookresearch/atlas-lean/blob/5bb0413ff5c4659cb8c3180ebdc4be76e82d3c6a/graph/roadmap/ComputerScience/databases/conjunctive-queries-and-join-processing/conjunctive-queries/conjunctive-regular-path-queries/regular-path-queries-under-existential-rules.md),
which credits [P. Ostropolski-Nalewaja and S. Rudolph, *The Sticky Path to Expressive Querying:
Decidability of Navigational Queries under Existential Rules* (Definition 2 of UCQ rewritings in
Section 2 of arXiv:2407.14384v1)][ostropolskinalewaja2407stickyv1] (not read; unverified). -/
def HoldsAt (I : ℕ → Set (List Term)) (Q : List Query) (a : List ℕ) : Prop :=
  ∃ q ∈ Q, ∃ σ : Match, q.head.map (Term.subst σ) = a.map Term.const ∧
    ∀ b ∈ q.body, b.2.map (Term.subst σ) ∈ I b.1

/-- **Finite unification sets.** A set $\mathcal R$ of tuple-generating dependencies is a finite
unification set (fus) when every union of conjunctive queries $Q$ has a UCQ rewriting $Q'$ under
$\mathcal R$: a union of conjunctive queries such that, for every database $D$ and every tuple
$\bar a$ of constants of $D$, $(D, \mathcal R)$ entails $Q(\bar a)$ exactly when $D$ satisfies
$Q'(\bar a)$. Here a database assigns a finite set of rows of constants to each of finitely many
relation names, a union of conjunctive queries is a list of conjunctive queries, each a head tuple
and a body list of atoms, $Q(\bar a)$ holds in an instance when some member of $Q$ has an
assignment, fixing constants, that maps its head to $\bar a$ and its body atoms to rows of the
instance, and $(D, \mathcal R)$ entails $Q(\bar a)$ when $Q(\bar a)$ holds in every model of $D$
and $\mathcal R$. The definition does not require $\mathcal R$ to be a ruleset.

Source: as defined on the repository page
[Regular path query entailment under existential rules](https://github.com/facebookresearch/atlas-lean/blob/5bb0413ff5c4659cb8c3180ebdc4be76e82d3c6a/graph/roadmap/ComputerScience/databases/conjunctive-queries-and-join-processing/conjunctive-queries/conjunctive-regular-path-queries/regular-path-queries-under-existential-rules.md),
which credits [P. Ostropolski-Nalewaja and S. Rudolph, *The Sticky Path to Expressive Querying:
Decidability of Navigational Queries under Existential Rules* (Definition 2 of UCQ rewritings in
Section 2 of arXiv:2407.14384v1)][ostropolskinalewaja2407stickyv1] (not read; unverified). -/
def IsFus (R : Set TGD) : Prop :=
  ∀ Q : List Query, ∃ Q' : List Query, ∀ D : ChaseDB, RestrictedChase.IsDatabase D →
    ∀ a : List ℕ, (∀ c ∈ a, occurs (Term.const c) D) →
      (Entails R D (fun I => HoldsAt I Q a) ↔ HoldsAt (fun r => (D r : Set (List Term))) Q' a)

/-- **Sticky rulesets.** A set $\mathcal R$ of tuple-generating dependencies, each with a body and
a head that are lists of atoms, is sticky when each member of $\mathcal R$ has a single head atom
$\beta$ and there is a marking, assigning to each relation name a set of marked positions, such
that in every member of $\mathcal R$ each join variable, a variable occurring more than once in
the body, and each variable at a marked position of a body atom occur at a marked position of the
head atom $\beta$: they occur in $\beta$, and every position of $\beta$ at which one of them
occurs is marked. Positions are argument indices counted from $0$, and occurrences are counted
over all body positions. This reading of occurring at a marked position of the head atom, which
requires every occurrence of the variable in the head atom to be at a marked position, is
introduced here; under it, for example, the rules $B(y, y) \to C(y, y)$ and $C(w, z) \to D(z)$
are not sticky. The definition does not require $\mathcal R$ to be finite.

Source: as defined on the repository page
[Regular path query entailment under existential rules](https://github.com/facebookresearch/atlas-lean/blob/5bb0413ff5c4659cb8c3180ebdc4be76e82d3c6a/graph/roadmap/ComputerScience/databases/conjunctive-queries-and-join-processing/conjunctive-queries/conjunctive-regular-path-queries/regular-path-queries-under-existential-rules.md),
which credits [P. Ostropolski-Nalewaja and S. Rudolph, *The Sticky Path to Expressive Querying:
Decidability of Navigational Queries under Existential Rules* (Definition 4 of sticky rulesets in
Section 2 of arXiv:2407.14384v1)][ostropolskinalewaja2407stickyv1] (not read; unverified), and Calì,
Gottlob and Pieris, whose definition it follows and for whom the page gives no full reference (not
read; unverified). -/
def IsSticky (R : Set TGD) : Prop :=
  ∃ marked : ℕ → Set ℕ, ∀ T ∈ R, ∃ b, T.head = [b] ∧
    ∀ v : ℕ, (2 ≤ (atomVars T.body).count v ∨
        ∃ a ∈ T.body, ∃ i ∈ marked a.1, a.2[i]? = some (Term.var v)) →
      Term.var v ∈ b.2 ∧ ∀ i, b.2[i]? = some (Term.var v) → i ∈ marked b.1

/-- **Labelled paths.** Let $E$ assign to each label $r$, a natural number, a binary relation
$E_r$ on terms, the edges labelled $r$. For terms $s$ and $t$ and a word $w = r_1 \cdots r_n$ of
labels, there is a path from $s$ to $t$ whose labels spell $w$ when there are terms
$s = u_0, u_1, \ldots, u_n = t$ with $E_{r_k}(u_{k-1}, u_k)$ for each $k$; for $n = 0$ the empty
path joins every term to itself.

Source: as defined on the repository page
[Regular path query entailment under existential rules](https://github.com/facebookresearch/atlas-lean/blob/5bb0413ff5c4659cb8c3180ebdc4be76e82d3c6a/graph/roadmap/ComputerScience/databases/conjunctive-queries-and-join-processing/conjunctive-queries/conjunctive-regular-path-queries/regular-path-queries-under-existential-rules.md),
which credits [P. Ostropolski-Nalewaja and S. Rudolph, *The Sticky Path to Expressive Querying:
Decidability of Navigational Queries under Existential Rules* (Section 2 of
arXiv:2407.14384v1)][ostropolskinalewaja2407stickyv1] (not read; unverified). -/
inductive LabelledPath (E : ℕ → Term → Term → Prop) : Term → List ℕ → Term → Prop
  /-- The empty path from a term to itself. -/
  | nil (s : Term) : LabelledPath E s [] s
  /-- An edge labelled $r$ from $s$ to $u$, followed by a path from $u$. -/
  | cons {s u t : Term} {r : ℕ} {w : List ℕ} : E r s u → LabelledPath E u w t →
      LabelledPath E s (r :: w) t

/-- **Path atoms.** For a language $L$ of words over relation names and an instance $I$, which
assigns to each relation name a possibly infinite set of rows of terms, the atom $L(s, t)$ holds
for terms $s$ and $t$ when there is a directed path from $s$ to $t$ whose sequence of edge labels
is a word of $L$, an edge labelled $r$ from $u$ to $u'$ being a binary fact $r(u, u')$ of $I$, a
row $(u, u')$ of the relation $r$. A path may have length $0$. The definition does not require
$L$ to be regular.

Source: as defined on the repository page
[Regular path query entailment under existential rules](https://github.com/facebookresearch/atlas-lean/blob/5bb0413ff5c4659cb8c3180ebdc4be76e82d3c6a/graph/roadmap/ComputerScience/databases/conjunctive-queries-and-join-processing/conjunctive-queries/conjunctive-regular-path-queries/regular-path-queries-under-existential-rules.md),
which credits [P. Ostropolski-Nalewaja and S. Rudolph, *The Sticky Path to Expressive Querying:
Decidability of Navigational Queries under Existential Rules* (Section 2 of
arXiv:2407.14384v1)][ostropolskinalewaja2407stickyv1] (not read; unverified). -/
def PathAtom (L : Language ℕ) (I : ℕ → Set (List Term)) (s t : Term) : Prop :=
  ∃ w ∈ L, LabelledPath (fun r u u' => [u, u'] ∈ I r) s w t

/-- **Higher-arity path atoms.** For a language $L$ of words over relation names and an instance
$I$, which assigns to each relation name a possibly infinite set of rows of terms, the higher-arity
atom $L(s, t)$ holds for terms $s$ and $t$ when there is a directed path from $s$ to $t$ whose
sequence of edge labels is a word of $L$, an edge labelled $r$ from $u$ to $u'$ being a row of the
relation $r$ of length at least two whose first two positions are $u$ and $u'$. A path may have
length $0$. The definition does not require $L$ to be regular.

Source: as defined on the repository page
[Regular path query entailment under existential rules](https://github.com/facebookresearch/atlas-lean/blob/5bb0413ff5c4659cb8c3180ebdc4be76e82d3c6a/graph/roadmap/ComputerScience/databases/conjunctive-queries-and-join-processing/conjunctive-queries/conjunctive-regular-path-queries/regular-path-queries-under-existential-rules.md),
which credits [P. Ostropolski-Nalewaja and S. Rudolph, *The Sticky Path to Expressive Querying:
Decidability of Navigational Queries under Existential Rules* (the definition of higher-arity
regular path queries in Section 5 of arXiv:2407.14384v1)][ostropolskinalewaja2407stickyv1] (not
read; unverified). -/
def HigherArityPathAtom (L : Language ℕ) (I : ℕ → Set (List Term)) (s t : Term) : Prop :=
  ∃ w ∈ L, LabelledPath (fun r u u' => ∃ rest, u :: u' :: rest ∈ I r) s w t

/-- **Boolean regular path queries.** A Boolean regular path query is $\exists x\, y\, L(x, y)$
with $x$ and $y$ distinct variables and $L$ a language of words over relation names given by a
regular expression: $L$ is the language denoted by some regular expression.

Source: as defined on the repository page
[Regular path query entailment under existential rules](https://github.com/facebookresearch/atlas-lean/blob/5bb0413ff5c4659cb8c3180ebdc4be76e82d3c6a/graph/roadmap/ComputerScience/databases/conjunctive-queries-and-join-processing/conjunctive-queries/conjunctive-regular-path-queries/regular-path-queries-under-existential-rules.md),
which credits [P. Ostropolski-Nalewaja and S. Rudolph, *The Sticky Path to Expressive Querying:
Decidability of Navigational Queries under Existential Rules* (Section 2 of
arXiv:2407.14384v1)][ostropolskinalewaja2407stickyv1] (not read; unverified). -/
structure RPQ where
  /-- The language $L$ of the query. -/
  lang : Language ℕ
  /-- The language $L$ is denoted by a regular expression. -/
  isRegexDenoted : IsRegexDenoted lang

/-- **Satisfaction of a Boolean regular path query.** A Boolean regular path query
$\exists x\, y\, L(x, y)$, with $L$ a language of words over relation names given by a regular
expression, holds in an instance $I$ when $L(s, t)$ holds for some terms $s$ and $t$ of $I$, terms
occurring in rows of $I$: there is a directed path from $s$ to $t$ whose edges are binary facts of
$I$ and whose sequence of edge labels is a word of $L$. This reading of the variables $x$ and $y$
as ranging over the terms of $I$ is introduced here.

Source: as defined on the repository page
[Regular path query entailment under existential rules](https://github.com/facebookresearch/atlas-lean/blob/5bb0413ff5c4659cb8c3180ebdc4be76e82d3c6a/graph/roadmap/ComputerScience/databases/conjunctive-queries-and-join-processing/conjunctive-queries/conjunctive-regular-path-queries/regular-path-queries-under-existential-rules.md),
which credits [P. Ostropolski-Nalewaja and S. Rudolph, *The Sticky Path to Expressive Querying:
Decidability of Navigational Queries under Existential Rules* (Section 2 of
arXiv:2407.14384v1)][ostropolskinalewaja2407stickyv1] (not read; unverified). -/
def RPQ.Holds (Q : RPQ) (I : ℕ → Set (List Term)) : Prop :=
  ∃ s t, IsTermOf s I ∧ IsTermOf t I ∧ PathAtom Q.lang I s t

/-- **Satisfaction of a higher-arity regular path query.** A higher-arity regular path query
$\exists x\, y\, L(x, y)$, with $L$ a language of words over relation names given by a regular
expression, holds in an instance $I$ when the higher-arity atom $L(s, t)$ holds for some terms $s$
and $t$ of $I$, terms occurring in rows of $I$: there is a directed path from $s$ to $t$ whose
sequence of edge labels is a word of $L$, an edge labelled $r$ being a row of the relation $r$ of
length at least two read through its first two positions. This reading of the variables $x$ and
$y$ as ranging over the terms of $I$ is introduced here.

Source: as defined on the repository page
[Regular path query entailment under existential rules](https://github.com/facebookresearch/atlas-lean/blob/5bb0413ff5c4659cb8c3180ebdc4be76e82d3c6a/graph/roadmap/ComputerScience/databases/conjunctive-queries-and-join-processing/conjunctive-queries/conjunctive-regular-path-queries/regular-path-queries-under-existential-rules.md),
which credits [P. Ostropolski-Nalewaja and S. Rudolph, *The Sticky Path to Expressive Querying:
Decidability of Navigational Queries under Existential Rules* (the definition of higher-arity
regular path queries in Section 5 of arXiv:2407.14384v1)][ostropolskinalewaja2407stickyv1] (not
read; unverified). -/
def RPQ.HoldsHigherArity (Q : RPQ) (I : ℕ → Set (List Term)) : Prop :=
  ∃ s t, IsTermOf s I ∧ IsTermOf t I ∧ HigherArityPathAtom Q.lang I s t

theorem isExistentialRule_iff (T : TGD) : IsExistentialRule T ↔ ∃ b, T.head = [b] := by
  rw [IsExistentialRule]

theorem isRuleset_iff (R : Set TGD) : IsRuleset R ↔ R.Finite ∧ ∀ T ∈ R, IsExistentialRule T := by
  rw [IsRuleset]

theorem isTermOf_iff (t : Term) (I : ℕ → Set (List Term)) :
    IsTermOf t I ↔ ∃ r, ∃ row ∈ I r, t ∈ row := by
  rw [IsTermOf]

theorem entails_iff (R : Set TGD) (D : ChaseDB) (Q : (ℕ → Set (List Term)) → Prop) :
    Entails R D Q ↔ ∀ I, RestrictedChase.IsModel R D I → Q I := by
  rw [Entails]

-- An existential rule is a rule of `RestrictedChase` with at most one head atom.
theorem isExistentialRule_iff_isRule (T : TGD) :
    IsExistentialRule T ↔ RestrictedChase.IsRule T ∧ T.head.length ≤ 1 := by
  rw [isExistentialRule_iff, RestrictedChase.IsRule]
  constructor
  · rintro ⟨b, hb⟩
    simp [hb]
  · rintro ⟨hne, hle⟩
    obtain ⟨b, l, hbl⟩ := List.exists_cons_of_ne_nil hne
    rw [hbl, List.length_cons] at hle
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨b, by rw [hbl, hl]⟩

-- A term of a fact set, read as an instance, is a term occurring in it in the sense of
-- `TgdEgdChase.occurs`.
theorem isTermOf_iff_occurs (t : Term) (I : ChaseDB) :
    IsTermOf t (fun r => (I r : Set (List Term))) ↔ occurs t I := by
  rw [isTermOf_iff, TgdEgdChase.occurs]
  constructor
  · rintro ⟨r, row, hrow, ht⟩
    exact ⟨r, row, hrow, ht⟩
  · rintro ⟨r, row, hrow, ht⟩
    exact ⟨r, row, hrow, ht⟩

theorem holdsAt_iff (I : ℕ → Set (List Term)) (Q : List Query) (a : List ℕ) :
    HoldsAt I Q a ↔ ∃ q ∈ Q, ∃ σ : Match, q.head.map (Term.subst σ) = a.map Term.const ∧
      ∀ b ∈ q.body, b.2.map (Term.subst σ) ∈ I b.1 := by
  rw [HoldsAt]

theorem isFus_iff (R : Set TGD) :
    IsFus R ↔ ∀ Q : List Query, ∃ Q' : List Query, ∀ D : ChaseDB,
      RestrictedChase.IsDatabase D → ∀ a : List ℕ, (∀ c ∈ a, occurs (Term.const c) D) →
        (Entails R D (fun I => HoldsAt I Q a) ↔
          HoldsAt (fun r => (D r : Set (List Term))) Q' a) := by
  rw [IsFus]

theorem isSticky_iff (R : Set TGD) :
    IsSticky R ↔ ∃ marked : ℕ → Set ℕ, ∀ T ∈ R, ∃ b, T.head = [b] ∧
      ∀ v : ℕ, (2 ≤ (atomVars T.body).count v ∨
          ∃ a ∈ T.body, ∃ i ∈ marked a.1, a.2[i]? = some (Term.var v)) →
        Term.var v ∈ b.2 ∧ ∀ i, b.2[i]? = some (Term.var v) → i ∈ marked b.1 := by
  rw [IsSticky]

theorem pathAtom_iff (L : Language ℕ) (I : ℕ → Set (List Term)) (s t : Term) :
    PathAtom L I s t ↔ ∃ w ∈ L, LabelledPath (fun r u u' => [u, u'] ∈ I r) s w t := by
  rw [PathAtom]

theorem higherArityPathAtom_iff (L : Language ℕ) (I : ℕ → Set (List Term)) (s t : Term) :
    HigherArityPathAtom L I s t ↔
      ∃ w ∈ L, LabelledPath (fun r u u' => ∃ rest, u :: u' :: rest ∈ I r) s w t := by
  rw [HigherArityPathAtom]

theorem RPQ.holds_iff (Q : RPQ) (I : ℕ → Set (List Term)) :
    Q.Holds I ↔ ∃ s t, IsTermOf s I ∧ IsTermOf t I ∧ PathAtom Q.lang I s t := by
  rw [RPQ.Holds]

theorem RPQ.holdsHigherArity_iff (Q : RPQ) (I : ℕ → Set (List Term)) :
    Q.HoldsHigherArity I ↔
      ∃ s t, IsTermOf s I ∧ IsTermOf t I ∧ HigherArityPathAtom Q.lang I s t := by
  rw [RPQ.HoldsHigherArity]

-- Entailment of a Boolean conjunctive query in the sense of `TgdEgdChase.Entails` is entailment of
-- the query read as a property of instances.
theorem tgdEgdChase_entails_iff (R : Set TGD) (D : ChaseDB) (Q : List Atom) :
    TgdEgdChase.Entails R D Q ↔
      Entails R D (fun I => ∃ σ : Match, ∀ a ∈ Q, a.2.map (Term.subst σ) ∈ I a.1) := by
  rw [entails_iff]
  constructor
  · rintro h I ⟨hD, hR⟩
    exact h I hD hR
  · intro h M hD hR
    exact h M ⟨hD, hR⟩

/-- **The empty word relates every term to itself.** Let $L$ be a language of words over relation
names that contains the empty word, and $I$ an instance, which assigns to each relation name a
possibly infinite set of rows of terms. Then the atom $L(s, s)$ holds for every term $s$, through
the path of length $0$ from $s$ to itself.

Source: as stated on the repository page
[Regular path query entailment under existential rules](https://github.com/facebookresearch/atlas-lean/blob/5bb0413ff5c4659cb8c3180ebdc4be76e82d3c6a/graph/roadmap/ComputerScience/databases/conjunctive-queries-and-join-processing/conjunctive-queries/conjunctive-regular-path-queries/regular-path-queries-under-existential-rules.md),
which credits [P. Ostropolski-Nalewaja and S. Rudolph, *The Sticky Path to Expressive Querying:
Decidability of Navigational Queries under Existential Rules* (Section 2 of
arXiv:2407.14384v1)][ostropolskinalewaja2407stickyv1] (not read; unverified). -/
theorem pathAtom_self_of_nil_mem {L : Language ℕ} (hL : [] ∈ L) (I : ℕ → Set (List Term))
    (s : Term) : PathAtom L I s s := by
  rw [pathAtom_iff]
  exact ⟨[], hL, .nil s⟩

/-- **The empty word makes a path query hold in every instance with a term.** Let
$\exists x\, y\, L(x, y)$ be a Boolean regular path query, with $L$ a language of words over
relation names given by a regular expression, and suppose that $L$ contains the empty word. Then
the query holds in every instance $I$ that has a term, a term occurring in some row of $I$. The
repository page states this for every nonempty instance; it is read here as an instance with at
least one term, since the variables range over the terms of the instance and an instance whose
rows are all empty has no term.

Source: as stated on the repository page
[Regular path query entailment under existential rules](https://github.com/facebookresearch/atlas-lean/blob/5bb0413ff5c4659cb8c3180ebdc4be76e82d3c6a/graph/roadmap/ComputerScience/databases/conjunctive-queries-and-join-processing/conjunctive-queries/conjunctive-regular-path-queries/regular-path-queries-under-existential-rules.md),
which credits [P. Ostropolski-Nalewaja and S. Rudolph, *The Sticky Path to Expressive Querying:
Decidability of Navigational Queries under Existential Rules* (Section 2 of
arXiv:2407.14384v1)][ostropolskinalewaja2407stickyv1] (not read; unverified). -/
theorem RPQ.holds_of_nil_mem (Q : RPQ) (hQ : [] ∈ Q.lang) {I : ℕ → Set (List Term)}
    (hI : ∃ t, IsTermOf t I) : Q.Holds I := by
  obtain ⟨t, ht⟩ := hI
  rw [RPQ.holds_iff]
  exact ⟨t, t, ht, ht, pathAtom_self_of_nil_mem hQ I t⟩

end Cslib.Databases.ExistentialRulePathQueries
