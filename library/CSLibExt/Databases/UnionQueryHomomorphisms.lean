/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.ConjunctiveQueryHomomorphisms

/-!
# Unions of conjunctive queries under database homomorphisms

A disjunct of a union may contain, besides relational atoms, equality atoms `y = a` between a
variable and a constant.

* `EqualityQuery`, `EqualityQuery.consts`, `EqualityQuery.answers`: a conjunctive query with a
  finite list of equality atoms, its constants and its answers.
* `equalityUnionAnswers`: the answers of a finite union of such queries.
* `mem_equalityUnionAnswers_of_databaseHom`: answers of such a union are preserved by database
  homomorphisms that fix its constants in the active domain.
* `negatedFactAnswers`, `negatedFactAnswers_homomorphism_test`: over the schema whose only
  relation is the unary `R`, the query `x = c ∧ ¬R(c)` passes the same test, but no such union
  has the same answers.

Databases, conjunctive queries with constants and the homomorphisms `DatabaseHom` are those of
`CSLibExt.ComputerScience.ConjunctiveQueryHomomorphisms` and the modules it imports. In
particular `DatabaseHom` asks the entries of both tuples to lie in the active domains of their
databases. Assignments range over all of `ℕ`.

## References

* M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
  Data*, preliminary version of 19 August 2022, Proposition 28.10 and the discussion of
  Theorem 28.11 (pp. 257–258), <https://github.com/pdm-book/community>
  (not read; unverified).
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

/-- **Conjunctive query with equality atoms.** A conjunctive query, given by a head tuple of terms
and a finite list of relational atoms on terms, together with a finite list of pairs $(y, a)$, each
standing for the equality atom $y = a$ between the variable $y$ and the constant $a$. A term is a
variable or a constant, variables are indexed by the natural numbers, and constants are natural
numbers. Each list may be empty. -/
abbrev EqualityQuery := Query × List (ℕ × ℕ)

/-- **Constants of a conjunctive query with equality atoms.** The list of the constants in the head
and in the relational atoms, followed by the constant $a$ of each equality atom $y = a$, with
repetitions. -/
def EqualityQuery.consts (q : EqualityQuery) : List ℕ :=
  q.1.consts ++ q.2.map Prod.snd

/-- **Answers of a conjunctive query with equality atoms.** Let $q$ be a conjunctive query with
head $\bar u$, a finite list of relational atoms and a finite list of equality atoms $y = a$ between
a variable and a constant, and let $D$ be a database, which assigns to each relation name a finite
set of tuples of natural numbers. The answers of $q$ on $D$ are the tuples $\sigma(\bar u)$ for the
assignments $\sigma$ of natural numbers to the variables, extended by the identity on constants,
that send every relational atom of $q$ to a fact of $D$ and satisfy $\sigma(y) = a$ for every
equality atom $y = a$ of $q$. Assignments range over all natural numbers, so a variable that occurs
only in an equality atom may take a value outside the active domain of $D$, and a variable that
occurs in no atom may take any value. -/
def EqualityQuery.answers (D : DB) (q : EqualityQuery) : Set (List ℕ) :=
  {t | ∃ σ : Assign, Satisfies D q.1 σ ∧ (∀ e ∈ q.2, σ e.1 = e.2) ∧
    q.1.head.map (Term.eval σ) = t}

/-- **Answers of a union of conjunctive queries with equality atoms.** For a finite list $U$ of
conjunctive queries whose disjuncts may also contain equality atoms between a variable and a
constant, and a database $D$, the set of the tuples that are answers on $D$ of some query in
$U$. -/
def equalityUnionAnswers (D : DB) (U : List EqualityQuery) : Set (List ℕ) :=
  {t | ∃ q ∈ U, t ∈ q.answers D}

/-- **Unions of conjunctive queries are preserved under homomorphisms.** Let $U$ be a finite union
of conjunctive queries whose disjuncts may also contain equality atoms $y = a$ between a variable
and a constant, and let $C$ be the set of all constants that occur in $U$, in its heads, relational
atoms or equality atoms. Let $D$ and $D'$ be databases, which assign to each relation name a finite
set of tuples of natural numbers, and let the active domain $\mathrm{Dom}(D)$ be the set of the
entries of the facts of $D$. Let $\bar a$ be a tuple of elements of $\mathrm{Dom}(D)$ and $\bar b$ a
tuple of elements of $\mathrm{Dom}(D')$, and suppose that some map
$h : \mathrm{Dom}(D) \to \mathrm{Dom}(D')$ is the identity on $C \cap \mathrm{Dom}(D)$, sends every
fact of $D$ to a fact of $D'$ and satisfies $h(\bar a) = \bar b$. If $\bar a$ is an answer of $U$ on
$D$, then $\bar b$ is an answer of $U$ on $D'$.

This covers the unions of arity $k$, whose disjuncts share one head tuple of $k$ variables, and with
$k = 0$ the Boolean ones, for which both tuples are empty. The disjuncts may also have different
heads, constants in their heads or no relational atom, and $U$ may be empty. Assignments range over
all natural numbers.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, Proposition 28.10 (pp. 257–258),
<https://github.com/pdm-book/community> (not read; unverified). -/
theorem mem_equalityUnionAnswers_of_databaseHom (U : List EqualityQuery) (D D' : DB)
    (a b : List ℕ) (hhom : DatabaseHom (U.flatMap EqualityQuery.consts).toFinset D D' a b)
    (ha : a ∈ equalityUnionAnswers D U) : b ∈ equalityUnionAnswers D' U := by
  classical
  obtain ⟨q, hq, σ, hσ, heq, rfl⟩ := ha
  obtain ⟨_, hmem, _, h, _, hconst, hfact, rfl⟩ := hhom
  have hfix (c : ℕ) (hc : c ∈ q.consts) (hcD : c ∈ databaseActiveDomain D) : h c = c :=
    hconst c (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨q, hq, hc⟩)) hcD
  -- Values outside the active domain, where `h` is not constrained, stay unchanged.
  let τ : Assign := fun v => if σ v ∈ databaseActiveDomain D then h (σ v) else σ v
  have heval (t : Term) (ht : ∀ c ∈ t.consts, c ∈ q.consts)
      (htD : t.eval σ ∈ databaseActiveDomain D) : t.eval τ = h (t.eval σ) := by
    cases t with
    | var v => exact ite_eq_left htD
    | const c => exact (hfix c (ht c (by simp [Term.consts])) htD).symm
  refine ⟨q, hq, τ, ?_, ?_, ?_⟩
  · intro atom hatom
    have hrow : atom.2.map (Term.eval τ) = (atom.2.map (Term.eval σ)).map h := by
      rw [List.map_map]
      refine List.map_congr_left fun t ht => heval t (fun c hc => ?_)
        ⟨atom.1, _, hσ atom hatom, List.mem_map.mpr ⟨t, ht, rfl⟩⟩
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨atom, hatom, List.mem_flatMap.mpr ⟨t, ht, hc⟩⟩))
    rw [hrow]
    exact hfact _ _ (hσ atom hatom)
  · intro e he
    change (if σ e.1 ∈ databaseActiveDomain D then h (σ e.1) else σ e.1) = e.2
    rw [heq e he]
    split_ifs with hD
    · exact hfix e.2 (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)) hD
    · rfl
  · rw [List.map_map]
    refine List.map_congr_left fun t ht => heval t (fun c hc => ?_)
      (hmem _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, hc⟩))

/-- **Answers of the query $x = c \wedge \neg R(c)$.** For a relation name $R$, a constant $c$ and
a database $D$, the answers on $D$ of the unary query $\varphi(x) = (x = c \wedge \neg R(c))$: the
one-element tuple $(c)$ if $R(c)$ is not a fact of $D$, and no tuple otherwise. -/
def negatedFactAnswers (r c : ℕ) (D : DB) : Set (List ℕ) :=
  {t | ∃ x, t = [x] ∧ x = c ∧ [c] ∉ D r}

/-- **A query with constants that passes the homomorphism test and is not a union of conjunctive
queries.** Let $R$ be a relation name and $c$ a constant, and consider databases over the schema
whose only relation is $R$, of arity $1$. The active domain $\mathrm{Dom}(D)$ of a database $D$ is
the set of the entries of its facts. The query $\varphi(x) = (x = c \wedge \neg R(c))$ has the
following properties.

1. Let $D$ be a database over this schema and $D'$ any database, let $\bar a$ be a tuple of
   elements of $\mathrm{Dom}(D)$ and $\bar b$ a tuple of elements of $\mathrm{Dom}(D')$, and suppose
   that some map $h : \mathrm{Dom}(D) \to \mathrm{Dom}(D')$ fixes $c$ if $c \in \mathrm{Dom}(D)$,
   sends every fact of $D$ to a fact of $D'$ and satisfies $h(\bar a) = \bar b$. If $\bar a$ is an
   answer of $\varphi$ on $D$, then $\bar b$ is an answer of $\varphi$ on $D'$.
2. The tuple $(c)$ is an answer of $\varphi$ on the empty database.
3. The tuple $(c)$ is not an answer of $\varphi$ on the database whose only fact is $R(c)$.
4. No finite union of conjunctive queries with constants, whose disjuncts may also contain equality
   atoms between a variable and a constant, has the same answers as $\varphi$ on every database over
   this schema. -/
theorem negatedFactAnswers_homomorphism_test (r c : ℕ) :
    (∀ (D D' : DB) (a b : List ℕ), (∀ s, ∀ row ∈ D s, s = r ∧ row.length = 1) →
      DatabaseHom {c} D D' a b → a ∈ negatedFactAnswers r c D → b ∈ negatedFactAnswers r c D') ∧
    [c] ∈ negatedFactAnswers r c (fun _ => ∅) ∧
    [c] ∉ negatedFactAnswers r c (fun s => if s = r then {[c]} else ∅) ∧
    ∀ U : List EqualityQuery, ¬ ∀ D : DB, (∀ s, ∀ row ∈ D s, s = r ∧ row.length = 1) →
      equalityUnionAnswers D U = negatedFactAnswers r c D := by
  have hempty : [c] ∈ negatedFactAnswers r c (fun _ => ∅) :=
    ⟨c, rfl, rfl, Finset.notMem_empty _⟩
  have hfact : [c] ∉ negatedFactAnswers r c (fun s => if s = r then {[c]} else ∅) := by
    rintro ⟨_, _, _, hc⟩
    exact hc (by simp)
  refine ⟨?_, hempty, hfact, ?_⟩
  · rintro D D' a b hD ⟨_, hmem, _⟩ ⟨x, rfl, rfl, hc⟩
    obtain ⟨s, row, hrow, hx⟩ := hmem x (List.mem_singleton_self x)
    obtain ⟨rfl, hlen⟩ := hD s row hrow
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hlen
    rw [List.mem_singleton] at hx
    exact absurd (hx ▸ hrow) hc
  · intro U hU
    apply hfact
    have h1 := hU (fun _ => ∅) (by simp)
    have h2 := hU (fun s => if s = r then {[c]} else ∅) (by
      intro s row hrow
      by_cases hs : s = r
      · simp_all
      · simp [hs] at hrow)
    rw [← h2]
    rw [← h1] at hempty
    obtain ⟨q, hq, σ, hσ, hrest⟩ := hempty
    exact ⟨q, hq, σ, fun atom hatom => absurd (hσ atom hatom) (Finset.notMem_empty _), hrest⟩

end Cslib.Databases.ConjunctiveQueries.WithConstants
