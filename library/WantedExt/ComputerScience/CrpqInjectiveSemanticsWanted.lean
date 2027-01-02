/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.RegularExpressions
public import Mathlib.Data.List.Nodup

/-!
# Conjunctive regular path queries under injective semantics

A conjunctive regular path query joins atoms asking for paths whose labels lie in regular
languages. Figueira and Romero evaluate such a query under three semantics: the standard one,
where the paths are arbitrary; the atom-injective one, where each path is simple; and the
query-injective one, where the assignment is injective as well and distinct paths share no
internal node.

`GraphDb` is a finite edge-labelled graph database over an alphabet, `IsPath` its paths and
`IsSimplePath`, `IsSimpleCycle` and `internalNodes` the notions the injective semantics use.
`Query` is a conjunctive query whose atoms carry languages, `Crpq` one whose atoms carry
regular expressions, and `Crpq.toQuery` reads a `Crpq` as a `Query`. `IsCq` and `IsCrpqFin`
pick out the subclasses of conjunctive queries and of star-free conjunctive regular path
queries. `Query.vars` is the set of variables a query uses. `IsMatch` says a candidate match meets a
`Semantics`, `IsAnswer` is the evaluation,
including the rule for atoms whose language contains the empty word, and `Contained` is
containment under a semantics.

The wanted statements are the hierarchy of the three semantics and the strictness of both of
its inclusions.

## References

Diego Figueira and Miguel Romero, "Conjunctive Regular Path Queries under Injective
Semantics", in Proceedings of the 42nd ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of
Database Systems (PODS 2023), ACM, 2023, pp. 231–240,
https://doi.org/10.1145/3584372.3588664. Section numbers cited in this file are those of
arXiv:2304.06232v1.
-/

@[expose] public section

namespace WantedExt.ComputerScience.CrpqInjectiveSemanticsWanted

open List

/-- A graph database over an alphabet `A`: an edge-labelled graph on a vertex type, whose
edge set is finite, together with the finiteness of the vertex type that the source asks for
and the statements below carry as an instance.

Source: Figueira and Romero, arXiv:2304.06232v1, Section 2, graph databases. -/
structure GraphDb (A : Type*) (V : Type*) where
  /-- The labelled edges of the graph. -/
  edges : Set (V × A × V)
  /-- The graph is finite, as the source's is. -/
  edges_finite : edges.Finite

variable {A V Var : Type*}

/-- `IsPath G u v ns w` says that the nodes `ns` and the letters `w` spell a path from `u` to
`v` in `G` whose label is `w`: the node list starts at `u`, ends at `v`, is one longer than
the label, and each consecutive pair is an edge with the matching letter. The empty word gives
the one-node path, which is a path from a node to itself.

Source: Figueira and Romero, arXiv:2304.06232v1, Section 2, paths and their labels. -/
def IsPath (G : GraphDb A V) (u v : V) (ns : List V) (w : List A) : Prop :=
  ns.head? = some u ∧ ns.getLast? = some v ∧ ns.length = w.length + 1 ∧
    ∀ (i : ℕ) (a b : V) (c : A), ns[i]? = some a → w[i]? = some c → ns[i + 1]? = some b →
      (a, c, b) ∈ G.edges

/-- A path is *simple* when its nodes are pairwise distinct.

Source: Figueira and Romero, arXiv:2304.06232v1, Section 2, simple paths. -/
def IsSimplePath (G : GraphDb A V) (u v : V) (ns : List V) (w : List A) : Prop :=
  IsPath G u v ns w ∧ ns.Nodup

/-- A path is a *simple cycle* when it returns to its first node and the nodes before the last
are pairwise distinct.

Source: Figueira and Romero, arXiv:2304.06232v1, Section 2, simple cycles. -/
def IsSimpleCycle (G : GraphDb A V) (u : V) (ns : List V) (w : List A) : Prop :=
  IsPath G u u ns w ∧ ns.dropLast.Nodup

/-- The internal nodes of a path: those strictly between its endpoints.

Source: Figueira and Romero, arXiv:2304.06232v1, Section 2, internal nodes. -/
def internalNodes (ns : List V) : List V := ns.dropLast.tail

/-- An atom `x -[L]-> y` of a query, carrying a language rather than a regular expression so
that the rule for the empty word can remove it from the language.

Source: Figueira and Romero, arXiv:2304.06232v1, Section 2, the atoms of a CRPQ. -/
structure Atom (A : Type*) (Var : Type*) where
  /-- The variable the atom's paths start at. -/
  src : Var
  /-- The language the labels of the atom's paths must lie in. -/
  lang : Language A
  /-- The variable the atom's paths end at. -/
  tgt : Var

/-- A conjunction of language atoms with a tuple of free variables; the other variables are
existentially quantified. A `Crpq` becomes one of these through `Crpq.toQuery`, and the
evaluation is defined at this generality because the rule for the empty word removes it from
an atom's language.

Source: Figueira and Romero, arXiv:2304.06232v1, Section 2, conjunctive regular path
queries. -/
structure Query (A : Type*) (Var : Type*) where
  /-- The atoms of the query. -/
  atoms : List (Atom A Var)
  /-- The tuple of free variables, which need not be distinct; an empty tuple is a Boolean
  query. -/
  free : List Var

/-- The variables of a query: those occurring in an atom or in the tuple of free variables.

Source: Figueira and Romero, arXiv:2304.06232v1, Section 2, `vars(Q)`. -/
def Query.vars (Q : Query A Var) : Set Var :=
  {z | (∃ a ∈ Q.atoms, z = a.src ∨ z = a.tgt) ∨ z ∈ Q.free}

/-- An atom of a conjunctive regular path query: two variables and a regular expression.

Source: Figueira and Romero, arXiv:2304.06232v1, Section 2, the atoms of a CRPQ. -/
structure CrpqAtom (A : Type*) (Var : Type*) where
  /-- The variable the atom's paths start at. -/
  src : Var
  /-- The regular expression the labels of the atom's paths must match. -/
  re : RegularExpression A
  /-- The variable the atom's paths end at. -/
  tgt : Var

/-- A conjunctive regular path query: a conjunction of atoms `x -[L]-> y` with `L` a regular
expression, and a tuple of free variables.

Source: Figueira and Romero, arXiv:2304.06232v1, Section 2, conjunctive regular path
queries. -/
structure Crpq (A : Type*) (Var : Type*) where
  /-- The atoms of the query. -/
  atoms : List (CrpqAtom A Var)
  /-- The tuple of free variables, which need not be distinct; an empty tuple is a Boolean
  query. -/
  free : List Var

/-- The query a conjunctive regular path query denotes, with each regular expression replaced
by the language it denotes. -/
def Crpq.toQuery (Q : Crpq A Var) : Query A Var :=
  ⟨Q.atoms.map fun a => ⟨a.src, a.re.matches', a.tgt⟩, Q.free⟩

/-- A conjunctive regular path query is a *conjunctive query* when each of its regular
expressions is a single letter.

Source: Figueira and Romero, arXiv:2304.06232v1, Section 2, conjunctive queries as CRPQs. -/
def IsCq (Q : Crpq A Var) : Prop :=
  ∀ a ∈ Q.atoms, ∃ c : A, a.re = RegularExpression.char c

/-- A regular expression is *star-free* when it uses no Kleene star; it then denotes a finite
language.

Source: Figueira and Romero, arXiv:2304.06232v1, Section 2, the class `CRPQ^fin`. -/
def IsStarFree : RegularExpression A → Prop
  | RegularExpression.zero => True
  | RegularExpression.epsilon => True
  | RegularExpression.char _ => True
  | RegularExpression.plus r s => IsStarFree r ∧ IsStarFree s
  | RegularExpression.comp r s => IsStarFree r ∧ IsStarFree s
  | RegularExpression.star _ => False

/-- A conjunctive regular path query lies in `CRPQ^fin` when every atom's regular expression is
star-free.

Source: Figueira and Romero, arXiv:2304.06232v1, Section 2, the class `CRPQ^fin`. -/
def IsCrpqFin (Q : Crpq A Var) : Prop := ∀ a ∈ Q.atoms, IsStarFree a.re

/-- Which of the three semantics an evaluation uses.

Source: Figueira and Romero, arXiv:2304.06232v1, Section 2.1. -/
inductive Semantics
  /-- Standard semantics: the paths are arbitrary. -/
  | standard
  /-- Atom-injective semantics: each path is simple, or a simple cycle when the atom's two
  variables are the same. -/
  | atomInjective
  /-- Query-injective semantics: the paths are simple, the assignment is injective, and
  distinct paths share no internal node. -/
  | queryInjective
  deriving DecidableEq

/-- `IsMatch sem G Q μ ps` says that the assignment `μ` of nodes to variables and the paths
`ps`, one for each atom in order, witness a match of `Q` in `G` under the semantics `sem`:
every path runs between the images of its atom's variables with a label in its atom's
language, and, beyond that,

* under `Semantics.standard`, nothing more;
* under `Semantics.atomInjective`, each path is simple when its atom's variables differ and a
  simple cycle when they agree;
* under `Semantics.queryInjective`, each path is simple in that same sense, `μ` is injective
  on the query's own variables, and no two distinct atoms' paths share an internal node.

Source: Figueira and Romero, arXiv:2304.06232v1, Section 2.1, the three semantics for a query
no atom of which has the empty word in its language. -/
def IsMatch (sem : Semantics) (G : GraphDb A V) (Q : Query A Var) (μ : Var → V)
    (ps : List (List V × List A)) : Prop :=
  ps.length = Q.atoms.length ∧
  (∀ (i : ℕ) (a : Atom A Var) (π : List V × List A),
    Q.atoms[i]? = some a → ps[i]? = some π →
      IsPath G (μ a.src) (μ a.tgt) π.1 π.2 ∧ π.2 ∈ a.lang ∧
      (sem ≠ Semantics.standard →
        (a.src = a.tgt → IsSimpleCycle G (μ a.src) π.1 π.2) ∧
        (a.src ≠ a.tgt → IsSimplePath G (μ a.src) (μ a.tgt) π.1 π.2))) ∧
  (sem = Semantics.queryInjective →
    Set.InjOn μ Q.vars ∧
    ∀ (i j : ℕ) (π ρ : List V × List A), i ≠ j → ps[i]? = some π → ps[j]? = some ρ →
      ∀ z ∈ internalNodes π.1, z ∉ internalNodes ρ.1)

/-- `IsAnswer sem G Q vs` says that the tuple `vs` of nodes is an answer of `Q` over `G` under
the semantics `sem`.

The first rule is the evaluation of a query no atom of which has the empty word in its
language: some assignment and some paths form a match, and `vs` is the image of the free
variables. The other two rules are the source's reading of an atom whose language contains the
empty word, under which the query is equivalent to the union of two queries: the one with the
empty word removed from that atom's language, and the one with the atom deleted and its source
variable replaced throughout by its target. So this is the least set of answers closed under
the source's equivalence, which is what the union of the ε-free evaluations amounts to.

Source: Figueira and Romero, arXiv:2304.06232v1, Section 2.1, the three semantics and the
clause for languages containing the empty word. -/
inductive IsAnswer (sem : Semantics) (G : GraphDb A V) :
    Query A Var → List V → Prop
  /-- A query no atom of which admits the empty word is evaluated by a match. -/
  | ofMatch {Q : Query A Var} {μ : Var → V} {ps : List (List V × List A)}
      (heps : ∀ a ∈ Q.atoms, [] ∉ a.lang) (hm : IsMatch sem G Q μ ps) :
      IsAnswer sem G Q (Q.free.map μ)
  /-- An atom whose language contains the empty word may have it removed. -/
  | dropEpsilon {Q : Query A Var} {i : ℕ} (hi : i < Q.atoms.length) {vs : List V}
      (h : IsAnswer sem G
        ⟨Q.atoms.set i ⟨Q.atoms[i].src, Q.atoms[i].lang \ {[]}, Q.atoms[i].tgt⟩, Q.free⟩ vs) :
      IsAnswer sem G Q vs
  /-- An atom whose language contains the empty word may instead be deleted, its source
  variable being replaced throughout by its target. -/
  | contractAtom {Q : Query A Var} {i : ℕ} (hi : i < Q.atoms.length) {vs : List V}
      (hmem : ([] : List A) ∈ Q.atoms[i].lang)
      (h : IsAnswer sem G
        (letI x := Q.atoms[i].src; letI y := Q.atoms[i].tgt;
         letI sub := fun z => open Classical in if z = x then y else z;
         ⟨(Q.atoms.eraseIdx i).map fun a => ⟨sub a.src, a.lang, sub a.tgt⟩,
          Q.free.map sub⟩) vs) :
      IsAnswer sem G Q vs

/-- The evaluation of a conjunctive regular path query over a graph database under a
semantics.

Source: Figueira and Romero, arXiv:2304.06232v1, Section 2.1. -/
def eval (sem : Semantics) (G : GraphDb A V) (Q : Crpq A Var) : Set (List V) :=
  {vs | IsAnswer sem G Q.toQuery vs}

/-- `Contained sem Q₁ Q₂` says that `Q₁` is contained in `Q₂` under the semantics `sem`: every
answer of `Q₁` over a graph database is an answer of `Q₂` over it, over the finite graph
databases the source's "for every graph database `G`" ranges over.

Source: Figueira and Romero, arXiv:2304.06232v1, Section 4, the containment problem. -/
def Contained (sem : Semantics) (Q₁ Q₂ : Crpq A Var) : Prop :=
  ∀ (V : Type) (_ : Finite V) (G : GraphDb A V), eval sem G Q₁ ⊆ eval sem G Q₂

/-- **The three semantics form a hierarchy.** Every query-injective answer is an
atom-injective answer, and every atom-injective answer is a standard answer, for every
conjunctive regular path query and every graph database.

Source: Diego Figueira and Miguel Romero, "Conjunctive Regular Path Queries under Injective
Semantics", in Proceedings of the 42nd ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of
Database Systems (PODS 2023), ACM, 2023, pp. 231–240,
https://doi.org/10.1145/3584372.3588664, read as arXiv:2304.06232v1; Section 2.1,
Remark 2.1. -/
theorem_wanted eval_subset_of_semantics {A V Var : Type} [Finite V] (G : GraphDb A V)
    (Q : Crpq A Var) :
    eval Semantics.queryInjective G Q ⊆ eval Semantics.atomInjective G Q ∧
      eval Semantics.atomInjective G Q ⊆ eval Semantics.standard G Q

/-- **The hierarchy is strict.** Over an alphabet with three distinct letters, some conjunctive
regular path query and finite graph database have an atom-injective answer that is not
query-injective, and some have a standard answer that is not atom-injective; so neither
converse inclusion holds in general.

The three letters are the source's: its separating query is
`Q(x, y) = x -[(ab)*]-> y ∧ y -[c*]-> x`. Fewer letters suffice, but the source does not say
so.

Source: Diego Figueira and Miguel Romero, "Conjunctive Regular Path Queries under Injective
Semantics", in Proceedings of the 42nd ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of
Database Systems (PODS 2023), ACM, 2023, pp. 231–240,
https://doi.org/10.1145/3584372.3588664, read as arXiv:2304.06232v1; Section 2.1, Remark 2.1
with the separating graph databases of Example 2.1. -/
theorem_wanted exists_eval_ssubset {A : Type} (a b c : A) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    (∃ (V : Type) (_ : Finite V) (Var : Type) (_ : Finite Var) (G : GraphDb A V)
        (Q : Crpq A Var),
        ¬ eval Semantics.atomInjective G Q ⊆ eval Semantics.queryInjective G Q) ∧
      ∃ (V : Type) (_ : Finite V) (Var : Type) (_ : Finite Var) (G : GraphDb A V)
        (Q : Crpq A Var),
        ¬ eval Semantics.standard G Q ⊆ eval Semantics.atomInjective G Q

end WantedExt.ComputerScience.CrpqInjectiveSemanticsWanted
