/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.ConjunctiveQueryCores
public import CSLibExt.Databases.TgdEgdChase
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Polynomial chase length and data exchange under weak acyclicity

The chase uses `Term.var` for variables in rules and for labelled nulls in instances.
`FinChaseData.length` counts only nonfailing steps, so a failure adds one to the length.
-/

namespace Cslib.Databases.TgdEgdChase

open Cslib.Databases.ConjunctiveQueries.WithConstants (Schema Term)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)

/-- **Weakly acyclic dependencies have polynomially bounded chase.** Fix a finite relational
schema with positive arities and finite sets of constant-free tuple-generating dependencies
(tgds) and equality-generating dependencies (egds) over it. A position is a relation and a
column. For each tgd and each variable shared by body and head, draw edges from each of its
body positions to each of its head positions, and special edges from the same body positions
to each position of an existential variable in the head. Suppose no cycle uses a special edge.

No restricted chase sequence is infinite. One polynomial in the number of distinct input
values (constants and labelled nulls) bounds all finite sequences, including prefixes and
sequences ending with a failure step.

Now use this schema and these rules as the target, fixing also a disjoint finite source schema
of positive arities and finitely many constant-free source-to-target tgds. For any finite
source instance of constants, a universal solution exists exactly when no chase from that
instance with empty target fails. A solution is a finite target instance satisfying the target
rules and, together with the source, the source-to-target rules. It is universal if it maps
homomorphically to every solution, fixing constants.

A polynomial-time function decides solution existence and returns a universal solution on
success. Here its inputs are lists of relation names paired with rows of constants; duplicates
are ignored. The output pairs a success bit with a fact list whose entries tag nulls by true
and constants by false. Ill-typed lists and insoluble inputs give false and an empty list.
The encoding uses binary naturals, self-delimiting list elements and first components of
pairs, and the deterministic multi-stack machine of `IsPolyTime`.

Source: [R. Fagin, Ph. G. Kolaitis, R. J. Miller and L. Popa, *Data exchange: semantics and
query answering*, Theoretical Computer Science 336 (2005) (§2, pp. 95–98, Definitions 2.1,
2.3 and 2.4; Definitions 3.1 and 3.2, Theorem 3.3, Definition 3.7, Theorem 3.9 and Corollary
3.10, pp. 100–107)][fagin2005dataexchange]. The proof of Theorem 3.9 leaves the egd case to
the reader. The machine, encoding and rejection convention are choices of this formulation. -/
public theorem_wanted weaklyAcyclic_chase (T : Schema) (tgds : Set TGD) (egds : Set EGD) :
    let typed (R : Schema) (atoms : List Atom) :=
      ∀ a ∈ atoms, a.1 ∈ R.rels ∧ a.2.length = R.arity a.1 ∧ ∀ t ∈ a.2, t.isVar
    let over (R : Schema) (K : ChaseDB) :=
      ∀ r, ∀ row ∈ K r, r ∈ R.rels ∧ row.length = R.arity r
    let atPos (atoms : List Atom) (x : ℕ) (p : ℕ × ℕ) :=
      ∃ row : List Term, (p.1, row) ∈ atoms ∧ row[p.2]? = some (.var x)
    let ordinary (p q : ℕ × ℕ) :=
      ∃ d ∈ tgds, ∃ x, atPos d.body x p ∧ atPos d.head x q
    let special (p q : ℕ × ℕ) :=
      ∃ d ∈ tgds, (∃ x ∈ atomVars d.head, atPos d.body x p) ∧ ∃ y ∈ d.exVars, atPos d.head y q
    let edge (p q : ℕ × ℕ) := ordinary p q ∨ special p q
    (∀ r ∈ T.rels, 0 < T.arity r) → tgds.Finite → egds.Finite →
    (∀ d ∈ tgds, typed T d.body ∧ typed T d.head) → (∀ e ∈ egds, typed T e.body) →
    (∀ p q, special p q → ¬ Relation.ReflTransGen edge q p) →
    (∃ P : Polynomial ℕ, ∀ K : ChaseDB, over T K →
      let C := (chase tgds egds).val
      let values := T.rels.biUnion fun r => (K r).biUnion List.toFinset
      (∀ s, C.finSeq K s → s.length + (if s.outcome.isNone then 1 else 0) ≤ P.eval values.card) ∧
      ¬ ∃ s, C.infSeq K s) ∧
    ∀ (S : Schema) (st : Set TGD), Disjoint S.rels T.rels → (∀ r ∈ S.rels, 0 < S.arity r) →
      st.Finite → (∀ d ∈ st, typed S d.body ∧ typed T d.head) →
      let C := (chase (st ∪ tgds) egds).val
      let solution (I J : ChaseDB) := over T J ∧
        (∀ d ∈ st, C.satTGD d (fun r => I r ∪ J r)) ∧
        (∀ d ∈ tgds, C.satTGD d J) ∧ ∀ e ∈ egds, C.satEGD e J
      let universal (I J : ChaseDB) := solution I J ∧
        ∀ J', solution I J' → ∃ h : Match, ∀ r, ∀ row ∈ J r, row.map (Term.subst h) ∈ J' r
      (∀ I, over S I → (∀ n, ¬ occurs (.var n) I) →
        ((∃ J, universal I J) ↔ ¬ ∃ s, C.finSeq I s ∧ s.outcome = none)) ∧
      ∃ solve : List (ℕ × List ℕ) → Bool × List (ℕ × List (Bool × ℕ)),
        IsPolyTime solve ∧ ∀ input,
          let I := addFacts (fun _ => ∅) (input.map fun a => (a.1, a.2.map Term.const))
          let output := solve input
          let value (x : Bool × ℕ) := if x.1 then Term.var x.2 else Term.const x.2
          let J := addFacts (fun _ => ∅) (output.2.map fun a => (a.1, a.2.map value))
          (output.1 = true ↔ over S I ∧ ∃ K, solution I K) ∧
          (output.1 = true → universal I J) ∧ (output.1 = false → output.2 = [])

end Cslib.Databases.TgdEgdChase
