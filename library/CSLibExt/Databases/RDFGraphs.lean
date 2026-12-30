/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.Datalog.Fixpoint
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.EquivFin

/-!
# RDF graphs

The type of a triple enforces the restrictions on the subject and predicate. The three
vocabularies of an RDF graph are infinite, but any one graph uses only finitely many terms.
We characterize the sets of triples of terms that represent graphs and compare membership
with membership in a finite set of binary Datalog facts.
-/

@[expose] public section

namespace Cslib.Databases.RDF

/-- RDF terms form the disjoint union of IRIs, blank nodes, and literals. The tags distinguish
the three kinds even when their underlying types coincide.

Source: [Xiaowang Zhang, Jan Van den Bussche and François Picalausa, *On the Satisfiability
Problem for SPARQL Patterns* (§2.1, p. 405)][zhang2016sparql] (not read; unverified). -/
inductive Term (I B L : Type*) where
  /-- An internationalized resource identifier. -/
  | iri (i : I)
  /-- A blank node. -/
  | blank (b : B)
  /-- A literal. -/
  | literal (l : L)
  deriving DecidableEq

/-- A subject (IRI or blank node), a predicate (IRI), and an object (any RDF term), in order.

Source: [Xiaowang Zhang, Jan Van den Bussche and François Picalausa, *On the Satisfiability
Problem for SPARQL Patterns* (§2.1, p. 405)][zhang2016sparql] (not read; unverified). -/
abbrev Triple (I B L : Type*) := (I ⊕ B) × I × Term I B L

/-- **RDF graphs.** For infinite types of IRIs, blank nodes, and literals, a graph is a finite
set of triples. The subject is an IRI or a blank node, the predicate is an IRI, and the object
is any RDF term. The empty graph is allowed.

Source: [Xiaowang Zhang, Jan Van den Bussche and François Picalausa, *On the Satisfiability
Problem for SPARQL Patterns* (§2.1, p. 405)][zhang2016sparql] (not read; unverified). -/
abbrev Graph (I B L : Type*) [_iris : Infinite I] [_blanks : Infinite B]
    [_literals : Infinite L] := Finset (Triple I B L)

variable {I B L : Type*}

/-- Embed triples into triples of RDF terms by tagging subjects and predicates and leaving
objects unchanged. -/
def Triple.toTerms : Triple I B L ↪ Term I B L × Term I B L × Term I B L where
  toFun t := (t.1.elim Term.iri Term.blank, .iri t.2.1, t.2.2)
  inj' := by
    rintro ⟨i | b, p, o⟩ ⟨j | c, q, u⟩ <;> simp

/-- An RDF term is a constant if it is an IRI or a literal. A blank node is never a constant.

Source: [Xiaowang Zhang, Jan Van den Bussche and François Picalausa, *On the Satisfiability
Problem for SPARQL Patterns* (§2.1, p. 405)][zhang2016sparql] (not read; unverified). -/
def Term.IsConstant : Term I B L → Prop
  | .blank _ => False
  | _ => True

/-- Constants form the union of the IRI and literal constructor images. -/
theorem Term.isConstant_iff (t : Term I B L) :
    t.IsConstant ↔ (∃ i, t = .iri i) ∨ ∃ l, t = .literal l := by
  cases t <;> simp [IsConstant]

/-- A triple of terms represents an RDF triple exactly when its subject is not a literal
and its predicate is an IRI. The object is unrestricted. -/
theorem Triple.mem_range_toTerms_iff (s p o : Term I B L) :
    (s, p, o) ∈ Set.range toTerms ↔ (∀ l, s ≠ .literal l) ∧ ∃ i, p = .iri i := by
  constructor
  · rintro ⟨⟨i | b, j, u⟩, e⟩ <;> cases e <;> simp
  · rintro ⟨hs, i, rfl⟩
    cases s with
    | iri a => exact ⟨(.inl a, i, o), rfl⟩
    | blank b => exact ⟨(.inr b, i, o), rfl⟩
    | literal l => exact (hs l rfl).elim

variable [Infinite I] [Infinite B] [Infinite L]

/-- Over infinite vocabularies of IRIs, blank nodes, and literals, a set of triples of terms
represents a unique RDF graph exactly when the set is finite, no subject is a literal, and
every predicate is an IRI. -/
theorem existsUnique_graph_iff (S : Set (Term I B L × Term I B L × Term I B L)) :
    (∃! G : Graph I B L, ↑(G.map Triple.toTerms) = S) ↔
      S.Finite ∧ ∀ t ∈ S, (∀ l, t.1 ≠ .literal l) ∧ ∃ i, t.2.1 = .iri i := by
  constructor
  · rintro ⟨G, rfl, _⟩
    refine ⟨Finset.finite_toSet _, fun t ht => ?_⟩
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ht
    exact (Triple.mem_range_toTerms_iff _ _ _).mp ⟨x, rfl⟩
  · rintro ⟨hS, valid⟩
    have cover : S ⊆ Set.range Triple.toTerms :=
      fun t ht => (Triple.mem_range_toTerms_iff _ _ _).mpr (valid t ht)
    have eq : ↑((hS.preimage_embedding Triple.toTerms).toFinset.map Triple.toTerms) = S := by
      rw [Finset.coe_map, Set.Finite.coe_toFinset, Set.image_preimage_eq_of_subset cover]
    exact ⟨_, eq, fun _ h => Finset.map_injective _ (Finset.coe_inj.mp (h.trans eq.symm))⟩

/-- Every RDF graph over infinite vocabularies admits a coding of its terms by natural
numbers that preserves its size and reflects membership for all triples of terms. The
Datalog fact for a triple uses the predicate as the relation name and the subject and
object as its two arguments. -/
theorem Graph.exists_datalog_facts (G : Graph I B L) :
    ∃ code : Term I B L → ℕ,
      let facts : Finset Datalog.Fact :=
        (G.map Triple.toTerms).image fun t => (code t.2.1, [code t.1, code t.2.2])
      facts.card = G.card ∧ ∀ s p o,
        (code p, [code s, code o]) ∈ facts ↔ (s, p, o) ∈ G.map Triple.toTerms := by
  classical
  let A := G.map Triple.toTerms
  let terms := A.biUnion fun x => {x.1, x.2.1, x.2.2}
  -- Code zero is reserved for terms outside this finite graph.
  let code (t : Term I B L) := if h : t ∈ terms then (terms.equivFin ⟨t, h⟩).val + 1 else 0
  have recover {x y} (hx : x ∈ terms) (e : code x = code y) : x = y := by
    by_cases hy : y ∈ terms
    · simpa [code, hx, hy, Fin.val_inj] using e
    · simp [code, hx, hy] at e
  let fact (x : Term I B L × Term I B L × Term I B L) : Datalog.Fact :=
    (code x.2.1, [code x.1, code x.2.2])
  have unique {x y} (hx : x ∈ A) (eq : fact x = fact y) : x = y := by
    have mem {z} (hz : z ∈ ({x.1, x.2.1, x.2.2} : Finset _)) : z ∈ terms :=
      Finset.mem_biUnion.mpr ⟨x, hx, hz⟩
    simp only [fact, Prod.mk.injEq, List.cons.injEq, and_true] at eq
    exact Prod.ext (recover (mem (by simp)) eq.2.1)
      (Prod.ext (recover (mem (by simp)) eq.1) (recover (mem (by simp)) eq.2.2))
  refine ⟨code, ?_, ?_⟩
  · have inj : Set.InjOn fact A := fun _ hx _ _ => unique hx
    exact (Finset.card_image_iff.mpr inj).trans (Finset.card_map _)
  · intro s p o
    change fact (s, p, o) ∈ A.image fact ↔ (s, p, o) ∈ A
    refine ⟨fun h => ?_, Finset.mem_image_of_mem fact⟩
    obtain ⟨x, hx, eq⟩ := Finset.mem_image.mp h
    exact unique hx eq ▸ hx

end Cslib.Databases.RDF
