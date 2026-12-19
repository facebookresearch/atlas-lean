/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
import MathlibExt.Combinatorics.SimpleGraph.SignedStructuralBalance
import Mathlib.Order.Setoid.Basic

/-!
# Seidel switching and two-graphs

Triangles record the parity of their three edges. The difference of two graphs with identical
triangle parities is a triangle-balanced signing, hence a cut. Conversely, from a two-graph one
can reconstruct a representative by isolating a chosen vertex and using the triples through it
to decide all remaining adjacencies.
-/

namespace SimpleGraph

open Finset

variable {V : Type*}

/-- **Seidel switch across a cut.** Switching a simple graph across a vertex subset $U$ reverses
adjacency between $U$ and its complement, without changing adjacency within either side.

Source: D. M. Duncan, T. R. Hoffman and J. P. Solazzo, *Numerical measures for two-graphs*,
[Definition 2.2, p. 2](https://arxiv.org/pdf/0810.3189v1#page=2), for finite graphs. Here the
vertex set and the switching subset may be infinite. -/
@[expose] public def seidelSwitch (G : SimpleGraph V) (U : Set V) : SimpleGraph V where
  Adj a b := G.Adj a b ↔ (a ∈ U ↔ b ∈ U)
  symm := ⟨fun _ _ h => (G.adj_comm ..).trans (h.trans iff_comm)⟩
  loopless := ⟨fun v h => G.loopless.irrefl v (h.mpr Iff.rfl)⟩

/-- **Odd triples of a graph.** These are its three-element vertex sets whose induced edge count
is odd, so a triple with either one or three edges is included.

Source: A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*,
[§10.2, pp. 148–149](https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf#page=148), for finite graphs;
only the triple itself needs to be finite here. -/
@[expose] public noncomputable def oddTriples (G : SimpleGraph V) : Set (Finset V) := by
  classical
  exact {s | s.card = 3 ∧ Odd (s.sym2.filter fun e => e ∈ G.edgeSet).card}

open Classical in
/-- **Two-graph on a labelled vertex set.** A family of unordered triples is a two-graph if
each four-element vertex set contains zero, two, or four of its triples.

Source: A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*,
[§10.2, p. 148](https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf#page=148), for a finite vertex set.
The definition here also applies to infinite vertex sets. -/
@[expose] public def IsTwoGraph (T : Set (Finset V)) : Prop :=
  (∀ s ∈ T, s.card = 3) ∧ ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    decide ({b,c,d} ∈ T) = ((decide ({a,b,c} ∈ T) ^^ decide ({a,b,d} ∈ T)) ^^
      decide ({a,c,d} ∈ T))

open Classical in
private noncomputable abbrev bit (G : SimpleGraph V) (a b : V) := decide (G.Adj a b)

open Classical in
private lemma triple (G : SimpleGraph V) {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    decide ({a,b,c} ∈ G.oddTriples) = ((bit G a b ^^ bit G a c) ^^ bit G b c) := by
  classical
  have pairs : (({a,b,c} : Finset V).sym2.filter fun e => e ∈ G.edgeSet) =
      ({s(a,b), s(a,c), s(b,c)} : Finset _).filter fun e => e ∈ G.edgeSet := by
    ext e; induction e using Sym2.ind with
    | _ i j =>
      simp only [mem_filter, mk_mem_sym2_iff, mem_edgeSet, mem_insert, mem_singleton, Sym2.eq_iff]
      grind
  have sz : ({a,b,c} : Finset V).card = 3 := card_eq_three.mpr ⟨a, b, c, ab, ac, bc, rfl⟩
  have m : {a,b,c} ∈ G.oddTriples ↔
      Odd (({s(a,b), s(a,c), s(b,c)} : Finset _).filter fun e => e ∈ G.edgeSet).card := by
    change (_ = 3 ∧ Odd _) ↔ _
    rw [pairs, sz]; simp
  rw [Bool.decide_congr m]
  by_cases x : G.Adj a b <;> by_cases y : G.Adj a c <;> by_cases z : G.Adj b c <;>
    simp [bit, filter_insert, filter_singleton, x, y, z, card_insert_of_notMem,
      ab, ac, bc, Ne.symm ab, Ne.symm bc, Nat.odd_iff]

private lemma triple_uniform {G : SimpleGraph V} {s : Finset V} (h : s ∈ G.oddTriples) :
    s.card = 3 := h.1

private lemma isTwoGraph_odd (G : SimpleGraph V) : IsTwoGraph G.oddTriples := by
  classical
  refine ⟨fun _ h => triple_uniform h, ?_⟩
  intro a b c d ab ac ad bc bd cd
  rw [triple G bc bd cd, triple G ab ac bc, triple G ab ad bd, triple G ac ad cd]
  simp [Bool.xor_left_comm]

open Classical in
private lemma switch_bit (G : SimpleGraph V) (U : Set V) (a b : V) :
    bit (G.seidelSwitch U) a b = (bit G a b ^^ (decide (a ∈ U) ^^ decide (b ∈ U))) := by
  by_cases h : G.Adj a b <;> by_cases x : a ∈ U <;> by_cases y : b ∈ U <;>
    simp [bit, seidelSwitch, h, x, y]

private lemma same_triples {G H : SimpleGraph V}
    (h : ∀ s, s.card = 3 → (s ∈ G.oddTriples ↔ s ∈ H.oddTriples)) :
    G.oddTriples = H.oddTriples := by
  ext s; by_cases hs : s.card = 3
  · exact h s hs
  · exact iff_of_false (mt triple_uniform hs) (mt triple_uniform hs)

private lemma switching_preserves (G : SimpleGraph V) (U : Set V) :
    (G.seidelSwitch U).oddTriples = G.oddTriples := by
  classical
  apply same_triples
  intro s hs; obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp hs
  apply decide_eq_decide.mp
  rw [triple _ ab ac bc, triple _ ab ac bc, switch_bit, switch_bit, switch_bit]
  simp [Bool.xor_comm, Bool.xor_left_comm]

/-- **Odd triples classify labelled switching classes.** Two simple graphs on the same vertex
set have exactly the same odd triples if and only if switching across a single cut turns one
into the other. Vertices are not relabelled.

Source: A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*,
[§10.2, pp. 148–149](https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf#page=148), for finite graphs.
The fixed-label statement here also allows infinite vertex sets. -/
public theorem oddTriples_eq_iff_seidelSwitch (G H : SimpleGraph V) :
    G.oddTriples = H.oddTriples ↔ ∃ U : Set V, G.seidelSwitch U = H := by
  classical
  constructor
  · intro eq
    let σ : TopEdgeLabeling V Bool := EdgeLabeling.mk (fun a b _ => bit G a b ^^ bit H a b) (by
      intro a b _; simp [bit, G.adj_comm b a, H.adj_comm b a])
    have balanced : σ.IsTriangleBalanced := by
      intro x y z xy xz yz
      change (((bit G x y ^^ bit H x y) ^^ (bit G x z ^^ bit H x z)) ^^
        (bit G y z ^^ bit H y z)) = false
      have same := congrArg (fun T : Set (Finset V) => decide ({x,y,z} ∈ T)) eq
      change decide ({x,y,z} ∈ G.oddTriples) = decide ({x,y,z} ∈ H.oddTriples) at same
      rw [triple G xy xz yz, triple H xy xz yz] at same
      calc _ = (((bit G x y ^^ bit G x z) ^^ bit G y z) ^^
          ((bit H x y ^^ bit H x z) ^^ bit H y z)) := by simp [Bool.xor_left_comm]
           _ = false := by rw [same]; simp
    obtain ⟨side, hs⟩ := (TopEdgeLabeling.isTriangleBalanced_iff_exists_isInducedBy σ).mp balanced
    refine ⟨{v | side v = true}, ?_⟩
    ext a b; by_cases he : a = b
    · subst b; simp
    · apply decide_eq_decide.mp
      change bit (G.seidelSwitch _) a b = bit H a b
      rw [switch_bit]; simp only [Set.mem_ofPred_eq, Bool.decide_eq_true]
      have diff : (bit G a b ^^ bit H a b) = (side a ^^ side b) := hs he
      rw [← diff]; simp
  · rintro ⟨U, rfl⟩; exact (switching_preserves G U).symm

open Classical in
private def rootGraph {T : Set (Finset V)} (h : IsTwoGraph T) (p : V) : SimpleGraph V where
  Adj a b := {p,a,b} ∈ T
  symm := ⟨fun a b hab => by rwa [show ({p,b,a} : Finset V) = {p,a,b} by ext; simp [or_comm]]⟩
  loopless := ⟨fun a ha => by
    have sz : ({p,a} : Finset V).card = 3 := h.1 _ (by simpa using ha)
    have := card_le_two (a := p) (b := a); omega⟩

private lemma root_isolated {T : Set (Finset V)} (h : IsTwoGraph T) (p : V) :
    (rootGraph h p).IsIsolated p := by
  classical
  intro v hv
  have sz := h.1 _ hv
  simp only [insert_idem] at sz
  have := card_le_two (a := p) (b := v); omega

private lemma rooted_triples {T : Set (Finset V)} (h : IsTwoGraph T) (p : V) :
    (rootGraph h p).oddTriples = T := by
  classical
  let G := rootGraph h p
  have hp := root_isolated h p
  have edge (a b : V) : bit G a b = decide ({p,a,b} ∈ T) := decide_eq_decide.mpr Iff.rfl
  have at_p (a : V) : bit G p a = false := decide_eq_false (hp a)
  have to_p (a : V) : bit G a p = false := decide_eq_false fun ha => hp a ha.symm
  ext s; by_cases hs : s.card = 3
  · obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp hs
    suffices hh : decide ({a,b,c} ∈ G.oddTriples) = decide ({a,b,c} ∈ T) from decide_eq_decide.mp hh
    rw [triple G ab ac bc]
    by_cases pa : p = a
    · subst a; simp only [at_p, Bool.false_xor, edge]
    by_cases pb : p = b
    · subst b; simp only [at_p, to_p, Bool.false_xor, Bool.xor_false, edge, insert_comm p a]
    by_cases pc : p = c
    · subst c
      have rot : ({p,a,b} : Finset V) = {a,b,p} := by ext; simp [or_comm, or_left_comm]
      simp only [to_p, Bool.xor_false, edge, rot]
    rw [edge, edge, edge, ← h.2 p a b c pa pb pc ab ac bc]
  · exact iff_of_false (mt triple_uniform hs) (mt (h.1 s) hs)

/-- **Rooted realization of a two-graph.** Given a two-graph and a specified vertex, exactly
one simple graph on the same labelled vertices has that odd-triple family and makes the
specified vertex isolated.

Source: A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*,
[§10.2, p. 149](https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf#page=149), for the rooted
construction on a finite vertex set. The construction here also applies to infinite sets. -/
public theorem IsTwoGraph.existsUnique_isolated_realization {T : Set (Finset V)}
    (h : IsTwoGraph T) (p : V) : ∃! G : SimpleGraph V, G.IsIsolated p ∧ G.oddTriples = T := by
  classical
  refine ⟨rootGraph h p, ⟨root_isolated h p, rooted_triples h p⟩, ?_⟩
  rintro H ⟨hp, eq⟩
  ext a b
  by_cases ab : a = b
  · subst b; simp
  by_cases pa : p = a
  · subst a; exact iff_of_false (hp b) (root_isolated h p b)
  by_cases pb : p = b
  · subst b; exact iff_of_false (fun ha => hp a ha.symm) (fun ha => root_isolated h p a ha.symm)
  apply decide_eq_decide.mp
  change bit H a b = decide ({p,a,b} ∈ T)
  rw [← eq, triple H pa pb ab]
  simp [bit, hp a, hp b]

/-- **Two-graphs are exactly odd-triple families.** A family of finite subsets of a labelled
vertex set consists of triples with even parity on every four-set if and only if it is the
odd-triple family of a simple graph on those vertices.

Source: A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*,
[§10.2, pp. 148–149](https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf#page=148), where the vertex
set is finite. The same equivalence here includes arbitrary vertex sets. -/
public theorem isTwoGraph_iff_exists_oddTriples (T : Set (Finset V)) :
    IsTwoGraph T ↔ ∃ G : SimpleGraph V, G.oddTriples = T := by
  classical
  constructor
  · intro h
    rcases isEmpty_or_nonempty V with hv | hv
    · refine ⟨⊥, ?_⟩
      ext s
      have zero : s.card = 0 := card_eq_zero.mpr (eq_empty_of_isEmpty s)
      exact iff_of_false (fun hs => by have := triple_uniform hs; omega)
        (fun hs => by have := h.1 s hs; omega)
    · obtain ⟨p⟩ := hv
      obtain ⟨G, ⟨_, eq⟩, _⟩ := h.existsUnique_isolated_realization p
      exact ⟨G, eq⟩
  · rintro ⟨G,rfl⟩; exact isTwoGraph_odd G

/-- **Labelled Seidel switching classes.** Two graphs on the same vertices represent the same
class if switching across a cut takes one graph to the other. No permutation of the vertices
is part of the relation.

Source: D. M. Duncan, T. R. Hoffman and J. P. Solazzo, *Numerical measures for two-graphs*,
[§2, between Definitions 2.2 and 2.3, p. 2](https://arxiv.org/pdf/0810.3189v1#page=2), for finite
labelled switching classes. The relation here also applies to infinite vertex sets. -/
@[expose] public def seidelSwitchingSetoid (V : Type*) : Setoid (SimpleGraph V) where
  r G H := ∃ U : Set V, G.seidelSwitch U = H
  iseqv := by
    simp_rw [← oddTriples_eq_iff_seidelSwitch]
    exact (Setoid.ker (oddTriples (V := V))).iseqv

/-- **Seidel correspondence between switching classes and two-graphs.** On a fixed vertex set,
assigning to each labelled switching class its odd-triple family gives a bijection onto all
two-graphs on those vertices. This is a correspondence before taking graph isomorphism classes.

Source: A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*,
[§10.2, pp. 148–149](https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf#page=148), for finite graphs;
the fixed-label correspondence here does not require finiteness. -/
@[expose] public noncomputable def seidelTwoGraphEquiv (V : Type*) :
    Quotient (seidelSwitchingSetoid V) ≃ {T : Set (Finset V) // IsTwoGraph T} := by
  let f (G : SimpleGraph V) : {T : Set (Finset V) // IsTwoGraph T} :=
    ⟨G.oddTriples, (isTwoGraph_iff_exists_oddTriples _).mpr ⟨G, rfl⟩⟩
  refine (Quotient.congrRight (r' := Setoid.ker f) ?_).trans
    (Setoid.quotientKerEquivOfSurjective f ?_)
  · intro G H
    change (∃ U, G.seidelSwitch U = H) ↔ f G = f H
    rw [← oddTriples_eq_iff_seidelSwitch, Subtype.ext_iff]
  · rintro ⟨T, h⟩
    obtain ⟨G, eq⟩ := (isTwoGraph_iff_exists_oddTriples T).mp h
    exact ⟨G, Subtype.ext eq⟩

end SimpleGraph
