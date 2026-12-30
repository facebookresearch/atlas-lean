/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.PathwidthDefs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import CSLibExt.Complexity.NPComplete.PathwidthBipartiteMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Pathwidth of bipartite distance-hereditary graphs belongs to NP

`pathwidthBipartiteDistanceHereditary_mem_NP` extends the bipartite pathwidth verifier
with a check for distance heredity. For each pair of vertices at distance two, the
certificate gives a set separating them after deletion of their common neighbors.
These cuts exist exactly when every connected induced subgraph preserves distances.
Restricting the sets to edge endpoints keeps the certificate polynomial in the input length.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthBipartiteDistanceHereditary

open PathwidthChordalGraphs (PathwidthChordalGraphsInstance Graph IsPathDecomposition
  PathwidthChordalGraphsFeasible)

/-- `G` is distance-hereditary: every connected induced subgraph preserves distances. -/
def IsDistanceHereditary {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, (G.induce S).Connected → ∀ u v : S, (G.induce S).dist u v = G.dist u v

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), the graph is bipartite
and distance-hereditary, and `0 < K`. -/
def WellFormed (i : PathwidthChordalGraphsInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    (Graph i).IsBipartite ∧ IsDistanceHereditary (Graph i) ∧ 0 < i.2.2

open Classical in
/-- PATHWIDTH OF BIPARTITE DISTANCE-HEREDITARY GRAPHS as a decision problem over bitstrings. -/
noncomputable def pathwidthBipartiteDistanceHereditaryDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PathwidthChordalGraphsInstance) x with
  | some i => decide (WellFormed i ∧ PathwidthChordalGraphsFeasible i)
  | none => false

open SimpleGraph
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

section Geometry

variable {V : Type} {G : SimpleGraph V}

-- An alternative route between the ends of a shortest two-edge walk
-- must visit a common neighbor.
private def Crosses (G : SimpleGraph V) : Prop :=
  ∀ a b c, G.Adj a b → G.Adj b c → a ≠ c → ¬G.Adj a c →
    ∀ p : G.Walk a c, ∃ z ∈ p.support, G.Adj a z ∧ G.Adj z c

private theorem crosses_of_dist (hd : IsDistanceHereditary G) : Crosses G := by
  intro a b c hab hbc hac hn p
  let S : Set V := {z | z ∈ p.support}
  let u : S := ⟨a, p.start_mem_support⟩
  let v : S := ⟨c, p.end_mem_support⟩
  have conn : (G.induce S).Connected := p.connected_induce_support
  obtain ⟨q, hq⟩ := conn.exists_walk_length_eq_dist u v
  have hl : q.length ≤ 2 := by
    rw [hq, hd S conn]
    exact dist_le (.cons hab (.cons hbc .nil))
  have huv : u ≠ v := fun e => hac (congrArg Subtype.val e)
  have hna : ¬(G.induce S).Adj u v := hn
  suffices ∀ x y : S, ∀ r : (G.induce S).Walk x y, r.length ≤ 2 → x ≠ y →
      ¬(G.induce S).Adj x y → ∃ z : S, G.Adj x z ∧ G.Adj z y by
    obtain ⟨z, hz⟩ := this u v q hl huv hna
    exact ⟨z, z.property, hz⟩
  intro x y r h ne na
  cases r with
  | nil => exact (ne rfl).elim
  | cons hx r =>
    cases r with
    | nil => exact (na hx).elim
    | cons hy r =>
      cases r with
      | nil => exact ⟨_, hx, hy⟩
      | cons => simp [Walk.length_cons] at h

-- A shortest ambient walk can be rerouted one step at a time inside S.
private theorem dist_of_crosses (hc : Crosses G) : IsDistanceHereditary G := by
  intro S conn u v
  have lift : ∀ x y : S, G.dist x y ≤ (G.induce S).dist x y := by
    intro x y
    obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist x y
    exact (dist_le (p.map (Embedding.induce S).toHom)).trans (by rw [Walk.length_map, hp])
  refine le_antisymm ?_ (lift u v)
  suffices ∀ d : ℕ, ∀ x y : V, ∀ (hx : x ∈ S) (hy : y ∈ S), G.dist x y = d →
      (G.induce S).dist ⟨x, hx⟩ ⟨y, hy⟩ ≤ d from this _ _ _ u.2 v.2 rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro x y hx hy hd
    obtain ⟨r⟩ := conn.preconnected ⟨x, hx⟩ ⟨y, hy⟩
    let w : G.Walk x y := r.map (Embedding.induce S).toHom
    obtain ⟨p, hp⟩ := w.reachable.exists_walk_length_eq_dist
    cases p with
    | nil => simp
    | cons hxb p =>
      cases p with
      | nil =>
        rw [dist_eq_one_iff_adj.mpr (show (G.induce S).Adj ⟨x, hx⟩ ⟨_, hy⟩ from hxb)]
        simp only [Walk.length_cons, Walk.length_nil] at hp
        omega
      | @cons _ c y hbc t =>
        simp only [Walk.length_cons] at hp
        have hxc : x ≠ c := by
          rintro rfl
          have := dist_le t
          omega
        have hna : ¬G.Adj x c := by
          intro e
          have := dist_le (Walk.cons e t)
          simp only [Walk.length_cons] at this
          omega
        obtain ⟨z, hz, hxz, hzc⟩ := hc _ _ _ hxb hbc hxc hna (w.append t.reverse)
        have hzs : z ∈ S := by
          rcases (Walk.mem_support_append_iff ..).mp hz with hz | hz
          · change z ∈ (r.map (Embedding.induce S).toHom).support at hz
            rw [Walk.support_map] at hz
            obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
            exact a.property
          · rw [Walk.support_reverse, List.mem_reverse] at hz
            classical
            have he := dist_le (Walk.cons hxz (t.dropUntil z hz))
            have := t.length_dropUntil_le_length hz
            simp only [Walk.length_cons] at he
            omega
        have hzy := dist_le (Walk.cons hzc t)
        simp only [Walk.length_cons] at hzy
        have hz' := ih _ (by omega) z y hzs hy rfl
        have ht := conn.dist_triangle (u := ⟨x, hx⟩) (v := ⟨z, hzs⟩) (w := ⟨y, hy⟩)
        rw [dist_eq_one_iff_adj.mpr (show (G.induce S).Adj ⟨x, hx⟩ ⟨z, hzs⟩ from hxz)] at ht
        omega

end Geometry

private abbrev Edges := List (ℕ × ℕ)
private abbrev Cuts := List (List ℕ)

private def vertices (E : Edges) := E.map Prod.fst ++ E.map Prod.snd

private def Link (E : Edges) (u v : ℕ) : Prop :=
  ¬u = v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)

private def Boundary (E : Edges) (a c : ℕ) (s : List ℕ) : Prop :=
  a ∈ s ∧ ¬c ∈ s ∧ ∀ u ∈ vertices E, ∀ v ∈ vertices E,
    u ∈ s → Link E u v → v ∈ s ∨ (Link E a v ∧ Link E v c)

private def Valid (E : Edges) (ss : Cuts) : Prop :=
  ∀ a ∈ vertices E, ∀ c ∈ vertices E, ∀ b ∈ vertices E,
    Link E a b → Link E b c → ¬a = c → ¬Link E a c → ∃ s ∈ ss, Boundary E a c s

section Certificates

variable {i : PathwidthChordalGraphsInstance}

private theorem link_iff {u v : Fin i.1} :
    Link i.2.1 u v ↔ (Graph i).Adj u v := by
  change (¬u.val = v.val) ∧ _ ↔ u ≠ v ∧ _
  rw [Fin.val_inj]

private theorem both_mem {E : Edges} {u v : ℕ} (h : Link E u v) :
    u ∈ vertices E ∧ v ∈ vertices E := by
  have step : ∀ x y, (x, y) ∈ E → x ∈ vertices E ∧ y ∈ vertices E := by
    intro x y he
    exact ⟨List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) he),
      List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) he)⟩
  exact h.2.elim (step u v) (fun h' => (step v u h').symm)

private theorem valid_sound {ss : Cuts} (ok : Valid i.2.1 ss) :
    IsDistanceHereditary (Graph i) := by
  apply dist_of_crosses
  intro a b c hab hbc ne na p
  have ab := link_iff.mpr hab
  have bc := link_iff.mpr hbc
  obtain ⟨s, _, ha, hn, hs⟩ := ok a (both_mem ab).1 c (both_mem bc).2 b (both_mem ab).2
    ab bc (fun e => ne (Fin.ext e)) (fun h => na (link_iff.mp h))
  suffices ∀ x y : Fin i.1, ∀ q : (Graph i).Walk x y, x.val ∈ s → y.val ∉ s →
      ∃ z ∈ q.support, (Graph i).Adj a z ∧ (Graph i).Adj z c from this _ _ p ha hn
  intro x y q
  induction q with
  | nil => exact fun h h' => (h' h).elim
  | @cons u v w e q ih =>
    intro hu hw
    have l := link_iff.mpr e
    rcases hs u (both_mem l).1 v (both_mem l).2 hu l with hv | ⟨hav, hvc⟩
    · obtain ⟨z, hz, h⟩ := ih hv hw
      exact ⟨z, by simp [hz], h⟩
    · exact ⟨v, by simp, link_iff.mp hav, link_iff.mp hvc⟩

private theorem in_range (hw : PathwidthBipartite.WellFormed i) (x : ℕ)
    (hx : x ∈ vertices i.2.1) : x < i.1 := by
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact (hw.1.2 e he).1
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact (hw.1.2 e he).2.1

-- Take the component of a in the graph avoiding all common neighbors of a and c.
private theorem valid_complete (hw : PathwidthBipartite.WellFormed i)
    (hd : IsDistanceHereditary (Graph i)) :
    ∃ ss : Cuts, Valid i.2.1 ss ∧ ss.length = (vertices i.2.1).length ^ 2 ∧
      ∀ s ∈ ss, s.Sublist (vertices i.2.1) := by
  classical
  let vs := vertices i.2.1
  let region (a c x : ℕ) : Prop := ∃ u v : Fin i.1, u.val = x ∧ v.val = a ∧
    ∃ p : (Graph i).Walk u v, ∀ z ∈ p.support, ¬(Link i.2.1 a z ∧ Link i.2.1 z c)
  let side (k : ℕ × ℕ) := vs.filter fun x => decide (region k.1 k.2 x)
  refine ⟨(vs.product vs).map side, ?_, ?_, ?_⟩
  · intro a ha c hc b hb ab bc ne na
    let A : Fin i.1 := ⟨a, in_range hw a ha⟩
    let B : Fin i.1 := ⟨b, in_range hw b hb⟩
    let C : Fin i.1 := ⟨c, in_range hw c hc⟩
    refine ⟨side (a, c), List.mem_map_of_mem (List.mem_product.mpr ⟨ha, hc⟩), ?_⟩
    simp only [Boundary, side, List.mem_filter, decide_eq_true_eq]
    refine ⟨⟨ha, A, A, rfl, rfl, .nil, ?_⟩, ?_, ?_⟩
    · intro z hz h
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact h.1.1 (congrArg Fin.val hz.symm)
    · rintro ⟨_, u, v, hu, hv, p, hp⟩
      have eu : u = C := Fin.ext hu
      have ev : v = A := Fin.ext hv
      subst u v
      obtain ⟨z, hz, hz₁, hz₂⟩ := crosses_of_dist hd A B C (link_iff.mp ab)
        (link_iff.mp bc) (fun h => ne (congrArg Fin.val h)) (fun h => na (link_iff.mpr h))
        p.reverse
      exact hp z (by simpa using hz) ⟨link_iff.mpr hz₁, link_iff.mpr hz₂⟩
    · rintro x _ y hy ⟨_, u, v, rfl, hv, p, hp⟩ hxy
      by_cases h : Link i.2.1 a y ∧ Link i.2.1 y c
      · exact .inr h
      let Y : Fin i.1 := ⟨y, in_range hw y hy⟩
      have e : (Graph i).Adj u Y := link_iff.mp hxy
      refine .inl ⟨hy, Y, v, rfl, hv, .cons e.symm p, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h
      · exact hp z hz
  · rw [List.length_map, pow_two]
    exact List.length_product ..
  · intro s hs
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs
    exact List.filter_sublist

end Certificates

section Computation

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

-- Closure under bounded quantification lets us verify cuts with the same
-- predicates used in the graph argument.
open scoped Classical in
private def Testable (P : α → Prop) : Prop := PolyRaw fun x => decide (P x)

variable {P Q : α → Prop}

private theorem negTest (h : Testable P) : Testable fun x => ¬P x := by
  classical
  unfold Testable at *
  exact (PolyRaw.boolOp (fun b _ => !b) h h).congr fun x => by simp

private theorem andTest (h : Testable P) (k : Testable Q) :
    Testable fun x => P x ∧ Q x := by
  classical
  unfold Testable at *
  exact (PolyRaw.boolOp Bool.and h k).congr fun x => by rw [Bool.eq_iff_iff]; simp

private theorem orTest (h : Testable P) (k : Testable Q) :
    Testable fun x => P x ∨ Q x := by
  classical
  unfold Testable at *
  exact (PolyRaw.boolOp Bool.or h k).congr fun x => by rw [Bool.eq_iff_iff]; simp

private theorem impTest (h : Testable P) (k : Testable Q) :
    Testable fun x => P x → Q x := by
  simp_rw [imp_iff_not_or]
  exact orTest (negTest h) k

private theorem eqTest {u v : α → ℕ} (hu : PolyRaw u) (hv : PolyRaw v) :
    Testable fun x => u x = v x := by
  unfold Testable
  exact ((hu.pair hv).comp PolyRaw.natEq).congr fun x => by rw [Bool.eq_iff_iff]; simp

private theorem someTest {L : α → List β} {R : α → β → Prop} (hl : PolyRaw L)
    (hr : Testable fun p : α × β => R p.1 p.2) :
    Testable fun x => ∃ y ∈ L x, R x y := by
  classical
  unfold Testable at *
  let f (x : α) (y : β) := if decide (R x y) then [true] else []
  have hf : PolyRaw (fun p : α × β => f p.1 p.2) :=
    hr.ite (PolyRaw.const [true]) PolyRaw.nil
  have ht := (hl.listFlatMap (f := f) hf).comp PolyRaw.length
  refine (((PolyRaw.const 0).pair ht).comp PolyRaw.natLt).congr fun x => ?_
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.length_pos_iff]
  constructor
  · intro h
    by_contra! hn
    apply h
    simpa [List.flatMap_eq_nil_iff, f] using hn
  · rintro ⟨y, hy, h⟩ he
    have hy' : true ∈ (L x).flatMap (f x) :=
      List.mem_flatMap.mpr ⟨y, hy, by simp [f, h]⟩
    simp [he] at hy'

private theorem everyTest {L : α → List β} {R : α → β → Prop} (hl : PolyRaw L)
    (hr : Testable fun p : α × β => R p.1 p.2) :
    Testable fun x => ∀ y ∈ L x, R x y := by
  simpa using negTest (someTest (R := fun x y => ¬R x y) hl (negTest hr))

private theorem memberTest {u : α → ℕ} {s : α → List ℕ} (hu : PolyRaw u) (hs : PolyRaw s) :
    Testable fun x => u x ∈ s x := by
  simpa using someTest (R := fun x y => u x = y) hs
    (eqTest (PolyRaw.fst.comp hu) PolyRaw.snd)

private theorem pairTest {u v : α → ℕ} {e : α → Edges} (he : PolyRaw e)
    (hu : PolyRaw u) (hv : PolyRaw v) : Testable fun x => (u x, v x) ∈ e x := by
  have h := someTest (R := fun x p => u x = p.1 ∧ v x = p.2) he
    (andTest (eqTest (PolyRaw.fst.comp hu) (PolyRaw.snd.comp PolyRaw.fst))
      (eqTest (PolyRaw.fst.comp hv) (PolyRaw.snd.comp PolyRaw.snd)))
  simpa [Prod.exists] using h

private theorem linkTest {u v : α → ℕ} {e : α → Edges} (he : PolyRaw e)
    (hu : PolyRaw u) (hv : PolyRaw v) : Testable fun x => Link (e x) (u x) (v x) :=
  andTest (negTest (eqTest hu hv)) (orTest (pairTest he hu hv) (pairTest he hv hu))

private theorem vertexMap {e : α → Edges} (he : PolyRaw e) :
    PolyRaw fun x => vertices (e x) :=
  (he.listMap (f := fun _ => (Prod.fst : ℕ × ℕ → ℕ)) (PolyRaw.snd.comp PolyRaw.fst)).append
    (he.listMap (f := fun _ => (Prod.snd : ℕ × ℕ → ℕ)) (PolyRaw.snd.comp PolyRaw.snd))

private theorem boundaryTest {e : α → Edges} {a c : α → ℕ} {s : α → List ℕ}
    (he : PolyRaw e) (ha : PolyRaw a) (hc : PolyRaw c) (hs : PolyRaw s) :
    Testable fun x => Boundary (e x) (a x) (c x) (s x) := by
  unfold Boundary
  refine andTest (memberTest ha hs) (andTest (negTest (memberTest hc hs)) ?_)
  refine everyTest (vertexMap he) ?_
  refine everyTest (vertexMap (PolyRaw.fst.comp he)) ?_
  have base : PolyRaw fun p : (α × ℕ) × ℕ => p.1.1 := PolyRaw.fst.comp PolyRaw.fst
  have u : PolyRaw fun p : (α × ℕ) × ℕ => p.1.2 := PolyRaw.fst.comp PolyRaw.snd
  have v : PolyRaw fun p : (α × ℕ) × ℕ => p.2 := PolyRaw.snd
  exact impTest (memberTest u (base.comp hs)) (impTest (linkTest (base.comp he) u v)
    (orTest (memberTest v (base.comp hs)) (andTest (linkTest (base.comp he) (base.comp ha) v)
      (linkTest (base.comp he) v (base.comp hc)))))

private theorem validTest : Testable fun p : Edges × Cuts => Valid p.1 p.2 := by
  unfold Valid
  refine everyTest (vertexMap PolyRaw.fst) ?_
  refine everyTest (vertexMap (PolyRaw.fst.comp PolyRaw.fst)) ?_
  refine everyTest (vertexMap (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst))) ?_
  let D := (((Edges × Cuts) × ℕ) × ℕ) × ℕ
  have base : PolyRaw fun p : D => p.1.1.1 := PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst)
  have a : PolyRaw fun p : D => p.1.1.2 := PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.snd)
  have c : PolyRaw fun p : D => p.1.2 := PolyRaw.fst.comp PolyRaw.snd
  have b : PolyRaw fun p : D => p.2 := PolyRaw.snd
  have e := base.comp PolyRaw.fst
  refine impTest (linkTest e a b) (impTest (linkTest e b c) (impTest (negTest (eqTest a c))
    (impTest (negTest (linkTest e a c)) ?_)))
  refine someTest (base.comp PolyRaw.snd) ?_
  exact boundaryTest (PolyRaw.fst.comp e) (PolyRaw.fst.comp a) (PolyRaw.fst.comp c) PolyRaw.snd

end Computation

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polySize polyLengthLe)
open Polynomial (C X)

-- Each of at most (2L)² cuts contains at most 2L vertex labels of at most L + 1 bits.
-- The two levels of list encoding each frame their entries.
private noncomputable def cutBound : Polynomial ℕ :=
  (C 2 * X) ^ 2 * (C 2 * (C 2 * X * (C 2 * (X + 1) + 1)) + 1)

private theorem cuts_length_le {x : Bits} {i : PathwidthChordalGraphsInstance}
    (hx : bitDecode x = some i) (hw : PathwidthBipartite.WellFormed i) {ss : Cuts}
    (hcnt : ss.length = (vertices i.2.1).length ^ 2)
    (hsub : ∀ s ∈ ss, s.Sublist (vertices i.2.1)) :
    (bitEncode ss).length ≤ cutBound.eval x.length := by
  have hv : (vertices i.2.1).length ≤ 2 * x.length := by
    have he := decoded_middle_list_length_le (a := i.1) (bs := i.2.1) (c := i.2.2) hx
    simp only [vertices, List.length_append, List.length_map]
    omega
  have hn : i.1.size ≤ x.length + 1 := by
    obtain ⟨a, b, hab, ha, _⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
    have h := MinimumEquivalentDigraph.size_decodeNat_le a
    rw [Option.some.inj ha] at h
    rw [hab, List.length_append, length_delimit]
    omega
  have hs : ∀ s ∈ ss, (bitEncode s).length ≤ 2 * x.length * (2 * (x.length + 1) + 1) := by
    intro s h
    have sub := hsub s h
    refine (list_nat_encode_length_le s (x.length + 1) ?_).trans
      (Nat.mul_le_mul_right _ (sub.length_le.trans hv))
    intro v hmem
    exact (Nat.size_le_size (in_range hw v (sub.subset hmem)).le).trans hn
  simp only [cutBound, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  refine (MinimumEquivalentDigraph.length_encode_list_le ss _ hs).trans
    (Nat.mul_le_mul_right _ ?_)
  rw [hcnt]
  exact Nat.pow_le_pow_left hv 2

-- The first frame is a witness for bipartite pathwidth. Its original length bound
-- must still hold. An unreadable list of cuts defaults to the empty list, which
-- must pass the same separation test as any other list.
open scoped Classical in
private noncomputable def verify (p : Polynomial ℕ) (R : Bits × Bits → Bool)
    (z : Bits × Bits) : Bool :=
  decide ((firstFrame z.2).length ≤ p.eval z.1.length) && R (z.1, firstFrame z.2) &&
    decide (Valid ((bitDecode (α := PathwidthChordalGraphsInstance) z.1).elim [] fun i => i.2.1)
      ((bitDecode (α := Cuts) (afterFrame z.2)).elim [] id))

private theorem verify_poly (p : Polynomial ℕ) {R : Bits × Bits → Bool} (hR : IsPolyTime R) :
    IsPolyTime (verify p R) := by
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  have edges : PolyRaw (fun i : PathwidthChordalGraphsInstance => i.2.1) :=
    PolyRaw.snd.comp PolyRaw.fst
  have readE := PolyRaw.decodeElim
    (polyCanonical_prod hc (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hc hc)) hc))
    (polyDecodable_prod hd (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hd hd)) hd))
    edges []
  have readS := PolyRaw.decodeElim (polyCanonical_list (polyCanonical_list hc))
    (polyDecodable_list (polyDecodable_list hd)) PolyRaw.id []
  have x := PolyTime.fst (α := Bits) (β := Bits)
  have w := PolyTime.snd (α := Bits) (β := Bits)
  have headTime := w.comp polyFirstFrame
  have size : IsPolyTime fun z : Bits × Bits =>
      decide ((firstFrame z.2).length ≤ p.eval z.1.length) := by
    exact PolyTime.of_eq (PolyTime.comp2 (x.comp (polySize p)) headTime polyLengthLe)
      fun z => by simp
  have test := PolyTime.comp2 (x.comp readE) ((w.comp polyAfterFrame).comp readS)
    (PolyRaw.isPolyTime validTest)
  exact PolyTime.comp2 (PolyTime.comp2 size (PolyTime.comp2 x headTime hR) PolyTime.band)
    test PolyTime.band

/-- **PATHWIDTH OF BIPARTITE DISTANCE-HEREDITARY GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem pathwidthBipartiteDistanceHereditary_mem_NP :
    pathwidthBipartiteDistanceHereditaryDec ∈ Cslib.Complexity.NP
    := by
  obtain ⟨p, R, hR, spec⟩ := PathwidthBipartite.pathwidthBipartite_mem_NP
  refine ⟨C 2 * p + 1 + cutBound, verify p R, verify_poly p hR, fun x => ?_⟩
  have base := spec x
  unfold PathwidthBipartite.pathwidthBipartiteDec at base
  simp only [pathwidthBipartiteDistanceHereditaryDec, verify, Bool.and_eq_true, decide_eq_true_eq]
  cases hx : bitDecode (α := PathwidthChordalGraphsInstance) x with
  | none =>
    rw [hx] at base
    refine ⟨fun h => (Bool.false_ne_true h).elim, ?_⟩
    rintro ⟨w, _, ⟨hl, hr⟩, _⟩
    exact base.mpr ⟨firstFrame w, hl, hr⟩
  | some i =>
    simp only [hx, decide_eq_true_eq] at base
    simp only [decide_eq_true_eq, Option.elim_some]
    constructor
    · rintro ⟨⟨he, hb, hd, hk⟩, hf⟩
      have hw : PathwidthBipartite.WellFormed i := ⟨he, hb, hk⟩
      obtain ⟨w, hl, hr⟩ := base.mp ⟨hw, hf⟩
      obtain ⟨ss, hs, hcnt, hsub⟩ := valid_complete hw hd
      refine ⟨delimit w ++ bitEncode ss, ?_, ?_⟩
      · have := cuts_length_le hx hw hcnt hsub
        simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_one]
        omega
      · simpa only [firstFrame_delimit, afterFrame_delimit, bitDecode_bitEncode,
          Option.elim_some, id_eq] using And.intro (And.intro hl hr) hs
    · rintro ⟨w, _, ⟨hl, hr⟩, hs⟩
      obtain ⟨⟨he, hb, hk⟩, hf⟩ := base.mpr ⟨firstFrame w, hl, hr⟩
      exact ⟨⟨he, hb, valid_sound hs, hk⟩, hf⟩

end MetaMathlibExt.Complexity.NPComplete.PathwidthBipartiteDistanceHereditary
