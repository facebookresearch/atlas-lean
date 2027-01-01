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
public import MathlibExt.Combinatorics.SimpleGraph.Connectivity
public import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Defs
import CSLibExt.Complexity.NPComplete.DominatingSetK33FreeDefs
import CSLibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian.Verify
import CSLibExt.Complexity.NPComplete.InducedSubgraphIsomorphismMemNP
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.Preimage
import MathlibExt.Combinatorics.Graph.MengerVertex
import Mathlib.Tactic.ReduceModChar

/-!
# INDEPENDENT SET on K₃,₃-free graphs belongs to NP

This module proves that INDEPENDENT SET for graphs with no subgraph homeomorphic to `K₃,₃`, as
defined in `CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Defs` (`HasK33Subdivision`,
`WellFormed`, and `independentSetK33FreeDec`), belongs to `Cslib.Complexity.NP`. The proof is
derived here.

## Main results

* `MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free.independentSetK33Free_mem_NP`: the
  decision problem belongs to `Cslib.Complexity.NP`.

## The certificate

A graph has an independent set of at least `K` vertices exactly when the graph with `K` vertices and
no edges is isomorphic to an induced subgraph. INDUCED SUBGRAPH ISOMORPHISM belongs to NP, and `K`
is easily checked to be positive, so it is enough to certify that a graph contains no subdivision of
`K₃,₃`. Such a graph is certified by a list of parts. A part has a list of vertices, a list of edges
between them and a table, and one part has the edges of the whole graph. Every part must satisfy one
of three conditions.

* It has at most five vertices.
* Its table is a drawing: it says for each edge `ab` and each vertex `v` whether `ab` passes above
  `v` an odd number of times. With the vertices in the order of the natural numbers, this fixes the
  parity of the number of crossings of two edges without a common end, and it must be even.
* It is covered by two parts of the list with fewer vertices, which have at most two common
  vertices, and if these are two different vertices, then they are joined by an edge in both parts.

*Soundness.* Since `K₃,₃` is cubic, a graph contains a subdivision of `K₃,₃` exactly when it has a
model, six disjoint connected sets of vertices with the nine required edges between them. In a
drawing, the equations for the pairs of the nine paths of a subdivision that have no common end add
up to `1 = 0`. A model in a graph covered by two parts gives a model in one of them, because
removing two vertices does not disconnect `K₃,₃`.

*Completeness.* A graph in which at most two vertices separate two others is glued from two smaller
graphs that again have no model, since the added edge can be replaced by a path on the other side.
Let no two vertices separate the graph. Then some edge `xy` has no separation by `x`, `y` and a
third vertex, so no two vertices separate the contraction of `xy` either, and by induction the
contraction has a drawing, unless it is the complete graph with five vertices, in which case there
is a model. The drawing lifts to the graph if a system of equations modulo two for the edges at `x`
and `y` has a solution. If it has none, then either there are neighbours `a`, `a'` of `x` and `b`,
`b'` of `y`, all different, such that no two disjoint paths join `a` to `a'` and `b` to `b'`, and
by Menger's theorem there is a cycle through `a`, `b`, `a'`, `b'` in this order, which gives a
model, or `x` and `y` have the same three further neighbours, which gives a model or the complete
graph with five vertices.

## References

* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [GT20] INDEPENDENT SET (not read; unverified).
* K. Kuratowski, *Sur le problème des courbes gauches en topologie*, Fundamenta Mathematicae 15
  (1930), 271-283 (not read; unverified). Proof derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)

/-! ### Connected sets, models of `K₃,₃` and drawings -/

/-- The set `S` is nonempty, and a nonempty part of it that is closed under adjacency inside `S` is
all of `S`: this says that `S` is connected in `G`. -/
private def Con {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Nonempty ∧ ∀ D ⊆ S, D.Nonempty → (∀ p ∈ D, ∀ q ∈ S, G.Adj p q → q ∈ D) → S ⊆ D

/-- An edge of `G` joins `S` and `T`. -/
private def Lk {V : Type*} (G : SimpleGraph V) (S T : Set V) : Prop := ∃ u ∈ S, ∃ v ∈ T, G.Adj u v

/-- Six disjoint connected sets of vertices, each of the first three joined by an edge to each of
the last three: a model of `K₃,₃` as a minor of `G`. -/
private inductive Model {V : Type*} (G : SimpleGraph V) : Prop
  | intro (A B : Fin 3 → Set V) (connA : ∀ i, Con G (A i)) (connB : ∀ i, Con G (B i))
    (disjA : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (disjB : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (disjAB : ∀ i j, Disjoint (A i) (B j)) (adj : ∀ i j, Lk G (A i) (B j))

/-- `1` if `x < y` and `0` otherwise. -/
private def lt2 (x y : ℕ) : ZMod 2 := if x < y then 1 else 0

/-- A drawing certificate over a tournament `t`: `X a b v` says how often, modulo two, the edge
`ab` passes above the vertex `v`, and the equation says that edges without a common end cross an
even number of times. -/
private def DrawT {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (t : V → V → ZMod 2) (X : V → V → V → ZMod 2), (∀ a b, a ≠ b → t a b + t b a = 1) ∧
    (∀ a b v, X a b v = X b a v) ∧ ∀ a b c d, G.Adj a b → G.Adj c d → a ≠ c → a ≠ d → b ≠ c →
      b ≠ d → X a b c + X a b d + (X c d a + X c d b) = t a c + t a d + (t b c + t b d)

/-- A drawing certificate in which the vertices lie in the order of the natural numbers. -/
private def Draw (G : SimpleGraph ℕ) : Prop :=
  ∃ X : ℕ → ℕ → ℕ → ZMod 2, (∀ a b v, X a b v = X b a v) ∧
    ∀ a b c d, G.Adj a b → G.Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      X a b c + X a b d + (X c d a + X c d b) = lt2 a c + lt2 a d + (lt2 b c + lt2 b d)

/-- The graph on the natural numbers with the edges listed in `E`. -/
private def gr (E : List (ℕ × ℕ)) : SimpleGraph ℕ := SimpleGraph.fromRel fun a b => (a, b) ∈ E

/-- The edges of `G` inside `S`, with the edge from `s` to `t` added. -/
private def part {V : Type*} (G : SimpleGraph V) (S : Set V) (s t : V) : SimpleGraph V :=
  SimpleGraph.fromRel fun a b => (a ∈ S ∧ b ∈ S ∧ G.Adj a b) ∨ (a = s ∧ b = t)

/-- The graph that arises from `G` by moving all edges at `y` to `x`. -/
private def ctr {V : Type*} [DecidableEq V] (G : SimpleGraph V) (x y : V) : SimpleGraph V :=
  SimpleGraph.fromRel fun a b => ∃ a' b', G.Adj a' b' ∧ (if a' = y then x else a') = a ∧
    (if b' = y then x else b') = b

private theorem ctr_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y a b : V} (hxy : x ≠ y)
    :
    (ctr G x y).Adj a b ↔ a ≠ b ∧ a ≠ y ∧ b ≠ y ∧
      (G.Adj a b ∨ (a = x ∧ G.Adj y b) ∨ (b = x ∧ G.Adj a y)) := by
  simp only [ctr, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, ⟨a', b', h', rfl, rfl⟩ | ⟨a', b', h', rfl, rfl⟩⟩ <;> split_ifs at * <;>
      simp_all [SimpleGraph.adj_comm]
  · rintro ⟨h, ha, hb, h' | ⟨rfl, h'⟩ | ⟨rfl, h'⟩⟩
    · exact ⟨h, .inl ⟨a, b, h', by simp [ha], by simp [hb]⟩⟩
    · exact ⟨h, .inl ⟨y, b, h', by simp, by simp [hb]⟩⟩
    · exact ⟨h, .inl ⟨a, y, h', by simp [ha], by simp⟩⟩

private theorem part_adj {V : Type*} {G : SimpleGraph V} {S : Set V} {s t a b : V} :
    (part G S s t).Adj a b ↔ (a ∈ S ∧ b ∈ S ∧ G.Adj a b) ∨
      (a ≠ b ∧ ((a = s ∧ b = t) ∨ (a = t ∧ b = s))) := by
  simp only [part, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, (⟨h1, h2, h3⟩ | h1) | (⟨h1, h2, h3⟩ | h1)⟩
    · exact .inl ⟨h1, h2, h3⟩
    · exact .inr ⟨h, .inl h1⟩
    · exact .inl ⟨h2, h1, h3.symm⟩
    · exact .inr ⟨h, .inr h1.symm⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h, h1 | h1⟩)
    · exact ⟨h3.ne, .inl (.inl ⟨h1, h2, h3⟩)⟩
    · exact ⟨h, .inl (.inr h1)⟩
    · exact ⟨h, .inr (.inr h1.symm)⟩

/-- `Con` is connectedness of the induced subgraph. -/
private theorem con_iff {V : Type*} {G : SimpleGraph V} {S : Set V} :
    Con G S ↔ (G.induce S).Connected := by
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    have : Nonempty S := ⟨⟨x, hx⟩⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨u, hu⟩ := u
    obtain ⟨v, hv⟩ := v
    obtain ⟨_, h'⟩ := h {w | ∃ hw : w ∈ S, (G.induce S).Reachable ⟨u, hu⟩ ⟨w, hw⟩}
      (fun w hw => hw.1) ⟨u, hu, .refl _⟩ (fun p ⟨hp, hr⟩ q hq hpq =>
        ⟨hq, hr.trans (SimpleGraph.Adj.reachable (G := G.induce S) hpq)⟩) hv
    exact h'
  · intro h
    obtain ⟨⟨x, hx⟩⟩ := h.nonempty
    refine ⟨⟨x, hx⟩, fun D hD ⟨d, hd⟩ hc v hv => ?_⟩
    obtain ⟨p⟩ := h.preconnected ⟨d, hD hd⟩ ⟨v, hv⟩
    have : ∀ {a b : S} (p : (G.induce S).Walk a b), a.1 ∈ D → b.1 ∈ D := by
      intro a b p
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun ha => ih (hc _ ha _ (Subtype.property _) h)
    exact this p hd

/-- The union of two connected sets that meet or are joined by an edge is connected. -/
private theorem Con.union {V : Type*} {G : SimpleGraph V} {S T : Set V} (hS : Con G S)
    (hT : Con G T) (h : Lk G S T ∨ (S ∩ T).Nonempty) : Con G (S ∪ T) := by
  obtain ⟨hS0, hS⟩ := hS
  obtain ⟨-, hT⟩ := hT
  refine ⟨hS0.mono Set.subset_union_left, fun D hD hne hc => ?_⟩
  have key : (D ∩ S).Nonempty ↔ (D ∩ T).Nonempty := by
    constructor
    · rintro ⟨x, hx, hxS⟩
      have : S ⊆ D := fun v hv => (hS (D ∩ S) Set.inter_subset_right ⟨x, hx, hxS⟩
        (fun p hp q hq hpq => ⟨hc p hp.1 q (.inl hq) hpq, hq⟩) hv).1
      rcases h with ⟨u, hu, v, hv, huv⟩ | ⟨u, hu, hv⟩
      · exact ⟨v, hc u (this hu) v (.inr hv) huv, hv⟩
      · exact ⟨u, this hu, hv⟩
    · rintro ⟨x, hx, hxS⟩
      have : T ⊆ D := fun v hv => (hT (D ∩ T) Set.inter_subset_right ⟨x, hx, hxS⟩
        (fun p hp q hq hpq => ⟨hc p hp.1 q (.inr hq) hpq, hq⟩) hv).1
      rcases h with ⟨u, hu, v, hv, huv⟩ | ⟨u, hu, hv⟩
      · exact ⟨u, hc v (this hv) u (.inl hu) huv.symm, hu⟩
      · exact ⟨u, this hv, hu⟩
  have both : (D ∩ S).Nonempty ∧ (D ∩ T).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    rcases hD hx with h | h
    · exact ⟨⟨x, hx, h⟩, key.1 ⟨x, hx, h⟩⟩
    · exact ⟨key.2 ⟨x, hx, h⟩, ⟨x, hx, h⟩⟩
  rintro v (hv | hv)
  · exact (hS (D ∩ S) Set.inter_subset_right both.1
      (fun p hp q hq hpq => ⟨hc p hp.1 q (.inl hq) hpq, hq⟩) hv).1
  · exact (hT (D ∩ T) Set.inter_subset_right both.2
      (fun p hp q hq hpq => ⟨hc p hp.1 q (.inr hq) hpq, hq⟩) hv).1

private theorem con_singleton {V : Type*} {G : SimpleGraph V} (x : V) : Con G {x} := by
  refine ⟨⟨x, rfl⟩, fun D hD ⟨d, hd⟩ _ => ?_⟩
  rintro _ rfl
  exact (hD hd) ▸ hd

private theorem Lk.symm {V : Type*} {G : SimpleGraph V} {S T : Set V} : Lk G S T → Lk G T S :=
  fun ⟨u, hu, v, hv, h⟩ => ⟨v, hv, u, hu, h.symm⟩

private theorem Lk.mono {V : Type*} {G : SimpleGraph V} {S T S' T' : Set V} (h : Lk G S T)
    (hS : S ⊆ S') (hT : T ⊆ T') : Lk G S' T' :=
  let ⟨u, hu, v, hv, h⟩ := h
  ⟨u, hS hu, v, hT hv, h⟩

/-- A model of `K₃,₃` lifts along a map with connected fibres. -/
private theorem Model.lift {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (D : Set V)
    (f : V → W) (hadj : ∀ w w', H.Adj w w' → ∃ v ∈ D, ∃ v' ∈ D, f v = w ∧ f v' = w' ∧ G.Adj v v')
    (hfib : ∀ w, (∃ v ∈ D, f v = w) → Con G {v | v ∈ D ∧ f v = w})
    (h : Model H) : Model G := by
  obtain ⟨A, B, hA, hB, dA, dB, dAB, hl⟩ := h
  let pre : Set W → Set V := fun S => {v | v ∈ D ∧ f v ∈ S}
  have conn : ∀ S : Set W, Con H S → (∃ u ∈ S, ∃ u', H.Adj u u') → Con G (pre S) := by
    rintro S ⟨-, hS⟩ ⟨u, hu, u', huu'⟩
    have whole : ∀ E ⊆ pre S, (∀ p ∈ E, ∀ q ∈ pre S, G.Adj p q → q ∈ E) →
        ∀ v ∈ E, ∀ v' ∈ pre S, f v' = f v → v' ∈ E := by
      intro E hE hc v hv v' hv' he
      exact ((hfib (f v) ⟨v, (hE hv).1, rfl⟩).2 (E ∩ {x | x ∈ D ∧ f x = f v})
        Set.inter_subset_right ⟨v, hv, (hE hv).1, rfl⟩ (fun p hp q hq hpq =>
          ⟨hc p hp.1 q ⟨hq.1, by rw [hq.2]; exact (hE hv).2⟩ hpq, hq⟩) ⟨hv'.1, he⟩).1
    refine ⟨?_, fun E hE ⟨e, he⟩ hc v hv => ?_⟩
    · obtain ⟨v, hv, -, -, h, -⟩ := hadj _ _ huu'
      exact ⟨v, hv, h ▸ hu⟩
    · have := hS (f '' E) (by rintro _ ⟨x, hx, rfl⟩; exact (hE hx).2) ⟨_, e, he, rfl⟩ (by
        rintro _ ⟨x, hx, rfl⟩ q hq hpq
        obtain ⟨y, hy, y', hy', ey, ey', hyy⟩ := hadj _ _ hpq
        have h1 : y ∈ E := whole E hE hc x hx y ⟨hy, ey ▸ (hE hx).2⟩ ey
        exact ⟨y', hc y h1 y' ⟨hy', ey' ▸ hq⟩ hyy, ey'⟩) hv.2
      obtain ⟨x, hx, hxv⟩ := this
      exact whole E hE hc x hx v hv hxv.symm
  have dis {S T : Set W} (h : Disjoint S T) : Disjoint (pre S) (pre T) :=
    Set.disjoint_left.2 fun _ hv hv' => Set.disjoint_left.1 h hv.2 hv'.2
  refine ⟨fun i => pre (A i), fun i => pre (B i), fun i => conn _ (hA i) ?_,
    fun j => conn _ (hB j) ?_, fun i j hij => dis (dA i j hij), fun i j hij => dis (dB i j hij),
    fun i j => dis (dAB i j), fun i j => ?_⟩
  · obtain ⟨u, hu, v, -, h⟩ := hl i 0
    exact ⟨u, hu, v, h⟩
  · obtain ⟨u, -, v, hv, h⟩ := hl 0 j
    exact ⟨v, hv, u, h.symm⟩
  · obtain ⟨u, hu, v, hv, h⟩ := hl i j
    obtain ⟨y, hy, y', hy', ey, ey', hyy⟩ := hadj _ _ h
    exact ⟨y, ⟨hy, ey ▸ hu⟩, y', ⟨hy', ey' ▸ hv⟩, hyy⟩

/-! ### Lifting a drawing from a contraction -/

section

variable {V : Type*}

private theorem add_self (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

/-- The sum of `X` over the edges of a walk. -/
private def walkSum {H : SimpleGraph V} (X : V → V → V → ZMod 2) : ∀ {a b : V}, H.Walk a b → V →
    ZMod 2
  | _, _, .nil, _ => 0
  | a, _, .cons (v := b) _ p, z => X a b z + walkSum X p z

/-- The equation of a drawing certificate for one edge and a walk that avoids its ends. -/
private theorem edge_walk {H : SimpleGraph V} {t : V → V → ZMod 2} {X : V → V → V → ZMod 2}
    (hX : ∀ a b c d, H.Adj a b → H.Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      X a b c + X a b d + (X c d a + X c d b) = t a c + t a d + (t b c + t b d))
    {a b c d : V} (hab : H.Adj a b) (q : H.Walk c d) (ha : a ∉ q.support) (hb : b ∉ q.support) :
    X a b c + X a b d + (walkSum X q a + walkSum X q b) = t a c + t a d + (t b c + t b d) := by
  induction q with
  | nil => simp only [walkSum, add_self, add_zero]
  | @cons c e d h q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at ha hb
    have h1 := ih ha.2 hb.2
    have h2 := hX a b c e hab h ha.1 (fun h => ha.2 (h ▸ q.start_mem_support)) hb.1
      (fun h => hb.2 (h ▸ q.start_mem_support))
    simp only [walkSum]
    linear_combination h1 + h2 - add_self (X a b e) + add_self (t a e) + add_self (t b e)

/-- The equation of a drawing certificate for two disjoint walks. -/
private theorem walk_walk {H : SimpleGraph V} {t : V → V → ZMod 2} {X : V → V → V → ZMod 2}
    (hX : ∀ a b c d, H.Adj a b → H.Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      X a b c + X a b d + (X c d a + X c d b) = t a c + t a d + (t b c + t b d))
    {a b c d : V} (p : H.Walk a b) (q : H.Walk c d) (h : ∀ v ∈ p.support, v ∉ q.support) :
    walkSum X p c + walkSum X p d + (walkSum X q a + walkSum X q b) =
      t a c + t a d + (t b c + t b d) := by
  induction p with
  | nil => simp only [walkSum, add_self, add_zero]
  | @cons a e b hae p ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, forall_eq_or_imp] at h
    have h1 := ih h.2
    have h2 := edge_walk hX hae q h.1 (h.2 _ p.start_mem_support)
    simp only [walkSum]
    linear_combination h1 + h2 - add_self (walkSum X q e) + add_self (t e c) + add_self (t e d)

/-- If `a, a'` and `b, b'` are joined by disjoint walks that avoid `z`, then the four edges from
`z` satisfy one more equation. -/
private theorem four_edges {H : SimpleGraph V} {t : V → V → ZMod 2} {X : V → V → V → ZMod 2}
    (hX : ∀ a b c d, H.Adj a b → H.Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      X a b c + X a b d + (X c d a + X c d b) = t a c + t a d + (t b c + t b d))
    {z a a' b b' : V} (ha : H.Adj z a) (ha' : H.Adj z a') (hb : H.Adj z b) (hb' : H.Adj z b')
    (p : H.Walk a a') (q : H.Walk b b') (h : ∀ v ∈ p.support, v ∉ q.support)
    (hp : z ∉ p.support) (hq : z ∉ q.support) :
    X z a b + X z a b' + (X z a' b + X z a' b') + (X z b a + X z b a' + (X z b' a + X z b' a')) =
      t b a + t b a' + (t b' a + t b' a') := by
  have h0 := walk_walk hX p q h
  have h1 := edge_walk hX ha q hq (h _ p.start_mem_support)
  have h2 := edge_walk hX ha' q hq (h _ p.end_mem_support)
  have h3 := edge_walk hX hb p hp fun h' => h _ h' q.start_mem_support
  have h4 := edge_walk hX hb' p hp fun h' => h _ h' q.end_mem_support
  linear_combination h0 + h1 + h2 + h3 + h4 - add_self (walkSum X p b) - add_self (walkSum X p b') -
    add_self (walkSum X q a) - add_self (walkSum X q a') - add_self (walkSum X q z) - add_self
      (walkSum X p z) +
    add_self (t z a) + add_self (t z a') + add_self (t z b) + add_self (t z b') + add_self (t a b) +
    add_self (t a b') + add_self (t a' b) + add_self (t a' b')

/-- The potentials exist if some element of `B` is not in `A`. -/
private theorem potential_aux {A B : Set V} {M : V → V → ZMod 2}
    (h4 : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, a ≠ a' → b ≠ b' → a ≠ b → a ≠ b' → a' ≠ b →
      a' ≠ b' → M a b + M a b' + (M a' b + M a' b') = 0) {b₀ : V} (hb₀ : b₀ ∈ B)
    (hb₀' : b₀ ∉ A) :
    ∃ α β : V → ZMod 2, ∀ a ∈ A, ∀ b ∈ B, a ≠ b → α a + β b = M a b := by
  classical
  refine ⟨fun a => M a b₀, fun b => if h : ∃ a ∈ A, a ≠ b then
    M h.choose b + M h.choose b₀ else 0, fun a ha b hb hab => ?_⟩
  have h : ∃ a ∈ A, a ≠ b := ⟨a, ha, hab⟩
  simp only [dite_eq_left h]
  obtain ⟨hc, hcb⟩ := h.choose_spec
  generalize h.choose = c at hc hcb
  by_cases hac : a = c
  · subst hac
    linear_combination add_self (M a b₀)
  · by_cases hbb : b = b₀
    · subst hbb
      linear_combination add_self (M c b)
    · have := h4 a ha c hc b hb b₀ hb₀ hac hbb hab (fun h => hb₀' (h ▸ ha)) hcb
        (fun h => hb₀' (h ▸ hc))
      linear_combination this - add_self (M a b)

/-- The potentials exist unless `A = B` has three elements. -/
private theorem potential {A B : Set V} {M : V → V → ZMod 2}
    (hM : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → M a b + M b a = 1)
    (h4 : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, a ≠ a' → b ≠ b' → a ≠ b → a ≠ b' → a' ≠ b →
      a' ≠ b' → M a b + M a b' + (M a' b + M a' b') = 0) :
    (∃ α β : V → ZMod 2, ∀ a ∈ A, ∀ b ∈ B, a ≠ b → α a + β b = M a b) ∨
      ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ (∀ v, v ∈ A ↔ v = p ∨ v = q ∨ v = r) ∧
        ∀ v, v ∈ B ↔ v = p ∨ v = q ∨ v = r := by
  classical
  by_cases hBA : B ⊆ A
  swap
  · obtain ⟨b₀, h, h'⟩ := Set.not_subset.1 hBA
    exact .inl (potential_aux h4 h h')
  by_cases hAB : A ⊆ B
  swap
  · obtain ⟨a₀, h, h'⟩ := Set.not_subset.1 hAB
    obtain ⟨β, α, hβ⟩ := potential_aux (A := B) (B := A) (M := fun b a => M a b)
      (fun b hb b' hb' a ha a' ha' h1 h2 h3 h5 h6 h7 => by
        have := h4 a ha a' ha' b hb b' hb' h2 h1 h3.symm h6.symm h5.symm h7.symm
        linear_combination this) h h'
    exact .inl ⟨α, β, fun a ha b hb hab => by rw [add_comm]; exact hβ b hb a ha hab.symm⟩
  obtain rfl := Set.Subset.antisymm hAB hBA
  by_cases h1 : ∃ p ∈ A, ∃ q ∈ A, p ≠ q
  swap
  · exact .inl ⟨0, 0, fun a ha b hb hab => (h1 ⟨a, ha, b, hb, hab⟩).elim⟩
  obtain ⟨p, hp, q, hq, hpq⟩ := h1
  by_cases h2 : ∃ r ∈ A, p ≠ r ∧ q ≠ r
  swap
  · refine .inl ⟨fun a => if a = p then M p q else M q p, 0, fun a ha b hb hab => ?_⟩
    have key : ∀ v ∈ A, v = p ∨ v = q := by
      intro v hv
      by_contra h
      rw [not_or] at h
      exact h2 ⟨v, hv, Ne.symm h.1, Ne.symm h.2⟩
    rcases key a ha with rfl | rfl <;> rcases key b hb with rfl | rfl
    · exact (hab rfl).elim
    · simp
    · simp [hab]
    · exact (hab rfl).elim
  obtain ⟨r, hr, hpr, hqr⟩ := h2
  by_cases h3 : ∃ s ∈ A, p ≠ s ∧ q ≠ s ∧ r ≠ s
  · obtain ⟨s, hs, hps, hqs, hrs⟩ := h3
    have e1 := h4 p hp r hr q hq s hs hpr hqs hpq hps hqr.symm hrs
    have e2 := h4 p hp q hq r hr s hs hpq hrs hpr hps hqr hqs
    have e3 := h4 p hp s hs q hq r hr hps hqr hpq hpr hqs.symm hrs.symm
    have m1 := hM q hq r hr hqr
    have m2 := hM r hr s hs hrs
    have m3 := hM q hq s hs hqs
    have : (1 : ZMod 2) = 0 := by
      linear_combination e1 + e2 + e3 - m1 - m2 - m3 - add_self (M p q) - add_self (M p r) -
        add_self (M p s) - add_self (1 : ZMod 2)
    exact absurd this one_ne_zero
  · have key : ∀ v, v ∈ A ↔ v = p ∨ v = q ∨ v = r := by
      intro v
      constructor
      · intro hv
        by_contra h
        rw [not_or, not_or] at h
        exact h3 ⟨v, hv, Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2⟩
      · rintro (rfl | rfl | rfl) <;> assumption
    exact .inr ⟨p, q, r, hpq, hpr, hqr, key, key⟩

/-- A walk inside a connected set that avoids `x` and `y` is a walk of the contraction. -/
private theorem exists_ctr_walk [DecidableEq V] {G : SimpleGraph V} {x y : V} (hxy : x ≠ y)
    {P : Set V} (hP : Con G P) (hy : y ∉ P) {a b : V} (ha : a ∈ P) (hb : b ∈ P) :
    ∃ p : (ctr G x y).Walk a b, ∀ v ∈ p.support, v ∈ P := by
  obtain ⟨p⟩ := (con_iff.1 hP).preconnected ⟨a, ha⟩ ⟨b, hb⟩
  let f : G.induce P →g ctr G x y := ⟨Subtype.val, fun {u v} h => (ctr_adj hxy).2
    ⟨fun e => h.ne (Subtype.ext e), fun e => hy (e ▸ u.2), fun e => hy (e ▸ v.2), .inl h⟩⟩
  refine ⟨p.map f, fun v hv => ?_⟩
  rw [SimpleGraph.Walk.support_map] at hv
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv
  exact w.2

/-- The tournament of `G`: the vertex `y` comes just after `x`. -/
private def splitT [DecidableEq V] (t : V → V → ZMod 2) (x y u v : V) : ZMod 2 :=
  if u = y then (if v = x then 0 else t x v) else if v = y then (if u = x then 1 else t u x)
  else t u v

/-- The edges of `G` run as in the contraction, except that `α` and `β` say how the edges at `x`
pass `y` and the edges at `y` pass `x`. -/
private def splitX [DecidableEq V] (X : V → V → V → ZMod 2) (α β : V → ZMod 2) (x y u w v : V) :
    ZMod 2 :=
  if u = y then (if w = x then 0 else if v = x then β w else X x w v)
  else if w = y then (if u = x then 0 else if v = x then β u else X x u v)
  else if v = y then (if u = x then α w else if w = x then α u else X u w x)
  else X u w v

private theorem splitT_add [DecidableEq V] {t : V → V → ZMod 2} {x y : V} (hxy : x ≠ y)
    (ht : ∀ a b, a ≠ b → t a b + t b a = 1) {a b : V} (hab : a ≠ b) :
    splitT t x y a b + splitT t x y b a = 1 := by
  unfold splitT
  by_cases ha : a = y
  · subst ha
    by_cases hb : b = x
    · simp [hb, hxy]
    · simp [hb, hab.symm, ht x b (Ne.symm hb)]
  · by_cases hb : b = y
    · subst hb
      by_cases hc : a = x
      · simp [hc, hxy]
      · simp [hc, ha, ht a x hc]
    · simp [ha, hb, ht a b hab]

private theorem splitX_symm [DecidableEq V] {X : V → V → V → ZMod 2} {α β : V → ZMod 2} {x y : V}
    (hs : ∀ a b v, X a b v = X b a v) (a b v : V) :
    splitX X α β x y a b v = splitX X α β x y b a v := by
  unfold splitX
  by_cases ha : a = y <;> by_cases hb : b = y
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]
  · by_cases hv : v = y
    · by_cases h1 : a = x <;> by_cases h2 : b = x <;> simp [ha, hb, hv, h1, h2, hs a b x]
    · simp [ha, hb, hv, hs a b v]

/-- The equation for an edge at `y` and an edge that avoids it. -/
private theorem splitX_eq [DecidableEq V] {G : SimpleGraph V} {t : V → V → ZMod 2}
    {X : V → V → V → ZMod 2} {α β : V → ZMod 2} {x y : V} (hne : x ≠ y)
    (hs : ∀ a b v, X a b v = X b a v) (hX : ∀ a b c d, (ctr G x y).Adj a b → (ctr G x y).Adj c d →
      a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      X a b c + X a b d + (X c d a + X c d b) = t a c + t a d + (t b c + t b d))
    (hαβ : ∀ d b, d ≠ y → G.Adj x d → b ≠ x → G.Adj y b → d ≠ b →
      α d + β b = X x b d + X x d b + t x d + t b x + t b d)
    {b c d : V} (hb : G.Adj y b) (hcd : G.Adj c d) (h1 : y ≠ c) (h2 : y ≠ d) (h3 : b ≠ c)
    (h4 : b ≠ d) :
    splitX X α β x y y b c + splitX X α β x y y b d + (splitX X α β x y c d y + splitX X α β x y c d
      b) =
      splitT t x y y c + splitT t x y y d + (splitT t x y b c + splitT t x y b d) := by
  have hby : b ≠ y := hb.ne'
  by_cases hbx : b = x
  · subst hbx
    simp only [splitX, splitT, h1.symm, h2.symm, h3.symm, h4.symm, hne, ite_true, ite_false]
    linear_combination add_self (X c d b) - add_self (t b c) - add_self (t b d)
  -- an edge at `y` and an edge at `x`
  have e1 : ∀ d, G.Adj x d → d ≠ y → b ≠ d →
      splitX X α β x y y b x + splitX X α β x y y b d + (splitX X α β x y x d y + splitX X α β x y x
        d b) =
        splitT t x y y x + splitT t x y y d + (splitT t x y b x + splitT t x y b d) := by
    intro d hd hdy hbd
    have hdx : d ≠ x := hd.ne'
    have := hαβ d b hdy hd hbx hb hbd.symm
    simp only [splitX, splitT, hbx, hdy, hby, hdx, hne, ite_true, ite_false]
    linear_combination this + add_self (X x b d) + add_self (X x d b)
  by_cases hcx : c = x
  · subst hcx
    exact e1 d hcd h2.symm h4
  by_cases hdx : d = x
  · subst hdx
    have := e1 c hcd.symm h1.symm h3
    rw [splitX_symm hs d c y, splitX_symm hs d c b] at this
    linear_combination this
  simp only [splitX, splitT, h1.symm, h2.symm, hcx, hdx, hbx, hby, ite_true, ite_false]
  exact hX x b c d ((ctr_adj hne).2 ⟨Ne.symm hbx, hne, hby, .inr (.inl ⟨rfl, hb⟩)⟩)
    ((ctr_adj hne).2 ⟨hcd.ne, h1.symm, h2.symm, .inl hcd⟩) (Ne.symm hcx) (Ne.symm hdx) h3 h4

private theorem drawT_of_ctr [DecidableEq V] {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y)
    (h : DrawT (ctr G x y))
    (hl : ∀ a a' b b', a ≠ a' → b ≠ b' → a ≠ b → a ≠ b' → a' ≠ b → a' ≠ b' → a ≠ y → a' ≠ y →
      b ≠ x → b' ≠ x → G.Adj x a → G.Adj x a' → G.Adj y b → G.Adj y b' →
      ∃ P Q : Set V, Disjoint P Q ∧ Con G P ∧ Con G Q ∧ a ∈ P ∧ a' ∈ P ∧ b ∈ Q ∧ b' ∈ Q ∧
        x ∉ P ∧ y ∉ P ∧ x ∉ Q ∧ y ∉ Q) :
    DrawT G ∨ ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      (∀ v, v ≠ y → (G.Adj x v ↔ v = p ∨ v = q ∨ v = r)) ∧
      (∀ v, v ≠ x → (G.Adj y v ↔ v = p ∨ v = q ∨ v = r)) := by
  obtain ⟨t, X, ht, hs, hX⟩ := h
  have hne := hxy.ne
  let M : V → V → ZMod 2 := fun a b => X x b a + X x a b + t x a + t b x + t b a
  let A : Set V := {v | v ≠ y ∧ G.Adj x v}
  let B : Set V := {v | v ≠ x ∧ G.Adj y v}
  have adA : ∀ v ∈ A, (ctr G x y).Adj x v := fun v hv =>
    (ctr_adj hne).2 ⟨hv.2.ne, hne, hv.1, .inl hv.2⟩
  have adB : ∀ v ∈ B, (ctr G x y).Adj x v := fun v hv =>
    (ctr_adj hne).2 ⟨hv.1.symm, hne, hv.2.ne', .inr (.inl ⟨rfl, hv.2⟩)⟩
  have hM : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → M a b + M b a = 1 := by
    intro a ha b hb hab
    simp only [M]
    linear_combination ht a b hab + ht a x ha.2.ne' + ht b x hb.2.ne' + add_self (X x b a) +
      add_self (X x a b) + add_self (1 : ZMod 2)
  have hF : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, a ≠ a' → b ≠ b' → a ≠ b → a ≠ b' →
      a' ≠ b → a' ≠ b' → M a b + M a b' + (M a' b + M a' b') = 0 := by
    intro a ha a' ha' b hb b' hb' h1 h2 h3 h4 h5 h6
    obtain ⟨P, Q, hPQ, cP, cQ, a1, a2, b1, b2, xP, yP, xQ, yQ⟩ := hl a a' b b' h1 h2 h3 h4 h5 h6
      ha.1 ha'.1 hb.1 hb'.1 ha.2 ha'.2 hb.2 hb'.2
    obtain ⟨p, hp⟩ := exists_ctr_walk hne cP yP a1 a2
    obtain ⟨q, hq⟩ := exists_ctr_walk hne cQ yQ b1 b2
    have := four_edges hX (adA a ha) (adA a' ha') (adB b hb) (adB b' hb') p q
      (fun v hv hv' => Set.disjoint_left.1 hPQ (hp v hv) (hq v hv')) (fun h => xP (hp _ h))
      (fun h => xQ (hq _ h))
    simp only [M]
    linear_combination this + add_self (t x a) + add_self (t x a') + add_self (t b x) + add_self
      (t b' x) +
      add_self (t b a) + add_self (t b a') + add_self (t b' a) + add_self (t b' a')
  rcases potential hM hF with ⟨α, β, hαβ⟩ | ⟨p, q, r, h1, h2, h3, h4, h5⟩
  · left
    refine ⟨splitT t x y, splitX X α β x y, fun a b hab => splitT_add hne ht hab, splitX_symm hs,
      ?_⟩
    have e2 : ∀ {b c d : V}, G.Adj y b → G.Adj c d → y ≠ c → y ≠ d → b ≠ c → b ≠ d → _ :=
      splitX_eq (α := α) (β := β) hne hs hX fun d b h1 h2 h3 h4 h5 => hαβ d ⟨h1, h2⟩ b ⟨h3, h4⟩ h5
    intro a b c d hab hcd h1 h2 h3 h4
    by_cases ha : a = y
    · subst ha
      exact e2 hab hcd h1 h2 h3 h4
    by_cases hb : b = y
    · subst hb
      have := e2 hab.symm hcd h3 h4 h1 h2
      rw [splitX_symm hs b a c, splitX_symm hs b a d] at this
      linear_combination this
    have sw : splitT t x y c a + splitT t x y c b + (splitT t x y d a + splitT t x y d b) =
        splitT t x y a c + splitT t x y a d + (splitT t x y b c + splitT t x y b d) := by
      linear_combination splitT_add hne ht h1 + splitT_add hne ht h2 + splitT_add hne ht h3 +
        splitT_add hne ht h4 - add_self (splitT t x y a c) - add_self (splitT t x y a d) -
        add_self (splitT t x y b c) - add_self (splitT t x y b d) + 2 * add_self (1 : ZMod 2)
    by_cases hc : c = y
    · subst hc
      have := e2 hcd hab h1.symm h3.symm h2.symm h4.symm
      linear_combination this + sw
    by_cases hd : d = y
    · subst hd
      have := e2 hcd.symm hab h2.symm h4.symm h1.symm h3.symm
      rw [splitX_symm hs d c a, splitX_symm hs d c b] at this
      linear_combination this + sw
    simp only [splitX, splitT, ha, hb, hc, hd, ite_false]
    exact hX a b c d ((ctr_adj hne).2 ⟨hab.ne, ha, hb, .inl hab⟩)
      ((ctr_adj hne).2 ⟨hcd.ne, hc, hd, .inl hcd⟩) h1 h2 h3 h4
  · refine .inr ⟨p, q, r, h1, h2, h3, fun v hv => ?_, fun v hv => ?_⟩
    · rw [← h4 v]
      exact ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩
    · rw [← h5 v]
      exact ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩

end

/-! ### A model of `K₃,₃` and a subdivision of `K₃,₃` -/

section

variable {V : Type*} {G : SimpleGraph V}

/-- The interior vertices of a path are its vertices other than its two ends. -/
private theorem mem_interior_iff {x y v : V} {p : G.Walk x y} (hp : p.IsPath) :
    v ∈ p.support.tail.dropLast ↔ v ∈ p.support ∧ v ≠ x ∧ v ≠ y := by
  cases p with
  | nil => simp
  | cons h p =>
    have hn := hp.support_nodup
    have hl := List.dropLast_append_getLast p.support_ne_nil
    rw [p.getLast_support] at hl
    rw [SimpleGraph.Walk.support_cons, ← hl, List.nodup_cons, List.nodup_append] at hn
    rw [SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_cons]
    conv_rhs => rw [← hl]
    grind

/-- The two ways to say that the nine paths meet only at common ends agree: the inner vertices of
different paths are different and are not branch vertices, or a common vertex of two paths is an end
of the first. -/
private theorem hasK33Subdivision_iff :
    HasK33Subdivision G ↔ DominatingSetK33Free.HasK33Subdivision G := by
  constructor
  · rintro ⟨f, hinj, P, hP, hav, hd⟩
    refine ⟨fun i => f (.inl i), fun j => f (.inr j), P, ?_, hP, fun i j k l hne v hv hv' => ?_⟩
    · exact (Sum.elim_comp_inl_inr f).symm ▸ hinj
    by_contra! h
    have hi := (mem_interior_iff (hP i j)).2 ⟨hv, h⟩
    exact hd i j k l hne hi ((mem_interior_iff (hP k l)).2 ⟨hv', hav i j v hi _, hav i j v hi _⟩)
  · rintro ⟨a, b, P, hinj, hP, hd⟩
    have hin : ∀ i j k l v, (i, j) ≠ (k, l) → v ∈ (P i j).support.tail.dropLast →
        v ∉ (P k l).support := fun i j k l v hne h h' =>
      have ⟨h₀, h₁, h₂⟩ := (mem_interior_iff (hP i j)).1 h
      (hd i j k l hne v h₀ h').elim h₁ h₂
    refine ⟨Sum.elim a b, hinj, P, hP, fun i j v h x e => ?_, fun i j k l hne v h h' => ?_⟩
    · subst e
      rcases x with k | k
      · by_cases hk : k = i
        · exact ((mem_interior_iff (hP i j)).1 h).2.1 (congrArg a hk)
        · exact hin i j k j _ (fun e => hk (congrArg Prod.fst e).symm) h (P k j).start_mem_support
      · by_cases hk : k = j
        · exact ((mem_interior_iff (hP i j)).1 h).2.2 (congrArg b hk)
        · exact hin i j i k _ (fun e => hk (congrArg Prod.snd e).symm) h (P i k).end_mem_support
    · exact hin i j k l v hne h ((mem_interior_iff (hP k l)).1 h').1

private theorem path_in {S : Set V} (h : (G.induce S).Connected) {x y : V} (hx : x ∈ S)
    (hy : y ∈ S) : ∃ p : G.Walk x y, p.IsPath ∧ ∀ v ∈ p.support, v ∈ S := by
  classical
  obtain ⟨p, hp⟩ := (h.preconnected ⟨x, hx⟩ ⟨y, hy⟩).exists_isPath
  let f : G.induce S →g G := ⟨Subtype.val, fun h => h⟩
  refine ⟨p.map f, hp.map Subtype.val_injective,
    fun v hv => ?_⟩
  rw [SimpleGraph.Walk.support_map] at hv
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv
  exact w.2

/-- A walk from `x` to a set stops at its first vertex in the set. -/
private theorem first_hit {x y : V} (p : G.Walk x y) (hp : p.IsPath) (T : Set V) (hy : y ∈ T) :
    ∃ c ∈ T, ∃ q : G.Walk x c, q.IsPath ∧ (∀ v ∈ q.support, v ∈ p.support) ∧
      ∀ v ∈ q.support, v ∈ T → v = c := by
  induction p with
  | nil => exact ⟨_, hy, .nil, .nil, by simp, by simp⟩
  | @cons u v w h p ih =>
    by_cases hu : u ∈ T
    · exact ⟨u, hu, .nil, .nil, by simp, by simp⟩
    · obtain ⟨c, hc, q, hq, hs, hT⟩ := ih hp.of_cons hy
      refine ⟨c, hc, .cons h q, hq.cons fun hm => ?_, ?_, ?_⟩
      · exact ((SimpleGraph.Walk.cons_isPath_iff _ _).1 hp).2 (hs _ hm)
      · intro z hz
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz ⊢
        exact hz.imp id (hs z)
      · intro z hz hzT
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact absurd hzT hu
        · exact hT z hz hzT

/-- Three vertices of a connected set are joined to a common centre by paths that share only it. -/
private theorem tripod {S : Set V} (h : (G.induce S).Connected) (x : Fin 3 → V)
    (hx : ∀ i, x i ∈ S) : ∃ c ∈ S, ∃ q : ∀ i, G.Walk c (x i), (∀ i, (q i).IsPath) ∧
      (∀ i, ∀ v ∈ (q i).support, v ∈ S) ∧
      ∀ i j, i ≠ j → ∀ v ∈ (q i).support, v ∈ (q j).support → v = c := by
  classical
  obtain ⟨p, hp, hpS⟩ := path_in h (hx 0) (hx 1)
  obtain ⟨p', hp', hpS'⟩ := path_in h (hx 2) (hx 0)
  obtain ⟨c, hc, q, hq, hs, hT⟩ := first_hit p' hp' {v | v ∈ p.support} p.start_mem_support
  have hc' : c ∈ p.support := hc
  let a := (p.takeUntil c hc').reverse
  let b := p.dropUntil c hc'
  have hab : ∀ v ∈ a.support, v ∈ b.support → v = c := by
    intro v hv hv'
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
    have hn : ((p.takeUntil c hc').append (p.dropUntil c hc')).support.Nodup := by
      rw [p.take_spec hc']; exact hp.support_nodup
    rw [SimpleGraph.Walk.support_append, List.nodup_append] at hn
    have hb : v ∈ (p.dropUntil c hc').support := hv'
    rw [← SimpleGraph.Walk.cons_tail_support, List.mem_cons] at hb
    rcases hb with rfl | hb
    · rfl
    · exact absurd rfl (hn.2.2 v hv v hb)
  have ha : ∀ v ∈ a.support, v ∈ p.support := fun v hv => by
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
    exact p.support_takeUntil_subset_support hc' hv
  have hb : ∀ v ∈ b.support, v ∈ p.support := fun v hv => p.support_dropUntil_subset_support hc' hv
  have hr : ∀ v ∈ q.reverse.support, v ∈ q.support := fun v hv => by
    rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
  let w : ∀ i, G.Walk c (x i) := fun i => match i with
    | 0 => a
    | 1 => b
    | 2 => q.reverse
  refine ⟨c, hpS c hc', w, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact (hp.takeUntil hc').reverse
    · exact hp.dropUntil hc'
    · exact hq.reverse
  · intro i v hv
    fin_cases i
    · exact hpS v (ha v hv)
    · exact hpS v (hb v hv)
    · exact hpS' v (hs v (hr v hv))
  · intro i j hij v hv hv'
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    · exact hab v hv hv'
    · exact hT v (hr v hv') (ha v hv)
    · exact hab v hv' hv
    · exact hT v (hr v hv') (hb v hv)
    · exact hT v (hr v hv) (ha v hv')
    · exact hT v (hr v hv) (hb v hv')

/-- Since `K₃,₃` is cubic, a model of it as a minor contains a subdivision. -/
private theorem subdivision_of_model (h : Model G) : HasK33Subdivision G := by
  classical
  obtain ⟨A, B, hA, hB, dA, dB, dAB, hadj⟩ := h
  replace hA := fun i => con_iff.1 (hA i)
  replace hB := fun i => con_iff.1 (hB i)
  choose u hu v hv huv using hadj
  choose a ha q hq hqA hq' using fun i => tripod (hA i) (u i) (hu i)
  choose b hb s hs hsB hs' using fun j => tripod (hB j) (fun i => v i j) (fun i => hv i j)
  have nAB {i j z} (h : z ∈ A i) (h' : z ∈ B j) : False := Set.disjoint_left.1 (dAB i j) h h'
  have nA {i j z} (h : z ∈ A i) (h' : z ∈ A j) : i = j := by
    by_contra hij; exact Set.disjoint_left.1 (dA i j hij) h h'
  have nB {i j z} (h : z ∈ B i) (h' : z ∈ B j) : i = j := by
    by_contra hij; exact Set.disjoint_left.1 (dB i j hij) h h'
  let P : ∀ i j, G.Walk (a i) (b j) := fun i j =>
    (q i j).append (.cons (huv i j) (s j i).reverse)
  have mem {i j z} : z ∈ (P i j).support ↔ z ∈ (q i j).support ∨ z ∈ (s j i).support := by
    simp only [P, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_cons,
      List.mem_cons, SimpleGraph.Walk.support_reverse, List.mem_reverse]
    constructor
    · rintro (h | rfl | h)
      · exact .inl h
      · exact .inl (q i j).end_mem_support
      · exact .inr h
    · rintro (h | h)
      · exact .inl h
      · exact .inr (.inr h)
  refine hasK33Subdivision_iff.2 ⟨a, b, P, ?_, ?_, ?_⟩
  · rintro (i | i) (j | j) h
    · exact congrArg _ (nA (ha i) ((show a i = a j from h) ▸ ha j))
    · exact (nAB (ha i) ((show a i = b j from h) ▸ hb j)).elim
    · exact (nAB (ha j) ((show b i = a j from h) ▸ hb i)).elim
    · exact congrArg _ (nB (hb i) ((show b i = b j from h) ▸ hb j))
  · intro i j
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
    refine ⟨(hq i j).support_nodup, ?_, ?_⟩
    · simpa using (hs j i).support_nodup
    · intro x hx y hy hxy
      subst hxy
      have : x ∈ (s j i).support := by simpa using hy
      exact nAB (hqA i j x hx) (hsB j i x this)
  · intro i j k l hne z hz hz'
    rcases mem.1 hz with h | h <;> rcases mem.1 hz' with h' | h'
    · obtain rfl := nA (hqA i j z h) (hqA k l z h')
      exact .inl (hq' i j l (fun e => hne (by rw [e])) z h h')
    · exact (nAB (hqA i j z h) (hsB l k z h')).elim
    · exact (nAB (hqA k l z h') (hsB j i z h)).elim
    · obtain rfl := nB (hsB j i z h) (hsB l k z h')
      exact .inr (hs' j i k (fun e => hne (by rw [e])) z h h')

/-- The vertices of a walk form a connected set. -/
private theorem con_support {x y : V} (p : G.Walk x y) : Con G {v | v ∈ p.support} := by
  induction p with
  | nil => simpa using con_singleton _
  | @cons u v w h p ih =>
    have := (con_singleton (G := G) u).union ih (.inl ⟨u, rfl, v, p.start_mem_support, h⟩)
    convert this using 1
    ext z
    simp

/-- A path without its first vertex is a connected set that meets a neighbour of this vertex. -/
private theorem con_tail {x y : V} (p : G.Walk x y) (hp : p.IsPath) (hxy : x ≠ y) :
    Con G {v | v ∈ p.support ∧ v ≠ x} ∧ Lk G {x} {v | v ∈ p.support ∧ v ≠ x} := by
  cases p with
  | nil => exact absurd rfl hxy
  | @cons _ v _ h p =>
    have hx := ((SimpleGraph.Walk.cons_isPath_iff _ _).1 hp).2
    have he : {z | z ∈ (SimpleGraph.Walk.cons h p).support ∧ z ≠ x} = {z | z ∈ p.support} := by
      ext z
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨rfl | h, h'⟩
        · exact absurd rfl h'
        · exact h
      · exact fun h => ⟨.inr h, fun e => hx (e ▸ h)⟩
    rw [he]
    exact ⟨con_support p, x, rfl, v, p.start_mem_support, h⟩

/-- A subdivision of `K₃,₃` gives a model of `K₃,₃`. -/
private theorem model_of_subdivision (h : HasK33Subdivision G) : Model G := by
  obtain ⟨a, b, P, hinj, hP, hd⟩ := hasK33Subdivision_iff.1 h
  have haa : ∀ i j, a i = a j → i = j := fun i j h => Sum.inl_injective (hinj h)
  have hbb : ∀ i j, b i = b j → i = j := fun i j h => Sum.inr_injective (hinj h)
  have hab : ∀ i j, a i ≠ b j := fun i j h => Sum.inl_ne_inr (hinj h)
  let T : Fin 3 → Fin 3 → Set V := fun j i => {v | v ∈ (P i j).support ∧ v ≠ a i}
  have hb : ∀ i j, b j ∈ T j i := fun i j => ⟨(P i j).end_mem_support, (hab i j).symm⟩
  have hT : ∀ i j, Con G (T j i) := fun i j => (con_tail _ (hP i j) (hab i j)).1
  refine ⟨fun i => {a i}, fun j => T j 0 ∪ T j 1 ∪ T j 2, fun i => con_singleton _, fun j => ?_,
    fun i j hij => ?_, fun j l hjl => ?_, fun i j => ?_, fun i j => ?_⟩
  · exact ((hT 0 j).union (hT 1 j) (.inr ⟨b j, hb 0 j, hb 1 j⟩)).union (hT 2 j)
      (.inr ⟨b j, .inl (hb 0 j), hb 2 j⟩)
  · exact Set.disjoint_singleton.2 fun h => hij (haa _ _ h)
  · have key : ∀ i k v, v ∈ T j i → v ∈ T l k → False := by
      intro i k v hv hv'
      have h1 := (hd i j k l (fun e => hjl (congrArg Prod.snd e)) v hv.1 hv'.1).resolve_left hv.2
      have h2 := (hd k l i j (fun e => hjl (congrArg Prod.snd e).symm) v hv'.1 hv.1).resolve_left
        hv'.2
      exact hjl (hbb _ _ (h1.symm.trans h2))
    rw [Set.disjoint_left]
    rintro v ((h | h) | h) ((h' | h') | h') <;> exact key _ _ v h h'
  · have key : ∀ k, a i ∉ T j k := by
      intro k hk
      have hik : k ≠ i := fun e => hk.2 (by rw [e])
      rcases hd k j i j (fun e => hik (congrArg Prod.fst e)) _ hk.1 (P i j).start_mem_support with
        h | h
      · exact hk.2 h
      · exact hab _ _ h
    rw [Set.disjoint_singleton_left]
    rintro ((h | h) | h) <;> exact key _ h
  · have h := (con_tail _ (hP i j) (hab i j)).2
    refine h.mono subset_rfl ?_
    fin_cases i
    · exact fun v hv => .inl (.inl hv)
    · exact fun v hv => .inl (.inr hv)
    · exact fun v hv => .inr hv

end

/-! ### Graphs on few vertices -/

/-- A graph with edges on at most five vertices has no model of `K₃,₃`. -/
private theorem small_sound {G : SimpleGraph ℕ} {S : Finset ℕ} (hS : ∀ a b, G.Adj a b → a ∈ S)
    (hc : S.card ≤ 5) : ¬Model G := by
  rintro ⟨A, B, -, -, dA, dB, dAB, hl⟩
  choose u hu u' hu' h1 using fun i => hl i 0
  choose v' hv' v hv h2 using fun j => hl 0 j
  let f : Fin 3 ⊕ Fin 3 → S := Sum.elim (fun i => ⟨u i, hS _ _ (h1 i)⟩)
    (fun j => ⟨v j, hS _ _ (h2 j).symm⟩)
  have hf : Function.Injective f := by
    rintro (i | i) (j | j) h
    · have h : u i = u j := congrArg Subtype.val h
      by_contra hij
      exact Set.disjoint_left.1 (dA i j fun e => hij (by rw [e])) (hu i) (h ▸ hu j)
    · have h : u i = v j := congrArg Subtype.val h
      exact (Set.disjoint_left.1 (dAB i j) (hu i) (h ▸ hv j)).elim
    · have h : v i = u j := congrArg Subtype.val h
      exact (Set.disjoint_left.1 (dAB j i) (hu j) (h ▸ hv i)).elim
    · have h : v i = v j := congrArg Subtype.val h
      by_contra hij
      exact Set.disjoint_left.1 (dB i j fun e => hij (by rw [e])) (hv i) (h ▸ hv j)
  have := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at this
  omega

/-! ### Two graphs with at most two common vertices -/

section

variable {G G₁ G₂ : SimpleGraph ℕ} {S₁ S₂ : Set ℕ} {u v : ℕ}

/-- A connected set that meets both parts contains a common vertex of the parts. -/
private theorem exists_common (h : ∀ a b, G.Adj a b → G₁.Adj a b ∨ G₂.Adj a b)
    (h₁ : ∀ a b, G₁.Adj a b → a ∈ S₁) (h₂ : ∀ a b, G₂.Adj a b → a ∈ S₂) {A : Set ℕ} (hA : Con G A)
    (m₁ : (A ∩ S₁).Nonempty) (m₂ : (A ∩ S₂).Nonempty) : ∃ w ∈ A, w ∈ S₁ ∧ w ∈ S₂ := by
  by_contra! hn
  obtain ⟨x, hx, hx'⟩ := m₂
  refine hn x hx ((hA.2 (A ∩ S₁) Set.inter_subset_left m₁ fun p hp q hq hpq => ⟨hq, ?_⟩) hx).2 hx'
  rcases h _ _ hpq with h | h
  · exact h₁ _ _ h.symm
  · exact (hn p hp.1 hp.2 (h₂ _ _ h)).elim

/-- If every set of a model meets the first part, then the traces on this part are a model. -/
private theorem model_restrict (h : ∀ a b, G.Adj a b → G₁.Adj a b ∨ G₂.Adj a b)
    (h₁ : ∀ a b, G₁.Adj a b → a ∈ S₁) (h₂ : ∀ a b, G₂.Adj a b → a ∈ S₂)
    (hS : ∀ w ∈ S₁, w ∈ S₂ → w = u ∨ w = v) (huv : u = v ∨ G₁.Adj u v) {A B : Fin 3 → Set ℕ}
    (hA : ∀ i, Con G (A i)) (hB : ∀ i, Con G (B i)) (dA : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (dB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (dAB : ∀ i j, Disjoint (A i) (B j))
    (hl : ∀ i j, Lk G (A i) (B j)) (mA : ∀ i, (A i ∩ S₁).Nonempty)
    (mB : ∀ i, (B i ∩ S₁).Nonempty) : Model G₁ := by
  have adj : ∀ w w', w ∈ S₁ → w ∈ S₂ → w' ∈ S₁ → w' ∈ S₂ → w ≠ w' → G₁.Adj w w' := by
    intro w w' a b c d hne
    rcases hS w a b with rfl | rfl <;> rcases hS w' c d with rfl | rfl
    · exact absurd rfl hne
    · exact huv.resolve_left hne
    · exact (huv.resolve_left hne.symm).symm
    · exact absurd rfl hne
  have con : ∀ A : Set ℕ, Con G A → (A ∩ S₁).Nonempty → Con G₁ (A ∩ S₁) := by
    intro A hA hne
    refine ⟨hne, fun D hD ⟨d, hd⟩ hc x hx => ?_⟩
    have := hA.2 (D ∪ {x | x ∈ A ∧ x ∉ S₁ ∧ ∃ w ∈ D, w ∈ S₂}) (by
      rintro y (hy | hy)
      · exact (hD hy).1
      · exact hy.1) ⟨d, .inl hd⟩ (by
      intro p hp q hq hpq
      rcases h _ _ hpq with e | e
      · have hp' : p ∈ D := hp.resolve_right fun hp => hp.2.1 (h₁ _ _ e)
        exact .inl (hc p hp' q ⟨hq, h₁ _ _ e.symm⟩ e)
      · obtain ⟨w, hw, hw'⟩ : ∃ w ∈ D, w ∈ S₂ := by
          rcases hp with hp | hp
          · exact ⟨p, hp, h₂ _ _ e⟩
          · exact hp.2.2
        by_cases hq1 : q ∈ S₁
        · by_cases hwq : w = q
          · exact .inl (hwq ▸ hw)
          · exact .inl (hc w hw q ⟨hq, hq1⟩ (adj w q (hD hw).2 hw' hq1 (h₂ _ _ e.symm) hwq))
        · exact .inr ⟨hq, hq1, w, hw, hw'⟩) hx.1
    exact this.resolve_right fun h => h.2.1 hx.2
  refine ⟨fun i => A i ∩ S₁, fun i => B i ∩ S₁, fun i => con _ (hA i) (mA i),
    fun i => con _ (hB i) (mB i), fun i j hij => (dA i j hij).mono Set.inter_subset_left
      Set.inter_subset_left, fun i j hij => (dB i j hij).mono Set.inter_subset_left
      Set.inter_subset_left, fun i j => (dAB i j).mono Set.inter_subset_left
      Set.inter_subset_left, fun i j => ?_⟩
  obtain ⟨p, hp, q, hq, hpq⟩ := hl i j
  rcases h _ _ hpq with e | e
  · exact ⟨p, ⟨hp, h₁ _ _ e⟩, q, ⟨hq, h₁ _ _ e.symm⟩, e⟩
  · obtain ⟨w, hw, a, b⟩ := exists_common h h₁ h₂ (hA i) (mA i) ⟨p, hp, h₂ _ _ e⟩
    obtain ⟨w', hw', c, d⟩ := exists_common h h₁ h₂ (hB j) (mB j) ⟨q, hq, h₂ _ _ e.symm⟩
    exact ⟨w, ⟨hw, a⟩, w', ⟨hw', c⟩, adj w w' a b c d fun he =>
      Set.disjoint_left.1 (dAB i j) hw (he ▸ hw')⟩

/-- Of three disjoint sets one contains neither `u` nor `v`. -/
private theorem exists_avoiding (B : Fin 3 → Set ℕ) (dB : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (u v : ℕ) :
    ∃ j, u ∉ B j ∧ v ∉ B j := by
  by_contra! hn
  have d : ∀ i j, i ≠ j → ∀ x, x ∈ B i → x ∈ B j → False := fun i j hij x h h' =>
    Set.disjoint_left.1 (dB i j hij) h h'
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  have d01 := d 0 1 (by decide)
  have d02 := d 0 2 (by decide)
  have d12 := d 1 2 (by decide)
  by_cases a0 : u ∈ B 0
  · have b1 := h1 fun h => d01 u a0 h
    have b2 := h2 fun h => d02 u a0 h
    exact d12 v b1 b2
  · have b0 := h0 a0
    by_cases a1 : u ∈ B 1
    · exact d02 v b0 (h2 fun h => d12 u a1 h)
    · exact d01 v b0 (h1 a1)

/-- A set of a model that misses the first part and one on the same side that misses the second
part cannot both exist. -/
private theorem not_both_missed (h : ∀ a b, G.Adj a b → G₁.Adj a b ∨ G₂.Adj a b)
    (h₁ : ∀ a b, G₁.Adj a b → a ∈ S₁) (h₂ : ∀ a b, G₂.Adj a b → a ∈ S₂)
    (hS : ∀ w ∈ S₁, w ∈ S₂ → w = u ∨ w = v) {B : Fin 3 → Set ℕ} (hB : ∀ i, Con G (B i))
    (dB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) {X Y : Set ℕ} (hX : ∀ j, Lk G X (B j))
    (hY : ∀ j, Lk G Y (B j)) (nX : ¬(X ∩ S₁).Nonempty) (nY : ¬(Y ∩ S₂).Nonempty) : False := by
  obtain ⟨j, hu, hv⟩ := exists_avoiding B dB u v
  obtain ⟨p, hp, q, hq, e⟩ := hX j
  obtain ⟨p', hp', q', hq', e'⟩ := hY j
  have e := (h _ _ e).resolve_left fun e => nX ⟨p, hp, h₁ _ _ e⟩
  have e' := (h _ _ e').resolve_right fun e => nY ⟨p', hp', h₂ _ _ e⟩
  obtain ⟨w, hw, a, b⟩ := exists_common h h₁ h₂ (hB j) ⟨q', hq', h₁ _ _ e'.symm⟩
    ⟨q, hq, h₂ _ _ e.symm⟩
  rcases hS w a b with rfl | rfl
  · exact hu hw
  · exact hv hw

/-- If the edges of `G` lie in two graphs that share at most two vertices, and these are joined by
an edge in both, then a model of `K₃,₃` in `G` gives one in one of the two graphs. -/
private theorem glue_sound {G G₁ G₂ : SimpleGraph ℕ} {S₁ S₂ : Set ℕ} {u v : ℕ}
    (h : ∀ a b, G.Adj a b → G₁.Adj a b ∨ G₂.Adj a b) (h₁ : ∀ a b, G₁.Adj a b → a ∈ S₁)
    (h₂ : ∀ a b, G₂.Adj a b → a ∈ S₂) (hS : ∀ w ∈ S₁, w ∈ S₂ → w = u ∨ w = v)
    (huv : u = v ∨ (G₁.Adj u v ∧ G₂.Adj u v)) (hM : Model G) : Model G₁ ∨ Model G₂ := by
  obtain ⟨A, B, hA, hB, dA, dB, dAB, hl⟩ := hM
  have cross : ∀ {X Y : Set ℕ}, Lk G X Y → ¬(X ∩ S₁).Nonempty → ¬(Y ∩ S₂).Nonempty → False := by
    rintro X Y ⟨p, hp, q, hq, e⟩ nX nY
    rcases h _ _ e with e | e
    · exact nX ⟨p, hp, h₁ _ _ e⟩
    · exact nY ⟨q, hq, h₂ _ _ e.symm⟩
  by_cases m : (∀ i, (A i ∩ S₁).Nonempty) ∧ ∀ i, (B i ∩ S₁).Nonempty
  · exact .inl (model_restrict h h₁ h₂ hS (huv.imp_right And.left) hA hB dA dB dAB hl m.1 m.2)
  · refine .inr (model_restrict (fun a b e => (h a b e).symm) h₂ h₁ (fun w a b => hS w b a)
      (huv.imp_right And.right) hA hB dA dB dAB hl (fun i => ?_) fun j => ?_)
    · by_contra nY
      refine m ⟨fun k => ?_, fun k => ?_⟩ <;> by_contra nX
      · exact not_both_missed h h₁ h₂ hS hB dB (hl k) (hl i) nX nY
      · exact cross (hl i k).symm nX nY
    · by_contra nY
      refine m ⟨fun k => ?_, fun k => ?_⟩ <;> by_contra nX
      · exact cross (hl k j) nX nY
      · exact not_both_missed h h₁ h₂ hS hA dA (fun i => (hl i k).symm) (fun i => (hl i j).symm) nX
          nY

end

/-! ### Drawings -/

section

variable {G : SimpleGraph ℕ}

/-- Of two different numbers, exactly one is the smaller. -/
private theorem lt2_add {x y : ℕ} (h : x ≠ y) : lt2 x y + lt2 y x = 1 := by
  unfold lt2
  rcases lt_or_gt_of_ne h with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), add_zero]
  · rw [ite_eq_right (by omega), ite_eq_left h, zero_add]

/-- The parity count: the equations for all pairs of independent edges of `K₃,₃` have no
solution. -/
private theorem parity_count (f g : Fin 3 → Fin 3 → Fin 3 → ZMod 2)
    (aa ab ba bb : Fin 3 → Fin 3 → ZMod 2) (hbb : ∀ i j, i ≠ j → bb i j + bb j i = 1)
    (h : ∀ i j k l, i ≠ k → j ≠ l → f i j k + g i j l + (f k l i + g k l j) =
      aa i k + ab i l + (ba j k + bb j l)) : False := by
  have : (1 : ZMod 2) = 0 := by
    linear_combination (norm := (ring_nf; reduce_mod_char))
      h 0 0 1 1 (by decide) (by decide) + h 0 0 1 2 (by decide) (by decide) +
      h 0 1 1 0 (by decide) (by decide) + h 0 1 1 2 (by decide) (by decide) +
      h 0 2 1 0 (by decide) (by decide) + h 0 2 1 1 (by decide) (by decide) +
      h 0 0 2 1 (by decide) (by decide) + h 0 0 2 2 (by decide) (by decide) +
      h 0 1 2 0 (by decide) (by decide) + h 0 1 2 2 (by decide) (by decide) +
      h 0 2 2 0 (by decide) (by decide) + h 0 2 2 1 (by decide) (by decide) +
      h 1 0 2 1 (by decide) (by decide) + h 1 0 2 2 (by decide) (by decide) +
      h 1 1 2 0 (by decide) (by decide) + h 1 1 2 2 (by decide) (by decide) +
      h 1 2 2 0 (by decide) (by decide) + h 1 2 2 1 (by decide) (by decide) +
      hbb 0 1 (by decide) + hbb 0 2 (by decide) +
      hbb 1 2 (by decide)
  exact one_ne_zero this

/-- A graph with a drawing certificate has no model of `K₃,₃`. -/
private theorem Draw.sound {G : SimpleGraph ℕ} (h : Draw G) : ¬Model G := by
  intro hM
  obtain ⟨a, b, P, hinj, -, hd⟩ := hasK33Subdivision_iff.1 (subdivision_of_model hM)
  obtain ⟨X, -, hX⟩ := h
  have haa : ∀ i j, a i = a j → i = j := fun i j h => Sum.inl_injective (hinj h)
  have hbb : ∀ i j, b i = b j → i = j := fun i j h => Sum.inr_injective (hinj h)
  have hab : ∀ i j, a i ≠ b j := fun i j h => Sum.inl_ne_inr (hinj h)
  refine parity_count (fun i j k => walkSum X (P i j) (a k)) (fun i j l => walkSum X (P i j) (b l))
    (fun i k => lt2 (a i) (a k)) (fun i l => lt2 (a i) (b l)) (fun j k => lt2 (b j) (a k))
    (fun j l => lt2 (b j) (b l)) (fun i j hij => lt2_add fun e => hij (hbb _ _ e)) ?_
  intro i j k l hik hjl
  refine walk_walk hX (P i j) (P k l) fun v hv hv' => ?_
  rcases hd i j k l (fun e => hik (congrArg Prod.fst e)) v hv hv' with e | e <;>
    rcases hd k l i j (fun e => hik (congrArg Prod.fst e).symm) v hv' hv with e' | e'
  · exact hik (haa _ _ (e.symm.trans e'))
  · exact hab _ _ (e.symm.trans e')
  · exact hab _ _ (e'.symm.trans e)
  · exact hjl (hbb _ _ (e.symm.trans e'))

/-- A drawing certificate over a tournament gives one over the order of the natural numbers. -/
private theorem DrawT.draw {G : SimpleGraph ℕ} (h : DrawT G) : Draw G := by
  obtain ⟨t, X, ht, hs, hX⟩ := h
  refine ⟨fun a b v => X a b v + (lt2 a v * (t a v + lt2 a v) + lt2 b v * (t b v + lt2 b v)),
    fun a b v => by simp only [hs a b v]; ring, fun a b c d hab hcd h1 h2 h3 h4 => ?_⟩
  have key : ∀ x y, x ≠ y → lt2 x y * (t x y + lt2 x y) + lt2 y x * (t y x + lt2 y x) =
      t x y + lt2 x y := by
    intro x y hxy
    have e1 := ht x y hxy
    have e2 := lt2_add hxy
    generalize t x y = p at *
    generalize t y x = q at *
    generalize lt2 x y = r at *
    generalize lt2 y x = s at *
    revert p q r s
    decide
  have e := hX a b c d hab hcd h1 h2 h3 h4
  have k1 := key a c h1
  have k2 := key a d h2
  have k3 := key b c h3
  have k4 := key b d h4
  linear_combination e + k1 + k2 + k3 + k4 + add_self (t a c) + add_self (t a d) +
    add_self (t b c) + add_self (t b d)

end

/-! ### The graph of an instance -/

/-- The graph on the vertices below `n` and the graph on the natural numbers with the same edges
have a subdivision and a model of `K₃,₃` in the same cases. -/
private theorem subdivision_iff {n : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    HasK33Subdivision (Cslib.Complexity.Karp.edgeGraph n E) ↔ Model (gr E) := by
  have lt : ∀ a b, (gr E).Adj a b → a < n ∧ b < n := by
    rintro a b ⟨-, h | h⟩
    · exact hE _ h
    · exact (hE _ h).symm
  constructor
  · intro h
    have hM := model_of_subdivision h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
      obtain ⟨A, -, hA, -⟩ := hM
      obtain ⟨x, -⟩ := (hA 0).1
      exact ⟨n - 1, by have := x.2; omega⟩
    refine hM.lift {v | v < m + 1} (Fin.ofNat (m + 1)) ?_ ?_
    · rintro w w' ⟨hne, h⟩
      refine ⟨w, w.2, w', w'.2, Fin.ext (Nat.mod_eq_of_lt w.2), Fin.ext (Nat.mod_eq_of_lt w'.2),
        fun e => hne (Fin.ext e), h⟩
    · intro w _
      have : {v | v ∈ {v | v < m + 1} ∧ Fin.ofNat (m + 1) v = w} = {w.val} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_ofNat]
        constructor
        · rintro ⟨h, h'⟩
          rwa [Nat.mod_eq_of_lt h] at h'
        · rintro rfl
          exact ⟨w.2, Nat.mod_eq_of_lt w.2⟩
      rw [this]
      exact con_singleton _
  · intro h
    refine subdivision_of_model (h.lift Set.univ Fin.val ?_ ?_)
    · intro w w' h
      obtain ⟨hw, hw'⟩ := lt _ _ h
      exact ⟨⟨w, hw⟩, trivial, ⟨w', hw'⟩, trivial, rfl, rfl, fun e => h.1 (congrArg Fin.val e), h.2⟩
    · rintro w ⟨v, -, rfl⟩
      have : {x : Fin n | x ∈ Set.univ ∧ x.val = v.val} = {v} := by
        ext x
        simp [Fin.ext_iff]
      rw [this]
      exact con_singleton _

/-! ### Two disjoint paths or a four-cycle -/

/-- A walk between two sets contains a path that meets each of them only in its end. -/
private theorem trim {V : Type*} {G : SimpleGraph V} {X Y : Set V} {x y : V} (p : G.Walk x y)
    (hx : x ∈ X) (hy : y ∈ Y) : ∃ x' ∈ X, ∃ y' ∈ Y, ∃ q : G.Walk x' y', q.IsPath ∧
      (∀ v ∈ q.support, v ∈ p.support) ∧ (∀ v ∈ q.support, v ∈ X → v = x') ∧
      ∀ v ∈ q.support, v ∈ Y → v = y' := by
  classical
  obtain ⟨y', hy', q, hq, hs, hT⟩ := first_hit p.bypass p.bypass_isPath Y hy
  obtain ⟨x', hx', r, hr, hs', hT'⟩ := first_hit q.reverse hq.reverse X hx
  have hrq : ∀ v ∈ r.support, v ∈ q.support := fun v hv => by simpa using hs' v hv
  refine ⟨x', hx', y', hy', r.reverse, hr.reverse, ?_, ?_, ?_⟩ <;> intro v hv <;>
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
  · exact p.support_bypass_subset_support (hs v (hrq v hv))
  · exact hT' v hv
  · exact hT v (hrq v hv)

/-- The graph on `U` with a source `none` joined to `X` and a sink `some none` joined to `Y`. -/
private def Aux {V : Type*} (G : SimpleGraph V) (U : Finset V) (X Y : Set V) :
    SimpleGraph (Option (Option U)) :=
  SimpleGraph.fromRel fun a b => match a, b with
    | none, some (some u) => u.1 ∈ X
    | some none, some (some u) => u.1 ∈ Y
    | some (some u), some (some v) => G.Adj u v
    | _, _ => False

section

variable {V : Type*} {G : SimpleGraph V} {U : Finset V} {X Y : Set V}

private theorem aux_source {b : Option (Option U)} (h : (Aux G U X Y).Adj none b) :
    ∃ u : U, b = some (some u) ∧ u.1 ∈ X := by
  rcases b with _ | _ | u <;> simp_all [Aux]

private theorem aux_inner {u : U} {b : Option (Option U)} (h : (Aux G U X Y).Adj (some (some u)) b)
    :
    b = none ∨ (b = some none ∧ u.1 ∈ Y) ∨ ∃ v : U, b = some (some v) ∧ G.Adj u v := by
  rcases b with _ | _ | v
  · exact .inl rfl
  · exact .inr (.inl ⟨rfl, by simpa [Aux] using h⟩)
  · refine .inr (.inr ⟨v, rfl, ?_⟩)
    simp only [Aux, SimpleGraph.fromRel_adj] at h
    exact h.2.elim id .symm

private theorem aux_adj_source {u : U} (h : u.1 ∈ X) : (Aux G U X Y).Adj none (some (some u)) := by
  simp [Aux, h]

/-- A walk to the sink that avoids the source gives a walk of `G` to `Y`. -/
private theorem extract_walk {c t : Option (Option U)} (p : (Aux G U X Y).Walk c t)
    (ht : t = some none) (hn : none ∉ p.support) : ∀ u : U, c = some (some u) → ∃ y ∈ Y, ∃ q :
      G.Walk u.1 y,
      ∀ v ∈ q.support, ∃ hv : v ∈ U, some (some ⟨v, hv⟩) ∈ p.support := by
  induction p with
  | nil => rintro u rfl; cases ht
  | @cons a b d h p ih =>
    rintro u rfl
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hn
    rcases aux_inner h with rfl | ⟨rfl, hu⟩ | ⟨v, rfl, hv⟩
    · exact absurd p.start_mem_support hn.2
    · refine ⟨u, hu, .nil, fun v hv => ?_⟩
      obtain rfl : v = u.1 := by simpa using hv
      exact ⟨u.2, by simp⟩
    · obtain ⟨y, hy, q, hq⟩ := ih ht hn.2 v rfl
      refine ⟨y, hy, .cons hv q, fun w hw => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ⟨u.2, by simp⟩
      · obtain ⟨hw, h'⟩ := hq w hw
        exact ⟨hw, by simp [h']⟩

/-- A path from the source to the sink gives a path from `X` to `Y`. -/
private theorem extract_path (p : (Aux G U X Y).Walk none (some none)) (hp : p.support.Nodup) :
    ∃ x ∈ X, ∃ y ∈ Y, ∃ q : G.Walk x y, q.IsPath ∧
      (∀ v ∈ q.support, ∃ hv : v ∈ U, some (some ⟨v, hv⟩) ∈ p.support) ∧
      (∀ v ∈ q.support, v ∈ X → v = x) ∧ ∀ v ∈ q.support, v ∈ Y → v = y := by
  cases p with
  | cons h p =>
    obtain ⟨u, rfl, hu⟩ := aux_source h
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hp
    obtain ⟨y, hy, q, hq⟩ := extract_walk p rfl hp.1 u rfl
    obtain ⟨x', hx', y', hy', r, hr, hs, h1, h2⟩ := trim q hu hy
    refine ⟨x', hx', y', hy', r, hr, fun v hv => ?_, h1, h2⟩
    obtain ⟨hw, h'⟩ := hq v (hs v hv)
    exact ⟨hw, by simp [h']⟩

private theorem mem_concat {W : Type*} {H : SimpleGraph W} {a b c w : W} (p : H.Walk a b)
    (h : H.Adj b c) (hw : w ∈ (p.concat h).support) : w ∈ p.support ∨ w = c := by
  rw [SimpleGraph.Walk.support_concat] at hw
  simpa using hw

/-- Two disjoint paths between two sets with at least two vertices each. -/
private theorem two_paths (h2 : ∀ z, ∀ D ⊆ (U : Set V), D.Nonempty → z ∉ D →
      (∀ u ∈ D, ∀ v ∈ U, G.Adj u v → v ∈ D ∨ v = z) → ∀ v ∈ U, v ∈ D ∨ v = z)
    (hX : X ⊆ U) (hY : Y ⊆ U) (hX2 : X.Nontrivial) (hY2 : Y.Nontrivial) :
    ∃ x₁ ∈ X, ∃ x₂ ∈ X, ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ∃ (p : G.Walk x₁ y₁) (q : G.Walk x₂ y₂),
      p.IsPath ∧ q.IsPath ∧ (∀ v ∈ p.support, v ∈ U) ∧ (∀ v ∈ q.support, v ∈ U) ∧
      (∀ v ∈ p.support, v ∉ q.support) ∧ (∀ v ∈ p.support, v ∈ X → v = x₁) ∧
      (∀ v ∈ p.support, v ∈ Y → v = y₁) ∧ (∀ v ∈ q.support, v ∈ X → v = x₂) ∧
      ∀ v ∈ q.support, v ∈ Y → v = y₂ := by
  classical
  obtain ⟨n, ⟨C, hC, hsC, htC, hhit, -⟩, P, hPn, hPd, -⟩ :=
    MetaMathlibExt.menger_vertex (Aux G U X Y) none (some none) (by simp) (by simp [Aux])
  have hn : 2 ≤ n := by
    by_contra hlt
    obtain ⟨z, hz⟩ : ∃ z : V, ∀ w ∈ C, ∃ u : U, w = some (some u) ∧ u.1 = z := by
      rcases Finset.card_le_one_iff_subset_singleton.1 (show C.card ≤ 1 by omega) with ⟨w, hw⟩
      rcases w with _ | _ | u
      · obtain ⟨x, -⟩ := hX2.nonempty
        exact ⟨x, fun w h => by
          obtain rfl := Finset.mem_singleton.1 (hw h); exact absurd h hsC⟩
      · obtain ⟨x, -⟩ := hX2.nonempty
        exact ⟨x, fun w h => by
          obtain rfl := Finset.mem_singleton.1 (hw h); exact absurd h htC⟩
      · exact ⟨u, fun w h => ⟨u, Finset.mem_singleton.1 (hw h), rfl⟩⟩
    have hnot {u : U} (hu : u.1 ≠ z) : some (some u) ∉ C := fun h => by
      obtain ⟨u', h1, h2⟩ := hz _ h
      simp only [Option.some.injEq] at h1
      exact hu (h1 ▸ h2)
    let D : Set V := {v | v ≠ z ∧ ∃ hv : v ∈ U, ∃ p : (Aux G U X Y).Walk none
      (some (some ⟨v, hv⟩)), ∀ w ∈ p.support, w ∉ C}
    obtain ⟨x, hx, hxz⟩ := hX2.exists_ne z
    obtain ⟨y, hy, hyz⟩ := hY2.exists_ne z
    have hxU : x ∈ U := hX hx
    have hxC : some (some ⟨x, hxU⟩) ∉ C := hnot (u := ⟨x, hxU⟩) hxz
    have hD := h2 z D (fun v hv => hv.2.choose) ⟨x, hxz, hxU, .cons (v := some (some ⟨x, hxU⟩))
      (aux_adj_source hx) .nil, by simp [hsC, hxC]⟩ (fun h => h.1 rfl) (by
        rintro u ⟨huz, hu, p, hp⟩ v hv huv
        by_cases hvz : v = z
        · exact .inr hvz
        · refine .inl ⟨hvz, hv, p.concat (by simp [Aux, huv, huv.ne]), fun w hw => ?_⟩
          rcases mem_concat _ _ hw with hw | rfl
          · exact hp w hw
          · exact hnot (u := ⟨v, hv⟩) hvz) y (hY hy)
    obtain ⟨-, hyU, p, hp⟩ := hD.resolve_right hyz
    obtain ⟨w, hw, hwC⟩ := hhit (p.concat (v := some (some ⟨y, hyU⟩)) (by simp [Aux, hy]))
    rcases mem_concat _ _ hw with hw | rfl
    · exact hp w hw hwC
    · exact htC hwC
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  obtain ⟨x₁, hx₁, y₁, hy₁, p, hp, hpU, hpX, hpY⟩ := extract_path (P i) (hPn i)
  obtain ⟨x₂, hx₂, y₂, hy₂, q, hq, hqU, hqX, hqY⟩ := extract_path (P j) (hPn j)
  refine ⟨x₁, hx₁, x₂, hx₂, y₁, hy₁, y₂, hy₂, p, q, hp, hq, fun v hv => (hpU v hv).1,
    fun v hv => (hqU v hv).1, fun v hv hv' => ?_, hpX, hpY, hqX, hqY⟩
  have := hPd i j hij _ (hpU v hv).2 (hqU v hv').2
  simp at this

/-- Between two of its vertices a path splits into two connected parts. -/
private theorem path_split {a b : V} (p : G.Walk a b) (hp : p.IsPath) {x y : V} (hx : x ∈ p.support)
    (hy : y ∈ p.support) (hxy : x ≠ y) : ∃ S T : Set V, Disjoint S T ∧
      (∀ v, v ∈ p.support ↔ v ∈ S ∨ v ∈ T) ∧ Con G S ∧ Con G T ∧ a ∈ S ∧ b ∈ T ∧ Lk G S T ∧
      ((x ∈ S ∧ y ∈ T) ∨ (x ∈ T ∧ y ∈ S)) := by
  induction p with
  | nil => simp_all
  | @cons u v w h p ih =>
    obtain ⟨hp', hu⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).1 hp
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx hy
    by_cases hc : x = u ∨ y = u
    · refine ⟨{u}, {z | z ∈ p.support}, by simpa using hu, by simp, con_singleton u,
        con_support p, rfl, p.end_mem_support, ⟨u, rfl, v, p.start_mem_support, h⟩, ?_⟩
      rcases hc with rfl | rfl
      · exact .inl ⟨rfl, hy.resolve_left hxy.symm⟩
      · exact .inr ⟨hx.resolve_left hxy, rfl⟩
    · rw [not_or] at hc
      obtain ⟨S, T, hd, hm, hS, hT, hv, hw, hl, hs⟩ :=
        ih hp' (hx.resolve_left hc.1) (hy.resolve_left hc.2)
      have huT : u ∉ T := fun h => hu ((hm u).2 (.inr h))
      refine ⟨{u} ∪ S, T, ?_, fun z => ?_, (con_singleton u).union hS (.inl ⟨u, rfl, v, hv, h⟩),
        hT, .inl rfl, hw, hl.mono Set.subset_union_right subset_rfl, ?_⟩
      · exact Set.disjoint_union_left.2 ⟨by simpa using huT, hd⟩
      · simp [hm z, or_assoc]
      · exact hs.imp (fun h => ⟨.inr h.1, h.2⟩) fun h => ⟨h.1, .inr h.2⟩

/-- A path without its first vertex. -/
private theorem path_tail {x y : V} (p : G.Walk x y) (hp : p.IsPath) (hxy : x ≠ y) : ∃ T : Set V,
    Con G T ∧ y ∈ T ∧ x ∉ T ∧ (∀ v ∈ T, v ∈ p.support) ∧ ∃ v ∈ T, G.Adj x v := by
  obtain ⟨h, _, rfl, v, hv, hxv⟩ := con_tail p hp hxy
  exact ⟨_, h, ⟨p.end_mem_support, hxy.symm⟩, fun h => h.2 rfl, fun _ h => h.1, v, hv, hxv⟩

/-- Either two disjoint connected sets join `a` to `a'` and `b` to `b'`, or four disjoint connected
sets around `a`, `b`, `a'`, `b'` are linked in this cyclic order. -/
private def Linked (G : SimpleGraph V) (U : Finset V) (a a' b b' : V) : Prop :=
  (∃ P Q : Set V, P ⊆ U ∧ Q ⊆ U ∧ Disjoint P Q ∧ Con G P ∧ Con G Q ∧ a ∈ P ∧ a' ∈ P ∧ b ∈ Q ∧
      b' ∈ Q) ∨
    ∃ A B A' B' : Set V, (A ⊆ U ∧ B ⊆ U ∧ A' ⊆ U ∧ B' ⊆ U) ∧ (Disjoint A B ∧ Disjoint A A' ∧
      Disjoint A B' ∧ Disjoint B A' ∧ Disjoint B B' ∧ Disjoint A' B') ∧
      (Con G A ∧ Con G B ∧ Con G A' ∧ Con G B') ∧ (a ∈ A ∧ b ∈ B ∧ a' ∈ A' ∧ b' ∈ B') ∧
      Lk G A B ∧ Lk G B A' ∧ Lk G A' B' ∧ Lk G B' A

private theorem Linked.swap {a a' b b' : V} (h : Linked G U a a' b' b) : Linked G U a a' b b' := by
  rcases h with ⟨P, Q, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨A, B, A', B', ⟨s1, s2, s3, s4⟩,
    ⟨d1, d2, d3, d4, d5, d6⟩, ⟨c1, c2, c3, c4⟩, ⟨m1, m2, m3, m4⟩, l1, l2, l3, l4⟩
  · exact .inl ⟨P, Q, h1, h2, h3, h4, h5, h6, h7, h9, h8⟩
  · exact .inr ⟨A, B', A', B, ⟨s1, s4, s3, s2⟩, ⟨d3, d2, d1, d6.symm, d5.symm, d4.symm⟩,
      ⟨c1, c4, c3, c2⟩, ⟨m1, m4, m3, m2⟩, l4.symm, l3.symm, l2.symm, l1.symm⟩

/-- One of the outcomes in `Linked` holds if two disjoint paths that are each split in two are
joined by two further disjoint paths. -/
private theorem join_paths {a a' b b' : V} {P₁ P₂ Q₁ Q₂ : Set V}
    (hU : P₁ ⊆ U ∧ P₂ ⊆ U ∧ Q₁ ⊆ U ∧ Q₂ ⊆ U) (dP : Disjoint P₁ P₂) (dQ : Disjoint Q₁ Q₂)
    (dPQ : ∀ v, v ∈ P₁ ∨ v ∈ P₂ → v ∈ Q₁ ∨ v ∈ Q₂ → False)
    (c1 : Con G P₁) (c2 : Con G P₂) (c3 : Con G Q₁) (c4 : Con G Q₂)
    (m1 : a ∈ P₁) (m2 : b ∈ P₂) (m3 : a' ∈ Q₁) (m4 : b' ∈ Q₂) (l1 : Lk G P₁ P₂)
    (l2 : Lk G Q₁ Q₂) {x₁ x₂ y₁ y₂ : V} (p : G.Walk x₁ y₁) (q : G.Walk x₂ y₂) (hp : p.IsPath)
    (hq : q.IsPath) (pU : ∀ v ∈ p.support, v ∈ U) (qU : ∀ v ∈ q.support, v ∈ U)
    (hpq : ∀ v ∈ p.support, v ∉ q.support) (pX : ∀ v ∈ p.support, v ∈ P₁ ∨ v ∈ P₂ → v = x₁)
    (pY : ∀ v ∈ p.support, v ∈ Q₁ ∨ v ∈ Q₂ → v = y₁)
    (qX : ∀ v ∈ q.support, v ∈ P₁ ∨ v ∈ P₂ → v = x₂)
    (qY : ∀ v ∈ q.support, v ∈ Q₁ ∨ v ∈ Q₂ → v = y₂) (hx₁ : x₁ ∈ P₁) (hx₂ : x₂ ∈ P₂)
    (hy : (y₁ ∈ Q₁ ∧ y₂ ∈ Q₂) ∨ (y₁ ∈ Q₂ ∧ y₂ ∈ Q₁)) : Linked G U a a' b b' := by
  obtain ⟨u1, u2, u3, u4⟩ := hU
  rw [Set.disjoint_left] at dP dQ
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine .inl ⟨P₁ ∪ {v | v ∈ p.support} ∪ Q₁, P₂ ∪ {v | v ∈ q.support} ∪ Q₂, ?_, ?_, ?_, ?_, ?_,
      .inl (.inl m1), .inr m3, .inl (.inl m2), .inr m4⟩
    · exact Set.union_subset (Set.union_subset u1 pU) u3
    · exact Set.union_subset (Set.union_subset u2 qU) u4
    · rw [Set.disjoint_left]
      rintro v ((h | h) | h) ((h' | h') | h')
      · exact dP h h'
      · exact dP h (qX v h' (.inl h) ▸ hx₂)
      · exact dPQ v (.inl h) (.inr h')
      · exact dP (pX v h (.inr h') ▸ hx₁) h'
      · exact hpq v h h'
      · exact dQ (pY v h (.inr h') ▸ h1) h'
      · exact dPQ v (.inr h') (.inl h)
      · exact dQ h (qY v h' (.inl h) ▸ h2)
      · exact dQ h h'
    · exact (c1.union (con_support p) (.inr ⟨x₁, hx₁, p.start_mem_support⟩)).union c3
        (.inr ⟨y₁, .inr p.end_mem_support, h1⟩)
    · exact (c2.union (con_support q) (.inr ⟨x₂, hx₂, q.start_mem_support⟩)).union c4
        (.inr ⟨y₂, .inr q.end_mem_support, h2⟩)
  · obtain ⟨S, cS, yS, xS, sS, v, hv, lS⟩ := path_tail p hp
      (fun e => dPQ x₁ (.inl hx₁) (.inr (e ▸ h1)))
    obtain ⟨T, cT, yT, xT, sT, w, hw, lT⟩ := path_tail q hq
      (fun e => dPQ x₂ (.inr hx₂) (.inl (e ▸ h2)))
    have nS : ∀ v ∈ S, v ∈ P₁ ∨ v ∈ P₂ → False := fun v hv h => xS (pX v (sS v hv) h ▸ hv)
    have nT : ∀ v ∈ T, v ∈ P₁ ∨ v ∈ P₂ → False := fun v hv h => xT (qX v (sT v hv) h ▸ hv)
    refine .inr ⟨P₁, P₂, Q₁ ∪ T, Q₂ ∪ S, ⟨u1, u2, Set.union_subset u3 fun v hv => qU v (sT v hv),
      Set.union_subset u4 fun v hv => pU v (sS v hv)⟩, ?_, ⟨c1, c2,
      c3.union cT (.inr ⟨y₂, h2, yT⟩), c4.union cS (.inr ⟨y₁, h1, yS⟩)⟩,
      ⟨m1, m2, .inl m3, .inl m4⟩, l1, ⟨x₂, hx₂, w, .inr hw, lT⟩,
      l2.mono Set.subset_union_left Set.subset_union_left, ⟨v, .inr hv, x₁, hx₁, lS.symm⟩⟩
    simp only [Set.disjoint_left]
    refine ⟨@dP, ?_, ?_, ?_, ?_, ?_⟩
    · rintro v h (h' | h')
      · exact dPQ v (.inl h) (.inl h')
      · exact nT v h' (.inl h)
    · rintro v h (h' | h')
      · exact dPQ v (.inl h) (.inr h')
      · exact nS v h' (.inl h)
    · rintro v h (h' | h')
      · exact dPQ v (.inr h) (.inl h')
      · exact nT v h' (.inr h)
    · rintro v h (h' | h')
      · exact dPQ v (.inr h) (.inr h')
      · exact nS v h' (.inr h)
    · rintro v (h | h) (h' | h')
      · exact dQ h h'
      · exact dQ h (pY v (sS v h') (.inl h) ▸ h1)
      · exact dQ (qY v (sT v h) (.inr h') ▸ h2) h'
      · exact hpq v (sS v h') (sT v h)

/-- One of the outcomes in `Linked` holds if two disjoint paths join `a` to `b` and `a'` to `b'`. -/
private theorem linked_of_paths (h2 : ∀ z, ∀ D ⊆ (U : Set V), D.Nonempty → z ∉ D →
      (∀ u ∈ D, ∀ v ∈ U, G.Adj u v → v ∈ D ∨ v = z) → ∀ v ∈ U, v ∈ D ∨ v = z)
    {a a' b b' : V} (hab : a ≠ b) (hab' : a' ≠ b') (r : G.Walk a b) (s : G.Walk a' b')
    (hr : r.IsPath) (hs : s.IsPath) (rU : ∀ v ∈ r.support, v ∈ U) (sU : ∀ v ∈ s.support, v ∈ U)
    (hrs : ∀ v ∈ r.support, v ∉ s.support) : Linked G U a a' b b' := by
  obtain ⟨x₁, hx₁, x₂, hx₂, y₁, hy₁, y₂, hy₂, p, q, hp, hq, pU, qU, hpq, pX, pY, qX, qY⟩ :=
    two_paths (X := {v | v ∈ r.support}) (Y := {v | v ∈ s.support}) h2 rU sU
      ⟨a, r.start_mem_support, b, r.end_mem_support, hab⟩
      ⟨a', s.start_mem_support, b', s.end_mem_support, hab'⟩
  have hx : x₁ ≠ x₂ := fun e => hpq x₁ p.start_mem_support (e ▸ q.start_mem_support)
  have hy : y₁ ≠ y₂ := fun e => hpq y₁ p.end_mem_support (e ▸ q.end_mem_support)
  obtain ⟨P₁, P₂, dP, mP, cP₁, cP₂, aP, bP, lP, sP⟩ := path_split r hr hx₁ hx₂ hx
  obtain ⟨Q₁, Q₂, dQ, mQ, cQ₁, cQ₂, aQ, bQ, lQ, sQ⟩ := path_split s hs hy₁ hy₂ hy
  simp only [Set.mem_ofPred_eq, mP, mQ] at pX pY qX qY hrs rU sU
  have hU : P₁ ⊆ U ∧ P₂ ⊆ U ∧ Q₁ ⊆ U ∧ Q₂ ⊆ U := ⟨fun v h => rU v (.inl h),
    fun v h => rU v (.inr h), fun v h => sU v (.inl h), fun v h => sU v (.inr h)⟩
  rcases sP with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact join_paths hU dP dQ hrs cP₁ cP₂ cQ₁ cQ₂ aP bP aQ bQ lP lQ p q hp hq pU qU hpq pX pY qX qY
      h1 h2 sQ
  · exact join_paths hU dP dQ hrs cP₁ cP₂ cQ₁ cQ₂ aP bP aQ bQ lP lQ q p hq hp qU pU
      (fun v h h' => hpq v h' h) qX qY pX pY h2 h1 (sQ.symm.imp And.symm And.symm)

end

/-- In a graph on `U` without a cut vertex, either two disjoint connected sets join `a` to `a'` and
`b` to `b'`, or there is a cycle of four connected sets through `a`, `b`, `a'`, `b'` in this
order. -/
private theorem linked_or_four_cycle {V : Type*} {G : SimpleGraph V} (U : Finset V)
    (h2 : ∀ z, ∀ D ⊆ (U : Set V), D.Nonempty → z ∉ D →
      (∀ u ∈ D, ∀ v ∈ U, G.Adj u v → v ∈ D ∨ v = z) → ∀ v ∈ U, v ∈ D ∨ v = z)
    {a a' b b' : V} (ha : a ∈ U) (ha' : a' ∈ U) (hb : b ∈ U) (hb' : b' ∈ U) (h1 : a ≠ a')
    (h3 : b ≠ b') (h4 : a ≠ b) (h5 : a ≠ b') (h6 : a' ≠ b) (h7 : a' ≠ b') :
    (∃ P Q : Set V, P ⊆ U ∧ Q ⊆ U ∧ Disjoint P Q ∧ Con G P ∧ Con G Q ∧ a ∈ P ∧ a' ∈ P ∧ b ∈ Q ∧
      b' ∈ Q) ∨
    ∃ A B A' B' : Set V, (A ⊆ U ∧ B ⊆ U ∧ A' ⊆ U ∧ B' ⊆ U) ∧ (Disjoint A B ∧ Disjoint A A' ∧
      Disjoint A B' ∧ Disjoint B A' ∧ Disjoint B B' ∧ Disjoint A' B') ∧
      (Con G A ∧ Con G B ∧ Con G A' ∧ Con G B') ∧ (a ∈ A ∧ b ∈ B ∧ a' ∈ A' ∧ b' ∈ B') ∧
      Lk G A B ∧ Lk G B A' ∧ Lk G A' B' ∧ Lk G B' A := by
  change Linked G U a a' b b'
  obtain ⟨x₁, hx₁, x₂, hx₂, y₁, hy₁, y₂, hy₂, p, q, hp, hq, pU, qU, hpq, -, -, -, -⟩ :=
    two_paths (X := {a, a'}) (Y := {b, b'}) h2 (by rintro _ (rfl | rfl) <;> assumption)
      (by rintro _ (rfl | rfl) <;> assumption) (Set.nontrivial_pair h1) (Set.nontrivial_pair h3)
  have hx : x₁ ≠ x₂ := fun e => hpq x₁ p.start_mem_support (e ▸ q.start_mem_support)
  have hy : y₁ ≠ y₂ := fun e => hpq y₁ p.end_mem_support (e ▸ q.end_mem_support)
  have hqp : ∀ v ∈ q.support, v ∉ p.support := fun v h h' => hpq v h' h
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;> rcases hy₁ with rfl | rfl <;>
    rcases hy₂ with rfl | rfl <;> first
      | exact absurd rfl hx
      | exact absurd rfl hy
      | exact linked_of_paths h2 h4 h7 p q hp hq pU qU hpq
      | exact linked_of_paths h2 h4 h7 q p hq hp qU pU hqp
      | exact (linked_of_paths h2 h5 h6 p q hp hq pU qU hpq).swap
      | exact (linked_of_paths h2 h5 h6 q p hq hp qU pU hqp).swap

/-! ### Edges that can be contracted -/

section

/-- No two vertices of `S` separate the graph `G` on `S`. -/
private def Tri (S : Finset ℕ) (G : SimpleGraph ℕ) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, ∀ D ⊆ (S : Set ℕ), D.Nonempty → s ∉ D → t ∉ D →
    (∀ u ∈ D, ∀ v, G.Adj u v → v ∈ D ∨ v = s ∨ v = t) → ∀ v ∈ S, v ∈ D ∨ v = s ∨ v = t

/-- The set `D` is one side of a separation of `S` by `x`, `y` and `z`. -/
private def Bad (S : Finset ℕ) (G : SimpleGraph ℕ) (x y z : ℕ) (D : Set ℕ) : Prop :=
  D ⊆ (S : Set ℕ) ∧ D.Nonempty ∧ (x ∉ D ∧ y ∉ D ∧ z ∉ D) ∧ z ∈ S ∧
    (∀ u ∈ D, ∀ v, G.Adj u v → v ∈ D ∨ v = x ∨ v = y ∨ v = z) ∧
      ∃ v ∈ S, v ∉ D ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z

variable {S : Finset ℕ} {G : SimpleGraph ℕ}

/-- The other side of a separation. -/
private theorem Bad.compl {x y z : ℕ} {D : Set ℕ} (hS : ∀ a b, G.Adj a b → a ∈ S)
    (h : Bad S G x y z D) :
    Bad S G x y z {v | v ∈ S ∧ v ∉ D ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z} := by
  obtain ⟨hD, ⟨d, hd⟩, ⟨hx, hy, hz⟩, hzS, hc, r, hr⟩ := h
  refine ⟨fun v hv => hv.1, ⟨r, hr⟩, ⟨by simp, by simp, by simp⟩, hzS, fun u hu v huv => ?_,
    d, hD hd, fun h => h.2.1 hd, fun e => hx (e ▸ hd), fun e => hy (e ▸ hd), fun e => hz (e ▸ hd)⟩
  by_cases hv : v ∈ D
  · have := hc v hv u huv.symm
    obtain ⟨-, h1, h2, h3, h4⟩ := hu
    tauto
  · have hvS := hS v u huv.symm
    simp only [Set.mem_ofPred_eq]
    tauto

/-- There is no smallest separation by two adjacent vertices and a third one, if every edge has
one and two vertices never separate. -/
private theorem no_smallest_bad (hS : ∀ a b, G.Adj a b → a ∈ S) (h3 : Tri S G)
    (hbad : ∀ x y, G.Adj x y → ∃ z D, Bad S G x y z D) :
    ∀ n x y z D, G.Adj x y → Bad S G x y z D → D.ncard = n → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y z D hxy hB hn
  obtain ⟨hD, hne, ⟨hx, hy, hz⟩, hzS, hc, r, hrS, hrD, hrx, hry, hrz⟩ := hB
  obtain ⟨v, hv, hzv⟩ : ∃ v ∈ D, G.Adj z v := by
    by_contra! h
    have := h3 x (hS _ _ hxy) y (hS _ _ hxy.symm) D hD hne hx hy (fun u hu w huw => by
      rcases hc u hu w huw with h' | h' | h' | rfl
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr h')
      · exact absurd huw.symm (h u hu)) r hrS
    tauto
  obtain ⟨w, E, hE⟩ := hbad z v hzv
  obtain ⟨F, hF, hxF, hyF⟩ : ∃ F, Bad S G z v w F ∧ x ∉ F ∧ y ∉ F := by
    by_cases hxE : x ∈ E
    · refine ⟨_, hE.compl hS, fun h => h.2.1 hxE, fun h => ?_⟩
      have := hE.2.2.2.2.1 x hxE y hxy
      obtain ⟨-, h1, h2, h3, h4⟩ := h
      tauto
    · by_cases hyE : y ∈ E
      · refine ⟨_, hE.compl hS, fun h => ?_, fun h => h.2.1 hyE⟩
        have := hE.2.2.2.2.1 y hyE x hxy.symm
        obtain ⟨-, h1, h2, h3, h4⟩ := h
        tauto
      · exact ⟨E, hE, hxE, hyE⟩
  obtain ⟨hFS, hFne, ⟨hzF, hvF, hwF⟩, hwS, hcF, r', hrS', hrF', h1, h2, h3'⟩ := hF
  obtain ⟨u, hu, hvu⟩ : ∃ u ∈ F, G.Adj v u := by
    by_contra! h
    have := h3 z hzS w hwS F hFS hFne hzF hwF (fun u hu q huq => by
      rcases hcF u hu q huq with h' | h' | rfl | h'
      · exact .inl h'
      · exact .inr (.inl h')
      · exact absurd huq.symm (h u hu)
      · exact .inr (.inr h')) r' hrS'
    tauto
  have huD : u ∈ D := by
    rcases hc v hv u hvu with h | rfl | rfl | rfl
    · exact h
    · exact absurd hu hxF
    · exact absurd hu hyF
    · exact absurd hu hzF
  have hlt : (F ∩ D).ncard < n := by
    rw [← hn]
    refine Set.ncard_lt_ncard ⟨Set.inter_subset_right, fun h => hvF (h hv).1⟩
      (S.finite_toSet.subset hD)
  refine ih _ hlt z v w (F ∩ D) hzv ⟨Set.inter_subset_right.trans hD, ⟨u, hu, huD⟩,
    ⟨fun h => hzF h.1, fun h => hvF h.1, fun h => hwF h.1⟩, hwS, fun p hp q hpq => ?_,
    r', hrS', fun h => hrF' h.1, h1, h2, h3'⟩ rfl
  rcases hcF p hp.1 q hpq with h | h | h | h
  · rcases hc p hp.2 q hpq with h' | rfl | rfl | rfl
    · exact .inl ⟨h, h'⟩
    · exact absurd h hxF
    · exact absurd h hyF
    · exact absurd h hzF
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- Some edge has no separation by its ends and a third vertex. -/
private theorem exists_good_edge (hS : ∀ a b, G.Adj a b → a ∈ S) (h3 : Tri S G)
    (hne : ∃ a b, G.Adj a b) :
    ∃ x y, G.Adj x y ∧ ∀ z D, ¬Bad S G x y z D := by
  by_contra! h
  obtain ⟨a, b, hab⟩ := hne
  obtain ⟨z, D, hD⟩ := h a b hab
  exact no_smallest_bad hS h3 h _ a b z D hab hD rfl

/-- Contracting an edge without a separation by its ends and a third vertex keeps the property that
no two vertices separate. -/
private theorem tri_ctr {x y : ℕ} (hS : ∀ a b, G.Adj a b → a ∈ S) (h3 : Tri S G) (hxy : G.Adj x y)
    (hg : ∀ z D, ¬Bad S G x y z D) : Tri (S.erase y) (ctr G x y) := by
  intro s hs t ht D hD hne hsD htD hc v hv
  have hne' := hxy.ne
  have hxS := hS _ _ hxy
  have hyS := hS _ _ hxy.symm
  obtain ⟨hsy, hsS⟩ := Finset.mem_erase.1 hs
  obtain ⟨hty, htS⟩ := Finset.mem_erase.1 ht
  obtain ⟨hvy, hvS⟩ := Finset.mem_erase.1 hv
  have hDS : D ⊆ (S : Set ℕ) := fun u hu => (Finset.mem_erase.1 (hD hu)).2
  have hyD : y ∉ D := fun h => (Finset.mem_erase.1 (hD h)).1 rfl
  have step : ∀ u ∈ D, ∀ w, G.Adj u w → w ≠ y → w ∈ D ∨ w = s ∨ w = t := fun u hu w h hw =>
    hc u hu w ((ctr_adj hne').2 ⟨h.ne, fun e => hyD (e ▸ hu), hw, .inl h⟩)
  by_cases hxD : x ∈ D
  · have := h3 s hsS t htS (insert y D) (Set.insert_subset hyS hDS) ⟨y, .inl rfl⟩
      (by simp [hsy, hsD]) (by simp [hty, htD]) (fun u hu w huw => ?_) v hvS
    · simp only [Set.mem_insert_iff] at this
      tauto
    · by_cases hw : w = y
      · exact .inl (.inl hw)
      · rcases hu with rfl | hu
        · by_cases hwx : w = x
          · exact .inl (.inr (hwx ▸ hxD))
          · have hxw := (ctr_adj hne').2 ⟨Ne.symm hwx, hne', hw, .inr (.inl ⟨rfl, huw⟩)⟩
            exact (hc x hxD w hxw).imp .inr id
        · exact (step u hu w huw hw).imp .inr id
  · by_cases hst : s = x ∨ t = x
    · obtain ⟨z, hzS, hzD, hz⟩ : ∃ z ∈ S, z ∉ D ∧ ∀ w, (w = s ∨ w = t) ↔ w = x ∨ w = z := by
        rcases hst with rfl | rfl
        · exact ⟨t, htS, htD, fun _ => Iff.rfl⟩
        · exact ⟨s, hsS, hsD, fun _ => or_comm⟩
      by_contra hcon
      refine hg z D ⟨hDS, hne, ⟨hxD, hyD, hzD⟩, hzS, fun u hu w huw => ?_, v, hvS, ?_⟩
      · by_cases hw : w = y
        · exact .inr (.inr (.inl hw))
        · rcases step u hu w huw hw with h | h
          · exact .inl h
          · rcases (hz w).1 h with h | h <;> tauto
      · exact ⟨fun h => hcon (.inl h), fun h => hcon (.inr ((hz v).2 (.inl h))), hvy,
          fun h => hcon (.inr ((hz v).2 (.inr h)))⟩
    · have hnx : ∀ u ∈ D, ¬G.Adj u y := fun u hu h => by
        have := hc u hu x ((ctr_adj hne').2 ⟨fun e => hxD (e ▸ hu), fun e => hyD (e ▸ hu), hne',
          .inr (.inr ⟨rfl, h⟩)⟩)
        have : x = s ∨ x = t := this.resolve_left hxD
        exact hst (this.imp Eq.symm Eq.symm)
      exact h3 s hsS t htS D hDS hne hsD htD (fun u hu w huw =>
        step u hu w huw fun e => hnx u hu (e ▸ huw)) v hvS

/-- A model in the contraction of an edge gives a model in the graph. -/
private theorem model_of_ctr {x y : ℕ} (hxy : G.Adj x y) (h : Model (ctr G x y)) : Model G := by
  refine Model.lift (H := ctr G x y) Set.univ (fun v => if v = y then x else v) ?_ ?_ h
  · intro w w' hw
    obtain ⟨h, h1, h2, h' | ⟨rfl, h'⟩ | ⟨rfl, h'⟩⟩ := (ctr_adj hxy.ne).1 hw
    · exact ⟨w, trivial, w', trivial, by simp [h1], by simp [h2], h'⟩
    · exact ⟨y, trivial, w', trivial, by simp, by simp [h2], h'⟩
    · exact ⟨w, trivial, y, trivial, by simp [h1], by simp, h'⟩
  · rintro w ⟨v, -, hv⟩
    by_cases hw : w = x
    · have : {v | v ∈ Set.univ ∧ (if v = y then x else v) = w} = {x} ∪ {y} := by
        ext v
        simp only [Set.mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
        split_ifs with h
        · simp [h, hw]
        · simp [h, hw]
      rw [this]
      exact (con_singleton x).union (con_singleton y) (.inl ⟨x, rfl, y, rfl, hxy⟩)
    · have hwy : w ≠ y := by
        rintro rfl
        split_ifs at hv with h
        · exact hw hv.symm
        · exact h hv
      have : {v | v ∈ Set.univ ∧ (if v = y then x else v) = w} = {w} := by
        ext v
        by_cases h : v = y
        · simp [h, Ne.symm hw, Ne.symm hwy]
        · simp [h]
      rw [this]
      exact con_singleton w

/-- A graph that contains the edges of a graph with a model has a model. -/
private theorem model_mono {G H : SimpleGraph ℕ} (h : ∀ a b, H.Adj a b → G.Adj a b) (hM : Model H) :
    Model G := by
  refine Model.lift (H := H) Set.univ id (fun w w' hw => ⟨w, trivial, w', trivial, rfl, rfl,
    h _ _ hw⟩) (fun w _ => ?_) hM
  have : {v | v ∈ Set.univ ∧ id v = w} = {w} := by ext; simp
  rw [this]
  exact con_singleton w

/-- Six disjoint connected sets with nine links form a model. -/
private theorem model_of_sets {A₀ A₁ A₂ B₀ B₁ B₂ : Set ℕ}
    (hc : (Con G A₀ ∧ Con G A₁ ∧ Con G A₂) ∧ Con G B₀ ∧ Con G B₁ ∧ Con G B₂)
    (dA : Disjoint A₀ A₁ ∧ Disjoint A₀ A₂ ∧ Disjoint A₁ A₂)
    (dB : Disjoint B₀ B₁ ∧ Disjoint B₀ B₂ ∧ Disjoint B₁ B₂)
    (d₀ : Disjoint A₀ B₀ ∧ Disjoint A₀ B₁ ∧ Disjoint A₀ B₂)
    (d₁ : Disjoint A₁ B₀ ∧ Disjoint A₁ B₁ ∧ Disjoint A₁ B₂)
    (d₂ : Disjoint A₂ B₀ ∧ Disjoint A₂ B₁ ∧ Disjoint A₂ B₂)
    (l₀ : Lk G A₀ B₀ ∧ Lk G A₀ B₁ ∧ Lk G A₀ B₂) (l₁ : Lk G A₁ B₀ ∧ Lk G A₁ B₁ ∧ Lk G A₁ B₂)
    (l₂ : Lk G A₂ B₀ ∧ Lk G A₂ B₁ ∧ Lk G A₂ B₂) : Model G := by
  refine ⟨![A₀, A₁, A₂], ![B₀, B₁, B₂], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [hc]
  · intro i; fin_cases i <;> simp [hc]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [dA, dA.1.symm,
      dA.2.1.symm, dA.2.2.symm]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [dB, dB.1.symm,
      dB.2.1.symm, dB.2.2.symm]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [d₀, d₁, d₂]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [l₀, l₁, l₂]

/-- A four-cycle through the neighbours of two adjacent vertices, in alternating order, gives a
model. -/
private theorem model_of_four_cycle {x y a a' b b' : ℕ} {A B A' B' : Set ℕ} (hxy : G.Adj x y)
    (hx : x ∉ A ∧ x ∉ B ∧ x ∉ A' ∧ x ∉ B') (hy : y ∉ A ∧ y ∉ B ∧ y ∉ A' ∧ y ∉ B')
    (hd : Disjoint A B ∧ Disjoint A A' ∧ Disjoint A B' ∧ Disjoint B A' ∧ Disjoint B B' ∧
      Disjoint A' B') (hc : Con G A ∧ Con G B ∧ Con G A' ∧ Con G B')
    (hm : a ∈ A ∧ b ∈ B ∧ a' ∈ A' ∧ b' ∈ B')
    (hl : Lk G A B ∧ Lk G B A' ∧ Lk G A' B' ∧ Lk G B' A)
    (ha : G.Adj x a) (ha' : G.Adj x a') (hb : G.Adj y b) (hb' : G.Adj y b') : Model G := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hd
  obtain ⟨c1, c2, c3, c4⟩ := hc
  obtain ⟨l1, l2, l3, l4⟩ := hl
  refine model_of_sets (A₀ := {x}) (A₁ := B) (A₂ := B') (B₀ := {y}) (B₁ := A) (B₂ := A')
    ⟨⟨con_singleton _, c2, c4⟩, con_singleton _, c1, c3⟩ ⟨?_, ?_, d5⟩ ⟨?_, ?_, d2⟩ ⟨?_, ?_, ?_⟩
    ⟨?_, d1.symm, d4⟩ ⟨?_, d3.symm, d6.symm⟩ ⟨⟨x, rfl, y, rfl, hxy⟩, ⟨x, rfl, a, hm.1, ha⟩,
      ⟨x, rfl, a', hm.2.2.1, ha'⟩⟩ ⟨⟨b, hm.2.1, y, rfl, hb.symm⟩, l1.symm, l2⟩
    ⟨⟨b', hm.2.2.2, y, rfl, hb'.symm⟩, l4, l3.symm⟩
  all_goals simp [hx, hy, hxy.ne]

/-! ### Graphs without a model -/

/-- A finite set whose edges leave it only into `T` has a connected part with this property. -/
private theorem exists_connected_part {T : Set ℕ} : ∀ n, ∀ D : Set ℕ, D.Finite → D.ncard = n →
    D.Nonempty → (∀ u ∈ D, ∀ v, G.Adj u v → v ∈ D ∨ v ∈ T) →
    ∃ C ⊆ D, C.Nonempty ∧ (∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C ∨ v ∈ T) ∧ Con G C := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D hf hn hne hc
  by_cases hD : Con G D
  · exact ⟨D, subset_rfl, hne, hc, hD⟩
  · simp only [Con, hne, true_and, not_forall, exists_prop] at hD
    obtain ⟨D', hD', hne', hc', hnot⟩ := hD
    obtain ⟨C, h1, h2⟩ := ih _ (hn ▸ Set.ncard_lt_ncard ⟨hD', hnot⟩ hf) D' (hf.subset hD') rfl hne'
      fun u hu v huv => (hc u (hD' hu) v huv).imp_left fun h => hc' u hu v h huv
    exact ⟨C, h1.trans hD', h2⟩

/-- An end of an edge has two further neighbours if no two vertices separate a graph with at least
four vertices. -/
private theorem two_neighbors {x y : ℕ} (hS : ∀ a b, G.Adj a b → a ∈ S) (h3 : Tri S G)
    (hxy : G.Adj x y) (h4 : 4 ≤ S.card) : ∃ a a', a ≠ a' ∧ a ≠ y ∧ a' ≠ y ∧ G.Adj x a ∧ G.Adj x
      a' := by
  by_contra! h
  have hxS := hS _ _ hxy
  have hyS := hS _ _ hxy.symm
  obtain ⟨p, hpS, hpx, hp⟩ : ∃ p ∈ S, p ≠ x ∧ ∀ v, G.Adj x v → v = y ∨ v = p := by
    by_cases h' : ∃ p, p ≠ y ∧ G.Adj x p
    · obtain ⟨p, hpy, hp⟩ := h'
      refine ⟨p, hS _ _ hp.symm, hp.ne', fun v hv => ?_⟩
      by_contra! hcon
      exact h p v (Ne.symm hcon.2) hpy hcon.1 hp hv
    · push Not at h'
      exact ⟨y, hyS, hxy.ne', fun v hv => .inl (by by_contra hcon; exact h' v hcon hv)⟩
  have := h3 y hyS p hpS {x} (by simpa using hxS) ⟨x, rfl⟩ (by simpa using hxy.ne') (by simpa)
    (by rintro _ rfl v hv; exact .inr (hp v hv))
  have hsub : S ⊆ {x, y, p} := fun v hv => by simpa using this v hv
  have := (Finset.card_le_card hsub).trans Finset.card_le_three
  omega

/-- A graph with six vertices whose contraction is complete has a model. -/
private theorem model_of_complete_ctr {x y : ℕ} (hS : ∀ a b, G.Adj a b → a ∈ S) (h3 : Tri S G)
    (hxy : G.Adj x y) (h6 : (S.erase y).card = 5)
    (hc : ∀ a ∈ S.erase y, ∀ b ∈ S.erase y, a ≠ b → (ctr G x y).Adj a b) : Model G := by
  classical
  have hxS := hS _ _ hxy
  have hyS := hS _ _ hxy.symm
  have hxS' : x ∈ S.erase y := Finset.mem_erase.2 ⟨hxy.ne, hxS⟩
  have h4 : ((S.erase y).erase x).card = 4 := by rw [Finset.card_erase_of_mem hxS']; omega
  have h5 : 4 ≤ S.card := by
    have := Finset.card_erase_of_mem hyS
    omega
  let e := (Finset.equivFinOfCardEq h4).symm
  have he : ∀ i, (e i).1 ≠ x ∧ (e i).1 ∈ S.erase y := fun i => Finset.mem_erase.1 (e i).2
  have hey : ∀ i, (e i).1 ≠ y := fun i => (Finset.mem_erase.1 (he i).2).1
  have sur : ∀ v, G.Adj x v ∨ G.Adj y v → v ≠ x → v ≠ y → ∃ i, (e i).1 = v := fun v hv h h' => by
    have : v ∈ (S.erase y).erase x := by
      refine Finset.mem_erase.2 ⟨h, Finset.mem_erase.2 ⟨h', ?_⟩⟩
      rcases hv with hv | hv <;> exact hS _ _ hv.symm
    exact ⟨e.symm ⟨v, this⟩, by simp⟩
  have inj : ∀ {i j}, i ≠ j → (e i).1 ≠ (e j).1 := fun h h' => h (e.injective (Subtype.ext h'))
  have key : ∀ f g : Fin 4 → Bool, (∀ i, f i = true ∨ g i = true) →
      (∃ i j, i ≠ j ∧ f i = true ∧ f j = true) → (∃ i j, i ≠ j ∧ g i = true ∧ g j = true) →
      ∃ i i' j j', (i ≠ i' ∧ j ≠ j' ∧ i ≠ j ∧ i ≠ j' ∧ i' ≠ j ∧ i' ≠ j') ∧ f i = true ∧
        f i' = true ∧ g j = true ∧ g j' = true := by decide +kernel
  obtain ⟨i, i', j, j', ⟨n1, n2, n3, n4, n5, n6⟩, h1, h2, h1', h2'⟩ :=
    key (fun i => decide (G.Adj x (e i))) (fun i => decide (G.Adj y (e i))) (fun i => by
      obtain ⟨-, -, -, h | ⟨-, h⟩ | ⟨h, -⟩⟩ :=
        (ctr_adj hxy.ne).1 (hc x hxS' _ (he i).2 (he i).1.symm)
      · exact .inl (by simpa using h)
      · exact .inr (by simpa using h)
      · exact absurd h (he i).1) (by
      obtain ⟨a, a', h, ha, ha', h1, h2⟩ := two_neighbors hS h3 hxy h5
      obtain ⟨i, rfl⟩ := sur a (.inl h1) h1.ne' ha
      obtain ⟨j, rfl⟩ := sur a' (.inl h2) h2.ne' ha'
      exact ⟨i, j, fun e => h (by rw [e]), by simpa using h1, by simpa using h2⟩) (by
      obtain ⟨a, a', h, ha, ha', h1, h2⟩ := two_neighbors hS h3 hxy.symm h5
      obtain ⟨i, rfl⟩ := sur a (.inr h1) ha h1.ne'
      obtain ⟨j, rfl⟩ := sur a' (.inr h2) ha' h2.ne'
      exact ⟨i, j, fun e => h (by rw [e]), by simpa using h1, by simpa using h2⟩)
  simp only [decide_eq_true_eq] at h1 h2 h1' h2'
  have lk : ∀ {i j}, i ≠ j → Lk G {(e i).1} {(e j).1} := fun {i j} h => by
    obtain ⟨-, -, -, h | ⟨h, -⟩ | ⟨h, -⟩⟩ :=
      (ctr_adj hxy.ne).1 (hc _ (he i).2 _ (he j).2 (inj h))
    · exact ⟨_, rfl, _, rfl, h⟩
    · exact absurd h (he i).1
    · exact absurd h (he j).1
  refine model_of_four_cycle (A := {(e i).1}) (A' := {(e i').1}) (B := {(e j).1}) (B' := {(e j').1})
    hxy ?_ ?_ ?_ ⟨con_singleton _, con_singleton _, con_singleton _, con_singleton _⟩
    ⟨rfl, rfl, rfl, rfl⟩ ⟨lk n3, lk n5.symm, lk n6, lk n4.symm⟩ h1 h2 h1' h2'
  · simp [fun i => (he i).1.symm]
  · simp [fun i => (hey i).symm]
  · simp [inj n1, inj n2, inj n3, inj n4, inj n5.symm, inj n6]

/-- Two adjacent vertices with the same three further neighbours occur only in the complete graph
with five vertices. -/
private theorem not_three_common {x y p q r : ℕ} (hS : ∀ a b, G.Adj a b → a ∈ S) (h3 : Tri S G)
    (hxy : G.Adj x y) (hg : ∀ z D, ¬Bad S G x y z D) (hM : ¬Model G)
    (h6 : ¬(S.card = 5 ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b)) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (hx : ∀ v, v ≠ y → (G.Adj x v ↔ v = p ∨ v = q ∨ v = r))
    (hy : ∀ v, v ≠ x → (G.Adj y v ↔ v = p ∨ v = q ∨ v = r)) : False := by
  have hxS := hS _ _ hxy
  have hyS := hS _ _ hxy.symm
  have ne : ∀ v, (v = p ∨ v = q ∨ v = r) → v ≠ x ∧ v ≠ y := fun v hv => by
    constructor
    · rintro rfl
      exact G.irrefl ((hx v hxy.ne).2 hv)
    · rintro rfl
      exact G.irrefl ((hy v hxy.ne').2 hv)
  have ax : ∀ v, (v = p ∨ v = q ∨ v = r) → G.Adj x v := fun v hv => (hx v (ne v hv).2).2 hv
  have ay : ∀ v, (v = p ∨ v = q ∨ v = r) → G.Adj y v := fun v hv => (hy v (ne v hv).1).2 hv
  have mS : ∀ v, (v = p ∨ v = q ∨ v = r) → v ∈ S := fun v hv => hS _ _ (ax v hv).symm
  let W : Set ℕ := {v | v ∈ S ∧ v ≠ x ∧ v ≠ y ∧ v ≠ p ∧ v ≠ q ∧ v ≠ r}
  by_cases hW : W.Nonempty
  · obtain ⟨C, hCW, hne, hc, hC⟩ := exists_connected_part (G := G)
      (T := {v | v = p ∨ v = q ∨ v = r}) _ W
      (S.finite_toSet.subset fun v hv => hv.1) rfl hW (fun u hu v huv => by
        obtain ⟨-, u1, u2, u3⟩ := hu
        by_cases h1 : v = x
        · subst h1
          have := (hx u u2).1 huv.symm
          tauto
        · by_cases h2 : v = y
          · subst h2
            have := (hy u u1).1 huv.symm
            tauto
          · have := hS _ _ huv.symm
            simp only [W, Set.mem_ofPred_eq]
            tauto)
    have hCS : C ⊆ (S : Set ℕ) := fun v hv => (hCW hv).1
    have nC : ∀ v, (v = x ∨ v = y ∨ v = p ∨ v = q ∨ v = r) → v ∉ C := fun v hv h => by
      have := hCW h
      simp only [W, Set.mem_ofPred_eq] at this
      tauto
    -- a part linked to only two of the three neighbours would be separated by them
    have lk : ∀ a b c, (∀ v, (v = p ∨ v = q ∨ v = r) ↔ (v = a ∨ v = b ∨ v = c)) →
        Lk G {a} C := by
      intro a b c habc
      by_contra hcon
      have := h3 b (mS b ((habc b).2 (by tauto))) c (mS c ((habc c).2 (by tauto))) C hCS hne
        (nC b (.inr (.inr ((habc b).2 (by tauto))))) (nC c (.inr (.inr ((habc c).2 (by tauto)))))
        (fun u hu v huv => (hc u hu v huv).imp_right fun h => by
          rcases (habc v).1 h with rfl | h | h
          · exact absurd ⟨v, rfl, u, hu, huv.symm⟩ hcon
          · exact .inl h
          · exact .inr h) x hxS
      rcases this with h | rfl | rfl
      · exact nC x (.inl rfl) h
      · exact (ne x ((habc x).2 (by tauto))).1 rfl
      · exact (ne x ((habc x).2 (by tauto))).1 rfl
    refine hM (model_of_sets (A₀ := {p}) (A₁ := {q}) (A₂ := {r}) (B₀ := {x}) (B₁ := {y}) (B₂ := C)
      ⟨⟨con_singleton _, con_singleton _, con_singleton _⟩, con_singleton _, con_singleton _, hC⟩
      (by simp [hpq, hpr, hqr]) (by simp [hxy.ne, nC]) (by simp [ne, nC]) (by simp [ne, nC])
      (by simp [ne, nC]) ⟨⟨p, rfl, x, rfl, (ax p (by tauto)).symm⟩,
        ⟨p, rfl, y, rfl, (ay p (by tauto)).symm⟩, lk p q r fun v => Iff.rfl⟩
      ⟨⟨q, rfl, x, rfl, (ax q (by tauto)).symm⟩, ⟨q, rfl, y, rfl, (ay q (by tauto)).symm⟩,
        lk q p r fun v => by tauto⟩
      ⟨⟨r, rfl, x, rfl, (ax r (by tauto)).symm⟩, ⟨r, rfl, y, rfl, (ay r (by tauto)).symm⟩,
        lk r p q fun v => by tauto⟩)
  · have hall : ∀ v ∈ S, v = x ∨ v = y ∨ v = p ∨ v = q ∨ v = r := fun v hv => by
      by_contra hcon
      exact hW ⟨v, hv, by tauto⟩
    refine h6 ⟨?_, ?_⟩
    · have : S = {x, y, p, q, r} := by
        ext v
        simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨hall v, ?_⟩
        rintro (rfl | rfl | h)
        · exact hxS
        · exact hyS
        · exact mS v h
      rw [this]
      have n1 := ne p (by tauto)
      have n2 := ne q (by tauto)
      have n3 := ne r (by tauto)
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hpq, hpr, hqr, n1.1.symm, n1.2.symm, n2.1.symm, n2.2.symm, n3.1.symm, n3.2.symm,
          hxy.ne]
    · -- two of the three neighbours that are not adjacent are separated by the edge and the third
      have key : ∀ a b c, (∀ v, (v = p ∨ v = q ∨ v = r) ↔ (v = a ∨ v = b ∨ v = c)) → a ≠ b →
          a ≠ c → b ≠ c → G.Adj a b := by
        intro a b c habc hab hac hbc
        by_contra hcon
        have na := ne a ((habc a).2 (by tauto))
        have nb := ne b ((habc b).2 (by tauto))
        refine hg c {a} ⟨by simpa using mS a ((habc a).2 (by tauto)), ⟨a, rfl⟩,
          by simp [na.1.symm, na.2.symm, hac.symm], mS c ((habc c).2 (by tauto)), ?_, b,
          mS b ((habc b).2 (by tauto)), by simp [hab.symm], nb.1, nb.2, hbc⟩
        rintro _ rfl v hv
        rcases hall v (hS _ _ hv.symm) with h | h | h
        · tauto
        · tauto
        · rcases (habc v).1 h with rfl | rfl | rfl
          · exact .inl rfl
          · exact absurd hv hcon
          · tauto
      have k1 := key p q r (fun v => Iff.rfl) hpq hpr hqr
      have k2 := key p r q (fun v => by tauto) hpr hpq hqr.symm
      have k3 := key q r p (fun v => by tauto) hqr hpq.symm hpr.symm
      intro a ha b hb hab
      rcases hall a ha with rfl | rfl | ha
      · rcases hall b hb with rfl | rfl | hb
        · exact absurd rfl hab
        · exact hxy
        · exact ax b hb
      · rcases hall b hb with rfl | rfl | hb
        · exact hxy.symm
        · exact absurd rfl hab
        · exact ay b hb
      · rcases hall b hb with rfl | rfl | hb
        · exact (ax a ha).symm
        · exact (ay a ha).symm
        · rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            first | exact absurd rfl hab | assumption | (apply SimpleGraph.Adj.symm; assumption)

/-- A graph in which no two vertices separate, without a model, has a drawing certificate unless
it is the complete graph with five vertices. -/
private theorem drawT_of_tri : ∀ n, ∀ (S : Finset ℕ) (G : SimpleGraph ℕ), S.card = n →
    (∀ a b, G.Adj a b → a ∈ S) → Tri S G → ¬Model G →
    ¬(S.card = 5 ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b) → DrawT G := by
  intro n
  induction n with
  | zero =>
    intro S G hn hS _ _ _
    rw [Finset.card_eq_zero] at hn
    exact ⟨lt2, fun _ _ _ => 0, fun a b h => lt2_add h, fun _ _ _ => rfl,
      fun a b _ _ h => by simpa [hn] using hS a b h⟩
  | succ n ih =>
  intro S G hn hS h3 hM h6
  by_cases h4 : S.card ≤ 3
  · refine ⟨lt2, fun _ _ _ => 0, fun a b h => lt2_add h, fun _ _ _ => rfl,
      fun a b c d h h' h1 h2 h3 h4' => ?_⟩
    · have hsub : ({a, b, c, d} : Finset ℕ) ⊆ S := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact hS _ _ h
        · exact hS _ _ h.symm
        · exact hS _ _ h'
        · exact hS _ _ h'.symm
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] at this
      · omega
      all_goals simp [h.ne, h'.ne, h1, h2, h3, h4']
  · have hne : ∃ a b, G.Adj a b := by
      by_contra! hcon
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < S.card by omega)
      have := h3 b hb b hb {a} (by simpa using ha) ⟨a, rfl⟩ (by simpa using hab.symm)
        (by simpa using hab.symm) (fun u _ v h => absurd h (hcon u v))
      have hsub : S ⊆ {a, b} := fun v hv => by simpa using this v hv
      have := (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    obtain ⟨x, y, hxy, hg⟩ := exists_good_edge hS h3 hne
    have hxS := hS _ _ hxy
    have hyS := hS _ _ hxy.symm
    have hcard := Finset.card_erase_of_mem hyS
    have hD : DrawT (ctr G x y) := by
      refine ih (S.erase y) (ctr G x y) (by omega) (fun a b h => ?_) (tri_ctr hS h3 hxy hg)
        (fun h => hM (model_of_ctr hxy h)) fun h => hM (model_of_complete_ctr hS h3 hxy h.1 h.2)
      obtain ⟨-, h1, -, h | ⟨rfl, -⟩ | ⟨-, h⟩⟩ := (ctr_adj hxy.ne).1 h
      · exact Finset.mem_erase.2 ⟨h1, hS _ _ h⟩
      · exact Finset.mem_erase.2 ⟨h1, hxS⟩
      · exact Finset.mem_erase.2 ⟨h1, hS _ _ h⟩
    have h2 : ∀ z, ∀ D ⊆ (((S.erase y).erase x : Finset ℕ) : Set ℕ), D.Nonempty → z ∉ D →
        (∀ u ∈ D, ∀ v ∈ (S.erase y).erase x, G.Adj u v → v ∈ D ∨ v = z) →
        ∀ v ∈ (S.erase y).erase x, v ∈ D ∨ v = z := by
      intro z D hD hne hz hc v hv
      by_contra! hcon
      have hmem : ∀ w, w ∈ (S.erase y).erase x ↔ w ≠ x ∧ w ≠ y ∧ w ∈ S := fun w => by
        simp only [Finset.mem_erase]
      have hDx : x ∉ D := fun h => ((hmem x).1 (hD h)).1 rfl
      have hDy : y ∉ D := fun h => ((hmem y).1 (hD h)).2.1 rfl
      have hDS : D ⊆ (S : Set ℕ) := fun w hw => ((hmem w).1 (hD hw)).2.2
      obtain ⟨v1, v2, v3⟩ := (hmem v).1 hv
      have hc' : ∀ u ∈ D, ∀ w, G.Adj u w → w ∈ D ∨ w = x ∨ w = y ∨ (w = z ∧ w ∈ S) := by
        intro u hu w huw
        by_cases w1 : w = x
        · exact .inr (.inl w1)
        · by_cases w2 : w = y
          · exact .inr (.inr (.inl w2))
          · have wS := hS _ _ huw.symm
            exact (hc u hu w ((hmem w).2 ⟨w1, w2, wS⟩) huw).imp_right fun h => .inr (.inr ⟨h, wS⟩)
      by_cases hzS : z ∈ S
      · exact hg z D ⟨hDS, hne, ⟨hDx, hDy, hz⟩, hzS, fun u hu w huw => by
          have := hc' u hu w huw; tauto, v, v3, hcon.1, v1, v2, hcon.2⟩
      · refine hg x D ⟨hDS, hne, ⟨hDx, hDy, hDx⟩, hxS, fun u hu w huw => ?_, v, v3, hcon.1, v1, v2,
          v1⟩
        rcases hc' u hu w huw with h | h | h | ⟨rfl, h⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact absurd h hzS
    rcases drawT_of_ctr hxy hD (fun a a' b b' n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 h1 h2x h3x h4x => by
      have hmem : ∀ w, (G.Adj x w ∨ G.Adj y w) → w ≠ x → w ≠ y → w ∈ (S.erase y).erase x := by
        intro w hw w1 w2
        refine Finset.mem_erase.2 ⟨w1, Finset.mem_erase.2 ⟨w2, ?_⟩⟩
        rcases hw with hw | hw <;> exact hS _ _ hw.symm
      have nx : ∀ T : Set ℕ, T ⊆ (((S.erase y).erase x : Finset ℕ) : Set ℕ) → x ∉ T := fun T hT h =>
        (Finset.mem_erase.1 (hT h)).1 rfl
      have ny : ∀ T : Set ℕ, T ⊆ (((S.erase y).erase x : Finset ℕ) : Set ℕ) → y ∉ T := fun T hT h =>
        (Finset.mem_erase.1 (Finset.mem_erase.1 (hT h)).2).1 rfl
      rcases linked_or_four_cycle _ h2 (hmem a (.inl h1) h1.ne' n7) (hmem a' (.inl h2x) h2x.ne' n8)
        (hmem b (.inr h3x) n9 h3x.ne') (hmem b' (.inr h4x) n10 h4x.ne') n1 n2 n3 n4 n5 n6 with
        ⟨P, Q, hP, hQ, hd, cP, cQ, aP, aP', bQ, bQ'⟩ |
        ⟨A, B, A', B', ⟨sA, sB, sA', sB'⟩, hd, hc, hm, hl⟩
      · exact ⟨P, Q, hd, cP, cQ, aP, aP', bQ, bQ', nx P hP, ny P hP, nx Q hQ, ny Q hQ⟩
      · exact absurd (model_of_four_cycle hxy ⟨nx A sA, nx B sB, nx A' sA', nx B' sB'⟩
          ⟨ny A sA, ny B sB, ny A' sA', ny B' sB'⟩ hd hc hm hl h1 h2x h3x h4x) hM) with
      h | ⟨p, q, r, hpq, hpr, hqr, hx, hy⟩
    · exact h
    · exact (not_three_common hS h3 hxy hg hM h6 hpq hpr hqr hx hy).elim

/-- A model in a part with an added edge gives a model in the graph if a connected set outside the
part is linked to both ends of the edge. -/
private theorem model_of_part {S₀ C : Set ℕ} {s t : ℕ} (hs : s ∈ S₀) (ht : t ∈ S₀)
    (hd : Disjoint S₀ C) (hC : Con G C) (h1 : Lk G {s} C) (h2 : Lk G C {t})
      (h : Model (part G S₀ s t)) : Model G := by
  classical
  have nC : ∀ {v}, v ∈ S₀ → v ∉ C := fun h h' => Set.disjoint_left.1 hd h h'
  obtain ⟨c, hc, t', ht', hct⟩ := h2
  obtain rfl : t' = t := ht'
  refine Model.lift (H := part G S₀ s t') (S₀ ∪ C) (fun v => if v ∈ C then s else v) ?_ ?_ h
  · intro w w' hw
    rcases part_adj.1 hw with ⟨h1, h2, h3⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨w, .inl h1, w', .inl h2, by simp [nC h1], by simp [nC h2], h3⟩
    · exact ⟨c, .inr hc, w', .inl ht, by simp [hc], by simp [nC ht], hct⟩
    · exact ⟨w, .inl ht, c, .inr hc, by simp [nC ht], by simp [hc], hct.symm⟩
  · rintro w ⟨v, hv, hvw⟩
    by_cases hw : w = s
    · have : {v | v ∈ S₀ ∪ C ∧ (if v ∈ C then s else v) = w} = {s} ∪ C := by
        ext v
        by_cases h : v ∈ C
        · simp [h, hw]
        · simp only [Set.mem_union, h, or_false, ite_false, Set.mem_ofPred_eq,
            Set.mem_singleton_iff,
            hw, and_iff_right_iff_imp]
          rintro rfl
          exact hs
      rw [this]
      exact (con_singleton s).union hC (.inl h1)
    · have hwS : w ∈ S₀ := by
        split_ifs at hvw with h
        · exact absurd hvw.symm hw
        · exact hvw ▸ hv.resolve_right h
      have : {v | v ∈ S₀ ∪ C ∧ (if v ∈ C then s else v) = w} = {w} := by
        ext v
        by_cases h : v ∈ C
        · simp only [Set.mem_union, h, or_true, ite_true, Set.mem_ofPred_eq, true_and,
            Set.mem_singleton_iff]
          exact ⟨fun e => absurd e.symm hw, fun e => absurd (e ▸ h) (nC hwS)⟩
        · simp only [Set.mem_union, h, or_false, ite_false, Set.mem_ofPred_eq,
            Set.mem_singleton_iff,
            and_iff_right_iff_imp]
          rintro rfl
          exact hwS
      rw [this]
      exact con_singleton w

/-- If `s` and `t` separate `D` from another vertex of `S`, then the graph is covered by two smaller
parts that share only `s` and `t`. -/
private theorem exists_parts {s t : ℕ} {D : Set ℕ} (hS : ∀ a b, G.Adj a b → a ∈ S) (hs : s ∈ S)
    (ht : t ∈ S) (hD : D ⊆ (S : Set ℕ)) (hne : D.Nonempty) (hsD : s ∉ D) (htD : t ∉ D)
    (hc : ∀ u ∈ D, ∀ v, G.Adj u v → v ∈ D ∨ v = s ∨ v = t)
    (hr : ∃ r ∈ S, r ∉ D ∧ r ≠ s ∧ r ≠ t) :
    ∃ S₁ S₂ : Finset ℕ, S₁ ⊂ S ∧ S₂ ⊂ S ∧ S₁.card + S₂.card ≤ S.card + 2 ∧ s ∈ S₁ ∧ s ∈ S₂ ∧
      t ∈ S₁ ∧ t ∈ S₂ ∧ (∀ w ∈ S₁, w ∈ S₂ → w = s ∨ w = t) ∧
      (∀ a b, G.Adj a b → (a ∈ S₁ ∧ b ∈ S₁) ∨ (a ∈ S₂ ∧ b ∈ S₂)) ∧
      (∀ w, w ∈ S₁ ↔ w ∈ D ∨ w = s ∨ w = t) ∧ ∀ w, w ∈ S₂ ↔ w ∈ S ∧ w ∉ D := by
  classical
  obtain ⟨d, hd⟩ := hne
  obtain ⟨r, hrS, hr⟩ := hr
  have m₁ : ∀ w, w ∈ (S.filter fun w => w ∈ D ∨ w = s ∨ w = t) ↔ w ∈ D ∨ w = s ∨ w = t := by
    intro w
    rw [Finset.mem_filter, and_iff_right_iff_imp]
    rintro (h | rfl | rfl)
    · exact hD h
    · exact hs
    · exact ht
  have m₂ : ∀ w, w ∈ (S.filter fun w => w ∉ D) ↔ w ∈ S ∧ w ∉ D := fun w => Finset.mem_filter
  refine ⟨_, _, ⟨Finset.filter_subset _ _, fun h => ?_⟩, ⟨Finset.filter_subset _ _, fun h => ?_⟩,
    ?_, (m₁ s).2 (by tauto), (m₂ s).2 ⟨hs, hsD⟩, (m₁ t).2 (by tauto), (m₂ t).2 ⟨ht, htD⟩, ?_, ?_,
    m₁, m₂⟩
  · have := (m₁ r).1 (h hrS)
    tauto
  · exact ((m₂ d).1 (h (hD hd))).2 hd
  · have h1 := Finset.card_filter_add_card_filter_not (s := S) fun w => w ∈ D
    have h2 : (S.filter fun w => w ∈ D ∨ w = s ∨ w = t).card ≤
        (S.filter fun w => w ∈ D).card + 2 := by
      refine (Finset.card_le_card (t := (S.filter fun w => w ∈ D) ∪ {s, t}) fun w hw => ?_).trans
        ((Finset.card_union_le _ _).trans (by have := Finset.card_le_two (a := s) (b := t); omega))
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hw ⊢
      tauto
    omega
  · intro w h1 h2
    exact ((m₁ w).1 h1).resolve_left ((m₂ w).1 h2).2
  · intro a b hab
    by_cases ha : a ∈ D
    · exact .inl ⟨(m₁ a).2 (.inl ha), (m₁ b).2 (hc a ha b hab)⟩
    · by_cases hb : b ∈ D
      · exact .inl ⟨(m₁ a).2 (hc b hb a hab.symm), (m₁ b).2 (.inl hb)⟩
      · exact .inr ⟨(m₂ a).2 ⟨hS _ _ hab, ha⟩, (m₂ b).2 ⟨hS _ _ hab.symm, hb⟩⟩

/-- A graph without a model has at most five vertices, has a drawing certificate, or is glued from
two smaller graphs without a model along at most two vertices, joined by an edge in both. -/
private theorem exists_split {G : SimpleGraph ℕ} (S : Finset ℕ) (hS : ∀ a b, G.Adj a b → a ∈ S)
    (h : ¬Model G) :
    S.card ≤ 5 ∨ Draw G ∨ ∃ (S₁ S₂ : Finset ℕ) (s t : ℕ), S₁ ⊂ S ∧ S₂ ⊂ S ∧
      S₁.card + S₂.card ≤ S.card + 2 ∧ s ∈ S₁ ∧ s ∈ S₂ ∧ t ∈ S₁ ∧ t ∈ S₂ ∧
      (∀ w ∈ S₁, w ∈ S₂ → w = s ∨ w = t) ∧
      (∀ a b, G.Adj a b → (a ∈ S₁ ∧ b ∈ S₁) ∨ (a ∈ S₂ ∧ b ∈ S₂)) ∧
      ¬Model (part G S₁ s t) ∧ ¬Model (part G S₂ s t) := by
  by_cases h5 : S.card ≤ 5
  · exact .inl h5
  refine .inr ?_
  by_cases h3 : Tri S G
  · exact .inl (drawT_of_tri _ S G rfl hS h3 h fun h => h5 h.1.le).draw
  refine .inr ?_
  -- first look for a single separating vertex
  by_cases h1 : ∃ s ∈ S, ∃ D ⊆ (S : Set ℕ), D.Nonempty ∧ s ∉ D ∧
      (∀ u ∈ D, ∀ v, G.Adj u v → v ∈ D ∨ v = s) ∧ ∃ r ∈ S, r ∉ D ∧ r ≠ s
  · obtain ⟨s, hs, D, hD, hne, hsD, hc, r, hr, hrD, hrs⟩ := h1
    obtain ⟨S₁, S₂, g1, g2, g3, g4, g5, g6, g7, g8, g9, -⟩ := exists_parts hS hs hs hD hne hsD hsD
      (fun u hu v huv => (hc u hu v huv).imp_right .inl) ⟨r, hr, hrD, hrs, hrs⟩
    refine ⟨S₁, S₂, s, s, g1, g2, g3, g4, g5, g6, g7, g8, g9, fun hM => h ?_, fun hM => h ?_⟩ <;>
    · refine model_mono (fun a b hab => ?_) hM
      rcases part_adj.1 hab with ⟨-, -, h⟩ | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact h
      · exact absurd rfl hne
      · exact absurd rfl hne
  · -- otherwise a connected part of either side is linked to both separating vertices
    have side : ∀ {s t : ℕ} {D : Set ℕ}, s ∈ S → t ∈ S → s ≠ t → D ⊆ (S : Set ℕ) → D.Nonempty →
        s ∉ D → t ∉ D → (∀ u ∈ D, ∀ v, G.Adj u v → v ∈ D ∨ v = s ∨ v = t) →
        ∃ C ⊆ D, Con G C ∧ Lk G {s} C ∧ Lk G C {t} := by
      intro s t D hs ht hst hD hne hsD htD hc
      obtain ⟨C, hCD, hCne, hCc, hC⟩ := exists_connected_part (G := G) (T := {v | v = s ∨ v = t}) _
        D
        (S.finite_toSet.subset hD) rfl hne hc
      refine ⟨C, hCD, hC, ?_, ?_⟩ <;> by_contra hcon
      · refine h1 ⟨t, ht, C, hCD.trans hD, hCne, fun h => htD (hCD h), fun u hu v huv => ?_,
          s, hs, fun h => hsD (hCD h), hst⟩
        rcases hCc u hu v huv with h | rfl | h
        · exact .inl h
        · exact absurd ⟨v, rfl, u, hu, huv.symm⟩ hcon
        · exact .inr h
      · refine h1 ⟨s, hs, C, hCD.trans hD, hCne, fun h => hsD (hCD h), fun u hu v huv => ?_,
          t, ht, fun h => htD (hCD h), hst.symm⟩
        rcases hCc u hu v huv with h | h | rfl
        · exact .inl h
        · exact .inr h
        · exact absurd ⟨u, hu, v, rfl, huv⟩ hcon
    simp only [Tri, not_forall, not_or] at h3
    obtain ⟨s, hs, t, ht, D, hD, hne, hsD, htD, hc, r, hr, hrD, hrs, hrt⟩ := h3
    have hst : s ≠ t := by
      rintro rfl
      exact h1 ⟨s, hs, D, hD, hne, hsD, fun u hu v huv => (hc u hu v huv).imp_right (by simp),
        r, hr, hrD, hrs⟩
    obtain ⟨S₁, S₂, g1, g2, g3, g4, g5, g6, g7, g8, g9, m₁, m₂⟩ := exists_parts hS hs ht hD hne hsD
      htD hc
      ⟨r, hr, hrD, hrs, hrt⟩
    refine ⟨S₁, S₂, s, t, g1, g2, g3, g4, g5, g6, g7, g8, g9, fun hM => h ?_, fun hM => h ?_⟩
    · obtain ⟨C, hCD, hC, l1, l2⟩ := side (D := {v | v ∈ S ∧ v ∉ D ∧ v ≠ s ∧ v ≠ t}) hs ht hst
        (fun v hv => hv.1) ⟨r, hr, hrD, hrs, hrt⟩ (by simp) (by simp) (fun u hu v huv => by
          by_cases hv : v ∈ D
          · have := hc v hv u huv.symm
            obtain ⟨-, u1, u2, u3⟩ := hu
            tauto
          · have := hS _ _ huv.symm
            simp only [Set.mem_ofPred_eq]
            tauto)
      refine model_of_part (S₀ := S₁) g4 g6 (Set.disjoint_left.2 fun v hv hv' => ?_) hC l1 l2 hM
      have h' := hCD hv'
      have := (m₁ v).1 hv
      obtain ⟨-, u1, u2, u3⟩ := h'
      tauto
    · obtain ⟨C, hCD, hC, l1, l2⟩ := side hs ht hst hD hne hsD htD hc
      exact model_of_part (S₀ := S₂) g5 g7 (Set.disjoint_left.2 fun v hv hv' => ((m₂ v).1 hv).2
        (hCD hv'))
        hC l1 l2 hM

end

section

open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding PolyRaw

/-! ### The verifier -/

/-- A part of the decomposition: its vertices, its edges, and the pairs of an edge and a vertex
such that the edge passes an odd number of times above the vertex. -/
private abbrev Node := (List ℕ × List (ℕ × ℕ)) × List ((ℕ × ℕ) × ℕ)

/-- Whether the table `T` lists the edge `e`, in one of its two directions, with the vertex `v`. -/
private def passes (T : List ((ℕ × ℕ) × ℕ)) (e : ℕ × ℕ) (v : ℕ) : Bool :=
  decide ((e, v) ∈ T) || decide (((e.2, e.1), v) ∈ T)

/-- Whether the edges `e` and `f` have a common end or cross an even number of times. -/
private def evenPair (T : List ((ℕ × ℕ) × ℕ)) (e f : ℕ × ℕ) : Bool :=
  (decide (e.1 = f.1) || decide (e.1 = f.2) || decide (e.2 = f.1) || decide (e.2 = f.2)) ||
    decide (((passes T e f.1 ^^ passes T e f.2) ^^ (passes T f e.1 ^^ passes T f e.2)) =
      ((decide (e.1 < f.1) ^^ decide (e.1 < f.2)) ^^ (decide (e.2 < f.1) ^^ decide (e.2 < f.2))))

/-- Whether a part has at most five vertices or its table is a drawing. -/
private def isAtom (d : Node) : Bool :=
  decide (d.1.1.length < 6) || d.1.2.all fun e => d.1.2.all fun f => evenPair d.2 e f

/-- Whether the parts `c` and `c'`, glued at the vertices `u` and `v`, cover the part `d`. -/
private def isGlued (d c c' : Node) (u v : ℕ) : Bool :=
  (d.1.2.all fun e => decide (e ∈ c.1.2) || decide (e ∈ c'.1.2)) &&
    (c.1.1.all fun w => !decide (w ∈ c'.1.1) || (decide (w = u) || decide (w = v))) &&
    (decide (u = v) || (decide ((u, v) ∈ c.1.2) && decide ((u, v) ∈ c'.1.2)))

/-- Whether the part `d` arises from two smaller parts by gluing. -/
private def isSum (d c c' : Node) : Bool :=
  decide (c.1.1.length < d.1.1.length) && decide (c'.1.1.length < d.1.1.length) &&
    c.1.1.any fun u => c.1.1.any fun v => isGlued d c c' u v

/-- Whether the part `d` is justified by the list `L` of parts. -/
private def justified (L : List Node) (d : Node) : Bool :=
  (d.1.2.all fun e => decide (e.1 ∈ d.1.1) && decide (e.2 ∈ d.1.1)) &&
    (isAtom d || L.any fun c => L.any fun c' => isSum d c c')

/-- The verifier: the bound on the number of independent vertices is positive, the ends of every
edge are different vertices of the graph, all listed parts are justified, and one of them has the
edges of the instance. -/
private def verify (x : TriangleFreeIndependentSetInstance × List Node) : Bool :=
  (decide (0 < x.1.2.2) && x.1.2.1.all fun e =>
    (decide (e.1 < x.1.1) && decide (e.2 < x.1.1)) && !decide (e.1 = e.2)) &&
    ((x.2.all fun d => justified x.2 d) && x.2.any fun d => decide (d.1.2 = x.1.2.1))

/-! ### The verifier runs in polynomial time -/

variable {α : Type} [BitstringEncoding α]

private theorem poly_xor {p q : α → Bool} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw (fun a => p a ^^ q a) := boolOp xor hp hq

private theorem poly_over {T : α → List ((ℕ × ℕ) × ℕ)} {e : α → ℕ × ℕ} {v : α → ℕ} (hT : PolyRaw T)
    (he : PolyRaw e) (hv : PolyRaw v) : PolyRaw (fun a => passes (T a) (e a) (v a)) := by
  unfold passes
  fun_prop

private theorem poly_even {T : α → List ((ℕ × ℕ) × ℕ)} {e f : α → ℕ × ℕ} (hT : PolyRaw T)
    (he : PolyRaw e) (hf : PolyRaw f) : PolyRaw (fun a => evenPair (T a) (e a) (f a)) := by
  unfold evenPair
  refine or_comp (by fun_prop) (decide_eq (poly_xor (poly_xor ?_ ?_) (poly_xor ?_ ?_))
    (poly_xor (poly_xor ?_ ?_) (poly_xor ?_ ?_)))
  iterate 4 exact poly_over (by fun_prop) (by fun_prop) (by fun_prop)
  all_goals fun_prop

private theorem poly_atom {d : α → Node} (hd : PolyRaw d) : PolyRaw (fun a => isAtom (d a)) := by
  unfold isAtom
  refine or_comp (by fun_prop) (all_comp (by fun_prop) (all_comp (by fun_prop) ?_))
  exact poly_even (by fun_prop) (by fun_prop) (by fun_prop)

private theorem poly_glue {d c c' : α → Node} {u v : α → ℕ} (hd : PolyRaw d) (hc : PolyRaw c)
    (hc' : PolyRaw c') (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun a => isGlued (d a) (c a) (c' a) (u a) (v a)) := by
  unfold isGlued
  fun_prop

private theorem poly_sum {d c c' : α → Node} (hd : PolyRaw d) (hc : PolyRaw c) (hc' : PolyRaw c') :
    PolyRaw (fun a => isSum (d a) (c a) (c' a)) := by
  unfold isSum
  refine and_comp (by fun_prop) (any_comp (by fun_prop) (any_comp (by fun_prop) ?_))
  exact poly_glue (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

private theorem poly_node {L : α → List Node} {d : α → Node} (hL : PolyRaw L) (hd : PolyRaw d) :
    PolyRaw (fun a => justified (L a) (d a)) := by
  unfold justified
  refine and_comp (by fun_prop) (or_comp (poly_atom hd)
    (any_comp hL (any_comp (by fun_prop) ?_)))
  exact poly_sum (by fun_prop) (by fun_prop) (by fun_prop)

private theorem poly_verify : PolyRaw verify := by
  unfold verify
  exact and_comp (by fun_prop) (and_comp (all_comp (by fun_prop)
    (poly_node (by fun_prop) (by fun_prop))) (by fun_prop))

/-! ### Accepted parts have no model -/

/-- A Boolean as a residue modulo two. -/
private def bit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bit_xor (a b : Bool) : bit (a ^^ b) = bit a + bit b := by
  revert a b; decide

private theorem bit_inj {a b : Bool} : bit a = bit b ↔ a = b := by
  revert a b; decide

private theorem bit_lt (a b : ℕ) : bit (decide (a < b)) = lt2 a b := by
  simp [bit, lt2]

/-- What the test of two edges without a common end says. -/
private theorem evenPair_iff {T : List ((ℕ × ℕ) × ℕ)} {a b c d : ℕ} (h₁ : a ≠ c) (h₂ : a ≠ d)
    (h₃ : b ≠ c) (h₄ : b ≠ d) : evenPair T (a, b) (c, d) = true ↔
      bit (passes T (a, b) c) + bit (passes T (a, b) d) +
        (bit (passes T (c, d) a) + bit (passes T (c, d) b)) =
        lt2 a c + lt2 a d + (lt2 b c + lt2 b d) := by
  simp only [evenPair, h₁, h₂, h₃, h₄, decide_false, Bool.or_false, Bool.false_or,
    decide_eq_true_eq,
    ← bit_lt, ← bit_xor, bit_inj]

private theorem passes_swap (T : List ((ℕ × ℕ) × ℕ)) (a b v : ℕ) :
    passes T (a, b) v = passes T (b, a) v := by
  simp only [passes]
  exact Bool.or_comm _ _

/-- A table that passes the test is a drawing. -/
private theorem draw_of_table {E : List (ℕ × ℕ)} {T : List ((ℕ × ℕ) × ℕ)}
    (h : ∀ e ∈ E, ∀ f ∈ E, evenPair T e f = true) : Draw (gr E) := by
  refine ⟨fun a b v => bit (passes T (a, b) v),
    fun a b v => congrArg bit (passes_swap T a b v), ?_⟩
  intro a b c d hab hcd h₁ h₂ h₃ h₄
  simp only [gr, SimpleGraph.fromRel_adj] at hab hcd
  rcases hab.2 with e | e <;> rcases hcd.2 with f | f
  · exact (evenPair_iff h₁ h₂ h₃ h₄).1 (h _ e _ f)
  · have := (evenPair_iff h₂ h₁ h₄ h₃).1 (h _ e _ f)
    rw [passes_swap T d c, passes_swap T d c] at this
    linear_combination this
  · have := (evenPair_iff h₃ h₄ h₁ h₂).1 (h _ e _ f)
    rw [passes_swap T b a, passes_swap T b a] at this
    linear_combination this
  · have := (evenPair_iff h₄ h₃ h₂ h₁).1 (h _ e _ f)
    rw [passes_swap T b a, passes_swap T b a, passes_swap T d c, passes_swap T d c] at this
    linear_combination this

private theorem gr_adj {E : List (ℕ × ℕ)} {a b : ℕ} :
    (gr E).Adj a b ↔ a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E) := by
  simp only [gr, SimpleGraph.fromRel_adj]

private theorem mem_of_adj {E : List (ℕ × ℕ)} {S : List ℕ} (h : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S)
    (a b : ℕ) (hab : (gr E).Adj a b) : a ∈ S := by
  rcases (gr_adj.1 hab).2 with e | e
  · exact (h _ e).1
  · exact (h _ e).2

/-- What the test of a part says. -/
private theorem justified_iff {L : List Node} {d : Node} : justified L d = true ↔
    (∀ e ∈ d.1.2, e.1 ∈ d.1.1 ∧ e.2 ∈ d.1.1) ∧
      (d.1.1.length < 6 ∨ (∀ e ∈ d.1.2, ∀ f ∈ d.1.2, evenPair d.2 e f = true) ∨
        ∃ c ∈ L, ∃ c' ∈ L, c.1.1.length < d.1.1.length ∧ c'.1.1.length < d.1.1.length ∧
          ∃ u ∈ c.1.1, ∃ v ∈ c.1.1, (∀ e ∈ d.1.2, e ∈ c.1.2 ∨ e ∈ c'.1.2) ∧
            (∀ w ∈ c.1.1, w ∈ c'.1.1 → w = u ∨ w = v) ∧
            (u = v ∨ ((u, v) ∈ c.1.2 ∧ (u, v) ∈ c'.1.2))) := by
  simp only [justified, isAtom, isSum, isGlued, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, or_assoc,
    and_assoc, imp_iff_not_or]

/-- A justified part contains no model of `K₃,₃`. -/
private theorem not_model_of_justified {L : List Node} (h : ∀ d ∈ L, justified L d = true) :
    ∀ k, ∀ d ∈ L, d.1.1.length ≤ k → ¬Model (gr d.1.2) := by
  intro k
  induction k with
  | zero =>
    intro d hd hk
    exact small_sound (S := d.1.1.toFinset)
      (fun a b hab => List.mem_toFinset.2 (mem_of_adj (justified_iff.1 (h d hd)).1 a b hab))
      ((List.toFinset_card_le _).trans (by omega))
  | succ k ih =>
    intro d hd hk
    obtain ⟨he, hs | hs | ⟨c, hc, c', hc', l, l', u, -, v, -, h₁, h₂, h₃⟩⟩ := justified_iff.1
      (h d hd)
    · exact small_sound (S := d.1.1.toFinset)
        (fun a b hab => List.mem_toFinset.2 (mem_of_adj he a b hab))
        ((List.toFinset_card_le _).trans (by omega))
    · exact (draw_of_table hs).sound
    · intro hM
      refine (glue_sound (S₁ := {w | w ∈ c.1.1}) (S₂ := {w | w ∈ c'.1.1}) (u := u) (v := v) ?_
        (mem_of_adj (justified_iff.1 (h c hc)).1) (mem_of_adj (justified_iff.1 (h c' hc')).1) h₂ ?_
          hM).elim
        (ih c hc (by omega)) (ih c' hc' (by omega))
      · intro a b hab
        obtain ⟨hne, hab⟩ := gr_adj.1 hab
        simp only [gr_adj]
        rcases hab with e | e <;> rcases h₁ _ e with e' | e' <;> simp [hne, e']
      · by_cases huv : u = v
        · exact .inl huv
        · obtain ⟨e, e'⟩ := h₃.resolve_left huv
          exact .inr ⟨gr_adj.2 ⟨huv, .inl e⟩, gr_adj.2 ⟨huv, .inl e'⟩⟩

/-! ### Every graph without a model has a decomposition -/

/-- The bounds on a part: it is no larger than the whole, uses only vertices of the list `S`, and
its table has length at most `S.length ^ 3`. -/
private structure Small (S : List ℕ) (m : ℕ) (d : Node) : Prop where
  verts : ∀ v ∈ d.1.1, v ∈ S
  len : d.1.1.length ≤ S.length
  size : d.1.2.length + d.1.1.length ≤ m
  edges : ∀ e ∈ d.1.2, e.1 ∈ S ∧ e.2 ∈ S
  table : ∀ x ∈ d.2, (x.1.1 ∈ S ∧ x.1.2 ∈ S) ∧ x.2 ∈ S
  count : d.2.length ≤ S.length * S.length * S.length

private theorem Small.mono {S S' : List ℕ} {m m' : ℕ} {d : Node} (h : Small S m d)
    (hS : ∀ v ∈ S, v ∈ S') (hl : S.length ≤ S'.length) (hm : m ≤ m') : Small S' m' d where
  verts v hv := hS v (h.verts v hv)
  len := h.len.trans hl
  size := h.size.trans hm
  edges e he := ⟨hS _ (h.edges e he).1, hS _ (h.edges e he).2⟩
  table x hx := ⟨⟨hS _ (h.table x hx).1.1, hS _ (h.table x hx).1.2⟩, hS _ (h.table x hx).2⟩
  count := h.count.trans (Nat.mul_le_mul (Nat.mul_le_mul hl hl) hl)

private theorem justified_mono {L L' : List Node} (h : ∀ d ∈ L, d ∈ L') {d : Node}
    (hd : justified L d = true) : justified L' d = true := by
  rw [justified_iff] at hd ⊢
  refine ⟨hd.1, hd.2.imp_right (Or.imp_right ?_)⟩
  rintro ⟨c, hc, c', hc', H⟩
  exact ⟨c, h c hc, c', h c' hc', H⟩

/-- The table of a drawing certificate. -/
private def table (X : ℕ → ℕ → ℕ → ZMod 2) (S : List ℕ) : List ((ℕ × ℕ) × ℕ) :=
  ((S.product S).product S).filter fun x => decide (X x.1.1 x.1.2 x.2 = 1)

private theorem mem_table {X : ℕ → ℕ → ℕ → ZMod 2} {S : List ℕ} {x : (ℕ × ℕ) × ℕ} :
    x ∈ table X S ↔ ((x.1.1 ∈ S ∧ x.1.2 ∈ S) ∧ x.2 ∈ S) ∧ X x.1.1 x.1.2 x.2 = 1 := by
  obtain ⟨⟨a, b⟩, v⟩ := x
  simp only [table, List.mem_filter, decide_eq_true_eq, List.pair_mem_product]

private theorem length_table (X : ℕ → ℕ → ℕ → ZMod 2) (S : List ℕ) :
    (table X S).length ≤ S.length * S.length * S.length := by
  refine (List.length_filter_le _ _).trans (le_of_eq ?_)
  exact (List.length_product _ _).trans (congrArg (· * _) (List.length_product _ _))

private theorem passes_table {X : ℕ → ℕ → ℕ → ZMod 2} (hX : ∀ a b v, X a b v = X b a v) {S : List ℕ}
    {a b v : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hv : v ∈ S) :
    bit (passes (table X S) (a, b) v) = X a b v := by
  have h : passes (table X S) (a, b) v = decide (X a b v = 1) := by
    rw [Bool.eq_iff_iff]
    simp only [passes, Bool.or_eq_true, decide_eq_true_eq, mem_table, ha, hb, hv, true_and,
      hX b a, or_self]
  rw [h, bit]
  generalize X a b v = z
  revert z
  decide

/-- The table of a drawing certificate passes the test. -/
private theorem evenPair_table {E : List (ℕ × ℕ)} {S : List ℕ} (hE : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S)
    {X : ℕ → ℕ → ℕ → ZMod 2} (hX : ∀ a b v, X a b v = X b a v)
    (h : ∀ a b c d, (gr E).Adj a b → (gr E).Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      X a b c + X a b d + (X c d a + X c d b) = lt2 a c + lt2 a d + (lt2 b c + lt2 b d)) :
    ∀ e ∈ E, ∀ f ∈ E, e.1 ≠ e.2 → f.1 ≠ f.2 → evenPair (table X S) e f = true := by
  rintro ⟨a, b⟩ he ⟨c, d⟩ hf hab hcd
  by_cases h₁ : a = c
  · simp [evenPair, h₁]
  by_cases h₂ : a = d
  · simp [evenPair, h₂]
  by_cases h₃ : b = c
  · simp [evenPair, h₃]
  by_cases h₄ : b = d
  · simp [evenPair, h₄]
  obtain ⟨ha, hb⟩ := hE _ he
  obtain ⟨hc, hd⟩ := hE _ hf
  rw [evenPair_iff h₁ h₂ h₃ h₄, passes_table hX ha hb hc, passes_table hX ha hb hd,
    passes_table hX hc hd ha, passes_table hX hc hd hb]
  exact h a b c d (gr_adj.2 ⟨hab, .inl he⟩) (gr_adj.2 ⟨hcd, .inl hf⟩) h₁ h₂ h₃ h₄

/-- The edges of `E` inside `S`, with the edge from `s` to `t` added if these are different. -/
private def pieceEdges (E : List (ℕ × ℕ)) (S : Finset ℕ) (s t : ℕ) : List (ℕ × ℕ) :=
  (E.filter fun e => decide (e.1 ∈ S ∧ e.2 ∈ S)) ++ if s = t then [] else [(s, t)]

private theorem mem_pieceEdges {E : List (ℕ × ℕ)} {S : Finset ℕ} {s t : ℕ} {e : ℕ × ℕ} :
    e ∈ pieceEdges E S s t ↔ (e ∈ E ∧ e.1 ∈ S ∧ e.2 ∈ S) ∨ (s ≠ t ∧ e = (s, t)) := by
  unfold pieceEdges
  split_ifs with h <;> simp [h]

private theorem gr_pieceEdges {E : List (ℕ × ℕ)} {S : Finset ℕ} {s t : ℕ} :
    gr (pieceEdges E S s t) = part (gr E) S s t := by
  ext a b
  simp only [gr_adj, part_adj, mem_pieceEdges, Finset.mem_coe, Prod.mk.injEq]
  constructor
  · rintro ⟨h, (⟨h₁, h₂, h₃⟩ | ⟨-, h₁⟩) | (⟨h₁, h₂, h₃⟩ | ⟨-, h₁⟩)⟩
    · exact .inl ⟨h₂, h₃, h, .inl h₁⟩
    · exact .inr ⟨h, .inl h₁⟩
    · exact .inl ⟨h₃, h₂, h, .inr h₁⟩
    · exact .inr ⟨h, .inr h₁.symm⟩
  · rintro (⟨h₁, h₂, h, h₃ | h₃⟩ | ⟨h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact ⟨h, .inl (.inl ⟨h₃, h₁, h₂⟩)⟩
    · exact ⟨h, .inr (.inl ⟨h₃, h₂, h₁⟩)⟩
    · exact ⟨h, .inl (.inr ⟨h, rfl, rfl⟩)⟩
    · exact ⟨h, .inr (.inr ⟨h.symm, rfl, rfl⟩)⟩

private theorem length_pieceEdges (E : List (ℕ × ℕ)) (S : Finset ℕ) (s t : ℕ) :
    (pieceEdges E S s t).length ≤ E.length + 1 := by
  unfold pieceEdges
  rw [List.length_append]
  have := List.length_filter_le (fun e : ℕ × ℕ => decide (e.1 ∈ S ∧ e.2 ∈ S)) E
  split_ifs <;> simp only [List.length_nil, List.length_singleton] <;> omega

/-- A list of justified parts for a graph without a model of `K₃,₃`. -/
private theorem exists_decomposition : ∀ (n : ℕ) (S : List ℕ) (E : List (ℕ × ℕ)), S.Nodup →
    S.length = n → (∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S) → (∀ e ∈ E, e.1 ≠ e.2) → ¬Model (gr E) →
    ∃ L : List Node, (∃ d ∈ L, d.1 = (S, E)) ∧ (∀ d ∈ L, justified L d = true) ∧
      L.length ≤ max 1 (2 * n - 5) ∧ ∀ d ∈ L, Small S (E.length + S.length) d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S E hS hn hE hl hM
    have single : ∀ T : List ((ℕ × ℕ) × ℕ), (S.length < 6 ∨ ∀ e ∈ E, ∀ f ∈ E, evenPair T e f = true)
      →
        (∀ x ∈ T, (x.1.1 ∈ S ∧ x.1.2 ∈ S) ∧ x.2 ∈ S) → T.length ≤ S.length * S.length * S.length →
        ∃ L : List Node, (∃ d ∈ L, d.1 = (S, E)) ∧ (∀ d ∈ L, justified L d = true) ∧
          L.length ≤ max 1 (2 * n - 5) ∧ ∀ d ∈ L, Small S (E.length + S.length) d := by
      intro T hT hm hc
      refine ⟨[((S, E), T)], ⟨_, List.mem_singleton_self _, rfl⟩, ?_, by simp, ?_⟩
      · intro d hd
        rw [List.mem_singleton] at hd
        subst hd
        exact justified_iff.2 ⟨hE, hT.imp_right .inl⟩
      · intro d hd
        rw [List.mem_singleton] at hd
        subst hd
        exact ⟨fun _ h => h, le_rfl, le_rfl, hE, hm, hc⟩
    have hcard : S.toFinset.card = n := (List.toFinset_card_of_nodup hS).trans hn
    rcases exists_split S.toFinset (fun a b h => List.mem_toFinset.2 (mem_of_adj hE a b h)) hM with
      h | ⟨X, hX, h⟩ | ⟨S₁, S₂, s, t, l₁, l₂, hc, s₁, s₂, t₁, t₂, hi, hu, m₁, m₂⟩
    · exact single [] (.inl (by omega)) (by simp) (by simp)
    · refine single (table X S) (.inr fun e he f hf =>
        evenPair_table hE hX h e he f hf (hl e he) (hl f hf)) (fun x hx => (mem_table.1 hx).1)
        (length_table X S)
    · by_cases h6 : n < 6
      · exact single [] (.inl (by omega)) (by simp) (by simp)
      -- both sides are justified by induction
      have side : ∀ S' : Finset ℕ, S' ⊂ S.toFinset → s ∈ S' → t ∈ S' →
          ¬Model (part (gr E) S' s t) → ∃ L : List Node, ∃ V : List ℕ, V.length = S'.card ∧
            (∀ v, v ∈ V ↔ v ∈ S') ∧ (∃ d ∈ L, d.1 = (V, pieceEdges E S' s t)) ∧
            (∀ d ∈ L, justified L d = true) ∧ L.length ≤ max 1 (2 * S'.card - 5) ∧
            ∀ d ∈ L, Small S (E.length + S.length) d := by
        intro S' hS' hs ht hM'
        have hlt := Finset.card_lt_card hS'
        have hV : ∀ v, v ∈ S.filter (fun v => decide (v ∈ S')) ↔ v ∈ S' := fun v => by
          rw [List.mem_filter, decide_eq_true_eq]
          exact ⟨And.right, fun h => ⟨List.mem_toFinset.1 (hS'.1 h), h⟩⟩
        have hVn : (S.filter fun v => decide (v ∈ S')).Nodup := hS.filter _
        have hVl : (S.filter fun v => decide (v ∈ S')).length = S'.card := by
          rw [← List.toFinset_card_of_nodup hVn]
          congr 1
          ext v
          rw [List.mem_toFinset, hV]
        have hE' : ∀ e ∈ pieceEdges E S' s t, e.1 ∈ S.filter (fun v => decide (v ∈ S')) ∧
            e.2 ∈ S.filter (fun v => decide (v ∈ S')) := by
          intro e he
          rw [hV, hV]
          rcases mem_pieceEdges.1 he with h | ⟨-, rfl⟩
          · exact h.2
          · exact ⟨hs, ht⟩
        have hl' : ∀ e ∈ pieceEdges E S' s t, e.1 ≠ e.2 := by
          intro e he
          rcases mem_pieceEdges.1 he with h | ⟨h, rfl⟩
          · exact hl e h.1
          · exact h
        obtain ⟨L, h₁, h₂, h₃, h₄⟩ := ih S'.card (by omega) (S.filter fun v => decide (v ∈ S'))
          (pieceEdges E S' s t) hVn hVl hE' hl' (by rw [gr_pieceEdges]; exact hM')
        have hp := length_pieceEdges E S' s t
        exact ⟨L, _, hVl, hV, h₁, h₂, h₃, fun d hd => (h₄ d hd).mono
          (fun v hv => (List.mem_filter.1 hv).1) (List.length_filter_le _ _) (by omega)⟩
      obtain ⟨L₁, V₁, a₁, b₁, ⟨d₁, c₁, e₁⟩, f₁, g₁, i₁⟩ := side S₁ l₁ s₁ t₁ m₁
      obtain ⟨L₂, V₂, a₂, b₂, ⟨d₂, c₂, e₂⟩, f₂, g₂, i₂⟩ := side S₂ l₂ s₂ t₂ m₂
      have k₁ := Finset.card_lt_card l₁
      have k₂ := Finset.card_lt_card l₂
      refine ⟨((S, E), []) :: (L₁ ++ L₂), ⟨_, List.mem_cons_self, rfl⟩, ?_, ?_, ?_⟩
      · intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · refine justified_iff.2 ⟨hE, .inr (.inr ⟨d₁, by simp [c₁], d₂, by simp [c₂], ?_⟩)⟩
          rw [e₁, e₂]
          refine ⟨by simp only; omega, by simp only; omega, s, (b₁ s).2 s₁, t, (b₁ t).2 t₁,
            fun e he => ?_, fun w hw hw' => hi w ((b₁ w).1 hw) ((b₂ w).1 hw'), ?_⟩
          · simp only [mem_pieceEdges]
            exact (hu e.1 e.2 (gr_adj.2 ⟨hl e he, .inl he⟩)).imp (fun h => .inl ⟨he, h⟩)
              fun h => .inl ⟨he, h⟩
          · by_cases hst : s = t
            · exact .inl hst
            · exact .inr ⟨mem_pieceEdges.2 (.inr ⟨hst, rfl⟩), mem_pieceEdges.2 (.inr ⟨hst, rfl⟩)⟩
        · rcases List.mem_append.1 hd with hd | hd
          · exact justified_mono (fun x hx => by simp [hx]) (f₁ d hd)
          · exact justified_mono (fun x hx => by simp [hx]) (f₂ d hd)
      · rw [List.length_cons, List.length_append]
        omega
      · intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact ⟨fun _ h => h, le_rfl, le_rfl, hE, by simp, by simp⟩
        · exact (List.mem_append.1 hd).elim (i₁ d) (i₂ d)

/-! ### Membership in NP -/

/-- The part of the problem that does not speak about independent sets: a positive bound, edges
between different vertices of the graph, and no subgraph homeomorphic to `K₃,₃`. -/
private def Free (i : TriangleFreeIndependentSetInstance) : Prop :=
  (0 < i.2.2 ∧ ∀ e ∈ i.2.1, (e.1 < i.1 ∧ e.2 < i.1) ∧ e.1 ≠ e.2) ∧
    ¬HasK33Subdivision (Graph i)

private theorem verify_iff {i : TriangleFreeIndependentSetInstance} {L : List Node} :
    verify (i, L) = true ↔
    (0 < i.2.2 ∧ ∀ e ∈ i.2.1, (e.1 < i.1 ∧ e.2 < i.1) ∧ e.1 ≠ e.2) ∧
      (∀ d ∈ L, justified L d = true) ∧ ∃ d ∈ L, d.1.2 = i.2.1 := by
  simp only [verify, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, ne_eq]

/-- A list of parts within the bounds of `Small` has a code of polynomial length. -/
private theorem length_certificate {i : TriangleFreeIndependentSetInstance} {S : List ℕ}
    {L : List Node} (hS : S.length ≤ 2 * i.2.1.length) (hb : ∀ v ∈ S, v < i.1)
    (hL : L.length ≤ max 1 (2 * S.length - 5))
    (h : ∀ d ∈ L, Small S (i.2.1.length + S.length) d) :
    (bitEncode L).length ≤ 900 * ((bitEncode i).length + 1) ^ 5 := by
  have hE : i.2.1.length ≤ (bitEncode i).length := (length_le_encode_list _).trans
    ((length_encode_fst_le i.2).trans (length_encode_snd_le i))
  have hn : (bitEncode i.1).length ≤ (bitEncode i).length := length_encode_fst_le i
  generalize (bitEncode i).length = N at *
  have num : ∀ v ∈ S, (bitEncode v).length ≤ N := fun v hv =>
    (length_encode_nat_mono (hb v hv).le).trans hn
  have node : ∀ d ∈ L, (bitEncode d).length ≤ 112 * (N + 1) ^ 4 := by
    intro d hd
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h d hd
    have b₁ : (bitEncode d.1.1).length ≤ (2 * N) * (2 * N + 1) :=
      (length_encode_list_le _ N fun v hv => num v (h₁ v hv)).trans
        (Nat.mul_le_mul_right _ (by omega))
    have b₂ : (bitEncode d.1.2).length ≤ (3 * N) * (2 * (3 * N + 1) + 1) := by
      refine (length_encode_list_le _ (3 * N + 1) fun e he => ?_).trans
        (Nat.mul_le_mul_right _ (by omega))
      have := num _ (h₄ e he).1
      have := num _ (h₄ e he).2
      rw [length_encode_prod]
      omega
    have b₃ : (bitEncode d.2).length ≤ (2 * N * (2 * N) * (2 * N)) * (2 * (7 * N + 3) + 1) := by
      refine (length_encode_list_le _ (7 * N + 3) fun x hx => ?_).trans
        (Nat.mul_le_mul_right _ (h₆.trans ?_))
      · have := num _ (h₅ x hx).1.1
        have := num _ (h₅ x hx).1.2
        have := num _ (h₅ x hx).2
        rw [length_encode_prod, length_encode_prod]
        omega
      · have hS' : S.length ≤ 2 * N := by omega
        exact Nat.mul_le_mul (Nat.mul_le_mul hS' hS') hS'
    rw [length_encode_prod, length_encode_prod]
    refine (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 b₁) 1) b₂)) 1) b₃).trans ?_
    ring_nf
    omega
  refine (length_encode_list_le L _ node).trans ?_
  have h₁ : L.length ≤ 4 * (N + 1) := by omega
  have h₂ : 1 ≤ (N + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  calc L.length * (2 * (112 * (N + 1) ^ 4) + 1) ≤ 4 * (N + 1) * (225 * (N + 1) ^ 4) :=
        Nat.mul_le_mul h₁ (by omega)
    _ = 900 * (N + 1) ^ 5 := by ring

/-- The ends of the edges in `E`, once each. -/
private def vertexList (E : List (ℕ × ℕ)) : List ℕ := (E.flatMap fun e => [e.1, e.2]).dedup

private theorem mem_vertexList {E : List (ℕ × ℕ)} {v : ℕ} : v ∈ vertexList E ↔ ∃ e ∈ E, v = e.1 ∨
    v = e.2 := by
  simp [vertexList, List.mem_flatMap]

private theorem length_vertexList (E : List (ℕ × ℕ)) : (vertexList E).length ≤ 2 * E.length := by
  refine (List.dedup_sublist _).length_le.trans (le_of_eq ?_)
  induction E with
  | nil => rfl
  | cons e E ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp; omega

/-- A certificate of polynomial length for an instance without a subgraph homeomorphic to
`K₃,₃`. -/
private theorem exists_certificate {i : TriangleFreeIndependentSetInstance} (h : Free i) :
    ∃ L, verify (i, L) = true ∧ (bitEncode L).length ≤ 900 * ((bitEncode i).length + 1) ^ 5 := by
  obtain ⟨hi, hK⟩ := h
  have hlt := fun e he => (hi.2 e he).1
  obtain ⟨L, ⟨d, hd, hde⟩, h₁, h₂, h₃⟩ := exists_decomposition _ (vertexList i.2.1) i.2.1
    (List.nodup_dedup _) rfl
    (fun e he => ⟨mem_vertexList.2 ⟨e, he, .inl rfl⟩, mem_vertexList.2 ⟨e, he, .inr rfl⟩⟩)
    (fun e he => (hi.2 e he).2) (fun hM => hK ((subdivision_iff hlt).2 hM))
  refine ⟨L, verify_iff.2 ⟨hi, h₁, d, hd, by rw [hde]⟩,
    length_certificate (length_vertexList _) (fun v hv => ?_) h₂ h₃⟩
  obtain ⟨e, he, rfl | rfl⟩ := mem_vertexList.1 hv
  · exact (hlt e he).1
  · exact (hlt e he).2

/-- An accepted instance has no subgraph homeomorphic to `K₃,₃`. -/
private theorem free_of_verify {i : TriangleFreeIndependentSetInstance} {L : List Node}
    (h : verify (i, L) = true) : Free i := by
  obtain ⟨hi, h₁, d, hd, hde⟩ := verify_iff.1 h
  refine ⟨hi, fun hK => not_model_of_justified h₁ _ d hd le_rfl ?_⟩
  rw [hde]
  exact (subdivision_iff fun e he => (hi.2 e he).1).1 hK

open FrameLoop (polyDecodable_nat polyDecodable_prod polyDecodable_list)

open Classical in
/-- The decision problem for the conditions in `Free`. -/
private noncomputable def freeDec : ComplexityTheory.DecisionProblem := fun x =>
  match bitDecode (α := TriangleFreeIndependentSetInstance) x with
  | some i => decide (Free i)
  | none => false

private theorem freeDec_mem_NP : freeDec ∈ Cslib.Complexity.NP := by
  have cN := polyCanonical_nat
  have dN := polyDecodable_nat
  have cE := polyCanonical_prod cN cN
  have dE := polyDecodable_prod dN dN
  refine mem_NP_of_polyRaw (α := TriangleFreeIndependentSetInstance) (β := List Node) (P := Free)
    (polyCanonical_prod cN (polyCanonical_prod (polyCanonical_list cE) cN))
    (polyDecodable_prod dN (polyDecodable_prod (polyDecodable_list dE) dN))
    (polyCanonical_list (polyCanonical_prod (polyCanonical_prod (polyCanonical_list cN)
      (polyCanonical_list cE)) (polyCanonical_list (polyCanonical_prod cE cN))))
    (polyDecodable_list (polyDecodable_prod (polyDecodable_prod (polyDecodable_list dN)
      (polyDecodable_list dE)) (polyDecodable_list (polyDecodable_prod dE dN))))
    (V := verify) (fun x => ?_) poly_verify (fun _ _ => free_of_verify)
    (Polynomial.C 900 * (Polynomial.X + 1) ^ 5) fun i hi => ?_
  · unfold freeDec
    cases bitDecode (α := TriangleFreeIndependentSetInstance) x <;> simp
  · obtain ⟨L, h₁, h₂⟩ := exists_certificate hi
    exact ⟨L, h₁, by simpa using h₂⟩

/-- A graph has an independent set of at least `K` vertices exactly when the graph with `K` vertices
and no edges is isomorphic to an induced subgraph. -/
private theorem feasible_iff_edgeless {n K : ℕ} {E : List (ℕ × ℕ)} :
    TriangleFreeIndependentSetFeasible (n, E, K) ↔
      InducedSubgraphIsomorphism.InducedSubgraphIsomorphismFeasible (n, E, K, []) := by
  have no (a b : Fin K) : ¬(InducedSubgraphIsomorphism.GraphPattern (n, E, K, [])).Adj a b :=
    fun h => h.2.elim List.not_mem_nil List.not_mem_nil
  constructor
  · rintro ⟨s, hK, hs⟩
    obtain ⟨g⟩ : Nonempty (Fin K ↪ s) := Function.Embedding.nonempty_of_card_le (by simpa using hK)
    exact ⟨fun a => g a, Subtype.val_injective.comp g.injective, fun a b =>
      iff_of_false (no a b) fun h => hs (g a).2 (g b).2 h.ne h⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨Finset.univ.map ⟨g, hg⟩, by simp, ?_⟩
    rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ - hab
    exact no a b ((h a b).2 hab)

end

/-- **INDEPENDENT SET on `K_3,3`-free graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem independentSetK33Free_mem_NP :
    independentSetK33FreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨_, f, _, _, hf, _, _, fields⟩ :=
    Cslib.Complexity.PolynomialEncoding.FrameLoop.graph_fields
  have heq : independentSetK33FreeDec =
      fun x => (InducedSubgraphIsomorphism.inducedSubgraphIsomorphismDec ∘ f) x && freeDec x := by
    funext x
    rw [Bool.eq_iff_iff, Bool.and_eq_true]
    unfold independentSetK33FreeDec freeDec
    cases hx : BitstringEncoding.bitDecode (α := TriangleFreeIndependentSetInstance) x with
    | none => simp
    | some i =>
      obtain ⟨n, E, K⟩ := i
      simp only [Function.comp_apply, InducedSubgraphIsomorphism.inducedSubgraphIsomorphismDec,
        (fields x n E K hx).2.1, decide_eq_true_eq, ← feasible_iff_edgeless]
      constructor
      · rintro ⟨⟨hw, hf, hK, -⟩, hs⟩
        exact ⟨⟨⟨hw.1, hw.2, List.nodup_nil, by simp⟩, hs⟩,
          ⟨hK, fun e he => ⟨⟨(hw.2 e he).1, (hw.2 e he).2.1⟩, (hw.2 e he).2.2.1⟩⟩, hf⟩
      · rintro ⟨⟨⟨hd, hw, -⟩, hs⟩, ⟨hK, -⟩, hf⟩
        have ⟨s, hle, _⟩ := hs
        exact ⟨⟨⟨hd, hw⟩, hf, hK, hle.trans (by simpa using s.card_le_univ)⟩, hs⟩
  rw [heq]
  exact Cslib.Complexity.and_mem_NP (ComplexityTheory.comp_mem_NP
    InducedSubgraphIsomorphism.inducedSubgraphIsomorphism_mem_NP hf) freeDec_mem_NP

end MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free
