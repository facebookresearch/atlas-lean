/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PARTITION INTO CLIQUES on line graphs of triangle-free graphs belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT15] PARTITION INTO CLIQUES.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFreeDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# PARTITION INTO CLIQUES on line graphs of triangle-free graphs belongs to NP

`partitionIntoCliquesLineGraphTriangleFree_mem_NP`: PARTITION INTO CLIQUES restricted to line
graphs of triangle-free graphs belongs to NP.

A certificate for an instance `(n, E, K)` is a triple `(m, c, R)`: `R` lists, for the vertices `v`
that are endpoints of edges, a record `(v, ℓ, a, b)` giving the label `ℓ < c` of the clique of `v`
and an edge `{a, b}` of a root graph `H` with `G ≅ L(H)`, and `m` is the length of `R`. The check
asks that the edge list is simple (through the GRAPH COLORING check
`GraphColoring.Verification.ok` with the identity coloring), that `0 < K ≤ n`, that the vertices
of `R` are strictly increasing, below `n` and cover every endpoint, that two records of distinct
vertices name distinct edges of `H`, share an endpoint of `H` exactly when their vertices are
adjacent, and are adjacent when they carry the same label, that no three records name the three
edges of a triangle of `H`, and that `n + c ≤ K + m`. The vertices outside `R` are isolated; each
of them forms its own clique and becomes an isolated edge of `H`, which lies on no triangle, so the
`c` labelled cliques and the `n - m` singletons give at most `K` cliques. Vertex numbers, labels
and endpoints of `H` are compared, never enumerated, so the certificate stays short when `n` is
large.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFree

open PartitionIntoCliques (PartitionIntoCliquesInstance Graph WellFormed
  PartitionIntoCliquesFeasible)

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)
open MaximumWeightConnectedSubgraph (size_decodeNat_le)
open DecodedInputTests (Reads Checks mem_NP_of_checks)

section Helpers

/-! ### The check on decoded instances -/

/-- A record `(v, ℓ, a, b)`: a vertex, the label of its clique and its edge `{a, b}` of `H`. -/
private abbrev Rec := ℕ × ℕ × ℕ × ℕ

/-- A certificate `(m, c, R)`: the number of records, the number of labels and the records. -/
private abbrev Cert := ℕ × ℕ × List Rec

/-- The vertices `u` and `v` are joined by an edge of `E`, in either orientation. -/
private def adjB (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.any fun e => (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))

/-- The edges of `H` of two records share an endpoint. -/
private def shareB (r s : Rec) : Bool :=
  decide (r.2.2.1 = s.2.2.1) || decide (r.2.2.1 = s.2.2.2) || decide (r.2.2.2 = s.2.2.1) ||
    decide (r.2.2.2 = s.2.2.2)

/-- Two records name the same edge of `H`. -/
private def sameB (r s : Rec) : Bool :=
  (decide (r.2.2.1 = s.2.2.1) && decide (r.2.2.2 = s.2.2.2)) ||
    (decide (r.2.2.1 = s.2.2.2) && decide (r.2.2.2 = s.2.2.1))

/-- Two records of distinct vertices name distinct edges of `H`, which share an endpoint exactly
when the vertices are adjacent, and the vertices are adjacent when they carry the same label. -/
private def pairOk (E : List (ℕ × ℕ)) (r s : Rec) : Bool :=
  decide (r.1 = s.1) || (!sameB r s && (adjB E r.1 s.1 == shareB r s) &&
    (!decide (r.2.1 = s.2.1) || adjB E r.1 s.1))

/-- A record has its vertex below `n`, its label below `c` and a proper edge of `H`. -/
private def singleOk (n c : ℕ) (r : Rec) : Bool :=
  decide (r.1 < n) && decide (r.2.1 < c) && !decide (r.2.2.1 = r.2.2.2)

/-- Some record has the vertex `u`. -/
private def hasVertex (R : List Rec) (u : ℕ) : Bool := R.any fun r => decide (r.1 = u)

/-- Both endpoints of the edge `e` have records. -/
private def edgeOk (R : List Rec) (e : ℕ × ℕ) : Bool := hasVertex R e.1 && hasVertex R e.2

/-- The list is strictly increasing. -/
private def chainB : List ℕ → Bool
  | a :: b :: l => decide (a < b) && chainB (b :: l)
  | _ => true

/-- The edge `{e, g}` is the edge `{x, y}`. -/
private def EdgeP {α : Type*} (x y e g : α) : Prop := (e = x ∧ g = y) ∨ (e = y ∧ g = x)

/-- The edges `{a, b}`, `{c, d}` and `{e, g}` are the three edges of a triangle: the first two
share an endpoint and the third joins their other endpoints. -/
private def TriP {α : Type*} (a b c d e g : α) : Prop :=
  (a = c ∧ EdgeP b d e g) ∨ (a = d ∧ EdgeP b c e g) ∨ (b = c ∧ EdgeP a d e g) ∨
    (b = d ∧ EdgeP a c e g)

/-- `EdgeP` on numbers. -/
private def edgeB (x y e g : ℕ) : Bool :=
  (decide (e = x) && decide (g = y)) || (decide (e = y) && decide (g = x))

/-- The edges of `H` of three records form a triangle. -/
private def triB (r s t : Rec) : Bool :=
  (decide (r.2.2.1 = s.2.2.1) && edgeB r.2.2.2 s.2.2.2 t.2.2.1 t.2.2.2) ||
    ((decide (r.2.2.1 = s.2.2.2) && edgeB r.2.2.2 s.2.2.1 t.2.2.1 t.2.2.2) ||
      ((decide (r.2.2.2 = s.2.2.1) && edgeB r.2.2.1 s.2.2.2 t.2.2.1 t.2.2.2) ||
        (decide (r.2.2.2 = s.2.2.2) && edgeB r.2.2.1 s.2.2.1 t.2.2.1 t.2.2.2)))

/-- The check of a certificate against a decoded instance. -/
private def check (i : PartitionIntoCliquesInstance) (w : Cert) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 i.2.1 && decide (0 < i.2.2) &&
    !decide (i.1 < i.2.2) && decide (w.2.2.length = w.1) &&
    !decide (i.2.2 + w.1 < i.1 + w.2.1) && w.2.2.all (singleOk i.1 w.2.1) &&
    i.2.1.all (edgeOk w.2.2) && chainB (w.2.2.map Prod.fst) &&
    (w.2.2.all fun r => w.2.2.all (pairOk i.2.1 r)) &&
    w.2.2.all fun r => w.2.2.all fun s => w.2.2.all fun t => !triB r s t

private theorem triB_iff {r s t : Rec} : triB r s t = true ↔
    TriP r.2.2.1 r.2.2.2 s.2.2.1 s.2.2.2 t.2.2.1 t.2.2.2 := by
  simp [triB, edgeB, TriP, EdgeP]

/-- `TriP` pulls back along a map that is injective on a set containing the six endpoints. -/
private theorem triP_of_map {α β : Type*} (f : α → β) {P : α → Prop}
    (I : ∀ x y, P x → P y → f x = f y → x = y) {a b c d e g : α} (ha : P a) (hb : P b)
    (hc : P c) (hd : P d) (he : P e) (hg : P g)
    (h : TriP (f a) (f b) (f c) (f d) (f e) (f g)) : TriP a b c d e g := by
  simp only [TriP, EdgeP] at h ⊢
  rcases h with ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ |
    ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
  · exact Or.inl ⟨I _ _ ha hc h1, Or.inl ⟨I _ _ he hb h2, I _ _ hg hd h3⟩⟩
  · exact Or.inl ⟨I _ _ ha hc h1, Or.inr ⟨I _ _ he hd h2, I _ _ hg hb h3⟩⟩
  · exact Or.inr (Or.inl ⟨I _ _ ha hd h1, Or.inl ⟨I _ _ he hb h2, I _ _ hg hc h3⟩⟩)
  · exact Or.inr (Or.inl ⟨I _ _ ha hd h1, Or.inr ⟨I _ _ he hc h2, I _ _ hg hb h3⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨I _ _ hb hc h1, Or.inl ⟨I _ _ he ha h2, I _ _ hg hd h3⟩⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨I _ _ hb hc h1, Or.inr ⟨I _ _ he hd h2, I _ _ hg ha h3⟩⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨I _ _ hb hd h1, Or.inl ⟨I _ _ he ha h2, I _ _ hg hc h3⟩⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨I _ _ hb hd h1, Or.inr ⟨I _ _ he hc h2, I _ _ hg ha h3⟩⟩))

/-- Three edges of a triangle-free graph never form a triangle. -/
private theorem not_triP {k : ℕ} {H : SimpleGraph (Fin k)} (htri : H.CliqueFree 3)
    {a b c d e g : Fin k} (hp : H.Adj a b) (hq : H.Adj c d) (hr : H.Adj e g) :
    ¬ TriP a b c d e g := by
  intro h
  have key : ∀ x y z : Fin k, H.Adj x y → H.Adj x z → H.Adj y z → False :=
    fun x y z h1 h2 h3 => htri {x, y, z} (SimpleGraph.is3Clique_triple_iff.2 ⟨h1, h2, h3⟩)
  simp only [TriP, EdgeP] at h
  rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  all_goals first
    | exact key _ _ _ hp hq hr
    | exact key _ _ _ hp hq hr.symm
    | exact key _ _ _ hp hq.symm hr
    | exact key _ _ _ hp hq.symm hr.symm
    | exact key _ _ _ hp.symm hq hr
    | exact key _ _ _ hp.symm hq hr.symm
    | exact key _ _ _ hp.symm hq.symm hr
    | exact key _ _ _ hp.symm hq.symm hr.symm

private theorem adjB_iff {E : List (ℕ × ℕ)} {u v : ℕ} :
    adjB E u v = true ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
  simp only [adjB, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, he, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact Or.inl he
    · exact Or.inr he
  · rintro (h | h)
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

private theorem graph_adj {n K : ℕ} {E : List (ℕ × ℕ)} {p q : Fin n} :
    (Graph (n, E, K)).Adj p q ↔ p ≠ q ∧ adjB E p q = true := by
  rw [adjB_iff]
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

private theorem shareB_iff {r s : Rec} : shareB r s = true ↔
    r.2.2.1 = s.2.2.1 ∨ r.2.2.1 = s.2.2.2 ∨ r.2.2.2 = s.2.2.1 ∨ r.2.2.2 = s.2.2.2 := by
  simp [shareB, or_assoc]

private theorem sameB_iff {r s : Rec} : sameB r s = true ↔
    (r.2.2.1 = s.2.2.1 ∧ r.2.2.2 = s.2.2.2) ∨ (r.2.2.1 = s.2.2.2 ∧ r.2.2.2 = s.2.2.1) := by
  simp [sameB]

private theorem hasVertex_iff {R : List Rec} {u : ℕ} :
    hasVertex R u = true ↔ ∃ r ∈ R, r.1 = u := by
  simp [hasVertex]

private theorem pairOk_true {E : List (ℕ × ℕ)} {r s : Rec} (h : pairOk E r s = true)
    (hne : r.1 ≠ s.1) : sameB r s = false ∧ adjB E r.1 s.1 = shareB r s ∧
      (r.2.1 = s.2.1 → adjB E r.1 s.1 = true) := by
  simp only [pairOk, decide_eq_false hne, Bool.false_or] at h
  revert h
  cases sameB r s <;> cases adjB E r.1 s.1 <;> cases shareB r s <;>
    by_cases hl : r.2.1 = s.2.1 <;> simp [hl]

private theorem pairOk_of {E : List (ℕ × ℕ)} {r s : Rec} (hs : sameB r s = false)
    (ha : adjB E r.1 s.1 = shareB r s) (hl : r.2.1 = s.2.1 → adjB E r.1 s.1 = true) :
    pairOk E r s = true := by
  unfold pairOk
  rw [hs, ha]
  by_cases h : r.2.1 = s.2.1
  · have h' := hl h
    rw [ha] at h'
    simp [h, h']
  · simp [h]

private theorem chainB_iff : ∀ l : List ℕ, chainB l = true ↔ l.Pairwise (· < ·)
  | [] => by simp [chainB]
  | [a] => by simp [chainB]
  | a :: b :: l => by
    rw [chainB, Bool.and_eq_true, decide_eq_true_eq, chainB_iff (b :: l)]
    constructor
    · rintro ⟨hab, h⟩
      refine List.Pairwise.cons (fun x hx => ?_) h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hab
      · exact hab.trans (List.rel_of_pairwise_cons h hx)
    · intro h
      exact ⟨List.rel_of_pairwise_cons h (by simp), h.of_cons⟩

/-- The rank of `x` in `S`: the number of elements of `S` below `x`. -/
private def rk {α : Type*} [LinearOrder α] (S : Finset α) (x : α) : ℕ := (S.filter (· < x)).card

private theorem rk_lt_rk {α : Type*} [LinearOrder α] {S : Finset α} {x y : α} (hx : x ∈ S)
    (hxy : x < y) : rk S x < rk S y := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).2 ⟨x, ?_, ?_⟩)
  · simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans hxy⟩
  · simp [hx, hxy]
  · simp

private theorem rk_inj {α : Type*} [LinearOrder α] {S : Finset α} {x y : α} (hx : x ∈ S)
    (hy : y ∈ S) : rk S x = rk S y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (rk_lt_rk hx hxy).ne
  · exact hxy
  · exact absurd h (rk_lt_rk hy hxy).ne'

private theorem rk_lt_card {α : Type*} [LinearOrder α] {S : Finset α} {x : α} (hx : x ∈ S) :
    rk S x < S.card :=
  Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2
    ⟨x, hx, by simp⟩)

/-- A graph is the line graph of a triangle-free graph when its vertices map to pairs of numbers
below `k` that are proper, distinct up to order, share an entry exactly on adjacent vertices, and
never form the three edges of a triangle. -/
private theorem isLineGraph_of {n k : ℕ} (G : SimpleGraph (Fin n)) (g : Fin n → ℕ × ℕ)
    (hlt : ∀ v, (g v).1 < k ∧ (g v).2 < k) (hne : ∀ v, (g v).1 ≠ (g v).2)
    (hinj : ∀ v w, v ≠ w → ¬((g v).1 = (g w).1 ∧ (g v).2 = (g w).2) ∧
      ¬((g v).1 = (g w).2 ∧ (g v).2 = (g w).1))
    (hadj : ∀ v w, v ≠ w → (G.Adj v w ↔ ((g v).1 = (g w).1 ∨ (g v).1 = (g w).2 ∨
      (g v).2 = (g w).1 ∨ (g v).2 = (g w).2)))
    (htri : ∀ u v w, ¬ TriP (g u).1 (g u).2 (g v).1 (g v).2 (g w).1 (g w).2) :
    IsLineGraphOfTriangleFree G := by
  let H : SimpleGraph (Fin k) := SimpleGraph.fromRel fun a b => ∃ v, (g v).1 = a ∧ (g v).2 = b
  have hadjH : ∀ v, H.Adj ⟨_, (hlt v).1⟩ ⟨_, (hlt v).2⟩ := fun v =>
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => hne v (Fin.val_eq_of_eq h), Or.inl ⟨v, rfl, rfl⟩⟩
  let f : Fin n → H.edgeSet := fun v => ⟨s(⟨_, (hlt v).1⟩, ⟨_, (hlt v).2⟩), hadjH v⟩
  have finj : Function.Injective f := by
    intro v w h
    have h' := congrArg Subtype.val h
    simp only [f, Sym2.eq_iff, Fin.mk.injEq] at h'
    by_contra hvw
    have := hinj v w hvw
    tauto
  have fsurj : Function.Surjective f := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h a b =>
      rcases (SimpleGraph.fromRel_adj _ _ _).1 ((SimpleGraph.mem_edgeSet _).1 he) with
        ⟨-, ⟨v, h1, h2⟩ | ⟨v, h1, h2⟩⟩
      · refine ⟨v, Subtype.ext ?_⟩
        change s(_, _) = s(a, b)
        rw [Sym2.eq_iff]
        exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
      · refine ⟨v, Subtype.ext ?_⟩
        change s(_, _) = s(a, b)
        rw [Sym2.eq_iff]
        exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
  have fbij : Function.Bijective f := ⟨finj, fsurj⟩
  have hcf : H.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hs
    rcases (SimpleGraph.fromRel_adj _ _ _).1 hab with ⟨-, ⟨v1, h1, h2⟩ | ⟨v1, h1, h2⟩⟩ <;>
    rcases (SimpleGraph.fromRel_adj _ _ _).1 hac with ⟨-, ⟨v2, h3, h4⟩ | ⟨v2, h3, h4⟩⟩ <;>
    rcases (SimpleGraph.fromRel_adj _ _ _).1 hbc with ⟨-, ⟨v3, h5, h6⟩ | ⟨v3, h5, h6⟩⟩ <;>
    exact htri v1 v2 v3 (by simp only [TriP, EdgeP]; omega)
  refine ⟨k, H, hcf, ⟨⟨Equiv.ofBijective f fbij, fun {v w} => ?_⟩⟩⟩
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  simp only [Equiv.ofBijective_apply]
  rw [finj.ne_iff]
  simp only [f, Sym2.mem_iff, Fin.ext_iff]
  constructor
  · rintro ⟨hvw, x, h1, h2⟩
    exact (hadj v w hvw).2 (by omega)
  · intro h
    have hvw := G.ne_of_adj h
    refine ⟨hvw, ?_⟩
    rcases (hadj v w hvw).1 h with h | h | h | h
    · exact ⟨⟨_, (hlt v).1⟩, Or.inl rfl, Or.inl h⟩
    · exact ⟨⟨_, (hlt v).1⟩, Or.inl rfl, Or.inr h⟩
    · exact ⟨⟨_, (hlt v).2⟩, Or.inr rfl, Or.inl h⟩
    · exact ⟨⟨_, (hlt v).2⟩, Or.inr rfl, Or.inr h⟩

/-- **Soundness.** A passing certificate gives a well-formed instance with a partition into at
most `K` cliques. -/
private theorem check_sound {i : PartitionIntoCliquesInstance} {w : Cert}
    (h : check i w = true) : LineGraphWellFormed i ∧ PartitionIntoCliquesFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨m, c, R⟩ := w
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hok, hK0⟩, hKn⟩, hm⟩, hcount⟩, hsingle⟩, hedge⟩, hchain⟩, hpair⟩, htr⟩ := h
  have hwf := (GraphColoring.Verification.sound hok).1
  have hsingle' : ∀ r ∈ R, r.1 < n ∧ r.2.1 < c ∧ r.2.2.1 ≠ r.2.2.2 := fun r hr => by
    simpa [singleOk, and_assoc] using hsingle r hr
  have hnd : (R.map Prod.fst).Nodup := ((chainB_iff _).1 hchain).imp Nat.ne_of_lt
  obtain ⟨inV, hinV⟩ : ∃ f : ℕ → Prop, ∀ v, f v ↔ ∃ r ∈ R, r.1 = v := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨rc, hrc⟩ : ∃ rc : ℕ → Rec, ∀ v, inV v → rc v ∈ R ∧ (rc v).1 = v := by
    refine ⟨fun v => (R.find? fun r => decide (r.1 = v)).getD (0, 0, 0, 0), fun v hv => ?_⟩
    obtain ⟨r, hr, hrv⟩ := (hinV v).1 hv
    cases hf : R.find? (fun r => decide (r.1 = v)) with
    | none => exact absurd (by simpa using hrv) (List.find?_eq_none.1 hf r hr)
    | some r' =>
      simp only [hf, Option.getD_some]
      exact ⟨List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
  have hP : ∀ r ∈ R, ∀ s ∈ R, r.1 ≠ s.1 → sameB r s = false ∧
      adjB E r.1 s.1 = shareB r s ∧ (r.2.1 = s.2.1 → adjB E r.1 s.1 = true) :=
    fun r hr s hs hne => pairOk_true (hpair r hr s hs) hne
  have hend : ∀ v w : Fin n, (Graph (n, E, K)).Adj v w → inV v ∧ inV w := by
    intro v w hvw
    obtain ⟨-, hadj⟩ := graph_adj.1 hvw
    rcases adjB_iff.1 hadj with he | he
    · have := hedge _ he
      simp only [edgeOk, Bool.and_eq_true, hasVertex_iff] at this
      exact ⟨(hinV _).2 this.1, (hinV _).2 this.2⟩
    · have := hedge _ he
      simp only [edgeOk, Bool.and_eq_true, hasVertex_iff] at this
      exact ⟨(hinV _).2 this.2, (hinV _).2 this.1⟩
  have hcardTS : (Finset.univ.filter fun v : Fin n => inV v).card +
      (Finset.univ.filter fun v : Fin n => ¬ inV v).card = n := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  generalize hT : (Finset.univ.filter fun v : Fin n => inV v) = T at hcardTS
  generalize hS : (Finset.univ.filter fun v : Fin n => ¬ inV v) = S at hcardTS
  have memS : ∀ v, v ∈ S ↔ ¬ inV v := fun v => by rw [← hS]; simp
  have hTm : T.card = m := by
    have hmap : T.map Fin.valEmbedding = (R.map Prod.fst).toFinset := by
      ext x
      rw [← hT]
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, List.mem_toFinset, List.mem_map, hinV]
      constructor
      · rintro ⟨v, ⟨r, hr, hrv⟩, rfl⟩
        exact ⟨r, hr, hrv⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨⟨r.1, (hsingle' r hr).1⟩, ⟨r, hr, rfl⟩, rfl⟩
    rw [← Finset.card_map Fin.valEmbedding, hmap, List.toFinset_card_of_nodup hnd,
      List.length_map, hm]
  have hk : c + S.card ≤ K := by omega
  have hlab : ∀ v : Fin n, inV v → (rc v).2.1 < c := fun v hv => (hsingle' _ (hrc v hv).1).2.1
  have hrkS : ∀ v : Fin n, ¬ inV v → rk S v < S.card := fun v hv => rk_lt_card ((memS v).2 hv)
  obtain ⟨M, hMdef⟩ : ∃ M, M = (R.map fun r => r.2.2.1 + r.2.2.2).sum + 1 := ⟨_, rfl⟩
  have hM : ∀ r ∈ R, r.2.2.1 < M ∧ r.2.2.2 < M := fun r hr => by
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun r : Rec => r.2.2.1 + r.2.2.2) hr)
    constructor <;> omega
  refine ⟨⟨⟨hwf, hK0, Nat.le_of_not_lt hKn⟩, ?_⟩, c + S.card, hk, fun v =>
    ⟨if inV v then (rc v).2.1 else c + rk S v, ?_⟩, fun j p hp q hq hpq => ?_⟩
  · refine isLineGraph_of (k := M + 2 * n) _ (fun v => if inV v then
      ((rc v).2.2.1, (rc v).2.2.2) else (M + 2 * rk S v, M + 2 * rk S v + 1)) ?_ ?_ ?_ ?_ ?_
    · intro v
      by_cases hv : inV v
      · simp only [hv, ↓reduceIte]
        have := hM _ (hrc v hv).1
        omega
      · simp only [hv, ↓reduceIte]
        have := hrkS v hv
        omega
    · intro v
      by_cases hv : inV v
      · simp only [hv, ↓reduceIte]
        exact (hsingle' _ (hrc v hv).1).2.2
      · simp only [hv, ↓reduceIte]
        omega
    · intro v w hvw
      have hvw' : (v : ℕ) ≠ w := Fin.val_ne_of_ne hvw
      by_cases hv : inV v <;> by_cases hw : inV w
      · simp only [hv, hw, ↓reduceIte]
        obtain ⟨hv1, hv2⟩ := hrc v hv
        obtain ⟨hw1, hw2⟩ := hrc w hw
        have := (hP _ hv1 _ hw1 (by rw [hv2, hw2]; exact hvw')).1
        rw [Bool.eq_false_iff, ne_eq, sameB_iff] at this
        tauto
      · simp only [hv, hw, ↓reduceIte]
        have := hM _ (hrc v hv).1
        omega
      · simp only [hv, hw, ↓reduceIte]
        have := hM _ (hrc w hw).1
        omega
      · simp only [hv, hw, ↓reduceIte]
        have := (rk_inj ((memS v).2 hv) ((memS w).2 hw)).not.2 hvw
        omega
    · intro v w hvw
      have hvw' : (v : ℕ) ≠ w := Fin.val_ne_of_ne hvw
      by_cases hv : inV v <;> by_cases hw : inV w
      · simp only [hv, hw, ↓reduceIte]
        obtain ⟨hv1, hv2⟩ := hrc v hv
        obtain ⟨hw1, hw2⟩ := hrc w hw
        have := (hP _ hv1 _ hw1 (by rw [hv2, hw2]; exact hvw')).2.1
        rw [hv2, hw2] at this
        rw [graph_adj, this, shareB_iff]
        exact ⟨fun h => h.2, fun h => ⟨hvw, h⟩⟩
      · simp only [hv, hw, ↓reduceIte]
        have := hM _ (hrc v hv).1
        exact ⟨fun h => absurd (hend v w h).2 hw, fun h => by omega⟩
      · simp only [hv, hw, ↓reduceIte]
        have := hM _ (hrc w hw).1
        exact ⟨fun h => absurd (hend v w h).1 hv, fun h => by omega⟩
      · simp only [hv, hw, ↓reduceIte]
        have := (rk_inj ((memS v).2 hv) ((memS w).2 hw)).not.2 hvw
        exact ⟨fun h => absurd (hend v w h).1 hv, fun h => by omega⟩
    · intro u v w htp
      have hMv : ∀ x, inV x → (rc x).2.2.1 < M ∧ (rc x).2.2.2 < M := fun x hx => hM _ (hrc x hx).1
      by_cases hu : inV u <;> by_cases hv : inV v <;> by_cases hw : inV w <;>
        simp only [hu, hv, hw, ↓reduceIte] at htp
      · have := htr _ (hrc u hu).1 _ (hrc v hv).1 _ (hrc w hw).1
        rw [Bool.eq_false_iff, ne_eq, triB_iff] at this
        exact this htp
      all_goals simp only [TriP, EdgeP] at htp
      all_goals
        (try have := hMv u ‹_›)
        (try have := hMv v ‹_›)
        (try have := hMv w ‹_›)
        omega
  · split_ifs with hv
    · exact lt_of_lt_of_le (hlab v hv) (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left (hrkS v hv) c
  · have e := congrArg Fin.val ((show _ = j from hp).trans (show _ = j from hq).symm)
    simp only at e
    have hpq' : (p : ℕ) ≠ q := Fin.val_ne_of_ne hpq
    by_cases hpv : inV p <;> by_cases hqv : inV q
    · simp only [hpv, hqv, ↓reduceIte] at e
      obtain ⟨hp1, hp2⟩ := hrc p hpv
      obtain ⟨hq1, hq2⟩ := hrc q hqv
      have := (hP _ hp1 _ hq1 (by rw [hp2, hq2]; exact hpq')).2.2 e
      rw [hp2, hq2] at this
      exact graph_adj.2 ⟨hpq, this⟩
    · simp only [hpv, hqv, ↓reduceIte] at e
      have := hlab p hpv
      omega
    · simp only [hpv, hqv, ↓reduceIte] at e
      have := hlab q hqv
      omega
    · simp only [hpv, hqv, ↓reduceIte] at e
      exact absurd ((rk_inj ((memS p).2 hpv) ((memS q).2 hqv)).1 (by omega)) hpq

private theorem ok_self {n : ℕ} {E : List (ℕ × ℕ)} (hnd : E.Nodup)
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) :
    GraphColoring.Verification.ok n n E E = true := by
  have hrecs : GraphColoring.Verification.recs E E = E.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using GraphColoring.Verification.recs_map E id
  unfold GraphColoring.Verification.ok
  rw [hrecs]
  simp only [Bool.and_eq_true, beq_self_eq_true, true_and]
  refine ⟨⟨by by_cases h : n = 0 <;> simp [h], ?_⟩, ?_⟩
  · rw [List.all_eq_true]
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
    rw [GraphColoring.Verification.single_iff]
    obtain ⟨h1, h2, h3, -⟩ := hE e he
    exact ⟨h1, h2, h1, h2, h3, h3⟩
  · rw [GraphColoring.Verification.allPairs_iff, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hnd
    rw [GraphColoring.Verification.pairOk_iff]
    refine ⟨fun h => hab (Prod.ext h.1 h.2), fun h => (hE a ha).2.2.2 ?_, id, id, id, id⟩
    have hb' : (a.2, a.1) = b := Prod.ext h.2 h.1
    exact hb' ▸ hb

private theorem length_endpoints (E : List (ℕ × ℕ)) :
    (E.flatMap fun e => [e.1, e.2]).length = 2 * E.length := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

/-- **Completeness.** A well-formed instance with a partition into at most `K` cliques has a
passing certificate with at most `2 |E|` records whose numbers are at most `2 n`. -/
private theorem check_complete {i : PartitionIntoCliquesInstance} (hw : LineGraphWellFormed i)
    (hf : PartitionIntoCliquesFeasible i) :
    ∃ w : Cert, check i w = true ∧ w.2.2.length ≤ 2 * i.2.1.length ∧ w.1 ≤ 2 * i.1 ∧
      w.2.1 ≤ 2 * i.1 ∧ ∀ r ∈ w.2.2, r.1 ≤ 2 * i.1 ∧ r.2.1 ≤ 2 * i.1 ∧ r.2.2.1 ≤ 2 * i.1 ∧
        r.2.2.2 ≤ 2 * i.1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨⟨⟨hnd, hE⟩, hK0, hKn⟩, k, H, htri, ⟨φ⟩⟩ := hw
  obtain ⟨k0, hk0, col, hcl⟩ := hf
  dsimp only at hnd hE hK0 hKn hk0 ⊢
  obtain ⟨isEnd, hisEnd⟩ : ∃ f : Fin n → Prop, ∀ v, f v ↔ ∃ e ∈ E, e.1 = v ∨ e.2 = v :=
    ⟨_, fun _ => Iff.rfl⟩
  have hadjEnd : ∀ v w : Fin n, (Graph (n, E, K)).Adj v w → isEnd v ∧ isEnd w := by
    intro v w h
    obtain ⟨-, ha⟩ := graph_adj.1 h
    rcases adjB_iff.1 ha with he | he
    · exact ⟨(hisEnd v).2 ⟨_, he, Or.inl rfl⟩, (hisEnd w).2 ⟨_, he, Or.inr rfl⟩⟩
    · exact ⟨(hisEnd v).2 ⟨_, he, Or.inr rfl⟩, (hisEnd w).2 ⟨_, he, Or.inl rfl⟩⟩
  have hsame : ∀ v w : Fin n, v ≠ w → col v = col w → (Graph (n, E, K)).Adj v w :=
    fun v w hvw h => hcl (col v) rfl h.symm hvw
  obtain ⟨pr, hpr⟩ : ∃ pr : Fin n → Fin k × Fin k,
      ∀ v, s((pr v).1, (pr v).2) = (φ v : Sym2 (Fin k)) :=
    ⟨fun v => Quot.out (φ v : Sym2 (Fin k)), fun v => Quot.out_eq _⟩
  have hpadj : ∀ v, H.Adj (pr v).1 (pr v).2 := by
    intro v
    have h2 := (φ v).2
    rw [← hpr v, SimpleGraph.mem_edgeSet] at h2
    exact h2
  have hpne : ∀ v, (pr v).1 ≠ (pr v).2 := fun v => (hpadj v).ne
  have key : ∀ v w : Fin n, ((pr v).1 = (pr w).1 ∧ (pr v).2 = (pr w).2 ∨
      (pr v).1 = (pr w).2 ∧ (pr v).2 = (pr w).1) → v = w := by
    intro v w h
    apply φ.injective
    apply Subtype.ext
    rw [← hpr v, ← hpr w, Sym2.eq_iff]
    exact h
  obtain ⟨U, hU⟩ : ∃ U : Finset (Fin k), ∀ x, x ∈ U ↔
      ∃ v, isEnd v ∧ (x = (pr v).1 ∨ x = (pr v).2) :=
    ⟨Finset.univ.filter fun x => ∃ v, isEnd v ∧ (x = (pr v).1 ∨ x = (pr v).2), fun x => by simp⟩
  obtain ⟨L, hL⟩ : ∃ L : Finset (Fin k0), ∀ j, j ∈ L ↔ ∃ v, isEnd v ∧ col v = j :=
    ⟨Finset.univ.filter fun j => ∃ v, isEnd v ∧ col v = j, fun j => by simp⟩
  have hU1 : ∀ v, isEnd v → (pr v).1 ∈ U := fun v hv => (hU _).2 ⟨v, hv, Or.inl rfl⟩
  have hU2 : ∀ v, isEnd v → (pr v).2 ∈ U := fun v hv => (hU _).2 ⟨v, hv, Or.inr rfl⟩
  have hL1 : ∀ v, isEnd v → col v ∈ L := fun v hv => (hL _).2 ⟨v, hv, rfl⟩
  obtain ⟨Vl, hVl, hVnd, hVsort⟩ : ∃ Vl : List (Fin n), (∀ v, v ∈ Vl ↔ isEnd v) ∧ Vl.Nodup ∧
      (Vl.map fun v : Fin n => (v : ℕ)).Pairwise (· < ·) :=
    ⟨(List.finRange n).filter fun v => decide (isEnd v), fun v => by simp,
      (List.nodup_finRange n).filter _,
      List.pairwise_map.2 ((List.pairwise_lt_finRange n).filter _)⟩
  have hcardTT : (Finset.univ.filter isEnd).card +
      (Finset.univ.filter fun v => ¬ isEnd v).card = n := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  generalize hT : Finset.univ.filter isEnd = T at hcardTT
  generalize hT2 : (Finset.univ.filter fun v => ¬ isEnd v) = T2 at hcardTT
  have memT : ∀ v, v ∈ T ↔ isEnd v := fun v => by rw [← hT]; simp
  have memT2 : ∀ v, v ∈ T2 ↔ ¬ isEnd v := fun v => by rw [← hT2]; simp
  have hVlen : Vl.length = T.card := by
    rw [← List.toFinset_card_of_nodup hVnd]
    congr 1
    ext v
    simp [memT, hVl]
  have hL2 : (T2.image col).card = T2.card := Finset.card_image_of_injOn fun u hu w hw h => by
    by_contra hne
    exact (memT2 w).1 hw (hadjEnd u w (hsame u w hne h)).2
  have hdisj : Disjoint L (T2.image col) := by
    rw [Finset.disjoint_left]
    intro j hj hj2
    obtain ⟨v, hv, rfl⟩ := (hL j).1 hj
    obtain ⟨u, hu, hcu⟩ := Finset.mem_image.1 hj2
    have hne : v ≠ u := fun e => (memT2 u).1 hu (e ▸ hv)
    exact (memT2 u).1 hu (hadjEnd v u (hsame v u hne hcu.symm)).2
  have hLcard : L.card + T2.card ≤ k0 := by
    rw [← hL2, ← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans (by simp)
  have hLT : L.card ≤ T.card := by
    have hsub : L ⊆ T.image col := fun j hj => by
      obtain ⟨v, hv, rfl⟩ := (hL j).1 hj
      exact Finset.mem_image_of_mem _ ((memT v).2 hv)
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hUcard : U.card ≤ 2 * T.card := by
    have hsub : U ⊆ T.image (fun v => (pr v).1) ∪ T.image (fun v => (pr v).2) := by
      intro x hx
      obtain ⟨v, hv, h | h⟩ := (hU x).1 hx
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨v, (memT v).2 hv, h.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨v, (memT v).2 hv, h.symm⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (T.image (fun v => (pr v).1)).card ≤ T.card := Finset.card_image_le
    have h3 : (T.image (fun v => (pr v).2)).card ≤ T.card := Finset.card_image_le
    omega
  have hTE : T.card ≤ 2 * E.length := by
    have hsub : T.map Fin.valEmbedding ⊆ (E.flatMap fun e => [e.1, e.2]).toFinset := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨e, he, h | h⟩ := (hisEnd v).1 ((memT v).1 hv)
      · exact List.mem_toFinset.2 (List.mem_flatMap.2 ⟨e, he, by simp [h]⟩)
      · exact List.mem_toFinset.2 (List.mem_flatMap.2 ⟨e, he, by simp [h]⟩)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_map] at h1
    exact h1.trans ((List.toFinset_card_le _).trans (le_of_eq (length_endpoints E)))
  let rc : Fin n → Rec := fun v => (v, rk L (col v), rk U (pr v).1, rk U (pr v).2)
  have c1 : GraphColoring.Verification.ok n n E E = true := ok_self hnd hE
  have c2 : decide (0 < K) = true := decide_eq_true hK0
  have c3 : decide (n < K) = false := decide_eq_false (by omega)
  have c5 : decide (K + (Vl.map rc).length < n + L.card) = false := by
    rw [List.length_map, hVlen]
    exact decide_eq_false (by omega)
  have c6 : (Vl.map rc).all (singleOk n L.card) = true := by
    rw [List.all_eq_true]
    intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
    have hv' := (hVl v).1 hv
    simp only [singleOk, rc, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]
    exact ⟨⟨v.isLt, rk_lt_card (hL1 v hv')⟩,
      fun h => hpne v ((rk_inj (hU1 v hv') (hU2 v hv')).1 h)⟩
  have c7 : E.all (edgeOk (Vl.map rc)) = true := by
    rw [List.all_eq_true]
    intro e he
    simp only [edgeOk, Bool.and_eq_true, hasVertex_iff]
    refine ⟨⟨rc ⟨e.1, (hE e he).1⟩, List.mem_map.2 ⟨_, (hVl _).2 ((hisEnd _).2
      ⟨e, he, Or.inl rfl⟩), rfl⟩, rfl⟩, ⟨rc ⟨e.2, (hE e he).2.1⟩, List.mem_map.2 ⟨_,
      (hVl _).2 ((hisEnd _).2 ⟨e, he, Or.inr rfl⟩), rfl⟩, rfl⟩⟩
  have c8 : chainB ((Vl.map rc).map Prod.fst) = true := by
    rw [List.map_map]
    exact (chainB_iff _).2 hVsort
  have c9 : ((Vl.map rc).all fun r => (Vl.map rc).all (pairOk E r)) = true := by
    rw [List.all_eq_true]
    intro r hr
    rw [List.all_eq_true]
    intro s hs
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hs
    have hv' := (hVl v).1 hv
    have hw' := (hVl w).1 hw
    by_cases hvw : v = w
    · subst hvw
      simp [pairOk]
    have hne : (v : ℕ) ≠ w := Fin.val_ne_of_ne hvw
    refine pairOk_of ?_ ?_ ?_
    · rw [Bool.eq_false_iff, ne_eq, sameB_iff]
      intro h
      apply hvw
      apply key
      simp only [rc] at h
      rwa [rk_inj (hU1 v hv') (hU1 w hw'), rk_inj (hU2 v hv') (hU2 w hw'),
        rk_inj (hU1 v hv') (hU2 w hw'), rk_inj (hU2 v hv') (hU1 w hw')] at h
    · rw [Bool.eq_iff_iff, shareB_iff]
      simp only [rc]
      rw [rk_inj (hU1 v hv') (hU1 w hw'), rk_inj (hU2 v hv') (hU2 w hw'),
        rk_inj (hU1 v hv') (hU2 w hw'), rk_inj (hU2 v hv') (hU1 w hw')]
      have hlg : (Graph (n, E, K)).Adj v w ↔
          ∃ x, x ∈ s((pr v).1, (pr v).2) ∧ x ∈ s((pr w).1, (pr w).2) := by
        rw [hpr v, hpr w, ← φ.map_adj_iff, SimpleGraph.lineGraph_adj_iff_exists]
        exact ⟨fun h => h.2, fun h => ⟨φ.injective.ne hvw, h⟩⟩
      have hadj : adjB E v w = true ↔ (Graph (n, E, K)).Adj v w :=
        ⟨fun h => graph_adj.2 ⟨hvw, h⟩, fun h => (graph_adj.1 h).2⟩
      rw [hadj, hlg]
      simp only [Sym2.mem_iff]
      constructor
      · rintro ⟨x, h1 | h1, h2 | h2⟩ <;> subst h1
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr h2))
      · rintro (h | h | h | h)
        · exact ⟨_, Or.inl rfl, Or.inl h⟩
        · exact ⟨_, Or.inl rfl, Or.inr h⟩
        · exact ⟨_, Or.inr rfl, Or.inl h⟩
        · exact ⟨_, Or.inr rfl, Or.inr h⟩
    · intro h
      simp only [rc] at h
      have hc := (rk_inj (hL1 v hv') (hL1 w hw')).1 h
      exact (graph_adj.1 (hsame v w hvw hc)).2
  have c10 : ((Vl.map rc).all fun r => (Vl.map rc).all fun s => (Vl.map rc).all fun t =>
      !triB r s t) = true := by
    simp only [List.all_eq_true, List.mem_map, Bool.not_eq_true', forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    intro u hu v hv w hw
    rw [Bool.eq_false_iff, ne_eq, triB_iff]
    intro h
    have hu' := (hVl u).1 hu
    have hv' := (hVl v).1 hv
    have hw' := (hVl w).1 hw
    exact not_triP htri (hpadj u) (hpadj v) (hpadj w)
      (triP_of_map (rk U) (P := (· ∈ U)) (fun x y hx hy hxy => (rk_inj hx hy).1 hxy)
        (hU1 u hu') (hU2 u hu') (hU1 v hv') (hU2 v hv') (hU1 w hw') (hU2 w hw') h)
  refine ⟨((Vl.map rc).length, L.card, Vl.map rc), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [check, c1, c2, c3, c5, c6, c7, c8, c9, c10, Bool.not_false, Bool.and_self,
      decide_true]
  · rw [List.length_map, hVlen]
    exact hTE
  · simp only [List.length_map, hVlen]
    omega
  · simp only
    omega
  · intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
    have hv' := (hVl v).1 hv
    have h1 := rk_lt_card (hL1 v hv')
    have h2 := rk_lt_card (hU1 v hv')
    have h3 := rk_lt_card (hU2 v hv')
    have h4 := v.isLt
    simp only [rc]
    omega

/-! ### Polynomial-time tests on decoded instances -/

variable {α : Type} [enc : BitstringEncoding α]

private theorem checks_edgeP {x y e g : α → ℕ} (hx : Reads x) (hy : Reads y) (he : Reads e)
    (hg : Reads g) : Checks (fun a => EdgeP (x a) (y a) (e a) (g a)) :=
  ((Checks.eq he hx).and (Checks.eq hg hy)).or ((Checks.eq he hy).and (Checks.eq hg hx))

private theorem checks_pair {E : α → List (ℕ × ℕ)} {r s : α → Rec}
    (he : Reads E) (hr : Reads r) (hs : Reads s) :
    Checks (fun x => pairOk (E x) (r x) (s x) = true) := by
  have a := hr.snd.snd.fst
  have b := hr.snd.snd.snd
  have c := hs.snd.snd.fst
  have d := hs.snd.snd.snd
  have same : Checks (fun x => sameB (r x) (s x) = true) := by
    simp only [sameB_iff]
    exact checks_edgeP c d a b
  have share : Checks (fun x => shareB (r x) (s x) = true) := by
    simp only [shareB_iff]
    exact (Checks.eq a c).or ((Checks.eq a d).or ((Checks.eq b c).or (Checks.eq b d)))
  have adj : Checks (fun x => adjB (E x) (r x).1 (s x).1 = true) := by
    simp only [adjB_iff]
    exact (Checks.edge he hr.fst hs.fst).or (Checks.edge he hs.fst hr.fst)
  have agree := (adj.imp share).and (share.imp adj)
  simp only [← iff_iff_implies_and_implies, ← Bool.eq_iff_iff] at agree
  simp only [pairOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, decide_eq_true_eq]
  exact (Checks.eq hr.fst hs.fst).or ((same.not.and agree).and
    ((Checks.eq hr.snd.fst hs.snd.fst).not.or adj))

private theorem checks_triangle {r s t : α → Rec} (hr : Reads r) (hs : Reads s) (ht : Reads t) :
    Checks (fun x => triB (r x) (s x) (t x) = true) := by
  have a := hr.snd.snd.fst
  have b := hr.snd.snd.snd
  have c := hs.snd.snd.fst
  have d := hs.snd.snd.snd
  have e := ht.snd.snd.fst
  have g := ht.snd.snd.snd
  simp only [triB_iff, TriP]
  apply Checks.or ((Checks.eq a c).and (checks_edgeP b d e g))
  apply Checks.or ((Checks.eq a d).and (checks_edgeP b c e g))
  apply Checks.or ((Checks.eq b c).and (checks_edgeP a d e g))
  exact (Checks.eq b d).and (checks_edgeP a c e g)

private theorem checkPoly : Checks (fun z : PartitionIntoCliquesInstance × Cert =>
    check z.1 z.2 = true) := by
  have z : Reads (fun z : PartitionIntoCliquesInstance × Cert => z) := Reads.self
  have n := z.fst.fst
  have E := z.fst.snd.fst
  have K := z.fst.snd.snd
  have m := z.snd.fst
  have c := z.snd.snd.fst
  have R := z.snd.snd.snd
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq,
    not_lt, List.all_eq_true, chainB_iff, List.pairwise_map, and_assoc]
  apply Checks.and (Checks.colour n E E)
  apply Checks.and (Checks.lt (Reads.const 0) K)
  apply Checks.and (Decoded.Reads.le K n)
  apply Checks.and (Checks.lengthEq R m)
  apply Checks.and (Decoded.Reads.le (Decoded.Reads.add n c) (Decoded.Reads.add K m))
  apply Checks.and
  · apply Checks.all R
    simp only [singleOk, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq]
    exact ((Checks.lt Reads.self.snd.fst n.lift).and (Checks.lt Reads.self.snd.snd.fst c.lift)).and
      (Checks.eq Reads.self.snd.snd.snd.fst Reads.self.snd.snd.snd.snd).not
  apply Checks.and
  · apply Checks.all E
    simp only [edgeOk, Bool.and_eq_true, hasVertex_iff]
    apply Checks.and
    · apply Checks.any R.lift
      exact Checks.eq Reads.self.snd.fst Reads.self.fst.snd.fst
    · apply Checks.any R.lift
      exact Checks.eq Reads.self.snd.fst Reads.self.fst.snd.snd
  apply Checks.and
  · apply MinimumSpanningTreeDeletingKEdges.Reads.pairwise R
    exact Checks.lt Reads.self.fst.fst Reads.self.snd.fst
  apply Checks.and
  · apply Checks.all R
    apply Checks.all R.lift
    exact checks_pair E.lift.lift Reads.self.fst.snd Reads.self.snd
  · apply Checks.all R
    apply Checks.all R.lift
    apply Checks.all R.lift.lift
    exact (checks_triangle Reads.self.fst.fst.snd Reads.self.fst.snd Reads.self.snd).not

/-! ### The certificate is short -/

/-- **The certificate is short.** A certificate with at most `2 |E|` records whose numbers are at
most `2 n` is at most `40 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_cert_le {x : List Bool} {i : PartitionIntoCliquesInstance}
    (hx : bitDecode x = some i) {w : Cert} (hlen : w.2.2.length ≤ 2 * i.2.1.length)
    (h1 : w.1 ≤ 2 * i.1) (h2 : w.2.1 ≤ 2 * i.1)
    (hR : ∀ r ∈ w.2.2, r.1 ≤ 2 * i.1 ∧ r.2.1 ≤ 2 * i.1 ∧ r.2.2.1 ≤ 2 * i.1 ∧
      r.2.2.2 ≤ 2 * i.1) :
    (bitEncode w).length ≤ 40 * (x.length + 1) ^ 2 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨m, c, R⟩ := w
  obtain ⟨Np, r₁, rfl, hNp, hr₁⟩ := decoded_pair_parts hx
  obtain ⟨Ep, Kp, rfl, hEp, -⟩ := decoded_pair_parts hr₁
  have en : decodeNat Np = n := Option.some.inj hNp
  have hEl : E.length ≤ Ep.length := decoded_list_length_le hEp
  have hsn := size_decodeNat_le Np
  rw [en] at hsn
  dsimp only at hlen h1 h2 hR
  have hL : ∀ t ≤ 2 * n, t.size ≤ Np.length + 2 := by
    intro t ht
    rw [Nat.size_le, pow_succ]
    have := Nat.size_le.mp hsn
    omega
  have hrec : ∀ r ∈ R, (bitEncode r).length ≤ 7 * (Np.length + 2) + 3 := by
    intro r hr
    obtain ⟨hv, hl, ha, hb⟩ := hR r hr
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    linarith only [hL _ hv, hL _ hl, hL _ ha, hL _ hb]
  have hm := hL m h1
  have hc := hL c h2
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode, List.length_append,
    length_delimit]
  set X := 2 * Np.length + 1 + (2 * Ep.length + 1 + Kp.length) with hX
  have hRb : (bitEncode R).length ≤ X * (14 * X + 35) :=
    (length_bitEncode_list_le hrec).trans (Nat.mul_le_mul (by omega) (by omega))
  nlinarith

end Helpers

/-- **PARTITION INTO CLIQUES on line graphs of triangle-free graphs belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem partitionIntoCliquesLineGraphTriangleFree_mem_NP :
    partitionIntoCliquesLineGraphTriangleFreeDec ∈ Cslib.Complexity.NP
    := by
  classical
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hi : PolyDecodable PartitionIntoCliquesInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hp) hn)
  have hr : PolyDecodable Rec := polyDecodable_prod hn (polyDecodable_prod hn hp)
  have hc : PolyDecodable Cert :=
    polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_list hr))
  refine mem_NP_of_checks (good := fun i => LineGraphWellFormed i ∧ PartitionIntoCliquesFeasible i)
    (check := fun i w => check i w = true) hi hc (Polynomial.C 40 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun _ _ h => check_sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := PartitionIntoCliquesInstance) x <;>
      simp [partitionIntoCliquesLineGraphTriangleFreeDec, hx]
  · obtain ⟨w, h, h1, h2, h3, h4⟩ := check_complete hg.1 hg.2
    exact ⟨w, h, by simpa using length_cert_le hx h1 h2 h3 h4⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFree
