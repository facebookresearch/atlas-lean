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
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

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

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.NPComplete.Partition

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
    | mk a b =>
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

/-! ### The check on raw bit strings -/

/-- An edge `e` equal to `(u, v)` or `(v, u)`, read on `delimit u ++ v`. -/
private def edgeIsRaw (c e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame c))) ||
    (decide (decodeNat (firstFrame e) = decodeNat (afterFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame c)))

/-- The vertices `u` and `v` are adjacent in the raw edge list `Eb`. -/
private def adjRaw (Eb u v : List Bool) : Bool := anyF edgeIsRaw (delimit u ++ v) Eb

/-- Two raw records name edges of `H` that share an endpoint. -/
private def shareRaw (r s : List Bool) : Bool :=
  decide (decodeNat (firstFrame (afterFrame (afterFrame r))) =
      decodeNat (firstFrame (afterFrame (afterFrame s)))) ||
    decide (decodeNat (firstFrame (afterFrame (afterFrame r))) =
      decodeNat (afterFrame (afterFrame (afterFrame s)))) ||
    decide (decodeNat (afterFrame (afterFrame (afterFrame r))) =
      decodeNat (firstFrame (afterFrame (afterFrame s)))) ||
    decide (decodeNat (afterFrame (afterFrame (afterFrame r))) =
      decodeNat (afterFrame (afterFrame (afterFrame s))))

/-- Two raw records name the same edge of `H`. -/
private def sameRaw (r s : List Bool) : Bool :=
  (decide (decodeNat (firstFrame (afterFrame (afterFrame r))) =
      decodeNat (firstFrame (afterFrame (afterFrame s)))) &&
    decide (decodeNat (afterFrame (afterFrame (afterFrame r))) =
      decodeNat (afterFrame (afterFrame (afterFrame s))))) ||
  (decide (decodeNat (firstFrame (afterFrame (afterFrame r))) =
      decodeNat (afterFrame (afterFrame (afterFrame s)))) &&
    decide (decodeNat (afterFrame (afterFrame (afterFrame r))) =
      decodeNat (firstFrame (afterFrame (afterFrame s)))))

/-- `pairOk` on a raw record `s`, read on `delimit Eb ++ r`. -/
private def pairRaw (c s : List Bool) : Bool :=
  decide (decodeNat (firstFrame (afterFrame c)) = decodeNat (firstFrame s)) ||
    (!sameRaw (afterFrame c) s &&
      (adjRaw (firstFrame c) (firstFrame (afterFrame c)) (firstFrame s) ==
        shareRaw (afterFrame c) s) &&
      (!decide (decodeNat (firstFrame (afterFrame (afterFrame c))) =
          decodeNat (firstFrame (afterFrame s))) ||
        adjRaw (firstFrame c) (firstFrame (afterFrame c)) (firstFrame s)))

/-- `pairOk` of a raw record `r` against every record, read on `delimit Eb ++ Rb`. -/
private def rowRaw (c r : List Bool) : Bool :=
  allF pairRaw (delimit (firstFrame c) ++ r) (afterFrame c)

/-- `singleOk` on a raw record `r`, read on `delimit N ++ C`. -/
private def singleRaw (c r : List Bool) : Bool :=
  decide (decodeNat (firstFrame r) < decodeNat (firstFrame c)) &&
    decide (decodeNat (firstFrame (afterFrame r)) < decodeNat (afterFrame c)) &&
    !decide (decodeNat (firstFrame (afterFrame (afterFrame r))) =
      decodeNat (afterFrame (afterFrame (afterFrame r))))

/-- A raw record with the vertex `u`. -/
private def vertIsRaw (u r : List Bool) : Bool := decide (decodeNat (firstFrame r) = decodeNat u)

/-- `edgeOk` on a raw edge `e`, read on the raw records `Rb`. -/
private def edgeOkRaw (Rb e : List Bool) : Bool :=
  anyF vertIsRaw (firstFrame e) Rb && anyF vertIsRaw (afterFrame e) Rb

/-- Consecutive raw records with increasing vertices; the empty frames bracket the list. -/
private def sortRaw (_c x y : List Bool) : Bool :=
  x.isEmpty || y.isEmpty || decide (decodeNat (firstFrame x) < decodeNat (firstFrame y))

/-- The sum of a framed list of numbers. -/
private def sumBits (y : List Bool) : List Bool := field true false (reduceToSubsetSum y)

/-- The first endpoint of the edge of `H` of a raw record. -/
private def endA (r : List Bool) : List Bool := firstFrame (afterFrame (afterFrame r))

/-- The second endpoint of the edge of `H` of a raw record. -/
private def endB (r : List Bool) : List Bool := afterFrame (afterFrame (afterFrame r))

/-- `edgeB` on raw numbers. -/
private def edgeL (x y e g : List Bool) : Bool :=
  (decide (decodeNat e = decodeNat x) && decide (decodeNat g = decodeNat y)) ||
    (decide (decodeNat e = decodeNat y) && decide (decodeNat g = decodeNat x))

/-- `triB` on the raw endpoints of three edges. -/
private def triL (a b c d e g : List Bool) : Bool :=
  (decide (decodeNat a = decodeNat c) && edgeL b d e g) ||
    ((decide (decodeNat a = decodeNat d) && edgeL b c e g) ||
      ((decide (decodeNat b = decodeNat c) && edgeL a d e g) ||
        (decide (decodeNat b = decodeNat d) && edgeL a c e g)))

/-- No triangle on the raw records `r`, `s` and `t`, read on `delimit r ++ s`. -/
private def tri3Raw (c t : List Bool) : Bool :=
  !triL (endA (firstFrame c)) (endB (firstFrame c)) (endA (afterFrame c)) (endB (afterFrame c))
    (endA t) (endB t)

/-- No triangle on the raw records `r`, `s` and any record, read on `delimit r ++ Rb` and
`s`. -/
private def tri2Raw (c s : List Bool) : Bool :=
  allF tri3Raw (delimit (firstFrame c) ++ s) (afterFrame c)

/-- No triangle on the raw record `r` and any two records, read on the raw records `Rb`. -/
private def tri1Raw (c r : List Bool) : Bool := allF tri2Raw (delimit r ++ c) c

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x))
      (firstFrame (afterFrame x)) &&
    decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    !decide (decodeNat (firstFrame x) < decodeNat (afterFrame (afterFrame x))) &&
    frameCountEq (firstFrame w) (afterFrame (afterFrame w)) &&
    !decide (decodeNat (sumBits (delimit (afterFrame (afterFrame x)) ++ delimit (firstFrame w))) <
      decodeNat (sumBits (delimit (firstFrame x) ++ delimit (firstFrame (afterFrame w))))) &&
    allF singleRaw (delimit (firstFrame x) ++ firstFrame (afterFrame w))
      (afterFrame (afterFrame w)) &&
    allF edgeOkRaw (afterFrame (afterFrame w)) (firstFrame (afterFrame x)) &&
    all2 sortRaw [] (delimit [] ++ afterFrame (afterFrame w))
      (afterFrame (afterFrame w) ++ delimit []) &&
    allF rowRaw (delimit (firstFrame (afterFrame x)) ++ afterFrame (afterFrame w))
      (afterFrame (afterFrame w)) &&
    allF tri1Raw (afterFrame (afterFrame w)) (afterFrame (afterFrame w))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := PartitionIntoCliquesInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem decode_mk {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p r : List Bool} {a : α} {b : β} (hp : bitDecode p = some a) (hr : bitDecode r = some b) :
    bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (block, rest) => match bitDecode (α := α) block, bitDecode (α := β) rest with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  simp only [hp, hr]

private theorem rec_fields {r : List Bool} {x : Rec} (h : bitDecode r = some x) :
    decodeNat (firstFrame r) = x.1 ∧ decodeNat (firstFrame (afterFrame r)) = x.2.1 ∧
      decodeNat (firstFrame (afterFrame (afterFrame r))) = x.2.2.1 ∧
      decodeNat (afterFrame (afterFrame (afterFrame r))) = x.2.2.2 := by
  obtain ⟨v, l, a, b⟩ := x
  obtain ⟨h1, h2⟩ := decode_pair_fields h
  obtain ⟨h3, h4⟩ := decode_pair_fields h2
  obtain ⟨h5, h6⟩ := decode_pair_fields h4
  exact ⟨decodeNat_eq_of_decode h1, decodeNat_eq_of_decode h3, decodeNat_eq_of_decode h5,
    decodeNat_eq_of_decode h6⟩

private theorem isEmpty_of_decode {r : List Bool} {x : Rec} (h : bitDecode r = some x) :
    r.isEmpty = false := by
  obtain ⟨p, q, rfl, -, -⟩ := decoded_pair_parts h
  cases p <;> rfl

private theorem edgeIsRaw_eq {u v e : List Bool} {p : ℕ × ℕ} (he : bitDecode e = some p) :
    edgeIsRaw (delimit u ++ v) e = ((decide (p.1 = decodeNat u) && decide (p.2 = decodeNat v)) ||
      (decide (p.1 = decodeNat v) && decide (p.2 = decodeNat u))) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨h1, h2⟩ := decode_pair_fields he
  simp only [edgeIsRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode h1,
    decodeNat_eq_of_decode h2]

private theorem adjRaw_eq {Eb u v : List Bool} {E : List (ℕ × ℕ)}
    (hE : bitDecode Eb = some E) : adjRaw Eb u v = adjB E (decodeNat u) (decodeNat v) := by
  unfold adjRaw adjB
  exact anyF_decode hE fun e p he => edgeIsRaw_eq he

private theorem shareRaw_eq {r s : List Bool} {x y : Rec} (hr : bitDecode r = some x)
    (hs : bitDecode s = some y) : shareRaw r s = shareB x y := by
  obtain ⟨-, -, r3, r4⟩ := rec_fields hr
  obtain ⟨-, -, s3, s4⟩ := rec_fields hs
  simp only [shareRaw, shareB, r3, r4, s3, s4]

private theorem sameRaw_eq {r s : List Bool} {x y : Rec} (hr : bitDecode r = some x)
    (hs : bitDecode s = some y) : sameRaw r s = sameB x y := by
  obtain ⟨-, -, r3, r4⟩ := rec_fields hr
  obtain ⟨-, -, s3, s4⟩ := rec_fields hs
  simp only [sameRaw, sameB, r3, r4, s3, s4]

private theorem pairRaw_eq {Eb r s : List Bool} {E : List (ℕ × ℕ)} {x y : Rec}
    (hE : bitDecode Eb = some E) (hr : bitDecode r = some x) (hs : bitDecode s = some y) :
    pairRaw (delimit Eb ++ r) s = pairOk E x y := by
  obtain ⟨r1, r2, -, -⟩ := rec_fields hr
  obtain ⟨s1, s2, -, -⟩ := rec_fields hs
  simp only [pairRaw, firstFrame_delimit, afterFrame_delimit, adjRaw_eq hE, shareRaw_eq hr hs,
    sameRaw_eq hr hs, r1, r2, s1, s2, pairOk]

private theorem rowRaw_eq {Eb Rb r : List Bool} {E : List (ℕ × ℕ)} {R : List Rec} {x : Rec}
    (hE : bitDecode Eb = some E) (hR : bitDecode Rb = some R) (hr : bitDecode r = some x) :
    rowRaw (delimit Eb ++ Rb) r = R.all (pairOk E x) := by
  simp only [rowRaw, firstFrame_delimit, afterFrame_delimit]
  exact allF_decode hR fun s y hs => pairRaw_eq hE hr hs

private theorem singleRaw_eq (N C : List Bool) {r : List Bool} {x : Rec}
    (hr : bitDecode r = some x) :
    singleRaw (delimit N ++ C) r = singleOk (decodeNat N) (decodeNat C) x := by
  obtain ⟨r1, r2, r3, r4⟩ := rec_fields hr
  simp only [singleRaw, firstFrame_delimit, afterFrame_delimit, r1, r2, r3, r4, singleOk]

private theorem hasVertexRaw_eq {Rb u : List Bool} {R : List Rec}
    (hR : bitDecode Rb = some R) : anyF vertIsRaw u Rb = hasVertex R (decodeNat u) := by
  unfold hasVertex
  exact anyF_decode hR fun r x hr => by simp only [vertIsRaw, (rec_fields hr).1]

private theorem edgeOkRaw_eq {Rb e : List Bool} {R : List Rec} {p : ℕ × ℕ}
    (hR : bitDecode Rb = some R) (he : bitDecode e = some p) : edgeOkRaw Rb e = edgeOk R p := by
  obtain ⟨h1, h2⟩ := decode_pair_fields he
  simp only [edgeOkRaw, edgeOk, hasVertexRaw_eq hR, decodeNat_eq_of_decode h1,
    decodeNat_eq_of_decode h2]

private theorem zip_sort (b : List Bool) (bs : List (List Bool)) (r : Rec) (R : List Rec)
    (hb : bitDecode b = some r)
    (hf : List.Forall₂ (fun b a => bitDecode (α := Rec) b = some a) bs R) :
    (((b :: bs).zip (bs ++ [[]])).all fun p => sortRaw [] p.1 p.2) =
      chainB ((r :: R).map Prod.fst) := by
  induction hf generalizing b r with
  | nil => simp [sortRaw, chainB]
  | @cons b₂ r₂ bs' R' hb₂ _ ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, List.map_cons, chainB]
    rw [← List.map_cons, ← ih b₂ r₂ hb₂]
    congr 1
    simp only [sortRaw, isEmpty_of_decode hb, isEmpty_of_decode hb₂, Bool.false_or,
      (rec_fields hb).1, (rec_fields hb₂).1]

private theorem sortRaw_eq {Rb : List Bool} {R : List Rec} (hR : bitDecode Rb = some R) :
    all2 sortRaw [] (delimit [] ++ Rb) (Rb ++ delimit []) = chainB (R.map Prod.fst) := by
  have h' : (undelimitBlocks Rb).bind (List.mapM bitDecode) = some R := hR
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h'
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  obtain rfl := blocks_decode_sound hb
  have e1 : delimit [] ++ (bs.map delimit).flatten = (([] :: bs).map delimit).flatten := rfl
  have e2 : (bs.map delimit).flatten ++ delimit [] = ((bs ++ [[]]).map delimit).flatten := by
    simp
  rw [e1, e2, all2_frames, List.length_cons, List.length_append, List.length_singleton,
    decide_eq_true rfl, Bool.true_and]
  cases hf with
  | nil => simp [sortRaw, chainB]
  | @cons b r bs' R' hb' hf' =>
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons]
    rw [zip_sort b bs' r R' hb' hf']
    simp [sortRaw]

private theorem triL_eq {r s t : List Bool} {x y z : Rec} (hr : bitDecode r = some x)
    (hs : bitDecode s = some y) (ht : bitDecode t = some z) :
    triL (endA r) (endB r) (endA s) (endB s) (endA t) (endB t) = triB x y z := by
  obtain ⟨-, -, r3, r4⟩ := rec_fields hr
  obtain ⟨-, -, s3, s4⟩ := rec_fields hs
  obtain ⟨-, -, t3, t4⟩ := rec_fields ht
  simp only [triL, edgeL, triB, edgeB, endA, endB, r3, r4, s3, s4, t3, t4]

private theorem tri3Raw_eq {r s t : List Bool} {x y z : Rec} (hr : bitDecode r = some x)
    (hs : bitDecode s = some y) (ht : bitDecode t = some z) :
    tri3Raw (delimit r ++ s) t = !triB x y z := by
  simp only [tri3Raw, firstFrame_delimit, afterFrame_delimit, triL_eq hr hs ht]

private theorem tri2Raw_eq {r Rb s : List Bool} {x y : Rec} {R : List Rec}
    (hr : bitDecode r = some x) (hR : bitDecode Rb = some R) (hs : bitDecode s = some y) :
    tri2Raw (delimit r ++ Rb) s = R.all fun z => !triB x y z := by
  simp only [tri2Raw, firstFrame_delimit, afterFrame_delimit]
  exact allF_decode hR fun t z ht => tri3Raw_eq hr hs ht

private theorem tri1Raw_eq {Rb r : List Bool} {x : Rec} {R : List Rec}
    (hR : bitDecode Rb = some R) (hr : bitDecode r = some x) :
    tri1Raw Rb r = R.all fun y => R.all fun z => !triB x y z := by
  unfold tri1Raw
  exact allF_decode hR fun s y hs => tri2Raw_eq hr hR hs

private theorem sumBits_flatten (ps : List (List Bool)) :
    sumBits (ps.map delimit).flatten = encodeNat (ps.map decodeNat).sum := by
  have h : bitDecode (α := List ℕ) (ps.map delimit).flatten = some (ps.map decodeNat) := by
    rw [decode_list_nat, undelimitBlocks_flatten_delimit]
    rfl
  rw [sumBits, reduceToSubsetSum, h]
  simp [Cslib.Complexity.Karp.encodeSS, field_delimit]

private theorem sumBits_two (a b : List Bool) :
    decodeNat (sumBits (delimit a ++ delimit b)) = decodeNat a + decodeNat b := by
  have h := sumBits_flatten [a, b]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.sum_cons, List.sum_nil, add_zero] at h
  rw [h, decode_encodeNat]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : PartitionIntoCliquesInstance} {T : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) : checkRaw x w = check i T := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨m, c, R⟩ := T
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hM, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hC, hR⟩ := decode_pair_fields hw₁
  have hgc : GraphColoring.Verification.gcCheck
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x))
      (firstFrame (afterFrame x)) = GraphColoring.Verification.ok n n E E := by
    rw [GraphColoring.Verification.gcCheck, decode_mk hN (decode_mk hE hN), hE]
  have hnil : decodeNat [] = 0 := (decodeNat_eq_zero_iff []).2 rfl
  simp only [checkRaw, check]
  rw [hgc, frameCountEq_decode hR, sumBits_two, sumBits_two,
    allF_decode hR (fun r y hr => singleRaw_eq _ _ hr),
    allF_decode hE (fun e p he => edgeOkRaw_eq hR he), sortRaw_eq hR,
    allF_decode hR (fun r y hr => rowRaw_eq hE hR hr),
    allF_decode hR (fun r y hr => tri1Raw_eq hR hr),
    decodeNat_eq_of_decode hN, decodeNat_eq_of_decode hK, decodeNat_eq_of_decode hM,
    decodeNat_eq_of_decode hC, hnil]

private theorem verify_of_decode {x w : List Bool} {i : PartitionIntoCliquesInstance}
    {T : Cert} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := PartitionIntoCliquesInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Cert) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem isPolyTime_sumBits : IsPolyTime sumBits :=
  MembershipMachine.isPolyTime_reduceToSubsetSum.comp (polyField true false)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have fV : ∀ {Y : List Bool → List Bool}, IsPolyTime Y →
      IsPolyTime fun t => firstFrame (Y t) := fun h => h.comp hF
  have fL : ∀ {Y : List Bool → List Bool}, IsPolyTime Y →
      IsPolyTime fun t => firstFrame (afterFrame (Y t)) := fun h => (h.comp hA).comp hF
  have fA : ∀ {Y : List Bool → List Bool}, IsPolyTime Y →
      IsPolyTime fun t => firstFrame (afterFrame (afterFrame (Y t))) :=
    fun h => ((h.comp hA).comp hA).comp hF
  have fB : ∀ {Y : List Bool → List Bool}, IsPolyTime Y →
      IsPolyTime fun t => afterFrame (afterFrame (afterFrame (Y t))) :=
    fun h => ((h.comp hA).comp hA).comp hA
  have hEdgeIs : IsPolyTime fun s => edgeIsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
        (polyNatEq (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA))
        (polyNatEq (hA.comp hA) (hF.comp hF)))
  have hAdj : ∀ {Eb U V : List Bool → List Bool}, IsPolyTime Eb → IsPolyTime U →
      IsPolyTime V → IsPolyTime fun s => adjRaw (Eb s) (U s) (V s) :=
    fun hEb hU hV => polyAnyF hEdgeIs (polyPack hU hV) hEb
  have hShare : ∀ {R S : List Bool → List Bool}, IsPolyTime R → IsPolyTime S →
      IsPolyTime fun s => shareRaw (R s) (S s) := fun hR hS =>
    combine Bool.or (combine Bool.or (combine Bool.or (polyNatEq (fA hR) (fA hS))
      (polyNatEq (fA hR) (fB hS))) (polyNatEq (fB hR) (fA hS))) (polyNatEq (fB hR) (fB hS))
  have hSame : ∀ {R S : List Bool → List Bool}, IsPolyTime R → IsPolyTime S →
      IsPolyTime fun s => sameRaw (R s) (S s) := fun hR hS =>
    combine Bool.or (combine Bool.and (polyNatEq (fA hR) (fA hS)) (polyNatEq (fB hR) (fB hS)))
      (combine Bool.and (polyNatEq (fA hR) (fB hS)) (polyNatEq (fB hR) (fA hS)))
  have hRr : IsPolyTime fun s => afterFrame (firstFrame s) := hF.comp hA
  have hEr : IsPolyTime fun s => firstFrame (firstFrame s) := hF.comp hF
  have hPair : IsPolyTime fun s => pairRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (fV hRr) (fV hA))
      (combine Bool.and (combine Bool.and (polyNotB (hSame hRr hA))
        (combine (fun a b => a == b) (hAdj hEr (fV hRr) (fV hA)) (hShare hRr hA)))
        (combine Bool.or (polyNotB (polyNatEq (fL hRr) (fL hA))) (hAdj hEr (fV hRr) (fV hA))))
  have hRow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) :=
    polyAllF hPair (polyPack (hF.comp hF) hA) (hF.comp hA)
  have hEdgeL : ∀ {X Y E G : List Bool → List Bool}, IsPolyTime X → IsPolyTime Y →
      IsPolyTime E → IsPolyTime G → IsPolyTime fun s => edgeL (X s) (Y s) (E s) (G s) :=
    fun hX hY hE hG => combine Bool.or (combine Bool.and (polyNatEq hE hX) (polyNatEq hG hY))
      (combine Bool.and (polyNatEq hE hY) (polyNatEq hG hX))
  have hTriL : ∀ {P Q C D E G : List Bool → List Bool}, IsPolyTime P → IsPolyTime Q →
      IsPolyTime C → IsPolyTime D → IsPolyTime E → IsPolyTime G →
      IsPolyTime fun s => triL (P s) (Q s) (C s) (D s) (E s) (G s) :=
    fun hP hQ hC hD hE hG =>
      combine Bool.or (combine Bool.and (polyNatEq hP hC) (hEdgeL hQ hD hE hG))
        (combine Bool.or (combine Bool.and (polyNatEq hP hD) (hEdgeL hQ hC hE hG))
          (combine Bool.or (combine Bool.and (polyNatEq hQ hC) (hEdgeL hP hD hE hG))
            (combine Bool.and (polyNatEq hQ hD) (hEdgeL hP hC hE hG))))
  have hTri3 : IsPolyTime fun s => tri3Raw (firstFrame s) (afterFrame s) :=
    polyNotB (hTriL (fA hEr) (fB hEr) (fA hRr) (fB hRr) (fA hA) (fB hA))
  have hTri2 : IsPolyTime fun s => tri2Raw (firstFrame s) (afterFrame s) :=
    polyAllF hTri3 (polyPack (hF.comp hF) hA) (hF.comp hA)
  have hTri1 : IsPolyTime fun s => tri1Raw (firstFrame s) (afterFrame s) :=
    polyAllF hTri2 (polyPack hA hF) hF
  have hSingle : IsPolyTime fun s => singleRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatLt (fV hA) (hF.comp hF))
      (polyNatLt (fL hA) (hF.comp hA))) (polyNotB (polyNatEq (fA hA) (fB hA)))
  have hVert : IsPolyTime fun s => vertIsRaw (firstFrame s) (afterFrame s) :=
    polyNatEq (fV hA) hF
  have hEdgeOk : IsPolyTime fun s => edgeOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAnyF hVert (hA.comp hF) hF) (polyAnyF hVert (hA.comp hA) hF)
  have hSort : IsPolyTime fun s => sortRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (combine Bool.or ((hA.comp hF).comp polyIsEmpty)
      ((hA.comp hA).comp polyIsEmpty)) (polyNatLt ((hA.comp hF).comp hF) ((hA.comp hA).comp hF))
  have hN := hX.comp hF
  have hEb := (hX.comp hA).comp hF
  have hKb := (hX.comp hA).comp hA
  have hMb := hW.comp hF
  have hCb := (hW.comp hA).comp hF
  have hRb := (hW.comp hA).comp hA
  have hgcIn : IsPolyTime fun s => delimit (firstFrame (X s)) ++
      (delimit (firstFrame (afterFrame (X s))) ++ firstFrame (X s)) := polyPack hN (polyPack hEb hN)
  have hpairIn : IsPolyTime fun s => ((delimit (firstFrame (X s)) ++
      (delimit (firstFrame (afterFrame (X s))) ++ firstFrame (X s)),
        firstFrame (afterFrame (X s))) : List Bool × List Bool) :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyDecode
      (polyPack (hgcIn.comp (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
        (α := List Bool))) (hEb.comp (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
          (α := List Bool))))
  have hgc := hpairIn.comp GraphColoring.Verification.isPolyTime_gcCheck
  have h1 := polyNatLt (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hKb
  have h2 := polyNotB (polyNatLt hN hKb)
  have h3 := polyFrameCountEq hMb hRb
  have h4 := polyNotB (polyNatLt ((polyPack hKb (hMb.comp polyDelimit)).comp isPolyTime_sumBits)
    ((polyPack hN (hCb.comp polyDelimit)).comp isPolyTime_sumBits))
  have h5 := polyAllF hSingle (polyPack hN hCb) hRb
  have h6 := polyAllF hEdgeOk hRb hEb
  have h7 := polyAll2 hSort (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [])
    (polyPack (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hRb)
    (polyAppend hRb (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst (delimit [])))
  have h8 := polyAllF hRow (polyPack hEb hRb) hRb
  have h9 := polyAllF hTri1 hRb hRb
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hgc h1) h2) h3) h4)
      h5) h6) h7) h8) h9

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable PartitionIntoCliquesInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hcert : PolyDecodable Cert :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
        polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_encode_rec (r : Rec) : (bitEncode r).length =
    2 * r.1.size + 2 * r.2.1.size + 2 * r.2.2.1.size + r.2.2.2.size + 3 := by
  change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++
    (delimit (bitEncode r.2.2.1) ++ bitEncode r.2.2.2))).length = _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

private theorem length_encode_recs (R : List Rec) (L : ℕ)
    (h : ∀ r ∈ R, r.1.size ≤ L ∧ r.2.1.size ≤ L ∧ r.2.2.1.size ≤ L ∧ r.2.2.2.size ≤ L) :
    (bitEncode R).length ≤ R.length * (14 * L + 7) := by
  induction R with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons r R ih =>
    have hr := h r (by simp)
    have hR := ih fun q hq => h q (by simp [hq])
    change (delimit (bitEncode r) ++ bitEncode R).length ≤ _
    simp only [List.length_append, length_delimit, length_encode_rec, List.length_cons,
      Nat.add_mul]
    omega

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem size_le_of_le_two_mul {t n : ℕ} (h : t ≤ 2 * n) : t.size ≤ n.size + 1 := by
  rw [Nat.size_le]
  have := Nat.lt_size_self n
  rw [pow_succ]
  omega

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
  have hL : ∀ t ≤ 2 * n, t.size ≤ Np.length + 2 := fun t ht =>
    (size_le_of_le_two_mul ht).trans (by omega)
  have hRb := length_encode_recs R (Np.length + 2) fun r hr =>
    ⟨hL _ (hR r hr).1, hL _ (hR r hr).2.1, hL _ (hR r hr).2.2.1, hL _ (hR r hr).2.2.2⟩
  have hm := hL m h1
  have hc := hL c h2
  change (delimit (bitEncode m) ++ (delimit (bitEncode c) ++ bitEncode R)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  set X := 2 * Np.length + 1 + (2 * Ep.length + 1 + Kp.length) with hX
  have h3 : R.length * (14 * (Np.length + 2) + 7) ≤ X * (14 * X + 35) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

end Helpers

/-- **PARTITION INTO CLIQUES on line graphs of triangle-free graphs belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem partitionIntoCliquesLineGraphTriangleFree_mem_NP :
    partitionIntoCliquesLineGraphTriangleFreeDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : MetaMathlibExt.BitstringEncoding.bitDecode (α := PartitionIntoCliquesInstance) x with
  | none =>
    simp [partitionIntoCliquesLineGraphTriangleFreeDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [partitionIntoCliquesLineGraphTriangleFreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hc, h1, h2, h3, h4⟩ := check_complete hw hf
      refine ⟨MetaMathlibExt.BitstringEncoding.bitEncode w, ?_, ?_⟩
      · simpa using length_cert_le hx h1 h2 h3 h4
      · rw [verify_of_decode hx (MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode _)]
        exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : MetaMathlibExt.BitstringEncoding.bitDecode (α := Cert) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphTriangleFree
