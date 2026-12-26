/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthDuallyChordalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fin.Tuple.Sort

-- Unfold the graph predicates and decision problem only in the proof.
import all CSLibExt.Complexity.NPComplete.DuallyChordalDefs
import all CSLibExt.Complexity.NPComplete.TreewidthDuallyChordalDefs

/-! # TREEWIDTH on dually chordal graphs belongs to NP -/

/-
The number of vertices is given in binary. Only edge endpoints need records: isolated vertices
can be inserted anywhere in either ordering. A record gives a vertex's ranks in a maximum
neighbourhood ordering and an elimination ordering, and a list of at most `K` entries. Only
entries naming listed vertices of higher elimination rank count as forward neighbours. As in
`MaximumLeafSpanningTreeMemNP`, the check uses the GRAPH COLORING verifier with `n` colours
to check edge-list well-formedness.

`short_certificate` bounds the encoding by `100 (|x| + 1)³` bits. `polyVerify` establishes the
polynomial running time on bitstrings by composition and a fixed nesting of `FrameLoop` scans.
The verifier compares binary ranks; it never loops up to the decoded vertex count.

We use `TreewidthRankedBags` in both directions. Reversing its ranks gives an elimination
order whose forward lists satisfy the fill condition even after restricting to edge endpoints.
For the converse, the first forward neighbour of each vertex can serve as its bag's parent.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthDuallyChordal

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Treewidth
open IndependentSetDuallyChordal (IsMaximumNeighbourhoodOrdering)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)

variable {n K : ℕ}

/-! ### Tree decompositions and elimination -/

/-- An elimination certificate. Only entries later than the row vertex matter. -/
private def Elimination (G : SimpleGraph (Fin n)) (K : ℕ) (r : Equiv.Perm (Fin n))
    (L : Fin n → Finset (Fin n)) : Prop :=
  (∀ a, (L a).card ≤ K) ∧
  (∀ a b, r a < r b → G.Adj a b → b ∈ L a) ∧
  ∀ a b c, r a < r b → r b < r c → b ∈ L a → c ∈ L a → c ∈ L b

/- Reverse the ranked-bag order. Two vertices in the same forward list stay together
in successive parent bags until the first of them owns the bag. -/
private theorem elimination_of_tree {G : SimpleGraph (Fin n)} (h : TreewidthAtMost G K) :
    ∃ r L, Elimination G K r L := by
  classical
  obtain ⟨d, B, -, size, edge, parent⟩ := h.rankedBags
  let r := (Tuple.sortDesc d).symm
  have later {a b : Fin n} (h : d b < d a) : r a < r b := by
    apply lt_of_not_ge
    intro le
    exact h.not_ge (by simpa [Function.comp, r] using Tuple.antitone_sortDesc d le)
  have forward (a : Fin n) : ∀ b ∈ B a, r a < r b := by
    induction a using (measure d).wf.induction with
    | h a ih =>
      intro b hb
      rcases parent a with ha | ⟨p, hp, sub⟩
      · simp [ha] at hb
      rcases Finset.mem_insert.mp (sub hb) with rfl | hbp
      · exact later hp
      · exact (later hp).trans (ih p hp b hbp)
  refine ⟨r, B, size, fun a b hab adj => (edge a b adj).resolve_right
    (fun ha => hab.asymm (forward b a ha)), ?_⟩
  rintro a b c - hbc hb hc
  induction a using (measure d).wf.induction with
  | h a ih =>
    rcases parent a with ha | ⟨p, hp, sub⟩
    · simp [ha] at hb
    rcases Finset.mem_insert.mp (sub hb) with rfl | hbp
    · exact (Finset.mem_insert.mp (sub hc)).resolve_left (fun e => hbc.ne (congrArg r e.symm))
    · have hpc := (forward p b hbp).trans hbc
      exact ih p hp hbp ((Finset.mem_insert.mp (sub hc)).resolve_left
        (fun e => hpc.ne (congrArg r e.symm)))

/- Discard entries that are not later in the order. By the fill condition, the first remaining
entry owns a bag containing all remaining entries. -/
private theorem tree_of_elimination {G : SimpleGraph (Fin n)} {r : Equiv.Perm (Fin n)}
    {L : Fin n → Finset (Fin n)} (h : Elimination G K r L) : TreewidthAtMost G K := by
  obtain ⟨size, edge, fill⟩ := h
  let B (a : Fin n) := (L a).filter fun b => r a < r b
  refine treewidthAtMost_of_rankedBags (fun a => n - (r a).val) B
    (fun a => (Finset.card_filter_le ..).trans (size a)) ?_ ?_
  · intro a b adj
    rcases lt_or_gt_of_ne (r.injective.ne adj.ne) with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨edge a b h adj, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨edge b a h adj.symm, h⟩)
  · intro a
    rcases (B a).eq_empty_or_nonempty with he | hn
    · exact Or.inl he
    obtain ⟨p, hp, first⟩ := (B a).exists_min_image r hn
    obtain ⟨hpa, hap⟩ := Finset.mem_filter.mp hp
    refine Or.inr ⟨p, by omega, fun b hb => Finset.mem_insert.mpr ?_⟩
    rcases (first b hb).eq_or_lt with he | hpb
    · exact Or.inl (r.injective he.symm)
    · exact Or.inr (Finset.mem_filter.mpr
        ⟨fill a p b hap hpb hpa (Finset.mem_filter.mp hb).1, hpb⟩)

/-! ### Checks on the decoded rows -/

/-- Vertex, maximum-neighbourhood rank, elimination rank and forward list. -/
private abbrev Row := ℕ × ℕ × ℕ × List ℕ

/-- A GRAPH COLORING certificate and the endpoint records. -/
private abbrev Certificate := List (ℕ × ℕ) × List Row

private def Listed (R : List Row) (v : ℕ) : Prop := ∃ x ∈ R, x.1 = v

/-- Closed neighbourhood membership in the edge list. -/
private def Near (E : List (ℕ × ℕ)) (a b : ℕ) : Prop :=
  a = b ∨ (a, b) ∈ E ∨ (b, a) ∈ E

private def Ranks (R : List Row) (key : Row → ℕ) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, x.1 = y.1 ↔ key x = key y

/-- Maximum neighbourhoods, considering only the records at or after `x`. -/
private def MaxCheck (E : List (ℕ × ℕ)) (R : List Row) : Prop :=
  ∀ x ∈ R, ∃ y ∈ R, x.2.1 ≤ y.2.1 ∧ Near E x.1 y.1 ∧
    ∀ z ∈ R, x.2.1 ≤ z.2.1 → Near E x.1 z.1 →
      ∀ w ∈ R, x.2.1 ≤ w.2.1 → Near E z.1 w.1 → Near E y.1 w.1

/-- For two records in increasing elimination rank, a closed-neighbourhood relation requires the
second vertex to occur in the first list. For three records in increasing rank, if both later
vertices occur in the first list then the third must also occur in the second list. -/
private def FillCheck (E : List (ℕ × ℕ)) (R : List Row) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, x.2.2.1 < y.2.2.1 →
    (Near E x.1 y.1 → y.1 ∈ x.2.2.2) ∧
    ∀ z ∈ R, y.2.2.1 < z.2.2.1 → y.1 ∈ x.2.2.2 → z.1 ∈ x.2.2.2 → z.1 ∈ y.2.2.2

/-- Only vertices mentioned in the input edges are required to have records. -/
private def Check (i : TreewidthInstance) (c : Certificate) : Prop :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 c.1 = true ∧
  (∀ e ∈ i.2.1, Listed c.2 e.1 ∧ Listed c.2 e.2) ∧
  (∀ x ∈ c.2, x.1 < i.1 ∧ x.2.2.2.length ≤ i.2.2) ∧
  Ranks c.2 (fun x => x.2.1) ∧ Ranks c.2 (fun x => x.2.2.1) ∧
  MaxCheck i.2.1 c.2 ∧ FillCheck i.2.1 c.2

variable {E : List (ℕ × ℕ)}

private theorem near_iff {a b : Fin n} : Near E a b ↔
    b = a ∨ (Cslib.Complexity.Karp.edgeGraph n E).Adj a b := by
  by_cases h : a = b
  · subst b; simp [Near]
  simp [Near, Cslib.Complexity.Karp.edgeGraph, h, Ne.symm h, ← Fin.ext_iff]

/-- Extend the rank comparisons on listed vertices to a permutation of all vertices.
Only records with labels below `n` constrain the permutation. -/
private theorem order_of_ranks {R : List Row} {key : Row → ℕ} (h : Ranks R key) (n : ℕ) :
    ∃ p : Equiv.Perm (Fin n), ∀ a b : Fin n, ∀ x ∈ R, x.1 = a.val → ∀ y ∈ R, y.1 = b.val →
      (p a ≤ p b ↔ key x ≤ key y) ∧ (p a < p b ↔ key x < key y) := by
  classical
  let f (a : Fin n) := if h : Listed R a then key h.choose else 0
  have get (a : Fin n) (x : Row) (hx : x ∈ R) (ha : x.1 = a.val) : f a = key x := by
    have hl : Listed R a := ⟨x, hx, ha⟩
    simp only [f, hl, ↓reduceDIte]
    exact (h _ hl.choose_spec.1 x hx).mp (hl.choose_spec.2.trans ha.symm)
  let p := (Tuple.sort f).symm
  have mono (a b : Fin n) (hab : p a ≤ p b) : f a ≤ f b := by
    simpa [Function.comp, p] using Tuple.monotone_sort f hab
  have strict (a b : Fin n) (x) (hx : x ∈ R) (ha : x.1 = a.val) (y) (hy : y ∈ R)
      (hb : y.1 = b.val) : p a < p b ↔ key x < key y := by
    have eqx := get a x hx ha
    have eqy := get b y hy hb
    constructor
    · intro lt
      have le : key x ≤ key y := eqx ▸ eqy ▸ mono _ _ lt.le
      exact lt_of_le_of_ne le fun eq => lt.ne (congrArg p
        (Fin.ext (ha.symm.trans (((h _ hx _ hy).mpr eq).trans hb))))
    · intro lt
      exact lt_of_not_ge fun le => lt.not_ge (eqy ▸ eqx ▸ mono _ _ le)
  refine ⟨p, fun a b x hx ha y hy hb => ⟨?_, strict a b x hx ha y hy hb⟩⟩
  rw [← not_lt, strict b a y hy hb x hx ha, not_lt]

/-- Index the maximum neighbourhood condition by vertices rather than positions. -/
private theorem maxOrder_iff (p : Equiv.Perm (Fin n)) :
    IsMaximumNeighbourhoodOrdering (Cslib.Complexity.Karp.edgeGraph n E) p.symm ↔
    ∀ a : Fin n, ∃ b : Fin n, p a ≤ p b ∧ Near E a b ∧
      ∀ c : Fin n, p a ≤ p c → Near E a c →
        ∀ d : Fin n, p a ≤ p d → Near E c d → Near E b d := by
  simp only [near_iff]
  constructor
  · intro h a
    obtain ⟨j, hj, hnear, rest⟩ := h (p a)
    refine ⟨p.symm j, by simpa, ?_, fun c hc ac d hd cd => ?_⟩
    · simpa [Equiv.symm_apply_eq, Equiv.eq_symm_apply] using hnear
    have step := rest (p c) hc (by simpa using ac) (p d) hd (by simpa using cd)
    simpa [Equiv.eq_symm_apply] using step
  · intro h i
    obtain ⟨b, hb, near, rest⟩ := h (p.symm i)
    refine ⟨p b, by simpa using hb, ?_, fun k hk ik l hl kl => ?_⟩
    · simpa [Equiv.eq_symm_apply] using near
    have step := rest (p.symm k) (by simpa using hk) (by simpa using ik)
      (p.symm l) (by simpa using hl) (by simpa using kl)
    simpa [Equiv.symm_apply_eq] using step

private theorem check_sound {c : Certificate} (h : Check (n, E, K) c) :
    DuallyChordalWellFormed (n, E, K) ∧ TreewidthFeasible (n, E, K) := by
  classical
  obtain ⟨cs, R⟩ := c
  obtain ⟨gc, edges, rows, rm, rt, mx, fill⟩ := h
  dsimp only at gc edges rows rm rt mx fill
  have covered {a b : ℕ} (hab : Near E a b) : a = b ∨ Listed R a ∧ Listed R b := by
    rcases hab with h | h | h
    · exact Or.inl h
    · exact Or.inr (edges _ h)
    · exact Or.inr (edges _ h).symm
  have propagate {a b : ℕ} (ha : Listed R a) (hab : Near E a b) : Listed R b :=
    (covered hab).elim (fun e => e ▸ ha) And.right
  refine ⟨⟨(GraphColoring.Verification.sound gc).1, ?_⟩, ?_⟩
  · obtain ⟨p, ord⟩ := order_of_ranks rm n
    refine ⟨p.symm, (maxOrder_iff p).mpr fun a => ?_⟩
    by_cases ha : Listed R a
    · obtain ⟨x, hx, ex⟩ := ha
      obtain ⟨y, hy, xy, near, rest⟩ := mx x hx
      let b : Fin n := ⟨y.1, (rows y hy).1⟩
      refine ⟨b, (ord a b x hx ex y hy rfl).1.mpr xy, ex ▸ near, fun d hd ad e he de => ?_⟩
      have hl := propagate ⟨x, hx, ex⟩ ad
      obtain ⟨w, hw, ew⟩ := propagate hl de
      obtain ⟨z, hz, ez⟩ := hl
      have last := rest z hz ((ord a d x hx ex z hz ez).1.mp hd) (by rwa [ex, ez]) w hw
        ((ord a e x hx ex w hw ew).1.mp he) (by rwa [ez, ew])
      exact ew ▸ last
    · refine ⟨a, le_rfl, Or.inl rfl, fun d _ ad e _ de => ?_⟩
      have heq := (covered ad).resolve_right (fun hh => ha hh.1)
      rwa [heq]
  · obtain ⟨r, ord⟩ := order_of_ranks rt n
    let L (a : Fin n) := Finset.univ.filter fun b : Fin n =>
      Listed R a ∧ Listed R b ∧ ∀ x ∈ R, x.1 = a.val → b.val ∈ x.2.2.2
    refine tree_of_elimination (r := r) (L := L) ⟨fun a => ?_, fun a b lt adj => ?_,
      fun a b d ab bd hb hd => ?_⟩
    · by_cases ha : Listed R a
      · obtain ⟨x, hx, ex⟩ := ha
        apply le_trans _ ((List.toFinset_card_le _).trans (rows x hx).2)
        exact Finset.card_le_card_of_injOn Fin.val
          (fun b hb => List.mem_toFinset.mpr ((Finset.mem_filter.mp hb).2.2.2 x hx ex))
          Fin.val_injective.injOn
      · simp [L, ha]
    · have near : Near E a b := near_iff.mpr (Or.inr adj)
      obtain ⟨ha, hb⟩ := (covered near).resolve_left (fun h => lt.ne (congrArg r (Fin.ext h)))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb, fun x hx ex => ?_⟩
      obtain ⟨y, hy, ey⟩ := hb
      rw [← ey]
      exact (fill _ hx _ hy ((ord a b x hx ex y hy ey).2.mp lt)).1 (by rwa [ex, ey])
    · obtain ⟨⟨x, hx, ex⟩, lb, hb'⟩ := (Finset.mem_filter.mp hb).2
      obtain ⟨-, ld, hd'⟩ := (Finset.mem_filter.mp hd).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, lb, ld, fun y hy ey => ?_⟩
      obtain ⟨z, hz, ez⟩ := ld
      rw [← ez]
      exact (fill _ hx _ hy ((ord a b x hx ex y hy ey).2.mp ab)).2 _ hz
        ((ord b d y hy ey z hz ez).2.mp bd) (by rw [ey]; exact hb' x hx ex)
        (by rw [ez]; exact hd' x hx ex)

/-- Bounds for the three ranks/labels and the list stored in one certificate record. -/
private def Small (n m : ℕ) (x : Row) : Prop :=
  x.1 < n ∧ x.2.1 < n ∧ x.2.2.1 < n ∧ x.2.2.2.length ≤ 2 * m ∧ ∀ v ∈ x.2.2.2, v < n

/-- Construct one record per endpoint, restricting each forward list to those endpoints. -/
private theorem check_complete (hw : DuallyChordalWellFormed (n, E, K))
    (hf : TreewidthFeasible (n, E, K)) :
    ∃ c : Certificate, Check (n, E, K) c ∧ c.1.length = E.length ∧
      (∀ e ∈ c.1, e.1 < 2 * E.length ∧ e.2 < 2 * E.length) ∧
      c.2.length ≤ 2 * E.length ∧ ∀ x ∈ c.2, Small n E.length x := by
  classical
  obtain ⟨well, σ, hσ⟩ := hw
  have color : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph n E).colorable_of_fintype
  obtain ⟨cs, gc, len, short⟩ := GraphColoring.Verification.complete (K := n) well color
  have mx := (maxOrder_iff (E := E) σ.symm).mp hσ
  obtain ⟨r, L, bound, edge, fill⟩ := elimination_of_tree hf
  let V := E.map Prod.fst ++ E.map Prod.snd
  let A := Finset.univ.filter fun a : Fin n => a.val ∈ V
  have mem (a : Fin n) : a ∈ A ↔ a.val ∈ V := by simp [A]
  have size : A.card ≤ 2 * E.length := by
    have h : A.card ≤ V.toFinset.card := Finset.card_le_card_of_injOn Fin.val
      (fun a ha => List.mem_toFinset.mpr ((mem a).mp ha)) Fin.val_injective.injOn
    simpa [V, two_mul] using h.trans V.toFinset_card_le
  have ends (e) (he : e ∈ E) : e.1 ∈ V ∧ e.2 ∈ V :=
    ⟨List.mem_append_left _ (List.mem_map_of_mem he),
      List.mem_append_right _ (List.mem_map_of_mem he)⟩
  let row (a : Fin n) : Row := (a.val, (σ.symm a).val, (r a).val,
    ((L a ∩ A).map Fin.valEmbedding).toList)
  let R := A.toList.map row
  have entry (a : Fin n) (ha : a ∈ A) : row a ∈ R :=
    List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩
  have get (x) (hx : x ∈ R) : ∃ a ∈ A, row a = x := by simpa [R] using hx
  have listed (v : ℕ) (hv : v < n) (h : v ∈ V) : Listed R v :=
    ⟨row ⟨v, hv⟩, entry _ ((mem _).mpr h), rfl⟩
  have contains (a b : Fin n) : b.val ∈ (row a).2.2.2 ↔ b ∈ L a ∧ b ∈ A := by
    simp [row, ← Fin.ext_iff]
  refine ⟨(cs, R), ⟨gc, ?_, ?_, ?_, ?_, ?_, ?_⟩, len, short, by simpa [R] using size, ?_⟩
  · intro e he
    obtain ⟨hu, hv, -⟩ := well.2 e he
    exact ⟨listed _ hu (ends _ he).1, listed _ hv (ends _ he).2⟩
  · intro x hx
    obtain ⟨a, -, rfl⟩ := get x hx
    exact ⟨a.isLt, by simpa [row] using (Finset.card_le_card
      (Finset.inter_subset_left (s₁ := L a) (s₂ := A))).trans (bound a)⟩
  · intro x hx y hy
    obtain ⟨a, -, rfl⟩ := get x hx
    obtain ⟨b, -, rfl⟩ := get y hy
    simp [row, ← Fin.ext_iff]
  · intro x hx y hy
    obtain ⟨a, -, rfl⟩ := get x hx
    obtain ⟨b, -, rfl⟩ := get y hy
    simp [row, ← Fin.ext_iff]
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := get x hx
    obtain ⟨b, ab, near, rest⟩ := mx a
    have hb : b ∈ A := by
      apply (mem b).mpr
      rcases near with h | h | h
      · rw [← h]; exact (mem a).mp ha
      · exact (ends _ h).2
      · exact (ends _ h).1
    refine ⟨row b, entry _ hb, ab, near, fun z hz az nz w hw aw nw => ?_⟩
    obtain ⟨d, -, rfl⟩ := get _ hz
    obtain ⟨e, -, rfl⟩ := get _ hw
    exact rest d az nz e aw nw
  · intro x hx y hy ab
    obtain ⟨a, -, rfl⟩ := get x hx
    obtain ⟨b, hb, rfl⟩ := get y hy
    refine ⟨fun near => (contains a b).mpr ⟨edge a b ab ?_, hb⟩, fun z hz bz yx zx => ?_⟩
    · exact (near_iff.mp near).resolve_left (fun eq => (show r a < r b from ab).ne
        (congrArg r eq.symm))
    · obtain ⟨d, hd, rfl⟩ := get z hz
      exact (contains b d).mpr ⟨fill a b d ab bz ((contains a b).mp yx).1
        ((contains a d).mp zx).1, hd⟩
  · intro x hx
    obtain ⟨a, -, rfl⟩ := get x hx
    refine ⟨a.isLt, (σ.symm a).isLt, (r a).isLt, ?_, ?_⟩
    · simpa [row] using (Finset.card_le_card
        (Finset.inter_subset_right (s₁ := L a) (s₂ := A))).trans size
    · intro v hv
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_toList.mp hv)
      exact b.isLt

/-! ### Size in the binary encoding -/

open Cslib.Complexity.PolynomialEncoding in
/-- Encoding the endpoint rows costs at most one frame per row, with a quadratic bound on
the bits in each frame when `m` bounds the edge count and `s` the vertex-label bit length. -/
private theorem rows_length {m s : ℕ} (R : List Row) (hs : n.size ≤ s)
    (hr : ∀ x ∈ R, Small n m x) :
    (bitEncode R).length ≤ R.length * (2 * (6 * s + 3 + 2 * m * (2 * s + 1)) + 1) := by
  apply MaximumLeafSpanningTree.length_encode_list_le
  intro x hx
  obtain ⟨ha, hb, hc, hlen, hvals⟩ := hr x hx
  have bits (a : ℕ) (h : a < n) : a.size ≤ s := (Nat.size_le_size h.le).trans hs
  have hl := (list_nat_encode_length_le x.2.2.2 s (fun a h => bits a (hvals a h))).trans
    (Nat.mul_le_mul_right _ hlen)
  change (delimit (bitEncode x.1) ++ (delimit (bitEncode x.2.1) ++
    (delimit (bitEncode x.2.2.1) ++ bitEncode x.2.2.2))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have := bits _ ha
  have := bits _ hb
  have := bits _ hc
  omega

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.FramedCNF in
/-- A cubic certificate bound in the length of the actual input, not the number of vertices. -/
private theorem short_certificate {x : List Bool} (hx : bitDecode x = some (n, E, K))
    (hw : DuallyChordalWellFormed (n, E, K)) (hf : TreewidthFeasible (n, E, K)) :
    ∃ c : Certificate, Check (n, E, K) c ∧ (bitEncode c).length ≤ 100 * (x.length + 1) ^ 3 := by
  obtain ⟨⟨cs, R⟩, ok, len, small, size, rows⟩ := check_complete hw hf
  refine ⟨(cs, R), ok, ?_⟩
  have he := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨b, t, rfl, hb, -⟩ := decoded_pair_parts hx
    rw [← (Option.some.inj hb : decodeNat b = n), ← BinaryNatEncoding.length_encodeNat,
      ← normalizeNat_eq_encode_decode, List.length_append, length_delimit]
    have := length_normalizeNat_le b
    omega
  dsimp only at len small size rows
  have hcs := GraphColoring.Verification.witness_length_le cs _ small
  have hrows := rows_length R hn rows
  change (delimit (bitEncode cs) ++ bitEncode R).length ≤ _
  rw [List.length_append, length_delimit]
  calc
    _ ≤ 2 * (x.length * (6 * (2 * x.length) + 3)) + 1 +
        2 * x.length * (2 * (6 * (x.length + 1) + 3 +
          2 * x.length * (2 * (x.length + 1) + 1)) + 1) := by
      have hc : cs.length ≤ x.length := len.trans_le he
      have hr : R.length ≤ 2 * x.length := by omega
      apply (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hcs) 1) hrows).trans
      gcongr
    _ ≤ _ := by ring_nf; omega

/-! ### Polynomial-time operations on decoded data -/

/-
A field is read as a raw string that decodes to its value, not necessarily the canonical string.
A test is required to agree with its predicate on every decodable input. We check decodability
separately at the top level. For a bounded quantifier the loop pairs the original context with
each raw list element, so the same operations work at every nesting depth.
-/

section

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Reads (f : α → β) : Prop :=
  ∃ g : List Bool → List Bool, IsPolyTime g ∧
    ∀ s a, bitDecode s = some a → bitDecode (g s) = some (f a)

private def Tests (P : α → Prop) : Prop :=
  ∃ g : List Bool → Bool, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → (g s = true ↔ P a)

private theorem Reads.self : Reads (fun a : α => a) := by
  refine ⟨id, ?_, fun _ _ h => h⟩
  exact polyFromRaw (f := unframeBits) (polyBlocks _ _ _) unframeBits_encode

private theorem Reads.left {f : α → β × γ} (h : Reads f) : Reads fun a => (f a).1 := by
  obtain ⟨g, hg, spec⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun s a ha => (decode_pair_fields (spec s a ha)).1⟩

private theorem Reads.right {f : α → β × γ} (h : Reads f) : Reads fun a => (f a).2 := by
  obtain ⟨g, hg, spec⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun s a ha => (decode_pair_fields (spec s a ha)).2⟩

private theorem decode_join {s t : List Bool} {a : α} {b : β} (ha : bitDecode s = some a)
    (hb : bitDecode t = some b) : bitDecode (delimit s ++ t) = some (a, b) := by
  simp [GraphColoring.Verification.Top.decode_delimit_append, ha, hb]

private theorem Reads.pair {f : α → β} {g : α → γ} (hf : Reads f) (hg : Reads g) :
    Reads fun a => (f a, g a) := by
  obtain ⟨u, hu, su⟩ := hf
  obtain ⟨v, hv, sv⟩ := hg
  exact ⟨_, polyPack hu hv, fun s a h => decode_join (su s a h) (sv s a h)⟩

variable {P Q : α → Prop}

private theorem Tests.conj (hp : Tests P) (hq : Tests Q) : Tests fun a => P a ∧ Q a := by
  obtain ⟨p, hp, sp⟩ := hp
  obtain ⟨q, hq, sq⟩ := hq
  exact ⟨_, hp.combine Bool.and hq, fun s a h => by simp [sp s a h, sq s a h]⟩

private theorem Tests.disj (hp : Tests P) (hq : Tests Q) : Tests fun a => P a ∨ Q a := by
  obtain ⟨p, hp, sp⟩ := hp
  obtain ⟨q, hq, sq⟩ := hq
  exact ⟨_, hp.combine Bool.or hq, fun s a h => by simp [sp s a h, sq s a h]⟩

private theorem Tests.congr (hp : Tests P) (he : ∀ a, P a ↔ Q a) : Tests Q :=
  (show P = Q from funext fun a => propext (he a)) ▸ hp

private theorem Tests.neg (hp : Tests P) : Tests fun a => ¬P a := by
  obtain ⟨p, hp, sp⟩ := hp
  refine ⟨_, polyNotB hp, fun s a h => ?_⟩
  simp [← sp s a h]

private theorem Tests.imp (hp : Tests P) (hq : Tests Q) : Tests fun a => P a → Q a :=
  (hp.neg.disj hq).congr fun _ => or_iff_not_imp_left.trans (by simp)

private theorem Tests.iff (hp : Tests P) (hq : Tests Q) : Tests fun a => P a ↔ Q a :=
  ((hp.imp hq).conj (hq.imp hp)).congr fun _ => iff_iff_implies_and_implies.symm

private theorem Reads.eq {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests fun a => f a = g a := by
  obtain ⟨u, hu, su⟩ := hf
  obtain ⟨v, hv, sv⟩ := hg
  refine ⟨_, polyNatEq hu hv, fun s a h => ?_⟩
  rw [decide_eq_true_eq, (Option.some.inj (su s a h) : decodeNat (u s) = f a),
    (Option.some.inj (sv s a h) : decodeNat (v s) = g a)]

private theorem Reads.lt {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests fun a => f a < g a := by
  obtain ⟨u, hu, su⟩ := hf
  obtain ⟨v, hv, sv⟩ := hg
  refine ⟨_, polyNatLt hu hv, fun s a h => ?_⟩
  rw [decide_eq_true_eq, (Option.some.inj (su s a h) : decodeNat (u s) = f a),
    (Option.some.inj (sv s a h) : decodeNat (v s) = g a)]

private theorem Reads.le {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests fun a => f a ≤ g a := (hg.lt hf).neg.congr fun _ => not_lt

private theorem Reads.lengthLe {f : α → List β} {g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests fun a => (f a).length ≤ g a := by
  obtain ⟨u, hu, su⟩ := hf
  obtain ⟨v, hv, sv⟩ := hg
  refine ⟨_, polyNotB (polyFrameLt hv hu), fun s a h => ?_⟩
  simp [frameLt_decode (su s a h), (Option.some.inj (sv s a h) : decodeNat (v s) = g a)]

private theorem Reads.all {f : α → List β} {p : α → β → Prop} (hf : Reads f)
    (hp : Tests fun t : α × β => p t.1 t.2) : Tests fun a => ∀ b ∈ f a, p a b := by
  classical
  obtain ⟨u, hu, su⟩ := hf
  obtain ⟨v, hv, sv⟩ := hp
  have hid : IsPolyTime (id : List Bool → List Bool) :=
    polyFromRaw (f := unframeBits) (polyBlocks _ _ _) unframeBits_encode
  refine ⟨_, polyAllF (P := fun c b => v (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp hv) hid hu,
    fun s a ha => ?_⟩
  rw [allF_decode (Q := fun b => decide (p a b)) (su s a ha) ?_]
  · simp
  · intro t b hb
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact sv _ (a, b) (decode_join ha hb)

private theorem Reads.any {f : α → List β} {p : α → β → Prop} (hf : Reads f)
    (hp : Tests fun t : α × β => p t.1 t.2) : Tests fun a => ∃ b ∈ f a, p a b := by
  exact (hf.all (p := fun a b => ¬p a b) hp.neg).neg.congr fun _ => by simp

end

/-! ### Compiling the checks -/

section

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

/-- Read a field of the original context inside a loop over elements of `γ`. -/
private theorem Reads.up {f : α → β} (hf : Reads f) : Reads fun t : α × γ => f t.1 := by
  obtain ⟨u, hu, su⟩ := hf
  exact ⟨_, polyFirstFrame.comp hu, fun s a h => su _ _ (decode_pair_fields h).1⟩

private theorem Reads.member {f : α → ℕ} {l : α → List ℕ} (hf : Reads f) (hl : Reads l) :
    Tests fun a => f a ∈ l a := by
  apply (hl.any (p := fun a b => f a = b) (hf.up.eq Reads.self.right)).congr
  simp

private theorem Reads.edge {e : α → List (ℕ × ℕ)} {u v : α → ℕ} (he : Reads e)
    (hu : Reads u) (hv : Reads v) : Tests fun a => (u a, v a) ∈ e a := by
  apply (he.any (p := fun a b => b.1 = u a ∧ b.2 = v a)
    ((Reads.self.right.left.eq hu.up).conj (Reads.self.right.right.eq hv.up))).congr
  simp

private theorem Reads.near {e : α → List (ℕ × ℕ)} {u v : α → ℕ} (he : Reads e)
    (hu : Reads u) (hv : Reads v) : Tests fun a => Near (e a) (u a) (v a) :=
  (hu.eq hv).disj ((he.edge hu hv).disj (he.edge hv hu))

private theorem Reads.listed {l : α → List Row} {v : α → ℕ} (hl : Reads l) (hv : Reads v) :
    Tests fun a => Listed (l a) (v a) :=
  hl.any (p := fun a (x : Row) => x.1 = v a) (Reads.self.right.left.eq hv.up)

private theorem Reads.ranks {l : α → List Row} {key : Row → ℕ} (hl : Reads l) (hk : Reads key) :
    Tests fun a => Ranks (l a) key := by
  unfold Ranks
  refine hl.all ?_
  refine hl.up.all ?_
  obtain ⟨g, hg, sg⟩ := hk
  have x : Reads fun t : (α × Row) × Row => key t.1.2 :=
    ⟨_, (polyFirstFrame.comp polyAfterFrame).comp hg,
      fun _ _ h => sg _ _ (decode_pair_fields (decode_pair_fields h).1).2⟩
  have y : Reads fun t : (α × Row) × Row => key t.2 :=
    ⟨_, polyAfterFrame.comp hg, fun _ _ h => sg _ _ (decode_pair_fields h).2⟩
  exact (Reads.self.left.right.left.eq Reads.self.right.left).iff (x.eq y)

private theorem Reads.maxCheck {e : α → List (ℕ × ℕ)} {l : α → List Row} (he : Reads e)
    (hl : Reads l) : Tests fun a => MaxCheck (e a) (l a) := by
  unfold MaxCheck
  refine hl.all ?_
  refine hl.up.any ?_
  have x : Reads fun t : (α × Row) × Row => t.1.2 := Reads.self.left.right
  have y : Reads fun t : (α × Row) × Row => t.2 := Reads.self.right
  refine (x.right.left.le y.right.left).conj ((he.up.up.near x.left y.left).conj ?_)
  refine hl.up.up.all ?_
  have z : Reads fun t : ((α × Row) × Row) × Row => t.2 := Reads.self.right
  refine (x.up.right.left.le z.right.left).imp ((he.up.up.up.near x.up.left z.left).imp ?_)
  refine hl.up.up.up.all ?_
  have w : Reads fun t : (((α × Row) × Row) × Row) × Row => t.2 := Reads.self.right
  exact (x.up.up.right.left.le w.right.left).imp
    ((he.up.up.up.up.near z.up.left w.left).imp (he.up.up.up.up.near y.up.up.left w.left))

private theorem Reads.fillCheck {e : α → List (ℕ × ℕ)} {l : α → List Row} (he : Reads e)
    (hl : Reads l) : Tests fun a => FillCheck (e a) (l a) := by
  unfold FillCheck
  refine hl.all ?_
  refine hl.up.all ?_
  have x : Reads fun t : (α × Row) × Row => t.1.2 := Reads.self.left.right
  have y : Reads fun t : (α × Row) × Row => t.2 := Reads.self.right
  refine (x.right.right.left.lt y.right.right.left).imp (Tests.conj
    ((he.up.up.near x.left y.left).imp (y.left.member x.right.right.right)) ?_)
  refine hl.up.up.all ?_
  have z : Reads fun t : ((α × Row) × Row) × Row => t.2 := Reads.self.right
  exact (y.up.right.right.left.lt z.right.right.left).imp
    ((y.up.left.member x.up.right.right.right).imp ((z.left.member x.up.right.right.right).imp
      (z.left.member y.up.right.right.right)))

private theorem Reads.coloring {i : α → TreewidthInstance} {cs : α → List (ℕ × ℕ)}
    (hi : Reads i) (hc : Reads cs) :
    Tests fun a => GraphColoring.Verification.ok (i a).1 (i a).1 (i a).2.1 (cs a) = true := by
  obtain ⟨x, hx, sx⟩ := hi.left.pair (hi.right.left.pair hi.left)
  obtain ⟨w, hw, sw⟩ := hc
  refine ⟨_, (polyPair hx hw).comp GraphColoring.Verification.isPolyTime_gcCheck, fun s a h => ?_⟩
  simp [Function.comp, GraphColoring.Verification.gcCheck, sx s a h, sw s a h]

end

private theorem polyCheck : Tests fun q : TreewidthInstance × Certificate => Check q.1 q.2 := by
  have i : Reads fun q : TreewidthInstance × Certificate => q.1 := Reads.self.left
  have c : Reads fun q : TreewidthInstance × Certificate => q.2 := Reads.self.right
  have e := i.right.left
  have l := c.right
  unfold Check
  refine (i.coloring c.left).conj (Tests.conj ?_ (Tests.conj ?_ ?_))
  · refine e.all ?_
    exact (l.up.listed Reads.self.right.left).conj (l.up.listed Reads.self.right.right)
  · refine l.all ?_
    exact (Reads.self.right.left.lt i.up.left).conj
      (Reads.self.right.right.right.right.lengthLe i.up.right.right)
  · exact (l.ranks Reads.self.right.left).conj ((l.ranks Reads.self.right.right.left).conj
      ((e.maxCheck l).conj (e.fillCheck l)))

/-- The verifier rejects undecodable inputs and certificates before interpreting the row test.
The outer decoding of the bitstring pair follows `MinTwoSatMemNP.polyVerify`. -/
private theorem polyVerify : ∃ V : List Bool × List Bool → Bool, IsPolyTime V ∧
    ∀ x w, V (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Check i c := by
  obtain ⟨g, hg, spec⟩ := polyCheck
  let V (q : List Bool × List Bool) := (bitDecode (α := TreewidthInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && g (delimit q.1 ++ q.2)
  refine ⟨V, ?_, fun x w => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have nat := polyDecodable_nat
    have edges := polyDecodable_list (polyDecodable_prod nat nat)
    have hi : PolyDecodable TreewidthInstance :=
      polyDecodable_prod nat (polyDecodable_prod edges nat)
    have row : PolyDecodable Row := polyDecodable_prod nat
      (polyDecodable_prod nat (polyDecodable_prod nat (polyDecodable_list nat)))
    have hc : PolyDecodable Certificate := polyDecodable_prod edges (polyDecodable_list row)
    have test := (polyPack hx hw).comp hg
    have h := ((hi _ hx).combine Bool.and (hc _ hw)).combine Bool.and test
    refine polyFromRaw h fun ⟨x, w⟩ => ?_
    have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, V]
  · cases hx : bitDecode (α := TreewidthInstance) x with
    | none => simp [V, hx]
    | some i =>
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [V, hw]
      | some c => simp [V, hx, hw, spec _ (i, c) (decode_join hx hw)]

/-- **TREEWIDTH OF DUALLY CHORDAL GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem treewidthDuallyChordal_mem_NP :
    treewidthDuallyChordalDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, poly, spec⟩ := polyVerify
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 3, V, poly, fun x => ?_⟩
  cases hx : bitDecode (α := TreewidthInstance) x with
  | none => simp [treewidthDuallyChordalDec, hx, spec]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [treewidthDuallyChordalDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, ok, bound⟩ := short_certificate hx hw hf
      exact ⟨bitEncode c, by simpa using bound,
        (spec _ _).mpr ⟨_, _, hx, bitDecode_bitEncode _, ok⟩⟩
    · rintro ⟨w, -, hv⟩
      obtain ⟨i, c, hi, -, ok⟩ := (spec _ _).mp hv
      rw [hx] at hi
      cases hi
      exact check_sound ok

end MetaMathlibExt.Complexity.NPComplete.TreewidthDuallyChordal
