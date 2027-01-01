/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthDuallyChordalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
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

`short_certificate` bounds the encoding by `100 (|x| + 1)³` bits. `polyCheck` establishes the
polynomial running time on bitstrings by composition and a fixed nesting of `FrameLoop` scans.
The verifier compares binary ranks; it never loops up to the decoded vertex count.

We use `TreewidthRankedBags` in both directions. Reversing its ranks gives an elimination
order whose forward lists satisfy the fill condition even after restricting to edge endpoints.
For the converse, the first forward neighbour of each vertex can serve as its bag's parent.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthDuallyChordal

open MetaMathlibExt BitstringEncoding Computability
open Treewidth
open IndependentSetDuallyChordal (IsMaximumNeighbourhoodOrdering)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)
open DecodedInputTests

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

/-- Encoding the endpoint rows costs at most one frame per row, with a quadratic bound on
the bits in each frame when `m` bounds the edge count and `s` the vertex-label bit length. -/
private theorem rows_length {m s : ℕ} (R : List Row) (hs : n.size ≤ s)
    (hr : ∀ x ∈ R, Small n m x) :
    (bitEncode R).length ≤ R.length * (2 * (6 * s + 3 + 2 * m * (2 * s + 1)) + 1) := by
  apply length_bitEncode_list_le
  intro x hx
  obtain ⟨ha, hb, hc, hlen, hvals⟩ := hr x hx
  have bits (a : ℕ) (h : a < n) : a.size ≤ s := (Nat.size_le_size h.le).trans hs
  have hl := (list_nat_encode_length_le x.2.2.2 s (fun a h => bits a (hvals a h))).trans
    (Nat.mul_le_mul_right _ hlen)
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  have := bits _ ha
  have := bits _ hb
  have := bits _ hc
  omega

open Cslib.Complexity.FramedCNF in
/-- A cubic certificate bound in the length of the actual input, not the number of vertices. -/
private theorem short_certificate {x : List Bool} (hx : bitDecode x = some (n, E, K))
    (hw : DuallyChordalWellFormed (n, E, K)) (hf : TreewidthFeasible (n, E, K)) :
    ∃ c : Certificate, Check (n, E, K) c ∧ (bitEncode c).length ≤ 100 * (x.length + 1) ^ 3 := by
  obtain ⟨⟨cs, R⟩, ok, len, small, size, rows⟩ := check_complete hw hf
  refine ⟨(cs, R), ok, ?_⟩
  have he := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    have hb := (decode_pair_fields hx).1
    rw [← (Option.some.inj hb : decodeNat (firstFrame x) = n), ← BinaryNatEncoding.length_encodeNat,
      ← normalizeNat_eq_encode_decode]
    exact (length_normalizeNat_le _).trans (by have := length_frames x; omega)
  dsimp only at len small size rows
  have hcs := GraphColoring.Verification.witness_length_le cs _ small
  have hrows := rows_length R hn rows
  rw [length_bitEncode_prod]
  calc
    _ ≤ 2 * (x.length * (6 * (2 * x.length) + 3)) + 1 +
        2 * x.length * (2 * (6 * (x.length + 1) + 3 +
          2 * x.length * (2 * (x.length + 1) + 1)) + 1) := by
      have hc : cs.length ≤ x.length := len.trans_le he
      have hr : R.length ≤ 2 * x.length := by omega
      apply (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hcs) 1) hrows).trans
      gcongr
    _ ≤ _ := by ring_nf; omega

/-! ### Compiling the checks -/

section

variable {α : Type} [BitstringEncoding α]

private theorem Checks.near {e : α → List (ℕ × ℕ)} {u v : α → ℕ} (he : Reads e)
    (hu : Reads u) (hv : Reads v) : Checks fun a => Near (e a) (u a) (v a) :=
  (Checks.eq hu hv).or ((Checks.edge he hu hv).or (Checks.edge he hv hu))

private theorem Checks.listed {l : α → List Row} {v : α → ℕ} (hl : Reads l) (hv : Reads v) :
    Checks fun a => Listed (l a) (v a) :=
  Checks.any (p := fun a (x : Row) => x.1 = v a) hl (Checks.eq Reads.self.snd.fst hv.lift)

private theorem Checks.ranks {l : α → List Row} {key : Row → ℕ} (hl : Reads l) (hk : Reads key) :
    Checks fun a => Ranks (l a) key := by
  unfold Ranks
  apply Checks.all hl
  apply Checks.all hl.lift
  have x : Reads fun t : (α × Row) × Row => t.1.2 := Reads.self.fst.snd
  have y : Reads fun t : (α × Row) × Row => t.2 := Reads.self.snd
  have sameVertex := Checks.eq x.fst y.fst
  have sameRank := Checks.eq (Decoded.Reads.comp x hk) (Decoded.Reads.comp y hk)
  simp only [iff_iff_implies_and_implies]
  exact (sameVertex.imp sameRank).and (sameRank.imp sameVertex)

private theorem Checks.maxCheck {e : α → List (ℕ × ℕ)} {l : α → List Row} (he : Reads e)
    (hl : Reads l) : Checks fun a => MaxCheck (e a) (l a) := by
  unfold MaxCheck
  apply Checks.all hl
  apply Checks.any hl.lift
  have x : Reads fun t : (α × Row) × Row => t.1.2 := Reads.self.fst.snd
  have y : Reads fun t : (α × Row) × Row => t.2 := Reads.self.snd
  apply Checks.and (Decoded.Reads.le x.snd.fst y.snd.fst)
  apply Checks.and (Checks.near he.lift.lift x.fst y.fst)
  apply Checks.all hl.lift.lift
  have z : Reads fun t : ((α × Row) × Row) × Row => t.2 := Reads.self.snd
  apply Checks.imp (Decoded.Reads.le x.lift.snd.fst z.snd.fst)
  apply Checks.imp (Checks.near he.lift.lift.lift x.lift.fst z.fst)
  apply Checks.all hl.lift.lift.lift
  have w : Reads fun t : (((α × Row) × Row) × Row) × Row => t.2 := Reads.self.snd
  apply Checks.imp (Decoded.Reads.le x.lift.lift.snd.fst w.snd.fst)
  exact (Checks.near he.lift.lift.lift.lift z.lift.fst w.fst).imp
    (Checks.near he.lift.lift.lift.lift y.lift.lift.fst w.fst)

private theorem Checks.fillCheck {e : α → List (ℕ × ℕ)} {l : α → List Row} (he : Reads e)
    (hl : Reads l) : Checks fun a => FillCheck (e a) (l a) := by
  unfold FillCheck
  apply Checks.all hl
  apply Checks.all hl.lift
  have x : Reads fun t : (α × Row) × Row => t.1.2 := Reads.self.fst.snd
  have y : Reads fun t : (α × Row) × Row => t.2 := Reads.self.snd
  apply Checks.imp (Checks.lt x.snd.snd.fst y.snd.snd.fst)
  apply Checks.and ((Checks.near he.lift.lift x.fst y.fst).imp (Checks.mem y.fst x.snd.snd.snd))
  apply Checks.all hl.lift.lift
  have z : Reads fun t : ((α × Row) × Row) × Row => t.2 := Reads.self.snd
  apply Checks.imp (Checks.lt y.lift.snd.snd.fst z.snd.snd.fst)
  apply Checks.imp (Checks.mem y.lift.fst x.lift.snd.snd.snd)
  exact (Checks.mem z.fst x.lift.snd.snd.snd).imp (Checks.mem z.fst y.lift.snd.snd.snd)

end

private theorem polyCheck : Checks fun q : TreewidthInstance × Certificate => Check q.1 q.2 := by
  have i : Reads fun q : TreewidthInstance × Certificate => q.1 := Reads.self.fst
  have c : Reads fun q : TreewidthInstance × Certificate => q.2 := Reads.self.snd
  have e := i.snd.fst
  have l := c.snd
  unfold Check
  apply Checks.and (Checks.colour i.fst e c.fst)
  apply Checks.and
  · apply Checks.all e
    exact (Checks.listed l.lift Reads.self.snd.fst).and (Checks.listed l.lift Reads.self.snd.snd)
  apply Checks.and
  · apply Checks.all l
    exact (Checks.lt Reads.self.snd.fst i.lift.fst).and
      (Checks.lengthLe Reads.self.snd.snd.snd.snd i.lift.snd.snd)
  apply Checks.and (Checks.ranks l Reads.self.snd.fst)
  apply Checks.and (Checks.ranks l Reads.self.snd.snd.fst)
  exact (Checks.maxCheck e l).and (Checks.fillCheck e l)

/-- **TREEWIDTH OF DUALLY CHORDAL GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem treewidthDuallyChordal_mem_NP :
    treewidthDuallyChordalDec ∈ Cslib.Complexity.NP := by
  classical
  have nat := polyDecodable_nat
  have edges := polyDecodable_list (polyDecodable_prod nat nat)
  have hi : PolyDecodable TreewidthInstance := polyDecodable_prod nat (polyDecodable_prod edges nat)
  have row : PolyDecodable Row := polyDecodable_prod nat
    (polyDecodable_prod nat (polyDecodable_prod nat (polyDecodable_list nat)))
  have hc : PolyDecodable Certificate := polyDecodable_prod edges (polyDecodable_list row)
  refine mem_NP_of_checks (good := fun i => DuallyChordalWellFormed i ∧ TreewidthFeasible i)
    hi hc (Polynomial.C 100 * (Polynomial.X + 1) ^ 3) (fun x => ?_) polyCheck ?_ ?_
  · cases hx : bitDecode (α := TreewidthInstance) x <;> simp [treewidthDuallyChordalDec, hx]
  · rintro ⟨n, E, K⟩ c h
    exact check_sound h
  · rintro x ⟨n, E, K⟩ hx ⟨hw, hf⟩
    simpa using short_certificate hx hw hf

end MetaMathlibExt.Complexity.NPComplete.TreewidthDuallyChordal
