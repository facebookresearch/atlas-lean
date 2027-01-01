/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingPlanarDegreeThreeDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.SmallDrawing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MINIMUM MAXIMAL MATCHING on planar graphs of maximum degree 3 belongs to NP

INSTANCE: a graph `G = (V, E)` that is planar and has maximum degree at most 3, and a positive
integer `K ≤ |E|`. QUESTION: is there a maximal matching `E'` with `|E'| ≤ K`?

This module proves that the decision problem belongs to `Cslib.Complexity.NP`. A certificate
consists of a list of points with natural coordinates and a list of edges. The edges form a maximal
matching of at most `K` edges.

The points certify planarity. A vertex with an edge takes the point at its first position in the
list of the ends of the edges. The check asks that the points of different ends differ, that no
three of them lie on a line, and that of every two edges without a common end one lies strictly on
one side of the line through the other. This compares sums of products of natural numbers. By the
results in the folder `MathlibExt/Combinatorics/SimpleGraph/PlanarGrid` such points give a
crossing-free drawing, and every finite planar graph has such points with coordinates of bit length
at most quadratic in its number of vertices. They are applied to the vertices with an edge only: the
number of all vertices is written in binary, so it can be exponential in the length of the instance.
The degrees are read off the list of edges.

## Main results

* `minimumMaximalMatchingPlanarDegreeThree_mem_NP`, in the namespace
  `MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingPlanarDegreeThree`: the decision
  problem `minimumMaximalMatchingPlanarDegreeThreeDec` belongs to `Cslib.Complexity.NP`.

Source: proof derived here for the NP membership statement in
`WantedExt.Complexity.NPComplete.MinimumMaximalMatchingPlanarDegreeThreeWanted` (M. R. Garey and
D. S. Johnson, "Computers and Intractability: A Guide to the Theory of NP-Completeness",
W. H. Freeman (1979), problem [GT10] MINIMUM MAXIMAL MATCHING (not read; unverified); M.
Yannakakis and F. Gavril, "Edge dominating sets in graphs", SIAM Journal on Applied Mathematics
38 (1980), 364–372 (not read; unverified)).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingPlanarDegreeThree

open SimpleGraph SimpleGraph.PlanarGrid
open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop
open MinimumMaximalMatching (Graph MinimumMaximalMatchingInstance MinimumMaximalMatchingFeasible)

/-- An edge of the instance, as a pair of vertices. -/
private abbrev Edge := ℕ × ℕ

/-- A certificate: the points of a drawing and the edges of the matching. -/
private abbrev Cert := List (ℕ × ℕ) × List Edge

/-- The edges in both directions. -/
private def darts (es : List Edge) : List Edge := es ++ es.map fun e => (e.2, e.1)

/-- The ends of the edges, with repetitions. -/
private def ends (es : List Edge) : List ℕ := (darts es).map fun e => e.1

/-- The pairs `e` and `f` have no common entry. -/
private def Apart (e f : Edge) : Prop := e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

private theorem mem_darts {es : List Edge} {u v : ℕ} :
    (u, v) ∈ darts es ↔ (u, v) ∈ es ∨ (v, u) ∈ es := by
  simp [darts]

private theorem mem_ends {es : List Edge} {u v : ℕ} (h : (u, v) ∈ darts es) : u ∈ ends es :=
  List.mem_map_of_mem (f := fun e : Edge => e.1) h

private theorem length_ends (es : List Edge) : (ends es).length = 2 * es.length := by
  simp [ends, darts, two_mul]

variable {n k : ℕ} {es : List Edge}

private theorem ends_lt (hw : MinimumMaximalMatching.WellFormed (n, es, k)) {v : ℕ}
    (hv : v ∈ ends es) : v < n := by
  obtain ⟨⟨u, w⟩, h, rfl⟩ := List.mem_map.mp hv
  exact (mem_darts.mp h).elim (fun h => (hw.1.2 _ h).1) fun h => (hw.1.2 _ h).2.1

private theorem adj_iff (hw : MinimumMaximalMatching.WellFormed (n, es, k)) {u v : Fin n} :
    (Graph (n, es, k)).Adj u v ↔ (u.val, v.val) ∈ darts es := by
  unfold Graph Cslib.Complexity.Karp.edgeGraph
  rw [SimpleGraph.fromRel_adj, mem_darts]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  exact (hw.1.2 _ (h.elim id id)).2.2.1 rfl

/-! ### The drawing -/

section Drawings

/-- A point with natural coordinates as a point of the real plane. -/
private abbrev pt (p : ℕ × ℕ) : ℝ × ℝ := (p.1, p.2)

/-- Twice the signed area of a triangle. -/
private noncomputable def turn (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The sum of the positive terms of `turn (pt p) (pt q) (pt r)` when it is multiplied out. -/
private def area (p q r : ℕ × ℕ) : ℕ := p.1 * q.2 + q.1 * r.2 + r.1 * p.2

/-- The point `r` lies to the left of the line from `p` to `q`. -/
private def Left (p q r : ℕ × ℕ) : Prop := area p r q < area p q r

/-- The points `r` and `s` lie strictly on the same side of the line through `p` and `q`. -/
private def Same (p q r s : ℕ × ℕ) : Prop := Left p q r ∧ Left p q s ∨ Left q p r ∧ Left q p s

private theorem left_iff (p q r : ℕ × ℕ) : Left p q r ↔ 0 < turn (pt p) (pt q) (pt r) := by
  have e : turn (pt p) (pt q) (pt r) = (area p q r : ℝ) - area p r q := by
    simp only [turn, area, Nat.cast_add, Nat.cast_mul]
    ring
  rw [e, sub_pos, Nat.cast_lt, Left]

private theorem turn_swap (a b c : ℝ × ℝ) : turn b a c = -turn a b c := by
  unfold turn
  ring

private theorem same_iff (p q r s : ℕ × ℕ) :
    Same p q r s ↔ 0 < turn (pt p) (pt q) (pt r) * turn (pt p) (pt q) (pt s) := by
  simp only [Same, left_iff, turn_swap (pt p) (pt q), mul_pos_iff, neg_pos]

/-- The points `p v` of different ends `v` of the edges are different, no three of them lie on a
line, and of every two edges without a common end one lies strictly on one side of the line through
the other. -/
private def Drawn (es : List Edge) (p : ℕ → ℕ × ℕ) : Prop :=
  (∀ a ∈ ends es, ∀ b ∈ ends es, a ≠ b → p a ≠ p b ∧
    ∀ c ∈ ends es, a ≠ c → b ≠ c → Left (p a) (p b) (p c) ∨ Left (p b) (p a) (p c)) ∧
  ∀ e ∈ darts es, ∀ f ∈ darts es, Apart e f →
    Same (p e.1) (p e.2) (p f.1) (p f.2) ∨ Same (p f.1) (p f.2) (p e.1) (p e.2)

/-- The vertices with an edge. -/
private abbrev End (n : ℕ) (es : List Edge) := {v : Fin n // v.val ∈ ends es}

/-- The graph on the vertices with an edge. -/
private abbrev core (n k : ℕ) (es : List Edge) : SimpleGraph (End n es) :=
  (Graph (n, es, k)).comap Subtype.val

private theorem End.val_ne {a b : End n es} (h : a ≠ b) : a.1.val ≠ b.1.val :=
  fun e => h (Subtype.ext (Fin.ext e))

private theorem drawn_iff (hw : MinimumMaximalMatching.WellFormed (n, es, k)) (p : ℕ → ℕ × ℕ) :
    Drawn es p ↔ General (fun v : End n es => pt (p v)) ∧
      Separate (fun v : End n es => pt (p v)) (core n k es) := by
  have hpt : Function.Injective pt := fun a b h => by simpa [Prod.ext_iff] using h
  have hne (a b c : ℕ × ℕ) : Left a b c ∨ Left b a c ↔ turn (pt a) (pt b) (pt c) ≠ 0 := by
    rw [left_iff, left_iff, turn_swap (pt a), neg_pos, or_comm, ne_iff_lt_or_gt]
  let mk {v : ℕ} (hv : v ∈ ends es) : End n es := ⟨⟨v, ends_lt hw hv⟩, hv⟩
  have ne {a b : ℕ} (ha : a ∈ ends es) (hb : b ∈ ends es) (hab : a ≠ b) : mk ha ≠ mk hb :=
    fun e => hab (congrArg (fun v : End n es => v.1.val) e)
  have hg : (∀ a ∈ ends es, ∀ b ∈ ends es, a ≠ b → p a ≠ p b ∧
      ∀ c ∈ ends es, a ≠ c → b ≠ c → Left (p a) (p b) (p c) ∨ Left (p b) (p a) (p c)) ↔
        General (fun v : End n es => pt (p v)) :=
    ⟨fun h => ⟨fun a b e => by_contra fun hab => (h _ a.2 _ b.2 (End.val_ne hab)).1 (hpt e),
      fun a b c hab hac hbc => (hne _ _ _).mp
        ((h _ a.2 _ b.2 (End.val_ne hab)).2 _ c.2 (End.val_ne hac) (End.val_ne hbc))⟩,
    fun h a ha b hb hab => ⟨fun e => h.inj.ne (ne ha hb hab) (congrArg pt e),
      fun c hc hac hbc => (hne _ _ _).mpr (h.pos (ne ha hb hab) (ne ha hc hac) (ne hb hc hbc))⟩⟩
  rw [Drawn, hg]
  refine and_congr_right fun hg => ?_
  have key {a b c d : End n es} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) :=
    (disjoint_iff (hg.pos hab hac hbc) (hg.pos hab had hbd) (hg.pos hcd hac.symm had.symm)
      (hg.pos hcd hbc.symm hbd.symm)).trans
        (or_congr (same_iff (p a) (p b) (p c) (p d)) (same_iff (p c) (p d) (p a) (p b))).symm
  constructor
  · intro h a b c d hab hcd hac had hbc hbd
    exact (key hab.ne hcd.ne hac had hbc hbd).mpr (h _ ((adj_iff hw).mp hab) _
      ((adj_iff hw).mp hcd) ⟨End.val_ne hac, End.val_ne had, End.val_ne hbc, End.val_ne hbd⟩)
  · rintro h ⟨a, b⟩ he ⟨c, d⟩ hf ⟨hac, had, hbc, hbd⟩
    have ha := mem_ends he
    have hb := mem_ends (mem_darts.mpr (mem_darts.mp he).symm)
    have hc := mem_ends hf
    have hd := mem_ends (mem_darts.mpr (mem_darts.mp hf).symm)
    have hab : (core n k es).Adj (mk ha) (mk hb) := (adj_iff hw).mpr he
    have hcd : (core n k es).Adj (mk hc) (mk hd) := (adj_iff hw).mpr hf
    have hac := ne ha hc hac
    have had := ne ha hd had
    have hbc := ne hb hc hbc
    have hbd := ne hb hd hbd
    exact (key hab.ne hcd.ne hac had hbc hbd).mp (h hab hcd hac had hbc hbd)

/-- For a well-formed MINIMUM MAXIMAL MATCHING instance, points as in `Drawn` give a crossing-free
drawing of the graph. Vertices without an edge are drawn to the left of all points. -/
private theorem Drawn.isPlanar (hw : MinimumMaximalMatching.WellFormed (n, es, k)) {p : ℕ → ℕ × ℕ}
    (h : Drawn es p) : (Graph (n, es, k)).IsPlanar := by
  obtain ⟨hg, hs⟩ := (drawn_iff hw p).mp h
  let f : Fin n → ℝ × ℝ := fun v => if v.val ∈ ends es then pt (p v) else (-(v.val : ℝ) - 1, 0)
  have hf : Function.Injective f := by
    have far {v w : Fin n} (hv : v.val ∈ ends es) (hw : w.val ∉ ends es) : f v ≠ f w := by
      intro e
      have h := congrArg Prod.fst e
      simp only [f, hv, hw, ite_true, ite_false] at h
      linarith [(p v).1.cast_nonneg (α := ℝ), w.val.cast_nonneg (α := ℝ)]
    intro v w e
    by_cases hv : v.val ∈ ends es <;> by_cases hw : w.val ∈ ends es
    · simp only [f, hv, hw, ite_true] at e
      exact congrArg Subtype.val (@hg.inj ⟨v, hv⟩ ⟨w, hw⟩ e)
    · exact (far hv hw e).elim
    · exact (far hw hv e.symm).elim
    · simpa [f, hv, hw, Fin.val_inj] using e
  refine Or.inr ⟨f, hf, fun v w h e => h.ne (hf e), ?_⟩
  intro a b c d hab hcd hne
  have mem {u v : Fin n} (h : (Graph (n, es, k)).Adj u v) : u.val ∈ ends es :=
    mem_ends ((adj_iff hw).mp h)
  have hab' : (core n k es).Adj ⟨a, mem hab⟩ ⟨b, mem hab.symm⟩ := hab
  have hcd' : (core n k es).Adj ⟨c, mem hcd⟩ ⟨d, mem hcd.symm⟩ := hcd
  have := hs.clear hg hab' hcd' fun e =>
    hne (by simpa [Set.image_pair] using congrArg (Set.image Subtype.val) e)
  simpa only [f, mem hab, mem hab.symm, mem hcd, mem hcd.symm, ite_true] using this

/-- The point of the vertex `v` in the list `P`: the entry at the first position of `v` among the
ends of the edges, or `(0, 0)` when there is none. -/
private def point (es : List Edge) (P : List (ℕ × ℕ)) (v : ℕ) : ℕ × ℕ :=
  P.getD ((ends es).idxOf v) (0, 0)

private theorem exists_drawn (hw : MinimumMaximalMatching.WellFormed (n, es, k))
    (h : (Graph (n, es, k)).IsPlanar) : ∃ P : List (ℕ × ℕ), P.length = 2 * es.length ∧
      (∀ q ∈ P, q.1.size ≤ bitBound (2 * es.length) ∧ q.2.size ≤ bitBound (2 * es.length)) ∧
      Drawn es (point es P) := by
  classical
  have hc : (core n k es).IsPlanar := by
    rcases h with h | ⟨f, hf, -, hc⟩
    · exact .inl fun ⟨v⟩ => h ⟨v.1⟩
    · refine .inr ⟨fun v => f v, hf.comp Subtype.val_injective,
        fun v w h e => h.ne (Subtype.ext (hf e)), fun a b c d hab hcd hne => hc hab hcd fun e =>
          hne (Subtype.val_injective.image_injective (by simpa [Set.image_pair] using e))⟩
  obtain ⟨x, y, hb, hg, hs⟩ := small_drawing hc
  have hcard : Fintype.card (End n es) ≤ 2 * es.length := by
    rw [← length_ends]
    refine (Fintype.card_le_of_injective (β := (ends es).toFinset)
      (fun v => ⟨v.1.val, List.mem_toFinset.mpr v.2⟩) fun a b e => ?_).trans ?_
    · exact Subtype.ext (Fin.ext (congrArg Subtype.val e))
    · rw [Fintype.card_coe]
      exact List.toFinset_card_le _
  let p (v : ℕ) : ℕ × ℕ := if h : v ∈ ends es then
    (x ⟨⟨v, ends_lt hw h⟩, h⟩, y ⟨⟨v, ends_lt hw h⟩, h⟩) else (0, 0)
  refine ⟨(ends es).map p, by rw [List.length_map, length_ends], fun q hq => ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
    have hm : bitBound (Fintype.card (End n es)) ≤ bitBound (2 * es.length) := by
      unfold bitBound
      gcongr
    simp only [p, hv, dite_true]
    exact ⟨(hb _).1.trans hm, (hb _).2.trans hm⟩
  · have e : (fun v : End n es => ((x v : ℝ), (y v : ℝ))) =
        fun v : End n es => pt (point es ((ends es).map p) v) := by
      funext v
      simp [point, List.getD_eq_getElem?_getD, List.getElem?_idxOf v.2, p, v.2]
    rw [e] at hg hs
    exact (drawn_iff hw _).mpr ⟨hg, hs.separate hg.inj⟩

end Drawings

/-! ### The degrees -/

/-- The neighbors of the vertex `v`, listed once for each edge at `v`. -/
private def nbrs (es : List Edge) (v : ℕ) : List ℕ :=
  ((darts es).filter fun e => decide (e.1 = v)).map fun e => e.2

open Classical in
private theorem degree_le_three_iff (hw : MinimumMaximalMatching.WellFormed (n, es, k)) :
    (∀ v, (Graph (n, es, k)).degree v ≤ 3) ↔ ∀ v ∈ ends es, (nbrs es v).dedup.length ≤ 3 := by
  have hd (v : Fin n) : (Graph (n, es, k)).degree v = (nbrs es v).dedup.length := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map Fin.valEmbedding,
      ← List.card_toFinset]
    congr 1
    ext w
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, adj_iff hw, List.mem_toFinset, nbrs]
    constructor
    · rintro ⟨u, h, rfl⟩
      exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩
    · intro h
      obtain ⟨⟨a, b⟩, hm, rfl⟩ := List.mem_map.mp h
      obtain ⟨h, ha⟩ := List.mem_filter.mp hm
      obtain rfl : a = v := of_decide_eq_true ha
      exact ⟨⟨b, ends_lt hw (mem_ends (mem_darts.mpr (mem_darts.mp h).symm))⟩, h, rfl⟩
  simp only [hd]
  refine ⟨fun h v hv => h ⟨v, ends_lt hw hv⟩, fun h v => ?_⟩
  by_cases hv : v.val ∈ ends es
  · exact h v hv
  · have : nbrs es v = [] := by
      rw [nbrs, List.map_eq_nil_iff, List.filter_eq_nil_iff]
      exact fun e he h => hv (of_decide_eq_true h ▸ mem_ends he)
    simp [this]

/-! ### The matching -/

/-- The list `M` is a maximal matching of at most `k` edges. -/
private def Matched (es : List Edge) (k : ℕ) (M : List Edge) : Prop :=
  M.length ≤ k ∧ (∀ m ∈ M, m ∈ es ∧ ∀ f ∈ M, m = f ∨ Apart m f) ∧ ∀ e ∈ es, ∃ m ∈ M, ¬Apart e m

private theorem Matched.feasible (hw : MinimumMaximalMatching.WellFormed (n, es, k)) {M : List Edge}
    (h : Matched es k M) : MinimumMaximalMatchingFeasible (n, es, k) := by
  classical
  obtain ⟨hlen, hM, hdom⟩ := h
  let P : (Graph (n, es, k)).Subgraph :=
    { verts := {v | ∃ w : Fin n, (v.val, w.val) ∈ darts M}
      Adj := fun v w => (v.val, w.val) ∈ darts M
      adj_sub := fun h => (adj_iff hw).mpr
        (mem_darts.mpr ((mem_darts.mp h).imp (fun h => (hM _ h).1) fun h => (hM _ h).1))
      edge_vert := fun h => ⟨_, h⟩
      symm := ⟨fun _ _ h => mem_darts.mpr (mem_darts.mp h).symm⟩ }
  refine ⟨P, ?_, ?_, ?_⟩
  · rintro v ⟨w, hvw⟩
    refine ⟨w, hvw, fun u hu => Fin.ext ?_⟩
    rcases mem_darts.mp hvw with a | a <;> rcases mem_darts.mp hu with b | b <;>
    · have := ((hM _ a).2 _ b).resolve_right (by simp [Apart])
      simp only [Prod.mk.injEq] at this
      omega
  · refine (Set.ncard_le_ncard_of_injOn (Sym2.map Fin.val)
      (t := ((M.map fun m => s(m.1, m.2)).toFinset : Set (Sym2 ℕ))) ?_
      (Sym2.map.injective Fin.val_injective).injOn (Finset.finite_toSet _)).trans ?_
    · rintro ⟨v, w⟩ he
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
      rcases mem_darts.mp he with h | h
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h, Sym2.eq_swap⟩
    · rw [Set.ncard_coe_finset]
      exact (List.toFinset_card_le _).trans (by simpa using hlen)
  · intro u v huv _
    have key {a b : Fin n} (hab : (a.val, b.val) ∈ es) : ∃ w, P.Adj a w ∨ P.Adj b w := by
      obtain ⟨⟨c, d⟩, hm, h⟩ := hdom _ hab
      obtain ⟨hc, hd, -⟩ := hw.1.2 _ (hM _ hm).1
      simp only [Apart, not_and_or, not_not] at h
      rcases h with h | h | h | h
      · exact ⟨⟨d, hd⟩, .inl (mem_darts.mpr (.inl (by rwa [h])))⟩
      · exact ⟨⟨c, hc⟩, .inl (mem_darts.mpr (.inr (by rwa [h])))⟩
      · exact ⟨⟨d, hd⟩, .inr (mem_darts.mpr (.inl (by rwa [h])))⟩
      · exact ⟨⟨c, hc⟩, .inr (mem_darts.mpr (.inr (by rwa [h])))⟩
    rcases mem_darts.mp ((adj_iff hw).mp huv) with h | h
    · exact key h
    · exact (key h).imp fun _ => Or.symm

private theorem exists_matched (hw : MinimumMaximalMatching.WellFormed (n, es, k))
    (hf : MinimumMaximalMatchingFeasible (n, es, k)) :
    ∃ M : List Edge, M.length ≤ es.length ∧ Matched es k M := by
  classical
  obtain ⟨P, hP, hsize, hmax⟩ := hf
  let M := es.filter fun e => ∃ u v : Fin n, P.Adj u v ∧ (u.val, v.val) = e
  have get {m : Edge} (hm : m ∈ M) : m ∈ es ∧ ∃ u v : Fin n, P.Adj u v ∧ (u.val, v.val) = m := by
    simpa [M] using hm
  have put {u v : Fin n} (h : P.Adj u v) : (u.val, v.val) ∈ M ∨ (v.val, u.val) ∈ M := by
    refine (mem_darts.mp ((adj_iff hw).mp h.adj_sub)).imp (fun he => ?_) fun he => ?_
    · exact List.mem_filter.mpr ⟨he, decide_eq_true ⟨u, v, h, rfl⟩⟩
    · exact List.mem_filter.mpr ⟨he, decide_eq_true ⟨v, u, h.symm, rfl⟩⟩
  have hlen : M.length ≤ k := by
    have hinj : ∀ e ∈ M, ∀ f ∈ M, s(e.1, e.2) = s(f.1, f.2) → e = f := by
      intro e he f hf h
      rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Prod.ext h₁ h₂
      · exact ((hw.1.2 e (get he).1).2.2.2 (by rw [h₁, h₂]; exact (get hf).1)).elim
    calc M.length = (M.map fun e => s(e.1, e.2)).toFinset.card := by
          rw [List.toFinset_card_of_nodup ((hw.1.1.filter _).map_on hinj), List.length_map]
      _ ≤ (Sym2.map Fin.val '' P.edgeSet).ncard := by
          rw [← Set.ncard_coe_finset]
          refine Set.ncard_le_ncard (fun e he => ?_) ((Set.toFinite _).image _)
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at he
          obtain ⟨m, hm, rfl⟩ := he
          obtain ⟨-, u, v, huv, rfl⟩ := get hm
          exact ⟨s(u, v), huv, rfl⟩
      _ ≤ P.edgeSet.ncard := Set.ncard_image_le (Set.toFinite _)
      _ ≤ k := hsize
  refine ⟨M, List.length_filter_le _ _, hlen, fun m hm => ⟨(get hm).1, fun f hf => ?_⟩,
    fun e he => ?_⟩
  · -- Two edges of a matching with a common end are equal.
    obtain ⟨hme, a, b, hab, rfl⟩ := get hm
    obtain ⟨hfe, c, d, hcd, rfl⟩ := get hf
    refine or_iff_not_imp_right.mpr fun h => ?_
    have hr := (hw.1.2 _ hme).2.2.2
    simp only [Apart, not_and_or, not_not, Fin.val_inj] at h
    rcases h with rfl | rfl | rfl | rfl
    · rw [hP.eq_of_adj_left hab hcd]
    · obtain rfl := hP.eq_of_adj_left hab hcd.symm
      exact (hr hfe).elim
    · obtain rfl := hP.eq_of_adj_left hab.symm hcd
      exact (hr hfe).elim
    · rw [hP.eq_of_adj_left hab.symm hcd.symm]
  · obtain ⟨h₁, h₂, -⟩ := hw.1.2 e he
    let u : Fin n := ⟨e.1, h₁⟩
    let v : Fin n := ⟨e.2, h₂⟩
    have huv : (Graph (n, es, k)).Adj u v := (adj_iff hw).mpr (mem_darts.mpr (.inl he))
    have hit {a b : Fin n} (hab : P.Adj a b) (ha : a = u ∨ a = v) : ∃ m ∈ M, ¬Apart e m := by
      rcases put hab with h | h <;> refine ⟨_, h, ?_⟩ <;> rcases ha with rfl | rfl <;>
        simp [Apart, u, v]
    by_cases hm : P.Adj u v
    · exact hit hm (.inl rfl)
    · obtain ⟨w, h | h⟩ := hmax u v huv hm
      · exact hit h (.inl rfl)
      · exact hit h (.inr rfl)

/-! ### The verifier -/

/-- The conditions on a certificate `c` for the instance `i`. -/
private def Accepts (i : MinimumMaximalMatchingInstance) (c : Cert) : Prop :=
  MinimumMaximalMatching.WellFormed i ∧ Drawn i.2.1 (point i.2.1 c.1) ∧
    (∀ v ∈ ends i.2.1, (nbrs i.2.1 v).dedup.length ≤ 3) ∧ Matched i.2.1 i.2.2 c.2

private theorem accepts_sound {i : MinimumMaximalMatchingInstance} {c : Cert} (h : Accepts i c) :
    WellFormed i ∧ MinimumMaximalMatchingFeasible i :=
  have ⟨hw, hp, hd, hM⟩ := h
  ⟨⟨hw, hp.isPlanar hw, (degree_le_three_iff hw).mpr hd⟩, hM.feasible hw⟩

/-- An instance `i` that is well formed (planar and of maximum degree 3 included) and has a maximal
matching within its bound has an accepted certificate whose encoding has length at most
`72 * (ℓ + 3) ^ 3`, where `ℓ` is the length of the encoding of `i`. -/
private theorem accepts_complete {i : MinimumMaximalMatchingInstance} (hw : WellFormed i)
    (hf : MinimumMaximalMatchingFeasible i) : ∃ c : Cert, Accepts i c ∧
      (bitEncode c).length ≤ 72 * ((bitEncode i).length + 3) ^ 3 := by
  obtain ⟨n, es, k⟩ := i
  obtain ⟨hw, hp, hd⟩ := hw
  obtain ⟨P, hPl, hPb, hP⟩ := exists_drawn hw hp
  obtain ⟨M, hMl, hM⟩ := exists_matched hw hf
  refine ⟨(P, M), ⟨hw, hP, (degree_le_three_iff hw).mp hd, hM⟩, ?_⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (bitEncode (n, es, k)).length := ⟨_, rfl⟩
  rw [← hL]
  simp only [PolyRaw.length_encode_prod] at hL ⊢
  have hes := PolyRaw.length_le_encode_list es
  have hB : bitBound (2 * es.length) ≤ 6 * (L + 3) ^ 2 + 2 := by
    unfold bitBound
    gcongr
    omega
  have h₁ := (PolyRaw.length_encode_list_le P (3 * (6 * (L + 3) ^ 2 + 2) + 1) fun q hq => by
    have := hPb q hq
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega).trans (Nat.mul_le_mul_right _ (show P.length ≤ L by omega))
  have h₂ := (PolyRaw.length_encode_list_le M L fun m hm =>
    (PolyRaw.length_encode_mem_le (hM.2.1 m hm).1).trans (by omega)).trans
      (Nat.mul_le_mul_right _ (show M.length ≤ L by omega))
  nlinarith [Nat.zero_le (L ^ 3)]

attribute [local fun_prop] PolyRaw.le

open Classical in
private theorem polyRaw_accepts :
    PolyRaw fun q : MinimumMaximalMatchingInstance × Cert => decide (Accepts q.1 q.2) := by
  have imp (p q : Prop) [Decidable p] [Decidable q] [Decidable (p → q)] :
      decide (p → q) = (!decide p || decide q) := by simp [imp_iff_not_or]
  unfold Accepts MinimumMaximalMatching.WellFormed Drawn Same Left area point Matched Apart nbrs
    ends darts
  simp only [List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, Bool.decide_or, imp,
    ne_eq, ← List.dedup_eq_self]
  fun_prop

/-- **MINIMUM MAXIMAL MATCHING belongs to NP on planar graphs of maximum degree 3.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumMaximalMatchingPlanarDegreeThree_mem_NP :
    minimumMaximalMatchingPlanarDegreeThreeDec ∈ Cslib.Complexity.NP := by
  classical
  have ce : PolyCanonical (List Edge) :=
    polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have de : PolyDecodable (List Edge) :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MinimumMaximalMatchingFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod ce polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod de polyDecodable_nat))
    (polyCanonical_prod ce ce) (polyDecodable_prod de de) (fun x => ?_) polyRaw_accepts
    (fun _ _ h => accepts_sound (of_decide_eq_true h)) (72 * (Polynomial.X + 3) ^ 3) fun i h => ?_
  · unfold minimumMaximalMatchingPlanarDegreeThreeDec
    cases bitDecode (α := MinimumMaximalMatchingInstance) x <;> simp
  · obtain ⟨c, hc, hl⟩ := accepts_complete h.1 h.2
    exact ⟨c, decide_eq_true hc, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingPlanarDegreeThree
