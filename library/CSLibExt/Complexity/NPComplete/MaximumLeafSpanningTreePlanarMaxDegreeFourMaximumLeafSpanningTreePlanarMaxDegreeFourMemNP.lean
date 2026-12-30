/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreePlanarMaxDegreeFourDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Graph.FiveColorDrawing

/-!
# MAXIMUM LEAF SPANNING TREE on planar graphs of maximum degree 4 belongs to NP

This module proves `maximumLeafSpanningTreePlanarMaxDegreeFour_mem_NP`: MAXIMUM LEAF SPANNING TREE
restricted to planar graphs with every degree at most 4 and with `0 < K ≤ |V|` belongs to NP.

A certificate is a certificate for the verifier of MAXIMUM LEAF SPANNING TREE that
`MaximumLeafSpanningTree.maximumLeafSpanningTree_mem_NP` provides, followed by the list of three
natural numbers, the ranks `t 0 v`, `t 1 v`, `t 2 v`, for each vertex `v`. The ranks certify
planarity: `Ranks G t` says that for every vertex or edge `xy` of `G` and every other vertex `z`,
one of the three ranks is larger at `z` than at `x` and at `y`.

* `isPlanar_of_ranks`: a graph with ranks is planar. The vertex `v` is drawn at the point with
  barycentric coordinates proportional to `3 ^ t j v`. At a common point of two edges, the weight of
  an end of one edge that is not an end of the other is at most a third of the total weight of the
  other edge (`weight_le`). So edges without a common end do not meet, and edges with a common end
  meet only there (`Comb.common`).
* `exists_ranks`: a planar graph on `n` vertices has ranks below `n`. For a drawing with distinct
  horizontal coordinates, `turn D z a b` counts the half-turns around the vertex `z` along the edge
  from `a` to `b`; it satisfies a reciprocity law for disjoint edges (`turn_recip`) and determines
  the cyclic order of the edges at a vertex (`spin_cycle`). A `Front` of a set `S` of vertices is a
  subset `W ⊆ S` with an integer table `P : V → V → ℤ` satisfying algebraic reciprocity and
  cyclic-order laws motivated by disjoint curves from far left that cross no edge inside `S`.
  A nonempty front has a vertex `y` without a
  chord to a vertex of the front that is not next to it (`Front.exists_chordless`); after `y` is
  deleted, its neighbors join the front (`Front.next`). By induction the remaining vertices have
  ranks, which extend to `y` (`Ranked.extend`): `y` comes last in the first rank, just after the
  vertices of the front before it in the second, and just after those behind it in the third. The
  ranks are then replaced by the numbers of vertices of smaller rank.
* `side`: the test of the restriction for an instance and a list of ranks: one entry for each
  vertex, the bounds on `K`, at most four neighbors at each vertex, and the condition on the ranks.
  For an instance that is well formed for MAXIMUM LEAF SPANNING TREE it is sound
  (`wellFormed_of_side`), and an instance of the restriction passes it with some list of ranks below
  `n` (`exists_side`). `rawSide` writes it as a program over encoded data.
* `verify`: the verifier, which also checks the length of the certificate for MAXIMUM LEAF SPANNING
  TREE. The certificates are short because a spanning tree has `n - 1` edges, so that `n` is at most
  the number of edges plus one, although `n` is written in binary.

Source: proof of membership in NP derived here for the problem stated in
`WantedExt.Complexity.NPComplete.MaximumLeafSpanningTreePlanarMaxDegreeFourWanted`
(M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND2] MAXIMUM LEAF SPANNING TREE,
comment on p. 206 (not read; unverified); A. Reich, "Complexity of the maximum leaf spanning tree
problem on planar and regular graphs", Theoretical Computer Science 626 (2016), 134–143,
Section 1 (not read; unverified)).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTreePlanarMaxDegreeFour

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.FiveColor
open MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree
  (MaximumLeafSpanningTreeInstance MaximumLeafSpanningTreeFeasible)
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding (PolyRaw)

/-! ### Half-turns around the vertices of a drawing -/

section Drawing

variable {V : Type*} {G : SimpleGraph V}

/-- The half-turns that a point makes around the vertex `z` when it moves along the edge from `a`
to `b`: the signed number of crossings with the upward vertical ray at `z`, minus the one with the
downward ray. -/
private noncomputable def turn (D : Drawing G) (z a b : V) : ℤ :=
  2 * rayEdge D a b (D.x z) (D.y z) - (tick (D.x a ≤ D.x z) - tick (D.x b ≤ D.x z))

private theorem turn_swap (D : Drawing G) {a b : V} (h : a ≠ b) (z : V) :
    turn D z b a = -turn D z a b := by
  rw [turn, turn, rayEdge_rev D h]
  ring

/-- For `c` to the left of `d` and a vertex `v` that is not on the segment from `c` to `d`, the term
`cut` of `v` is given by the half-turns around `v`. -/
private theorem two_cut (D : Drawing G) {c d v : V} (hcd : D.x c < D.x d) (hc : v ≠ c)
    (hd : v ≠ d) (hv : D.x c ≤ D.x v → D.x v ≤ D.x d → D.height c d (D.x v) ≠ D.y v) :
    2 * cut D c d (D.x c) (D.x d) v =
      tick (D.x v ≤ D.x d) - tick (D.x v ≤ D.x c) - turn D v c d := by
  have hc' := D.xinj.ne hc
  have hd' := D.xinj.ne hd
  rcases lt_or_gt_of_ne hc' with h1 | h1
  · have h2 : D.x v < D.x d := h1.trans hcd
    simp [turn, cut, rayEdge, tick, h1.le, h2.le, not_le.mpr h1, not_le.mpr h2, not_lt.mpr h1.le]
  · rcases lt_or_gt_of_ne hd' with h2 | h2
    · rcases lt_or_gt_of_ne (hv h1.le h2.le) with h3 | h3
      · simp [turn, cut, rayEdge, tick, h1, h1.le, h2.le, not_le.mpr h1, not_le.mpr h2, h3,
          not_lt.mpr h3.le]
      · simp [turn, cut, rayEdge, tick, h1, h1.le, h2.le, not_le.mpr h1, not_le.mpr h2, h3,
          not_lt.mpr h3.le]
    · simp [turn, cut, rayEdge, tick, h1.le, h2.le, not_le.mpr h1, not_le.mpr h2]

/-- **Reciprocity.** For two edges without common ends, the half-turns along the first edge change
between the ends of the second as those along the second change between the ends of the first. -/
private theorem turn_recip (D : Drawing G) {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    turn D d a b - turn D c a b = turn D b c d - turn D a c d := by
  wlog h : D.x c < D.x d generalizing c d
  · have h' : D.x d < D.x c := lt_of_le_of_ne (not_lt.mp h) (D.xinj.ne hcd.ne.symm)
    have h2 := this hcd.symm had hac hbd hbc h'
    rw [turn_swap D hcd.ne, turn_swap D hcd.ne] at h2
    omega
  have hne : ({c, d} : Set V) ≠ {a, b} := by
    intro he
    have hc : c ∈ ({a, b} : Set V) := he ▸ Set.mem_insert c _
    rcases hc with hc | hc
    · exact hac hc.symm
    · exact hbc hc.symm
  have hsep : ∀ z, D.x c ≤ z → z ≤ D.x d → Span D a b z →
      D.height c d z ≠ D.height a b z := by
    intro z h1 h2 h3 he
    obtain ⟨w, hw1, hw2, -⟩ := shared_of_equal D hcd hab hne
      ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩ h3 he
    rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
    · exact hac h.symm
    · exact hbc h.symm
    · exact had h.symm
    · exact hbd h.symm
  have key := edge_diff D hab.ne h.le hsep
  rw [D.height_right hcd.ne, D.height_left] at key
  have ha := two_cut D h hac had fun h1 h2 => by
    simpa using hsep _ h1 h2 ⟨min_le_left _ _, le_max_left _ _⟩
  have hb := two_cut D h hbc hbd fun h1 h2 => by
    simpa [D.height_right hab.ne] using hsep _ h1 h2 ⟨min_le_right _ _, le_max_right _ _⟩
  rw [turn, turn]
  omega

/-- The half-turns around two neighbors `u` and `v` of `w`, compared: the direction from the edge
`wu` to the edge `wv` at `w`. -/
private noncomputable def spin (D : Drawing G) (w u v : V) : ℤ := turn D v w u - turn D u w v

private theorem height_lt_left (D : Drawing G) {w a b : V} {t : ℝ} (ht : t < D.x w) :
    D.height w a t < D.height w b t ↔ D.slope w b < D.slope w a := by
  simp only [Drawing.height, add_lt_add_iff_left, mul_lt_mul_left_of_neg (sub_neg.mpr ht)]

/-- Two edges at `w` on the same side of `w` have different slopes. -/
private theorem slope_ne_side (D : Drawing G) {w u v : V} (hu : G.Adj w u) (hv : G.Adj w v)
    (hne : u ≠ v) (hs : D.x w < D.x u ↔ D.x w < D.x v) : D.slope w u ≠ D.slope w v := by
  intro he
  -- `m` is the nearer one of the two neighbors.
  have key : ∀ m, D.x m ≠ D.x w → Span D w u (D.x m) → Span D w v (D.x m) → False := by
    intro m hm h1 h2
    have hset : ({w, u} : Set V) ≠ {w, v} := by
      intro h
      have : u ∈ ({w, v} : Set V) := h ▸ Set.mem_insert_of_mem _ rfl
      rcases this with h | h
      · exact hu.ne h.symm
      · exact hne h
    obtain ⟨z, hz1, hz2, hz⟩ := shared_of_equal D hu hv hset h1 h2 (by
      simp only [Drawing.height, he])
    rcases hz1 with rfl | rfl
    · exact hm hz.symm
    · rcases hz2 with h | h
      · exact hu.ne h.symm
      · exact hne h
  have hu' := D.xinj.ne hu.ne
  have hv' := D.xinj.ne hv.ne
  rcases lt_or_gt_of_ne hu' with h1 | h1
  · have h2 := hs.mp h1
    rcases le_total (D.x u) (D.x v) with h | h
    · exact key u h1.ne' ⟨(min_le_left _ _).trans h1.le, le_max_right _ _⟩
        ⟨(min_le_left _ _).trans h1.le, h.trans (le_max_right _ _)⟩
    · exact key v h2.ne' ⟨(min_le_left _ _).trans h2.le, h.trans (le_max_right _ _)⟩
        ⟨(min_le_left _ _).trans h2.le, le_max_right _ _⟩
  · have h2 : D.x v < D.x w :=
      lt_of_le_of_ne (not_lt.mp fun h => lt_asymm h1 (hs.mpr h)) hv'.symm
    rcases le_total (D.x u) (D.x v) with h | h
    · exact key v h2.ne ⟨(min_le_right _ _).trans h, h2.le.trans (le_max_left _ _)⟩
        ⟨min_le_right _ _, h2.le.trans (le_max_left _ _)⟩
    · exact key u h1.ne ⟨min_le_right _ _, h1.le.trans (le_max_left _ _)⟩
        ⟨(min_le_right _ _).trans h, h1.le.trans (le_max_left _ _)⟩

open Classical in
/-- The direction at `w` compares the slopes of two edges on the same side, and is `0` for edges on
different sides. -/
private theorem spin_eq (D : Drawing G) {w u v : V} (hu : G.Adj w u) (hv : G.Adj w v)
    (hne : u ≠ v) : spin D w u v =
      if (D.x w < D.x u ↔ D.x w < D.x v) then (if D.slope w v < D.slope w u then 1 else -1)
      else 0 := by
  have hyu : D.y u = D.height w u (D.x u) := (D.height_right hu.ne).symm
  have hyv : D.y v = D.height w v (D.x v) := (D.height_right hv.ne).symm
  have hu' := D.xinj.ne hu.ne
  have hv' := D.xinj.ne hv.ne
  have huv := D.xinj.ne hne
  rw [spin, turn, turn, rayEdge, rayEdge, hyu, hyv]
  rcases lt_or_gt_of_ne hu' with h1 | h1 <;> rcases lt_or_gt_of_ne hv' with h2 | h2
  · have hs := slope_ne_side D hu hv hne ⟨fun _ => h2, fun _ => h1⟩
    rw [D.height_lt_iff_slope h1, D.height_lt_iff_slope h2]
    rcases lt_or_gt_of_ne huv with h3 | h3 <;> rcases lt_or_gt_of_ne hs with h4 | h4 <;>
      simp [tick, h1, h2, h1.le, h2.le, h3.le, not_le.mpr h3, h4, not_lt.mpr h4.le]
  · simp [tick, h1, h1.le, not_le.mpr h2, (h2.trans h1).le, not_le.mpr (h2.trans h1),
      not_lt.mpr h2.le]
  · simp [tick, h2, h2.le, not_le.mpr h1, (h1.trans h2).le, not_le.mpr (h1.trans h2),
      not_lt.mpr h1.le]
  · have hs := slope_ne_side D hu hv hne
      ⟨fun h => absurd h (lt_asymm h1), fun h => absurd h (lt_asymm h2)⟩
    rw [height_lt_left D h1, height_lt_left D h2]
    rcases lt_or_gt_of_ne huv with h3 | h3 <;> rcases lt_or_gt_of_ne hs with h4 | h4 <;>
      simp [tick, not_le.mpr h1, not_le.mpr h2, not_lt.mpr h1.le, not_lt.mpr h2.le, h3.le,
        not_le.mpr h3, h4, not_lt.mpr h4.le]

/-- Three edges at a vertex have one of the two cyclic orders. -/
private theorem spin_cycle (D : Drawing G) {w a b c : V} (ha : G.Adj w a) (hb : G.Adj w b)
    (hc : G.Adj w c) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    spin D w a b + spin D w b c + spin D w c a = 1 ∨
      spin D w a b + spin D w b c + spin D w c a = -1 := by
  have h1 := slope_ne_side D ha hb hab
  have h2 := slope_ne_side D hb hc hbc
  have h3 := slope_ne_side D hc ha hca
  rw [spin_eq D ha hb hab, spin_eq D hb hc hbc, spin_eq D hc ha hca]
  by_cases sa : D.x w < D.x a <;> by_cases sb : D.x w < D.x b <;> by_cases sc : D.x w < D.x c <;>
    simp only [sa, sb, sc, iff_true, iff_false, not_true_eq_false, forall_true_left, ite_true,
      ite_false, false_imp_iff] at h1 h2 h3 ⊢ <;>
    split_ifs <;> first
      | omega
      | (exfalso
         rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
           rcases lt_or_gt_of_ne h3 with h3 | h3 <;> linarith)

/-! ### Peeling a drawing from its front -/

/-- A front of the subgraph on `S`: a subset `W ⊆ S` together with an integer table
`P : V → V → ℤ` satisfying the algebraic reciprocity and cyclic-order laws below (geometrically
motivated by half-turn counts along disjoint curves from far left reaching `W` without crossing
edges inside `S`, though the predicate enforces only these integer identities). -/
private structure Front (D : Drawing G) (S W : Finset V) (P : V → V → ℤ) : Prop where
  sub : W ⊆ S
  edge : ∀ w ∈ W, ∀ c ∈ S, ∀ d ∈ S, G.Adj c d → w ≠ c → w ≠ d →
    P w d - P w c = turn D w c d
  star : ∀ w ∈ W, ∀ u ∈ S, ∀ v ∈ S, G.Adj w u → G.Adj w v → u ≠ v →
    P w v - P w u + spin D w u v = 1 ∨ P w v - P w u + spin D w u v = -1
  pair : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → P a b - P b a = 1 ∨ P a b - P b a = -1
  cyc : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, a ≠ b → b ≠ c → c ≠ a →
    P a b - P b a + (P b c - P c b) + (P c a - P a c) = 1 ∨
      P a b - P b a + (P b c - P c b) + (P c a - P a c) = -1

/-- The vertex `a` of a front comes before the vertex `b`. -/
private def Before (P : V → V → ℤ) (a b : V) : Prop := P b a = P a b + 1

/-- `r` numbers the vertices of a front in their order. -/
private def Numbers (P : V → V → ℤ) (W : Finset V) (r : V → ℕ) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, a ≠ b → (Before P a b ∧ r a < r b) ∨ (Before P b a ∧ r b < r a)

private theorem Front.exists_numbers {D : Drawing G} {S W : Finset V} {P : V → V → ℤ}
    (h : Front D S W P) : ∃ r, Numbers P W r := by
  classical
  have step : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → Before P a b →
      (W.filter fun w => w ≠ a ∧ Before P w a).card <
        (W.filter fun w => w ≠ b ∧ Before P w b).card := by
    intro a ha b hb hab hlt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, by simp [ha, hab, hlt], by simp⟩
    · intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      obtain ⟨hw, hwa, hw'⟩ := hw
      unfold Before at hw' hlt ⊢
      have hwb : w ≠ b := by
        rintro rfl
        omega
      have := h.cyc w hw a ha b hb hwa hab hwb.symm
      have := h.pair w hw b hb hwb
      exact ⟨hw, hwb, by omega⟩
  refine ⟨fun a => (W.filter fun w => w ≠ a ∧ Before P w a).card, fun a ha b hb hab => ?_⟩
  rcases h.pair a ha b hb hab with h1 | h1
  · have hba : Before P b a := by unfold Before; omega
    exact Or.inr ⟨hba, step b hb a ha hab.symm hba⟩
  · have hba : Before P a b := by unfold Before; omega
    exact Or.inl ⟨hba, step a ha b hb hab hba⟩

/-- Two edges between vertices of a front do not interleave. -/
private theorem Front.no_cross {D : Drawing G} {S W : Finset V} {P : V → V → ℤ} {r : V → ℕ}
    (h : Front D S W P) (hr : Numbers P W r) {a b c d : V} (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W)
    (hd : d ∈ W) (hab : G.Adj a b) (hcd : G.Adj c d) (h1 : r a < r c) (h2 : r c < r b)
    (h3 : r b < r d) : False := by
  have hac : a ≠ c := by rintro rfl; omega
  have had : a ≠ d := by rintro rfl; omega
  have hbc : b ≠ c := by rintro rfl; omega
  have hbd : b ≠ d := by rintro rfl; omega
  have e1 := h.edge a ha c (h.sub hc) d (h.sub hd) hcd hac had
  have e2 := h.edge b hb c (h.sub hc) d (h.sub hd) hcd hbc hbd
  have e3 := h.edge c hc a (h.sub ha) b (h.sub hb) hab hac.symm hbc.symm
  have e4 := h.edge d hd a (h.sub ha) b (h.sub hb) hab had.symm hbd.symm
  have e5 := turn_recip D hab hcd hac had hbc hbd
  have o1 := hr a ha c hc hac
  have o2 := hr a ha d hd had
  have o3 := hr b hb c hc hbc
  have o4 := hr b hb d hd hbd
  unfold Before at o1 o2 o3 o4
  omega

/-- A nonempty front has a vertex without a chord: no vertex of the front lies strictly between it
and a neighbor of it in the front. -/
private theorem Front.exists_chordless {D : Drawing G} {S W : Finset V} {P : V → V → ℤ}
    {r : V → ℕ} (h : Front D S W P) (hr : Numbers P W r) (hW : W.Nonempty) :
    ∃ y ∈ W, ∀ u ∈ W, G.Adj y u → ∀ w ∈ W,
      ¬(r y < r w ∧ r w < r u) ∧ ¬(r u < r w ∧ r w < r y) := by
  classical
  by_contra! hbad
  have hbad' : ∀ y ∈ W, ∃ u ∈ W, G.Adj y u ∧ ∃ w ∈ W,
      (r y < r w ∧ r w < r u) ∨ (r u < r w ∧ r w < r y) := by
    intro y hy
    obtain ⟨u, hu, hyu, w, hw, h'⟩ := hbad y hy
    refine ⟨u, hu, hyu, w, hw, ?_⟩
    by_cases h1 : r y < r w ∧ r w < r u
    · exact Or.inl h1
    · exact Or.inr (h' (by simpa using h1))
  -- The chords, from left to right.
  let T := (W ×ˢ W).filter fun p => G.Adj p.1 p.2 ∧ ∃ w ∈ W, r p.1 < r w ∧ r w < r p.2
  have hT : ∀ a b, (a, b) ∈ T ↔ (a ∈ W ∧ b ∈ W) ∧ G.Adj a b ∧ ∃ w ∈ W, r a < r w ∧ r w < r b := by
    intro a b
    simp only [T, Finset.mem_filter, Finset.mem_product]
  have hTne : T.Nonempty := by
    obtain ⟨y, hy⟩ := hW
    obtain ⟨u, hu, hyu, w, hw, h' | h'⟩ := hbad' y hy
    · exact ⟨(y, u), (hT _ _).mpr ⟨⟨hy, hu⟩, hyu, w, hw, h'⟩⟩
    · exact ⟨(u, y), (hT _ _).mpr ⟨⟨hu, hy⟩, hyu.symm, w, hw, h'⟩⟩
  obtain ⟨⟨a, b⟩, hab, hmin⟩ := T.exists_min_image (fun p => r p.2 - r p.1) hTne
  obtain ⟨⟨ha, hb⟩, hadj, c, hc, hc1, hc2⟩ := (hT a b).mp hab
  obtain ⟨u, hu, hcu, w, hw, h' | h'⟩ := hbad' c hc
  · rcases lt_or_ge (r b) (r u) with h1 | h1
    · exact h.no_cross hr ha hb hc hu hadj hcu hc1 hc2 h1
    · have := hmin (c, u) ((hT _ _).mpr ⟨⟨hc, hu⟩, hcu, w, hw, h'⟩)
      simp only at this
      omega
  · rcases lt_or_ge (r u) (r a) with h1 | h1
    · exact h.no_cross hr hu hc ha hb hcu.symm hadj h1 hc1 hc2
    · have := hmin (u, c) ((hT _ _).mpr ⟨⟨hu, hc⟩, hcu.symm, w, hw, h'⟩)
      simp only at this
      omega

open Classical in
/-- Integer-table update after deleting `y` from `W`: retains `P w z` for `w ∈ W` and sets
`P y z + turn D z y w` otherwise (motivated by continuing a curve to `y` along an edge). -/
private noncomputable def advance (D : Drawing G) (W : Finset V) (P : V → V → ℤ) (y : V) :
    V → V → ℤ :=
  fun w z => if w ∈ W then P w z else P y z + turn D z y w

/-- The front after the vertex `y` of the front `W` is deleted: the neighbors of `y` join it. -/
private noncomputable def nextFront (G : SimpleGraph V) (S W : Finset V) (y : V) : Finset V := by
  classical
  exact W.erase y ∪ (S.erase y).filter (G.Adj y)

private theorem mem_nextFront {S W : Finset V} {y w : V} :
    w ∈ nextFront G S W y ↔ (w ≠ y ∧ w ∈ W) ∨ ((w ≠ y ∧ w ∈ S) ∧ G.Adj y w) := by
  simp only [nextFront, Finset.mem_union, Finset.mem_erase, Finset.mem_filter]

/-- An old vertex and a new vertex of the next front are ordered as the old one and `y`. -/
private theorem Front.old_new {D : Drawing G} {S W : Finset V} {P : V → V → ℤ} {y a u : V}
    (h : Front D S W P) (hy : y ∈ W) (ha : a ∈ W) (hay : a ≠ y) (hu : u ∈ S) (huW : u ∉ W)
    (hyu : G.Adj y u) :
    advance D W P y a u - advance D W P y u a = P a y - P y a := by
  have hau : a ≠ u := by rintro rfl; exact huW ha
  have := h.edge a ha y (h.sub hy) u hu hyu hay hau
  simp only [advance, ite_eq_left ha, ite_eq_right huW]
  omega

/-- For two vertices outside `W`, the antisymmetric difference of `advance` equals the table
offset `P y b - P y a` plus `spin D y a b`. -/
private theorem advance_new (D : Drawing G) {W : Finset V} {P : V → V → ℤ} {y a b : V}
    (ha : a ∉ W) (hb : b ∉ W) :
    advance D W P y a b - advance D W P y b a = P y b - P y a + spin D y a b := by
  simp only [advance, ite_eq_right ha, ite_eq_right hb, spin]
  ring

/-- **Deleting a vertex of a front** gives a front of the remaining vertices. -/
private theorem Front.next [DecidableEq V] {D : Drawing G} {S W : Finset V} {P : V → V → ℤ} {y : V}
    (h : Front D S W P) (hy : y ∈ W) :
    Front D (S.erase y) (nextFront G S W y) (advance D W P y) := by
  have hyS := h.sub hy
  have hmem : ∀ w ∈ nextFront G S W y, w ≠ y ∧ w ∈ S ∧ (w ∉ W → G.Adj y w) := by
    intro w hw
    rcases mem_nextFront.mp hw with h1 | h1
    · exact ⟨h1.1, h.sub h1.2, fun h2 => absurd h1.2 h2⟩
    · exact ⟨h1.1.1, h1.1.2, fun _ => h1.2⟩
  have hnn : ∀ a b, a ∉ W → b ∉ W → advance D W P y a b - advance D W P y b a =
      P y b - P y a + spin D y a b := fun a b ha hb => advance_new D ha hb
  have hoo : ∀ a b, a ∈ W → b ∈ W → advance D W P y a b - advance D W P y b a =
      P a b - P b a := fun a b ha hb => by simp only [advance, ite_eq_left ha, ite_eq_left hb]
  refine ⟨fun w hw => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, -⟩ := hmem w hw
    exact Finset.mem_erase.mpr ⟨h1, h2⟩
  · intro w hw c hc d hd hcd hwc hwd
    obtain ⟨hwy, hwS, hyw⟩ := hmem w hw
    obtain ⟨hcy, hcS⟩ := Finset.mem_erase.mp hc
    obtain ⟨hdy, hdS⟩ := Finset.mem_erase.mp hd
    by_cases hwW : w ∈ W
    · simp only [advance, ite_eq_left hwW]
      exact h.edge w hwW c hcS d hdS hcd hwc hwd
    · have h1 := h.edge y hy c hcS d hdS hcd hcy.symm hdy.symm
      have h2 := turn_recip D (hyw hwW) hcd hcy.symm hdy.symm hwc hwd
      simp only [advance, ite_eq_right hwW]
      omega
  · intro w hw u hu v hv hwu hwv huv
    obtain ⟨hwy, hwS, hyw⟩ := hmem w hw
    obtain ⟨huy, huS⟩ := Finset.mem_erase.mp hu
    obtain ⟨hvy, hvS⟩ := Finset.mem_erase.mp hv
    by_cases hwW : w ∈ W
    · simp only [advance, ite_eq_left hwW]
      exact h.star w hwW u huS v hvS hwu hwv huv
    · have hyw' := hyw hwW
      have h1 := h.edge y hy w hwS v hvS hwv hwy.symm hvy.symm
      have h2 := h.edge y hy w hwS u huS hwu hwy.symm huy.symm
      have h3 := spin_cycle D hwu hwv hyw'.symm huv hvy huy.symm
      have h4 := turn_swap D hyw'.ne u
      have h5 := turn_swap D hyw'.ne v
      simp only [spin] at h3
      simp only [advance, ite_eq_right hwW, spin]
      omega
  · intro a ha b hb hab
    obtain ⟨hay, haS, hya⟩ := hmem a ha
    obtain ⟨hby, hbS, hyb⟩ := hmem b hb
    by_cases haW : a ∈ W <;> by_cases hbW : b ∈ W
    · rw [hoo a b haW hbW]
      exact h.pair a haW b hbW hab
    · rw [h.old_new hy haW hay hbS hbW (hyb hbW)]
      exact h.pair a haW y hy hay
    · have h1 := h.old_new hy hbW hby haS haW (hya haW)
      have h2 := h.pair b hbW y hy hby
      omega
    · rw [hnn a b haW hbW]
      exact h.star y hy a haS b hbS (hya haW) (hyb hbW) hab
  · intro a ha b hb c hc hab hbc hca
    obtain ⟨hay, haS, hya⟩ := hmem a ha
    obtain ⟨hby, hbS, hyb⟩ := hmem b hb
    obtain ⟨hcy, hcS, hyc⟩ := hmem c hc
    by_cases haW : a ∈ W <;> by_cases hbW : b ∈ W <;> by_cases hcW : c ∈ W
    · rw [hoo a b haW hbW, hoo b c hbW hcW, hoo c a hcW haW]
      exact h.cyc a haW b hbW c hcW hab hbc hca
    · have h1 := hoo a b haW hbW
      have h2 := h.old_new hy hbW hby hcS hcW (hyc hcW)
      have h3 := h.old_new hy haW hay hcS hcW (hyc hcW)
      have h4 := h.cyc a haW b hbW y hy hab hby hay.symm
      omega
    · have h1 := hoo c a hcW haW
      have h2 := h.old_new hy haW hay hbS hbW (hyb hbW)
      have h3 := h.old_new hy hcW hcy hbS hbW (hyb hbW)
      have h4 := h.cyc c hcW a haW y hy hca hay hcy.symm
      omega
    · have h1 := hnn b c hbW hcW
      have h2 := h.old_new hy haW hay hbS hbW (hyb hbW)
      have h3 := h.old_new hy haW hay hcS hcW (hyc hcW)
      have h4 := h.star y hy b hbS c hcS (hyb hbW) (hyc hcW) hbc
      omega
    · have h1 := hoo b c hbW hcW
      have h2 := h.old_new hy hbW hby haS haW (hya haW)
      have h3 := h.old_new hy hcW hcy haS haW (hya haW)
      have h4 := h.cyc b hbW c hcW y hy hbc hcy hby.symm
      omega
    · have h1 := hnn c a hcW haW
      have h2 := h.old_new hy hbW hby haS haW (hya haW)
      have h3 := h.old_new hy hbW hby hcS hcW (hyc hcW)
      have h4 := h.star y hy c hcS a haS (hyc hcW) (hya haW) hca
      omega
    · have h1 := hnn a b haW hbW
      have h2 := h.old_new hy hcW hcy haS haW (hya haW)
      have h3 := h.old_new hy hcW hcy hbS hbW (hyb hbW)
      have h4 := h.star y hy a haS b hbS (hya haW) (hyb hbW) hab
      omega
    · have h1 := hnn a b haW hbW
      have h2 := hnn b c hbW hcW
      have h3 := hnn c a hcW haW
      have h4 := spin_cycle D (hya haW) (hyb hbW) (hyc hcW) hab hbc hca
      omega

/-! ### Three rank functions from the peeling -/

/-- Three rank functions on `S` that fit the front `W`: for every vertex or edge of `S` and every
other vertex `z` of `S`, one of the ranks is larger at `z`; along `W` the second rank increases and
the third one decreases; and the first rank is not needed at the vertices of `W`. -/
private structure Ranked (G : SimpleGraph V) (S W : Finset V) (P : V → V → ℤ)
    (t : Fin 3 → V → ℕ) : Prop where
  cover : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x = y ∨ G.Adj x y → z ≠ x → z ≠ y →
    ∃ j, t j x < t j z ∧ t j y < t j z
  mono : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → Before P a b → t 1 a < t 1 b ∧ t 2 b < t 2 a
  free : ∀ w ∈ W, ∀ z ∈ S, z ≠ w → t 1 w < t 1 z ∨ t 2 w < t 2 z

/-- **Putting a vertex back.** Ranks for the vertices without a chordless vertex `y` of the front
extend to `y`: its first rank is the largest, its second rank comes right after those of the
vertices of the front before `y`, and its third rank right after those of the ones behind `y`. -/
private theorem Ranked.extend [DecidableEq V] {D : Drawing G} {S W : Finset V} {P : V → V → ℤ}
    {r : V → ℕ} {y : V} {t : Fin 3 → V → ℕ} (h : Front D S W P) (hr : Numbers P W r) (hy : y ∈ W)
    (hgood : ∀ u ∈ W, G.Adj y u → ∀ w ∈ W,
      ¬(r y < r w ∧ r w < r u) ∧ ¬(r u < r w ∧ r w < r y))
    (h' : Ranked G (S.erase y) (nextFront G S W y) (advance D W P y) t) :
    ∃ t', Ranked G S W P t' := by
  let L := (W.erase y).filter fun w => r w < r y
  let R := (W.erase y).filter fun w => r y < r w
  have hL : ∀ w, w ∈ L ↔ (w ≠ y ∧ w ∈ W) ∧ r w < r y := by
    intro w
    simp only [L, Finset.mem_filter, Finset.mem_erase]
  have hR : ∀ w, w ∈ R ↔ (w ≠ y ∧ w ∈ W) ∧ r y < r w := by
    intro w
    simp only [R, Finset.mem_filter, Finset.mem_erase]
  let B : Fin 3 → Finset V := ![S.erase y, L, R]
  let T : Fin 3 → V → ℕ := fun j z =>
    if z = y then (B j).sup fun w => 2 * t j w + 3 else 2 * t j z + 2
  have hBy : ∀ j, ∀ w ∈ B j, w ≠ y := by
    intro j w hw
    fin_cases j
    · exact (Finset.mem_erase.mp hw).1
    · exact ((hL w).mp hw).1.1
    · exact ((hR w).mp hw).1.1
  -- `y` is just above the vertices of `B j` in the rank `j`.
  have above : ∀ j, ∀ z, z ≠ y → (∀ w ∈ B j, t j w < t j z) → T j y < T j z := by
    intro j z hz hw
    simp only [T, ite_eq_right hz, ite_true]
    rw [Finset.sup_lt_iff (by simp)]
    intro w hwB
    have := hw w hwB
    omega
  have below : ∀ j, ∀ w ∈ B j, T j w < T j y := by
    intro j w hw
    have h1 : 2 * t j w + 3 ≤ (B j).sup fun w => 2 * t j w + 3 :=
      Finset.le_sup (f := fun w => 2 * t j w + 3) hw
    simp only [T, ite_eq_right (hBy j w hw), ite_true]
    omega
  have keep : ∀ j a b, a ≠ y → b ≠ y → t j a < t j b → T j a < T j b := by
    intro j a b ha hb hab
    simp only [T, ite_eq_right ha, ite_eq_right hb]
    omega
  -- The order of the front, read by the ranks.
  have old : ∀ a ∈ W, ∀ b ∈ W, a ≠ y → b ≠ y → r a < r b → t 1 a < t 1 b ∧ t 2 b < t 2 a := by
    intro a ha b hb hay hby hab
    have hne : a ≠ b := by rintro rfl; omega
    refine h'.mono a (mem_nextFront.mpr (Or.inl ⟨hay, ha⟩)) b
      (mem_nextFront.mpr (Or.inl ⟨hby, hb⟩)) hne ?_
    rcases hr a ha b hb hne with h1 | h1
    · unfold Before at h1 ⊢
      simp only [advance, ite_eq_left ha, ite_eq_left hb]
      exact h1.1
    · omega
  have near : ∀ u ∈ S, u ≠ y → G.Adj y u →
      (∀ w ∈ L, w = u ∨ t 1 w < t 1 u) ∧ (∀ w ∈ R, w = u ∨ t 2 w < t 2 u) := by
    intro u hu huy hyu
    constructor
    · intro w hw
      obtain ⟨⟨hwy, hwW⟩, hlt⟩ := (hL w).mp hw
      refine or_iff_not_imp_left.mpr fun hwu => ?_
      by_cases huW : u ∈ W
      · refine (old w hwW u huW hwy huy ?_).1
        have h1 := (hgood u huW hyu w hwW).2
        have h2 := hr w hwW u huW hwu
        omega
      · refine (h'.mono w (mem_nextFront.mpr (Or.inl ⟨hwy, hwW⟩)) u
          (mem_nextFront.mpr (Or.inr ⟨⟨huy, hu⟩, hyu⟩)) hwu ?_).1
        have h1 := h.old_new hy hwW hwy hu huW hyu
        have h2 := hr w hwW y hy hwy
        unfold Before at h2 ⊢
        omega
    · intro w hw
      obtain ⟨⟨hwy, hwW⟩, hlt⟩ := (hR w).mp hw
      refine or_iff_not_imp_left.mpr fun hwu => ?_
      by_cases huW : u ∈ W
      · refine (old u huW w hwW huy hwy ?_).2
        have h1 := (hgood u huW hyu w hwW).1
        have h2 := hr w hwW u huW hwu
        omega
      · refine (h'.mono u (mem_nextFront.mpr (Or.inr ⟨⟨huy, hu⟩, hyu⟩)) w
          (mem_nextFront.mpr (Or.inl ⟨hwy, hwW⟩)) (Ne.symm hwu) ?_).2
        have h1 := h.old_new hy hwW hwy hu huW hyu
        have h2 := hr w hwW y hy hwy
        unfold Before at h2 ⊢
        omega
  -- An edge at `y`, against another vertex.
  have edge_y : ∀ u ∈ S, u ≠ y → G.Adj y u → ∀ z ∈ S, z ≠ y → z ≠ u →
      ∃ j, T j y < T j z ∧ T j u < T j z := by
    intro u hu huy hyu z hz hzy hzu
    obtain ⟨n1, n2⟩ := near u hu huy hyu
    rcases h'.free u (mem_nextFront.mpr (Or.inr ⟨⟨huy, hu⟩, hyu⟩)) z
      (Finset.mem_erase.mpr ⟨hzy, hz⟩) hzu with h1 | h1
    · refine ⟨1, above 1 z hzy fun w hw => ?_, keep 1 u z huy hzy h1⟩
      rcases n1 w hw with rfl | h2
      · exact h1
      · exact h2.trans h1
    · refine ⟨2, above 2 z hzy fun w hw => ?_, keep 2 u z huy hzy h1⟩
      rcases n2 w hw with rfl | h2
      · exact h1
      · exact h2.trans h1
  have free_y : ∀ z ∈ S, z ≠ y → T 1 y < T 1 z ∨ T 2 y < T 2 z := by
    intro z hz hzy
    by_cases h1 : ∀ w ∈ L, t 1 w < t 1 z
    · exact Or.inl (above 1 z hzy h1)
    · refine Or.inr (above 2 z hzy fun w hw => ?_)
      push Not at h1
      obtain ⟨l, hl, hlz⟩ := h1
      obtain ⟨⟨hly, hlW⟩, hlt⟩ := (hL l).mp hl
      obtain ⟨⟨hwy, hwW⟩, hgt⟩ := (hR w).mp hw
      have h2 := (old l hlW w hwW hly hwy (hlt.trans hgt)).2
      by_cases hzl : z = l
      · rw [hzl]
        exact h2
      · have h3 := h'.free l (mem_nextFront.mpr (Or.inl ⟨hly, hlW⟩)) z
          (Finset.mem_erase.mpr ⟨hzy, hz⟩) hzl
        omega
  refine ⟨T, ?_, ?_, ?_⟩
  · intro x hx x' hx' z hz hxx hzx hzx'
    by_cases hzy : z = y
    · subst hzy
      exact ⟨0, below 0 x (Finset.mem_erase.mpr ⟨hzx.symm, hx⟩),
        below 0 x' (Finset.mem_erase.mpr ⟨hzx'.symm, hx'⟩)⟩
    by_cases hxy : x = y
    · subst hxy
      by_cases hxy' : x' = x
      · subst hxy'
        rcases free_y z hz hzy with h1 | h1
        · exact ⟨1, h1, h1⟩
        · exact ⟨2, h1, h1⟩
      · exact edge_y x' hx' hxy' (hxx.resolve_left (Ne.symm hxy')) z hz hzy hzx'
    · by_cases hxy' : x' = y
      · subst hxy'
        obtain ⟨j, h1, h2⟩ := edge_y x hx hxy (hxx.resolve_left hxy).symm z hz hzy hzx
        exact ⟨j, h2, h1⟩
      · obtain ⟨j, h1, h2⟩ := h'.cover x (Finset.mem_erase.mpr ⟨hxy, hx⟩) x'
          (Finset.mem_erase.mpr ⟨hxy', hx'⟩) z (Finset.mem_erase.mpr ⟨hzy, hz⟩) hxx hzx hzx'
        exact ⟨j, keep j x z hxy hzy h1, keep j x' z hxy' hzy h2⟩
  · intro a ha b hb hab hlt
    have hrab : r a < r b := by
      have := hr a ha b hb hab
      unfold Before at this hlt
      omega
    by_cases hay : a = y
    · subst hay
      have hbR : b ∈ R := (hR b).mpr ⟨⟨hab.symm, hb⟩, hrab⟩
      refine ⟨above 1 b hab.symm fun l hl => ?_, below 2 b hbR⟩
      obtain ⟨⟨hly, hlW⟩, hl'⟩ := (hL l).mp hl
      exact (old l hlW b hb hly hab.symm (hl'.trans hrab)).1
    · by_cases hby : b = y
      · subst hby
        have haL : a ∈ L := (hL a).mpr ⟨⟨hay, ha⟩, hrab⟩
        refine ⟨below 1 a haL, above 2 a hay fun l hl => ?_⟩
        obtain ⟨⟨hly, hlW⟩, hl'⟩ := (hR l).mp hl
        exact (old a ha l hlW hay hly (hrab.trans hl')).2
      · obtain ⟨h1, h2⟩ := old a ha b hb hay hby hrab
        exact ⟨keep 1 a b hay hby h1, keep 2 b a hby hay h2⟩
  · intro w hw z hz hzw
    by_cases hwy : w = y
    · subst hwy
      exact free_y z hz hzw
    · by_cases hzy : z = y
      · subst hzy
        rcases hr w hw z hy hwy with h1 | h1
        · exact Or.inl (below 1 w ((hL w).mpr ⟨⟨hwy, hw⟩, h1.2⟩))
        · exact Or.inr (below 2 w ((hR w).mpr ⟨⟨hwy, hw⟩, h1.2⟩))
      · rcases h'.free w (mem_nextFront.mpr (Or.inl ⟨hwy, hw⟩)) z
          (Finset.mem_erase.mpr ⟨hzy, hz⟩) hzw with h1 | h1
        · exact Or.inl (keep 1 w z hwy hzy h1)
        · exact Or.inr (keep 2 w z hwy hzy h1)

/-- The leftmost vertex of a nonempty set is a front of it, with constant half-turns. -/
private theorem front_leftmost (D : Drawing G) {S : Finset V} {u : V} (hu : u ∈ S)
    (hmin : ∀ v ∈ S, D.x u ≤ D.x v) : Front D S {u} fun _ _ => 0 := by
  have hlt : ∀ v ∈ S, u ≠ v → D.x u < D.x v := fun v hv h =>
    lt_of_le_of_ne (hmin v hv) (D.xinj.ne h)
  refine ⟨Finset.singleton_subset_iff.mpr hu, ?_, ?_, ?_, ?_⟩
  · intro w hw c hc d hd _ hwc hwd
    obtain rfl := Finset.mem_singleton.mp hw
    simp [turn, rayEdge, tick, not_le.mpr (hlt c hc hwc), not_le.mpr (hlt d hd hwd)]
  · intro w hw a ha b hb hwa hwb hab
    obtain rfl := Finset.mem_singleton.mp hw
    rw [spin_eq D hwa hwb hab, ite_eq_left (by simp [hlt a ha hwa.ne, hlt b hb hwb.ne])]
    split_ifs <;> simp
  · intro a ha b hb hab
    exact absurd ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm) hab
  · intro a ha b hb _ _ hab
    exact absurd ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm) hab

/-- Every front has ranks that fit it, by peeling off chordless vertices. -/
private theorem exists_ranked (D : Drawing G) (S : Finset V) :
    ∀ W P, Front D S W P → ∃ t, Ranked G S W P t := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    have key : ∀ W P, W.Nonempty → Front D S W P → ∃ t, Ranked G S W P t := by
      intro W P hW h
      obtain ⟨r, hr⟩ := h.exists_numbers
      obtain ⟨y, hy, hgood⟩ := h.exists_chordless hr hW
      obtain ⟨t, ht⟩ := ih _ (Finset.erase_ssubset (h.sub hy)) _ _ (h.next hy)
      exact ht.extend h hr hy hgood
    intro W P h
    rcases W.eq_empty_or_nonempty with rfl | hW
    · rcases S.eq_empty_or_nonempty with rfl | hS
      · exact ⟨fun _ _ => 0, by simp, by simp, by simp⟩
      · obtain ⟨u, hu, hmin⟩ := S.exists_min_image D.x hS
        obtain ⟨t, ht⟩ := key {u} _ (Finset.singleton_nonempty u) (front_leftmost D hu hmin)
        exact ⟨t, ht.cover, by simp, by simp⟩
    · exact key W P hW h

end Drawing

/-- `t` ranks the graph `G` three times so that, for every vertex or edge and every other vertex
`z`, one of the ranks is larger at `z`. -/
private def Ranks {V : Type*} (G : SimpleGraph V) (t : Fin 3 → V → ℕ) : Prop :=
  ∀ x y z, x = y ∨ G.Adj x y → z ≠ x → z ≠ y → ∃ j, t j x < t j z ∧ t j y < t j z

/-- **Planar graphs have ranks**, with values below the number of vertices. -/
private theorem exists_ranks {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 0 < n) (hG : G.IsPlanar) :
    ∃ t, Ranks G t ∧ ∀ j v, t j v < n := by
  have instLocalAuto1 : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨D⟩ := drawing_of_planar hG
  obtain ⟨t, ht⟩ := exists_ranked D Finset.univ ∅ (fun _ _ => 0) (by constructor <;> simp)
  -- Replace each rank by the number of vertices of smaller rank.
  have hlt : ∀ j x z, t j x < t j z → (Finset.univ.filter fun u => t j u < t j x).card <
      (Finset.univ.filter fun u => t j u < t j z).card := by
    intro j x z hxz
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨x, by simp [hxz], by simp⟩
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu.trans hxz
  refine ⟨fun j v => (Finset.univ.filter fun u => t j u < t j v).card, ?_, fun j v => ?_⟩
  · intro x y z hxy hzx hzy
    obtain ⟨j, h1, h2⟩ := ht.cover x (Finset.mem_univ x) y (Finset.mem_univ y) z
      (Finset.mem_univ z) hxy hzx hzy
    exact ⟨j, hlt j x z h1, hlt j y z h2⟩
  · calc (Finset.univ.filter fun u => t j u < t j v).card
        < (Finset.univ : Finset (Fin n)).card :=
          Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨v, Finset.mem_univ v, by simp⟩)
      _ = n := by simp

/-! ### A drawing from three ranks -/

section Realize

variable {V : Type*} {G : SimpleGraph V}

/-- The weight `3 ^ t j v` of the vertex `v` in the rank `j`. -/
private noncomputable def wt (t : Fin 3 → V → ℕ) (j : Fin 3) (v : V) : ℝ := 3 ^ t j v

private theorem wt_pos (t : Fin 3 → V → ℕ) (j : Fin 3) (v : V) : 0 < wt t j v := by
  unfold wt
  positivity

/-- The sum of the three weights of the vertex `v`. -/
private noncomputable def total (t : Fin 3 → V → ℕ) (v : V) : ℝ := wt t 0 v + wt t 1 v + wt t 2 v

private theorem total_pos (t : Fin 3 → V → ℕ) (v : V) : 0 < total t v :=
  add_pos (add_pos (wt_pos t 0 v) (wt_pos t 1 v)) (wt_pos t 2 v)

/-- The point of the vertex `v`: the first two barycentric coordinates with weights `wt`. -/
private noncomputable def place (t : Fin 3 → V → ℕ) (v : V) : ℝ × ℝ :=
  (wt t 0 v / total t v, wt t 1 v / total t v)

private theorem wt_three (t : Fin 3 → V → ℕ) {j : Fin 3} {x z : V} (h : t j x < t j z) :
    3 * wt t j x ≤ wt t j z := by
  unfold wt
  calc (3 : ℝ) * 3 ^ t j x = 3 ^ (t j x + 1) := by ring
    _ ≤ 3 ^ t j z := pow_le_pow_right₀ (by norm_num) h

/-- The point `p` is the combination of the points of `v` and `w` with the scaled weights `a` and
`b`. -/
private def Comb (t : Fin 3 → V → ℕ) (p : ℝ × ℝ) (v w : V) (a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ a * total t v + b * total t w = 1 ∧
    p.1 = a * wt t 0 v + b * wt t 0 w ∧ p.2 = a * wt t 1 v + b * wt t 1 w

private theorem Comb.symm {t : Fin 3 → V → ℕ} {p : ℝ × ℝ} {v w : V} {a b : ℝ}
    (h : Comb t p v w a b) : Comb t p w v b a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h2, h1, by linarith, by linarith, by linarith⟩

private theorem exists_comb {t : Fin 3 → V → ℕ} {p : ℝ × ℝ} {v w : V}
    (h : p ∈ SimpleGraph.Segment (place t v) (place t w)) : ∃ a b, Comb t p v w a b := by
  obtain ⟨s, h0, h1, hx, hy⟩ := h
  have hv := total_pos t v
  have hw := total_pos t w
  refine ⟨(1 - s) / total t v, s / total t w, div_nonneg (by linarith) hv.le,
    div_nonneg h0 hw.le, ?_, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ hv.ne', div_mul_cancel₀ _ hw.ne']
    ring
  · rw [hx]
    simp only [place]
    ring
  · rw [hy]
    simp only [place]
    ring

/-- Two combinations that give the same point agree in all three weights. -/
private theorem Comb.eq {t : Fin 3 → V → ℕ} {p : ℝ × ℝ} {v w x y : V} {a b c d : ℝ}
    (h : Comb t p v w a b) (h' : Comb t p x y c d) (j : Fin 3) :
    a * wt t j v + b * wt t j w = c * wt t j x + d * wt t j y := by
  obtain ⟨-, -, h3, h4, h5⟩ := h
  obtain ⟨-, -, h3', h4', h5'⟩ := h'
  unfold total at h3 h3'
  fin_cases j
  · exact h4.symm.trans h4'
  · exact h5.symm.trans h5'
  · change a * wt t 2 v + b * wt t 2 w = c * wt t 2 x + d * wt t 2 y
    linarith

/-- Let `v = w` or let `vw` be an edge, and let `z` be another vertex. If the combination of `v` and
`w` with weights `a` and `b` equals one in which `z` has weight `c`, then `3 c ≤ a + b`. -/
private theorem weight_le {t : Fin 3 → V → ℕ} (ht : Ranks G t) {v w z u : V} {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hvw : v = w ∨ G.Adj v w) (hzv : z ≠ v) (hzw : z ≠ w)
    (h : ∀ j, a * wt t j v + b * wt t j w = c * wt t j z + d * wt t j u) : 3 * c ≤ a + b := by
  obtain ⟨j, h1, h2⟩ := ht v w z hvw hzv hzw
  have h3 := mul_le_mul_of_nonneg_left (wt_three t h1) ha
  have h4 := mul_le_mul_of_nonneg_left (wt_three t h2) hb
  have h5 := mul_nonneg hd (wt_pos t j u).le
  have h6 := h j
  exact le_of_mul_le_mul_right (by linarith) (wt_pos t j z)

/-- Two combinations over edges `vw` and `vy` with a common end `v` that give the same point only
use `v`. -/
private theorem common_end {t : Fin 3 → V → ℕ} (ht : Ranks G t) {v w y : V} {a b c d : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hvw : G.Adj v w) (hvy : G.Adj v y) (hwy : w ≠ y) (hac : c ≤ a)
    (h : ∀ j, a * wt t j v + b * wt t j w = c * wt t j v + d * wt t j y) : b = 0 ∧ d = 0 := by
  have h1 := weight_le (c := d) (d := 0) (u := y) ht (sub_nonneg.mpr hac) hb le_rfl
    (Or.inr hvw) hvy.ne.symm hwy.symm fun j => by linarith [h j]
  have h2 := weight_le (a := d) (b := 0) (c := b) (u := v) ht hd le_rfl (sub_nonneg.mpr hac)
    (Or.inl rfl) hwy hwy fun j => by linarith [h j]
  have h3 := weight_le (a := d) (b := 0) (c := a - c) (u := w) ht hd le_rfl hb
    (Or.inl rfl) hvy.ne hvy.ne fun j => by linarith [h j]
  constructor <;> linarith

/-- A common point of two edges at `v` is the point of `v`. -/
private theorem Comb.common {t : Fin 3 → V → ℕ} (ht : Ranks G t) {p : ℝ × ℝ} {v w y : V}
    {a b c d : ℝ} (h : Comb t p v w a b) (h' : Comb t p v y c d) (hvw : G.Adj v w)
    (hvy : G.Adj v y) (hwy : w ≠ y) : p = place t v := by
  have hj := h.eq h'
  have hb : b = 0 := by
    rcases le_total c a with hac | hac
    · exact (common_end ht h.2.1 h'.2.1 hvw hvy hwy hac hj).1
    · exact (common_end ht h'.2.1 h.2.1 hvy hvw hwy.symm hac fun j => (hj j).symm).2
  obtain ⟨-, -, h3, h4, h5⟩ := h
  subst hb
  have ha : a = 1 / total t v := by
    rw [eq_div_iff (total_pos t v).ne']
    linarith
  refine Prod.ext ?_ ?_
  · rw [h4, ha, place]
    ring
  · rw [h5, ha, place]
    ring

/-- **Graphs with ranks are planar.** -/
private theorem isPlanar_of_ranks {t : Fin 3 → V → ℕ} (ht : Ranks G t) : G.IsPlanar := by
  have hinj : Function.Injective (place t) := by
    intro v w h
    by_contra hne
    have hv : Comb t (place t v) v v (1 / total t v) 0 := by
      refine ⟨(one_div_pos.mpr (total_pos t v)).le, le_rfl, ?_, ?_, ?_⟩
      · rw [one_div, inv_mul_cancel₀ (total_pos t v).ne', zero_mul, add_zero]
      · simp only [place]
        ring
      · simp only [place]
        ring
    have hw : Comb t (place t v) w w (1 / total t w) 0 := by
      rw [h]
      refine ⟨(one_div_pos.mpr (total_pos t w)).le, le_rfl, ?_, ?_, ?_⟩
      · rw [one_div, inv_mul_cancel₀ (total_pos t w).ne', zero_mul, add_zero]
      · simp only [place]
        ring
      · simp only [place]
        ring
    have h1 := weight_le ht hv.1 hv.2.1 hw.2.1 (Or.inl rfl) (Ne.symm hne) (Ne.symm hne) (hv.eq hw)
    have h2 := weight_le ht hw.1 hw.2.1 hv.2.1 (Or.inl rfl) hne hne (hw.eq hv)
    have h3 := one_div_pos.mpr (total_pos t v)
    linarith
  refine Or.inr ⟨place t, hinj, fun v w h => hinj.ne h.ne, ?_⟩
  rintro v w x y hvw hxy hne p ⟨h1, h2⟩
  obtain ⟨a, b, hc⟩ := exists_comb h1
  obtain ⟨c, d, hc'⟩ := exists_comb h2
  by_cases hvx : v = x
  · subst hvx
    have hwy : w ≠ y := by rintro rfl; exact hne rfl
    rw [hc.common ht hc' hvw hxy hwy]
    exact ⟨Or.inl rfl, Or.inl rfl⟩
  by_cases hvy : v = y
  · subst hvy
    have hwx : w ≠ x := by rintro rfl; exact hne (Set.pair_comm _ _)
    rw [hc.common ht hc'.symm hvw hxy.symm hwx]
    exact ⟨Or.inl rfl, Or.inr rfl⟩
  by_cases hwx : w = x
  · subst hwx
    rw [hc.symm.common ht hc' hvw.symm hxy hvy]
    exact ⟨Or.inr rfl, Or.inl rfl⟩
  by_cases hwy : w = y
  · subst hwy
    rw [hc.symm.common ht hc'.symm hvw.symm hxy.symm hvx]
    exact ⟨Or.inr rfl, Or.inr rfl⟩
  exfalso
  have e1 := weight_le ht hc.1 hc.2.1 hc'.2.1 (Or.inr hvw) (Ne.symm hvx) (Ne.symm hwx) (hc.eq hc')
  have e2 := weight_le ht hc.1 hc.2.1 hc'.1 (Or.inr hvw) (Ne.symm hvy) (Ne.symm hwy)
    (hc.eq hc'.symm)
  have e3 := weight_le ht hc'.1 hc'.2.1 hc.2.1 (Or.inr hxy) hvx hvy (hc'.eq hc)
  have e4 := weight_le ht hc'.1 hc'.2.1 hc.1 (Or.inr hxy) hwx hwy (hc'.eq hc.symm)
  have ha0 : a = 0 := by linarith [hc.1, hc.2.1]
  have hb0 : b = 0 := by linarith [hc.1, hc.2.1]
  have h3 := hc.2.2.1
  rw [ha0, hb0] at h3
  linarith

end Realize

/-! ### The test of the restriction -/

/-- The three ranks of a vertex. -/
private abbrev Rank := ℕ × ℕ × ℕ

/-- One of the three ranks is larger at `r` than at `p` and at `q`. -/
private def tops (p q r : Rank) : Bool :=
  (decide (p.1 < r.1) && decide (q.1 < r.1)) ||
    ((decide (p.2.1 < r.2.1) && decide (q.2.1 < r.2.1)) ||
      (decide (p.2.2 < r.2.2) && decide (q.2.2 < r.2.2)))

/-- `i` and `j` are equal, or `(i, j)` is an entry of the edge list `es`. -/
private def linked (es : List (ℕ × ℕ)) (i j : ℕ) : Bool :=
  decide (i = j) || !es.all fun e => !(decide (e.1 = i) && decide (e.2 = j))

/-- The other ends of the entries of the edge list `es` at `v`. -/
private def nbrs (es : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  es.flatMap fun e => (if decide (e.1 = v) then [e.2] else []) ++
    if decide (e.2 = v) then [e.1] else []

/-- The test of the restriction on an instance `(n, es, K)`, with a list `C` of the ranks of its
vertices: `C` has `n` entries, `0 < K ≤ n`, every vertex has at most four neighbors, and for every
vertex or edge and every other vertex, one of the ranks is larger at the latter. -/
private def side (i : MaximumLeafSpanningTreeInstance) (C : List Rank) : Bool :=
  decide (C.length = i.1) && (decide (0 < i.2.2) && (!decide (i.1 < i.2.2) &&
    C.zipIdx.all fun p => decide ((nbrs i.2.1 p.2).length < 5) &&
      C.zipIdx.all fun q => !linked i.2.1 p.2 q.2 ||
        C.zipIdx.all fun r => (decide (r.2 = p.2) || decide (r.2 = q.2)) || tops p.1 q.1 r.1))

private theorem mem_nbrs {es : List (ℕ × ℕ)} {v w : ℕ} :
    w ∈ nbrs es v ↔ (v, w) ∈ es ∨ (w, v) ∈ es := by
  simp only [nbrs, List.mem_flatMap, List.mem_append, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, he, h | h⟩
    · split_ifs at h with h1
      · obtain rfl := List.mem_singleton.mp h
        exact Or.inl (h1 ▸ he)
      · simp at h
    · split_ifs at h with h1
      · obtain rfl := List.mem_singleton.mp h
        exact Or.inr (h1 ▸ he)
      · simp at h
  · rintro (h | h)
    · exact ⟨_, h, Or.inl (by simp)⟩
    · exact ⟨_, h, Or.inr (by simp)⟩

/-- In a well-formed instance no neighbor is listed twice. -/
private theorem nodup_nbrs {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : MaximumLeafSpanningTree.WellFormed (n, es, K)) (v : ℕ) : (nbrs es v).Nodup := by
  obtain ⟨-, hnd, hes⟩ := hw
  -- The entries that give the neighbor `w`.
  have hent : ∀ (e : ℕ × ℕ) (w : ℕ), w ∈ (if decide (e.1 = v) then [e.2] else []) ++
      (if decide (e.2 = v) then [e.1] else []) → e = (v, w) ∨ e = (w, v) := by
    rintro ⟨a, b⟩ w h
    rcases List.mem_append.mp h with h | h
    · split_ifs at h with h1
      · exact Or.inl (Prod.ext (of_decide_eq_true h1) (List.mem_singleton.mp h).symm)
      · simp at h
    · split_ifs at h with h1
      · exact Or.inr (Prod.ext (List.mem_singleton.mp h).symm (of_decide_eq_true h1))
      · simp at h
  rw [nbrs, List.nodup_flatMap]
  refine ⟨fun e he => ?_, hnd.imp_of_mem fun {e f} he hf hef => ?_⟩
  · have h1 := (hes e he).2.2.1
    split_ifs with h2 h3 h3
    · exact absurd ((of_decide_eq_true h2).trans (of_decide_eq_true h3).symm) h1
    all_goals simp
  · intro w h1 h2
    rcases hent e w h1 with rfl | rfl <;> rcases hent f w h2 with rfl | rfl
    · exact hef rfl
    · exact (hes _ he).2.2.2 hf
    · exact (hes _ he).2.2.2 hf
    · exact hef rfl

private theorem adj_edgeGraph {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : MaximumLeafSpanningTree.WellFormed (n, es, K)) (v w : Fin n) :
    (edgeGraph n es).Adj v w ↔ ((v : ℕ), (w : ℕ)) ∈ es ∨ ((w : ℕ), (v : ℕ)) ∈ es := by
  simp only [edgeGraph, SimpleGraph.fromRel_adj, and_iff_right_iff_imp]
  rintro (h | h) rfl
  · exact (hw.2.2 _ h).2.2.1 rfl
  · exact (hw.2.2 _ h).2.2.1 rfl

/-- In a well-formed instance the degree of a vertex is the number of its listed neighbors. -/
private theorem degree_eq_length {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : MaximumLeafSpanningTree.WellFormed (n, es, K)) (v : Fin n)
    [Fintype ((edgeGraph n es).neighborSet v)] :
    (edgeGraph n es).degree v = (nbrs es v).length := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← List.toFinset_card_of_nodup (nodup_nbrs hw v),
    ← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
  congr 1
  ext w
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk,
    List.mem_toFinset, mem_nbrs, adj_edgeGraph hw]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · intro h
    have hwn : w < n := by
      rcases h with h | h
      · exact (hw.2.2 _ h).2.1
      · exact (hw.2.2 _ h).1
    exact ⟨⟨w, hwn⟩, h, rfl⟩

private theorem linked_iff {es : List (ℕ × ℕ)} {i j : ℕ} :
    linked es i j = true ↔ i = j ∨ (i, j) ∈ es := by
  simp only [linked, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_false]
  refine or_congr Iff.rfl ⟨?_, fun h => ⟨_, h, by simp⟩⟩
  rintro ⟨⟨a, b⟩, he, h⟩
  simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact he

/-- What the test says, for the ranks `t` of the vertices listed in `C`. -/
private theorem side_iff {n K : ℕ} {es : List (ℕ × ℕ)} {C : List Rank}
    (hw : MaximumLeafSpanningTree.WellFormed (n, es, K)) {t : Fin 3 → Fin n → ℕ}
    (hC : C = (List.finRange n).map fun v => (t 0 v, t 1 v, t 2 v)) :
    side (n, es, K) C = true ↔ 0 < K ∧ K ≤ n ∧ (∀ v : Fin n, (nbrs es v).length ≤ 4) ∧
      Ranks (edgeGraph n es) t := by
  have hall : ∀ f : Rank × ℕ → Bool, C.zipIdx.all f = true ↔
      ∀ v : Fin n, f ((t 0 v, t 1 v, t 2 v), v) = true := by
    intro f
    rw [List.all_eq_true]
    constructor
    · intro h v
      refine h _ (List.mem_zipIdx_iff_getElem?.mpr ?_)
      simp [hC]
    · rintro h ⟨p, k⟩ hp
      have hp' := List.mem_zipIdx_iff_getElem?.mp hp
      simp only [hC, List.getElem?_map, Option.map_eq_some_iff] at hp'
      obtain ⟨v, hv, rfl⟩ := hp'
      obtain ⟨hk, hv⟩ := List.getElem?_eq_some_iff.mp hv
      rw [List.getElem_finRange] at hv
      have : k = v := by rw [← hv]; rfl
      rw [this]
      exact h v
  have hlen : C.length = n := by simp [hC]
  have htops : ∀ x y z : Fin n, tops (t 0 x, t 1 x, t 2 x) (t 0 y, t 1 y, t 2 y)
      (t 0 z, t 1 z, t 2 z) = true ↔ ∃ j, t j x < t j z ∧ t j y < t j z := by
    intro x y z
    simp only [tops, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (h | h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    · rintro ⟨j, h⟩
      fin_cases j
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  simp only [side, hall, htops, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, not_lt, hlen, true_and]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro h
    refine ⟨fun v => by have := (h v).1; omega, fun x y z hxy hzx hzy => ?_⟩
    have go : ∀ x y : Fin n, linked es x y = true → z ≠ x → z ≠ y →
        ∃ j, t j x < t j z ∧ t j y < t j z := by
      intro x y hl hx hy
      rcases (h x).2 y with h1 | h1
      · rw [hl] at h1
        cases h1
      · rcases h1 z with (h2 | h2) | h2
        · exact absurd (Fin.ext h2) hx
        · exact absurd (Fin.ext h2) hy
        · exact h2
    rcases hxy with rfl | hxy
    · exact go x x (linked_iff.mpr (Or.inl rfl)) hzx hzx
    · rcases (adj_edgeGraph hw x y).mp hxy with h1 | h1
      · exact go x y (linked_iff.mpr (Or.inr h1)) hzx hzy
      · obtain ⟨j, h2, h3⟩ := go y x (linked_iff.mpr (Or.inr h1)) hzy hzx
        exact ⟨j, h3, h2⟩
  · rintro ⟨h1, h2⟩ x
    refine ⟨by have := h1 x; omega, fun y => ?_⟩
    cases hl : linked es x y with
    | false => exact Or.inl rfl
    | true =>
      refine Or.inr fun z => ?_
      by_cases hzx : z = x
      · exact Or.inl (Or.inl (congrArg Fin.val hzx))
      by_cases hzy : z = y
      · exact Or.inl (Or.inr (congrArg Fin.val hzy))
      refine Or.inr (h2 x y z ?_ hzx hzy)
      rcases linked_iff.mp hl with h3 | h3
      · exact Or.inl (Fin.ext h3)
      · exact Or.inr ((adj_edgeGraph hw x y).mpr (Or.inl h3))

/-- **Soundness of the test.** -/
private theorem wellFormed_of_side {i : MaximumLeafSpanningTreeInstance} {C : List Rank}
    (hw : MaximumLeafSpanningTree.WellFormed i) (h : side i C = true) : WellFormed i := by
  obtain ⟨n, es, K⟩ := i
  have hlen : C.length = n := by
    simp only [side, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  let c : Fin n → Rank := fun v => C[v]'(hlen ▸ v.isLt)
  have hC : C = (List.finRange n).map fun v => ((fun v => (c v).1) v,
      (fun v => (c v).2.1) v, (fun v => (c v).2.2) v) := by
    apply List.ext_getElem (by simp [hlen])
    intro k h1 h2
    simp [c]
  obtain ⟨h1, h2, h3, h4⟩ := (side_iff hw (t := ![fun v => (c v).1, fun v => (c v).2.1,
    fun v => (c v).2.2]) hC).mp h
  refine ⟨hw, isPlanar_of_ranks h4, fun v => ?_, h1, h2⟩
  rw [degree_eq_length hw]
  exact h3 v

/-- **Completeness of the test**, with ranks below the number of vertices. -/
private theorem exists_side {n K : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es, K)) :
    ∃ C : List Rank, side (n, es, K) C = true ∧ C.length = n ∧
      ∀ c ∈ C, c.1 < n ∧ c.2.1 < n ∧ c.2.2 < n := by
  obtain ⟨hw, hpl, hdeg, h1, h2⟩ := hw
  obtain ⟨t, ht, hlt⟩ := exists_ranks hw.1 hpl
  refine ⟨_, (side_iff hw rfl).mpr ⟨h1, h2, fun v => ?_, ht⟩, by simp, ?_⟩
  · have := hdeg v
    rwa [degree_eq_length hw] at this
  · intro c hc
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
    exact ⟨hlt 0 v, hlt 1 v, hlt 2 v⟩

/-! ### The test is polynomial-time -/

section Programs

variable {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]

private theorem rawAnd {p q : α → Bool} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw fun a => p a && q a := PolyRaw.boolOp Bool.and hp hq

private theorem rawOr {p q : α → Bool} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw fun a => p a || q a := PolyRaw.boolOp Bool.or hp hq

private theorem rawNot {p : α → Bool} (hp : PolyRaw p) : PolyRaw fun a => !p a :=
  (PolyRaw.boolOp (fun b _ => !b) hp hp).congr fun _ => rfl

private theorem rawLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp PolyRaw.natLt

private theorem rawEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (hf.pair hg).comp PolyRaw.natEq

/-- A test of all entries of a list, with a shared context, is raw polynomial-time: it emits one
`true` marker per failing entry and tests whether the marker list has length zero. -/
private theorem rawAll {l : α → List δ} {p : α → δ → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × δ => p q.1 q.2) : PolyRaw fun a => (l a).all (p a) := by
  have h1 : PolyRaw fun a => (l a).flatMap fun d => if p a d then ([] : List Bool) else [true] :=
    PolyRaw.listFlatMap (f := fun a d => if p a d then ([] : List Bool) else [true]) hl
      (PolyRaw.ite hp (PolyRaw.const _) (PolyRaw.const _))
  refine (rawEq (h1.comp PolyRaw.length) (PolyRaw.const 0)).congr fun a => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff,
    List.all_eq_true]
  refine forall₂_congr fun d _ => ?_
  cases p a d <;> simp

private theorem rawTops {f g h : α → Rank} (hf : PolyRaw f) (hg : PolyRaw g) (hh : PolyRaw h) :
    PolyRaw fun a => tops (f a) (g a) (h a) :=
  rawOr (rawAnd (rawLt (hf.comp .fst) (hh.comp .fst)) (rawLt (hg.comp .fst) (hh.comp .fst)))
    (rawOr
      (rawAnd (rawLt ((hf.comp .snd).comp .fst) ((hh.comp .snd).comp .fst))
        (rawLt ((hg.comp .snd).comp .fst) ((hh.comp .snd).comp .fst)))
      (rawAnd (rawLt ((hf.comp .snd).comp .snd) ((hh.comp .snd).comp .snd))
        (rawLt ((hg.comp .snd).comp .snd) ((hh.comp .snd).comp .snd))))

private theorem rawLinked {es : α → List (ℕ × ℕ)} {f g : α → ℕ} (hes : PolyRaw es)
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => linked (es a) (f a) (g a) :=
  rawOr (rawEq hf hg) (rawNot (rawAll hes (rawNot (rawAnd
    (rawEq (PolyRaw.snd.comp .fst) (PolyRaw.fst.comp hf))
    (rawEq (PolyRaw.snd.comp .snd) (PolyRaw.fst.comp hg))))))

private theorem rawNbrs {es : α → List (ℕ × ℕ)} {f : α → ℕ} (hes : PolyRaw es)
    (hf : PolyRaw f) : PolyRaw fun a => nbrs (es a) (f a) := by
  have h1 : PolyRaw fun q : α × (ℕ × ℕ) => q.2.1 := PolyRaw.snd.comp .fst
  have h2 : PolyRaw fun q : α × (ℕ × ℕ) => q.2.2 := PolyRaw.snd.comp .snd
  have h3 : PolyRaw fun q : α × (ℕ × ℕ) => f q.1 := PolyRaw.fst.comp hf
  exact PolyRaw.listFlatMap (f := fun a e => (if decide (e.1 = f a) then [e.2] else []) ++
    if decide (e.2 = f a) then [e.1] else []) hes
    ((PolyRaw.ite (rawEq h1 h3) (PolyRaw.singleton h2) PolyRaw.nil).append
      (PolyRaw.ite (rawEq h2 h3) (PolyRaw.singleton h1) PolyRaw.nil))

end Programs

private theorem rawSide :
    PolyRaw fun a : MaximumLeafSpanningTreeInstance × List Rank => side a.1 a.2 := by
  have hn : PolyRaw fun a : MaximumLeafSpanningTreeInstance × List Rank => a.1.1 :=
    PolyRaw.fst.comp .fst
  have hK : PolyRaw fun a : MaximumLeafSpanningTreeInstance × List Rank => a.1.2.2 :=
    (PolyRaw.fst.comp .snd).comp .snd
  have hes : PolyRaw fun a : MaximumLeafSpanningTreeInstance × List Rank => a.1.2.1 :=
    (PolyRaw.fst.comp .snd).comp .fst
  have hC : PolyRaw fun a : MaximumLeafSpanningTreeInstance × List Rank => a.2 := .snd
  have hz := hC.comp PolyRaw.zipIdx
  refine rawAnd (rawEq (hC.comp .length) hn) (rawAnd (rawLt (PolyRaw.const 0) hK)
    (rawAnd (rawNot (rawLt hn hK)) (rawAll hz (rawAnd
      (rawLt ((rawNbrs (PolyRaw.fst.comp hes) (PolyRaw.snd.comp .snd)).comp .length)
        (PolyRaw.const 5))
      (rawAll (PolyRaw.fst.comp hz) (rawOr
        (rawNot (rawLinked ((PolyRaw.fst.comp .fst).comp hes)
          ((PolyRaw.fst.comp .snd).comp .snd) (PolyRaw.snd.comp .snd)))
        (rawAll ((PolyRaw.fst.comp .fst).comp hz) (rawOr (rawOr
          (rawEq (PolyRaw.snd.comp .snd) (((PolyRaw.fst.comp .fst).comp .snd).comp .snd))
          (rawEq (PolyRaw.snd.comp .snd) ((PolyRaw.fst.comp .snd).comp .snd)))
          (rawTops (((PolyRaw.fst.comp .fst).comp .snd).comp .fst)
            ((PolyRaw.fst.comp .snd).comp .fst) (PolyRaw.snd.comp .fst))))))))))

/-! ### Membership in NP -/

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyPair unframeBits unframeBits_encode
  polyBlocks)
open Cslib.Complexity.PolynomialEncoding (polyCanonical_nat polyCanonical_list polyCanonical_prod)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize polyLengthLe polyFromRaw)

/-- The verifier on `delimit x ++ (delimit w ++ c)`: the verifier `R` of MAXIMUM LEAF SPANNING TREE
accepts `x` with a certificate `w` within its length bound `p`, and `x` and the encoding `c` of a
list of ranks pass the test of the restriction. -/
private noncomputable def verify (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (s : List Bool) : Bool :=
  (decide ((firstFrame (afterFrame s)).length ≤
      (List.replicate (p.eval (firstFrame s).length) false).length) &&
    R (firstFrame s, firstFrame (afterFrame s))) &&
    (bitDecode (α := MaximumLeafSpanningTreeInstance × List Rank)
      (delimit (firstFrame s) ++ afterFrame (afterFrame s))).elim false fun a => side a.1 a.2

private theorem isPolyTime_verify (p : Polynomial ℕ) {R : List Bool × List Bool → Bool}
    (hR : IsPolyTime R) :
    IsPolyTime fun q : List Bool × List Bool => verify p R (delimit q.1 ++ q.2) := by
  have hw : IsPolyTime fun s => firstFrame (afterFrame s) := polyAfterFrame.comp polyFirstFrame
  have hc : IsPolyTime fun s => afterFrame (afterFrame s) := polyAfterFrame.comp polyAfterFrame
  have hdec := PolyRaw.decodeElim
    (polyCanonical_prod (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat)) (polyCanonical_list (polyCanonical_prod polyCanonical_nat
        (polyCanonical_prod polyCanonical_nat polyCanonical_nat))))
    (polyDecodable_prod (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)) (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))
    rawSide false
  have hV : IsPolyTime (verify p R) :=
    combine Bool.and (combine Bool.and
      ((polyPair (polyFirstFrame.comp (polySize p)) hw).comp polyLengthLe)
      ((polyPair polyFirstFrame hw).comp hR))
      ((polyPack polyFirstFrame hc).comp hdec)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  refine polyFromRaw ((polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp hV)
    fun q => ?_
  simp only [PolyRaw.encode_prod, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]

/-- Two decodable strings, the first one framed, decode as a pair. -/
private theorem decode_append {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x c : List Bool} {a : α} {b : β} (hx : bitDecode x = some a) (hc : bitDecode c = some b) :
    bitDecode (delimit x ++ c) = some (a, b) := by
  have h1 : (bitDecode (α := α × β) (delimit x ++ c)).isSome = true := by
    simp [decode_pair_isSome, hx, hc]
  obtain ⟨⟨a', b'⟩, h2⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨h3, h4⟩ := decode_pair_fields h2
  rw [firstFrame_delimit, hx] at h3
  rw [afterFrame_delimit, hc] at h4
  rw [h2, Option.some.inj h3, Option.some.inj h4]

/-- An instance and a list of ranks that decode from an accepted string pass the test. -/
private theorem side_of_verify {x c : List Bool}
    (h : (bitDecode (α := MaximumLeafSpanningTreeInstance × List Rank)
      (delimit x ++ c)).elim false (fun a => side a.1 a.2) = true) :
    ∃ i C, bitDecode (α := MaximumLeafSpanningTreeInstance) x = some i ∧ side i C = true := by
  cases hd : bitDecode (α := MaximumLeafSpanningTreeInstance × List Rank) (delimit x ++ c) with
  | none =>
    rw [hd] at h
    cases h
  | some a =>
    rw [hd] at h
    have h1 := (decode_pair_fields hd).1
    rw [firstFrame_delimit] at h1
    exact ⟨a.1, a.2, h1, h⟩

/-- The encoding of a list with short encodings of its entries is short. -/
private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ B) :
    (bitEncode l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp [PolyRaw.encode_nil]
  | cons a l ih =>
    have h1 := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    have h2 := h a List.mem_cons_self
    rw [PolyRaw.encode_cons, List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

/-- The encoding of a rank with entries below `n`. -/
private theorem length_encode_rank_le {n : ℕ} {c : Rank} (h1 : c.1 < n) (h2 : c.2.1 < n)
    (h3 : c.2.2 < n) : (bitEncode c).length ≤ 5 * n + 2 := by
  have hs : ∀ a < n, (bitEncode a).length ≤ n := fun a ha => by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans ha.le
  have e1 := hs _ h1
  have e2 := hs _ h2
  have e3 := hs _ h3
  rw [PolyRaw.encode_prod c, PolyRaw.encode_prod c.2]
  simp only [List.length_append, length_delimit]
  omega

/-- **MAXIMUM LEAF SPANNING TREE on planar graphs of maximum degree 4 belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem maximumLeafSpanningTreePlanarMaxDegreeFour_mem_NP :
    maximumLeafSpanningTreePlanarMaxDegreeFourDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, hiff⟩ := MaximumLeafSpanningTree.maximumLeafSpanningTree_mem_NP
  refine ⟨2 * p + 1 + (Polynomial.X + 1) * (2 * (5 * (Polynomial.X + 1) + 2) + 1),
    fun q => verify p R (delimit q.1 ++ q.2), isPolyTime_verify p hR, fun x => ?_⟩
  have hx := hiff x
  unfold MaximumLeafSpanningTree.maximumLeafSpanningTreeDec at hx
  unfold maximumLeafSpanningTreePlanarMaxDegreeFourDec
  simp only [verify, firstFrame_delimit, afterFrame_delimit, List.length_replicate,
    Bool.and_eq_true, decide_eq_true_eq]
  cases hi : bitDecode (α := MaximumLeafSpanningTreeInstance) x with
  | none =>
    refine ⟨fun h => absurd h (by simp), ?_⟩
    rintro ⟨u, -, -, hs⟩
    obtain ⟨j, C, hj, -⟩ := side_of_verify hs
    exact absurd (hi.symm.trans hj) (by simp)
  | some i =>
    obtain ⟨n, es, K⟩ := i
    simp only [hi, decide_eq_true_eq] at hx
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hwl, hwR⟩ := hx.mp ⟨hw.1, hf⟩
      obtain ⟨C, hC, hCl, hCn⟩ := exists_side hw
      refine ⟨delimit w ++ bitEncode C, ?_, ⟨?_, ?_⟩, ?_⟩
      · -- A spanning tree has `n - 1` edges, so there are at most `|x| + 1` vertices.
        obtain ⟨T, hT, -, hTl, -⟩ := hf
        have h1 : n ≤ x.length + 1 := by
          have h2 := hT.length_le
          have h3 := Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hi
          simp only at h2 hTl
          omega
        have h2 := length_encode_list_le C (5 * n + 2) fun c hc =>
          length_encode_rank_le (hCn c hc).1 (hCn c hc).2.1 (hCn c hc).2.2
        have h3 : C.length * (2 * (5 * n + 2) + 1) ≤
            (x.length + 1) * (2 * (5 * (x.length + 1) + 2) + 1) := by
          rw [hCl]
          gcongr
        simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
        omega
      · simpa using hwl
      · simpa using hwR
      · rw [afterFrame_delimit, decode_append hi (bitDecode_bitEncode C)]
        exact hC
    · rintro ⟨u, -, ⟨hwl, hwR⟩, hs⟩
      obtain ⟨hw, hf⟩ := hx.mpr ⟨_, hwl, hwR⟩
      obtain ⟨j, C, hj, hC⟩ := side_of_verify hs
      obtain rfl := Option.some.inj (hi.symm.trans hj)
      exact ⟨wellFormed_of_side hw hC, hf⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTreePlanarMaxDegreeFour
