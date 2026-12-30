/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChinesePostmanMixedGraphsPlanarDegreeThreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ChinesePostmanMixedGraphsMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import Mathlib.Data.Finset.Max
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# CHINESE POSTMAN FOR MIXED GRAPHS, planar, maximum degree 3, equal lengths, belongs to NP

INSTANCE: a mixed graph `G = (V, A, E)`, where `A` is a set of directed edges and `E` a set of
undirected edges on `V`, a length `l(e) ∈ Z₀⁺` for each `e ∈ A ∪ E`, and a bound `B ∈ Z⁺`,
restricted to uniform edge lengths, a planar underlying graph, and vertices incident to at most
three edges.
QUESTION: is there a cycle in `G` that includes each directed and undirected edge at least once,
traversing directed edges only in the specified direction, and that has total length no more
than `B`?

## Main results

In the namespace `MetaMathlibExt.Complexity.NPComplete.ChinesePostmanMixedGraphsPlanarDegreeThree`:

* `chinesePostmanMixedGraphsPlanarDegreeThree_mem_NP`: the restricted problem belongs to NP.

## The proof

The unrestricted problem belongs to NP, so it has a polynomial-time verifier `R` with a polynomial
length bound `p`. A certificate for the restricted problem consists of a certificate for `R` and a
list `C` of vertices, each with three natural numbers, its ranks. The verifier (`verify`) runs `R`,
after checking the bound `p` on the length of its certificate, and `check`, which asks that

* all lengths are equal and every endpoint of an edge is an endpoint of at most three edges
  (`shapeOk`);
* every endpoint of an edge occurs in `C`, any two different vertices of `C` are each above the
  other one in some rank, and for each edge every vertex of `C` that is not an endpoint is above
  both endpoints in some rank (`rankOk`).

Vertices without edges need not occur in `C`: the number of vertices is given in binary, so there
may be exponentially many of them. The certificate for planarity consists of three vertex
rankings: a graph is planar exactly when three rankings with the property in `rankOk` exist.
Both directions are proved here.

* From rankings to a drawing (`planar_of_ranks`): the vertex `v` with ranks `r₁`, `r₂`, `r₃` is
  placed at the point of a triangle with barycentric coordinates proportional to `3 ^ r₁`,
  `3 ^ r₂`, `3 ^ r₃`. When two edges meet, comparing the coordinates in which an endpoint of one
  edge is above both endpoints of the other one shows that they meet in a common endpoint. The
  vertices that are not ranked have no edges and are placed outside the triangle.
* From a drawing to rankings (`exists_ranks`): the vertices are removed one at a time, and the
  neighbours of a removed vertex are marked. Counts of signed crossings with vertical rays order
  the marked vertices along the outside of the rest of the drawing (`Sweep`). There is always a
  marked vertex with no marked vertex strictly between it and a marked neighbour
  (`Sweep.exists_free`). It is removed next (`Sweep.next`). When it is put back, it is last in the
  first ranking, just after its marked predecessors in the second one and just after its marked
  successors in the third one (`Sweep.extend`).

A graph with `m` edges needs at most `2 * m` entries with ranks at most `2 * m` (`exists_rankOk`),
hence at most `62 * (|x| + 1) ^ 2` bits when the string `x` encodes the instance
(`Small.length_le`). The check is a program over encoded data, so it runs in polynomial time
(`polyCheck`, `polyVerify`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source: membership in NP is derived here for the problem defined in
`CSLibExt.Complexity.NPComplete.ChinesePostmanMixedGraphsPlanarDegreeThreeDefs`
([M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness* (problem [ND25], p. 212)][garey1979computers] (not read; unverified); see also
C. H. Papadimitriou (1976), doi:10.1145/321958.321974 (not read; unverified), credited in
`ChinesePostmanMixedGraphsPlanarDegreeThreeDefs`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChinesePostmanMixedGraphsPlanarDegreeThree

open MetaMathlibExt.FiveColor SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.ChinesePostmanMixedGraphs
  (ChinesePostmanMixedGraphsInstance)

/-! ### Signed ray counts in a drawing -/

section Rays

variable {V : Type} {G : SimpleGraph V} (D : Drawing G)

private theorem tick_add {r s : ℝ} (h : r ≠ s) : tick (r ≤ s) + tick (s ≤ r) = 1 := by
  rcases lt_or_gt_of_ne h with h | h <;> simp [tick, h.le, not_le.2 h]

/-- `1`, `-1` or `0`: the abscissa of `z` lies in the span of `a b`, of `b a`, or in neither. -/
private noncomputable def gap (a b z : V) : ℤ := tick (D.x a ≤ D.x z) - tick (D.x b ≤ D.x z)

/-- The signed side of the edge `a b` on which `z` lies: `0` when `z` is outside the vertical strip
of the edge, and otherwise `1` or `-1` as `z` is below or above the edge directed to the right. -/
private noncomputable def side (a b z : V) : ℤ :=
  2 * rayEdge D a b (D.x z) (D.y z) - gap D a b z

private theorem side_rev {a b : V} (h : a ≠ b) (z : V) : side D b a z = -side D a b z := by
  rw [side, side, rayEdge_rev D h, gap, gap]
  ring

private theorem cut_eq {p q w w' : V} (hpq : G.Adj p q) (hw : G.Adj w w') (hx : D.x p < D.x q)
    (hwp : w ≠ p) (hwq : w ≠ q) :
    cut D p q (D.x p) (D.x q) w = gap D p q w - rayEdge D p q (D.x w) (D.y w) := by
  have hqw : D.x w ≠ D.x q := D.xinj.ne hwq
  have hpw : D.x w ≠ D.x p := D.xinj.ne hwp
  by_cases h₁ : D.x p < D.x w
  · by_cases h₂ : D.x w < D.x q
    · have hne : D.height p q (D.x w) ≠ D.y w := by
        intro he
        have hd : ({p, q} : Set V) ≠ {w, w'} := by
          intro h
          have : w ∈ ({p, q} : Set V) := h ▸ Set.mem_insert _ _
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
          exact this.elim hwp hwq
        obtain ⟨u, hu, -, hxu⟩ := shared_of_equal D hpq hw hd (t := D.x w)
          ⟨(min_le_left _ _).trans h₁.le, h₂.le.trans (le_max_right _ _)⟩
          ⟨min_le_left _ _, le_max_left _ _⟩ (by rw [he, D.height_left])
        have hu' : u = w := D.xinj hxu
        subst hu'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        exact hu.elim hwp hwq
      rcases lt_or_gt_of_ne hne with h | h
      · simp [cut, gap, rayEdge, tick, h₁, h₁.le, h₂.le, not_le.2 h₂, h, not_lt.2 h.le]
      · simp [cut, gap, rayEdge, tick, h₁, h₁.le, h₂.le, not_le.2 h₂, h, not_lt.2 h.le]
    · have h₃ : D.x q < D.x w := lt_of_le_of_ne (not_lt.1 h₂) hqw.symm
      simp [cut, gap, rayEdge, tick, h₁.le, h₃.le, not_le.2 h₃]
  · have h₃ : D.x w < D.x p := lt_of_le_of_ne (not_lt.1 h₁) hpw
    simp [cut, gap, rayEdge, tick, h₁, not_le.2 h₃, not_le.2 (h₃.trans hx)]

/-- Reciprocity: for two edges without a common endpoint, the change of side along each of them
with respect to the other one agrees. -/
private theorem side_exchange {a b p q : V} (hab : G.Adj a b) (hpq : G.Adj p q)
    (hap : a ≠ p) (haq : a ≠ q) (hbp : b ≠ p) (hbq : b ≠ q) :
    side D a b q - side D a b p = side D p q b - side D p q a := by
  have key : ∀ {p q : V}, G.Adj p q → a ≠ p → a ≠ q → b ≠ p → b ≠ q → D.x p < D.x q →
      side D a b q - side D a b p = side D p q b - side D p q a := by
    intro p q hpq hap haq hbp hbq hx
    have h := edge_diff D (a := a) (b := b) (p := p) (q := q) hab.ne hx.le (by
      intro z hs ht hz he
      have hd : ({p, q} : Set V) ≠ {a, b} := by
        intro h
        have : a ∈ ({p, q} : Set V) := h ▸ Set.mem_insert _ _
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
        exact this.elim hap haq
      obtain ⟨u, hu, hu', -⟩ := shared_of_equal D hpq hab hd
        ⟨(min_le_left _ _).trans hs, ht.trans (le_max_right _ _)⟩ hz he
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hu'
      rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl <;> contradiction)
    rw [D.height_right hpq.ne, D.height_left, cut_eq D hpq hab hx hap haq,
      cut_eq D hpq hab.symm hx hbp hbq] at h
    have h₁ := tick_add (D.xinj.ne hap)
    have h₂ := tick_add (D.xinj.ne haq)
    have h₃ := tick_add (D.xinj.ne hbp)
    have h₄ := tick_add (D.xinj.ne hbq)
    unfold side gap at *
    linarith
  rcases lt_or_gt_of_ne (D.xinj.ne hpq.ne) with h | h
  · exact key hpq hap haq hbp hbq h
  · have := key hpq.symm haq hap hbq hbp h
    rw [side_rev D hpq.ne, side_rev D hpq.ne] at this
    linarith

/-- The orientation of two edges `y a` and `y b` at their common endpoint `y`. -/
private noncomputable def turn (y a b : V) : ℤ := side D y a b - side D y b a

private theorem turn_rev (y a b : V) : turn D y b a = -turn D y a b := by
  rw [turn, turn, neg_sub]

private theorem height_lt_left {y a b : V} {t : ℝ} (ht : t < D.x y) :
    D.height y a t < D.height y b t ↔ D.slope y b < D.slope y a := by
  simp only [Drawing.height, add_lt_add_iff_left]
  exact mul_lt_mul_left_of_neg (sub_neg.2 ht)

private theorem slope_ne' {y a b : V} (ha : G.Adj y a) (hb : G.Adj y b) (hab : a ≠ b)
    (h : (D.x y < D.x a ∧ D.x a < D.x b) ∨ (D.x a < D.x b ∧ D.x b < D.x y)) :
    D.slope y a ≠ D.slope y b := by
  intro he
  have hd : ({y, a} : Set V) ≠ {y, b} := by
    intro h
    have : a ∈ ({y, b} : Set V) := h ▸ Set.mem_insert_of_mem _ rfl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this.elim ha.ne' hab
  have hh (t : ℝ) : D.height y a t = D.height y b t := by simp only [Drawing.height, he]
  have fin {u : V} (hu : u ∈ ({y, a} : Set V)) (hu' : u ∈ ({y, b} : Set V)) : u = y := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hu'
    rcases hu with h | rfl
    · exact h
    · exact hu'.resolve_right hab
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · obtain ⟨u, hu, hu', hx⟩ := shared_of_equal D ha hb hd (t := D.x a)
      ⟨min_le_right _ _, le_max_right _ _⟩
      ⟨(min_le_left _ _).trans h₁.le, h₂.le.trans (le_max_right _ _)⟩ (hh _)
    rw [fin hu hu'] at hx
    exact h₁.ne hx
  · obtain ⟨u, hu, hu', hx⟩ := shared_of_equal D ha hb hd (t := D.x b)
      ⟨(min_le_right _ _).trans h₁.le, h₂.le.trans (le_max_left _ _)⟩
      ⟨min_le_right _ _, le_max_right _ _⟩ (hh _)
    rw [fin hu hu'] at hx
    exact h₂.ne hx.symm

private theorem turn_spec {y a b : V} (ha : G.Adj y a) (hb : G.Adj y b) (hab : a ≠ b) :
    ((D.x y < D.x a ↔ D.x y < D.x b) ∧
      ((D.slope y a < D.slope y b ∧ turn D y a b = -1) ∨
        (D.slope y b < D.slope y a ∧ turn D y a b = 1))) ∨
    (¬(D.x y < D.x a ↔ D.x y < D.x b) ∧ turn D y a b = 0) := by
  have key : ∀ {a b : V}, G.Adj y a → G.Adj y b → a ≠ b → D.x a < D.x b →
      ((D.x y < D.x a ↔ D.x y < D.x b) ∧
        ((D.slope y a < D.slope y b ∧ turn D y a b = -1) ∨
          (D.slope y b < D.slope y a ∧ turn D y a b = 1))) ∨
      (¬(D.x y < D.x a ↔ D.x y < D.x b) ∧ turn D y a b = 0) := by
    intro a b ha hb hab hx
    rcases lt_or_gt_of_ne (D.xinj.ne ha.ne) with h | h
    · -- `y` is to the left of both
      have hs := slope_ne' D ha hb hab (.inl ⟨h, hx⟩)
      have hi := D.height_lt_iff_slope (a := y) (b := a) (c := b) h
      rw [D.height_right ha.ne] at hi
      refine .inl ⟨iff_of_true h (h.trans hx), ?_⟩
      have e : turn D y a b = 1 - 2 * tick (D.slope y a < D.slope y b) := by
        simp [turn, side, gap, rayEdge, tick, h.le, hx.le, (h.trans hx).le, not_le.2 hx, hi]
      rcases lt_or_gt_of_ne hs with h' | h'
      · exact .inl ⟨h', by simp [e, tick, h']⟩
      · exact .inr ⟨h', by simp [e, tick, not_lt.2 h'.le]⟩
    · rcases lt_or_gt_of_ne (D.xinj.ne hb.ne) with h₂ | h₂
      · -- `y` is between them
        refine .inr ⟨fun hc => absurd (hc.2 h₂) (not_lt.2 h.le), ?_⟩
        simp [turn, side, gap, rayEdge, tick, h₂.le, hx.le, not_le.2 h, not_le.2 hx]
      · -- `y` is to the right of both
        have hs := slope_ne' D ha hb hab (.inr ⟨hx, h₂⟩)
        have hi := height_lt_left D (y := y) (a := b) (b := a) h₂
        rw [D.height_right hb.ne] at hi
        refine .inl ⟨iff_of_false (not_lt.2 h.le) (not_lt.2 h₂.le), ?_⟩
        have e : turn D y a b = 1 - 2 * tick (D.slope y a < D.slope y b) := by
          simp [turn, side, gap, rayEdge, tick, hx.le, not_le.2 h, not_le.2 h₂, not_le.2 hx, hi]
          ring
        rcases lt_or_gt_of_ne hs with h' | h'
        · exact .inl ⟨h', by simp [e, tick, h']⟩
        · exact .inr ⟨h', by simp [e, tick, not_lt.2 h'.le]⟩
  rcases lt_or_gt_of_ne (D.xinj.ne hab) with h | h
  · exact key ha hb hab h
  · have hk := key hb ha hab.symm h
    rw [turn_rev D y a b] at hk
    rcases hk with ⟨h₁, ⟨h₂, h₃⟩ | ⟨h₂, h₃⟩⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨h₁.symm, .inr ⟨h₂, by omega⟩⟩
    · exact .inl ⟨h₁.symm, .inl ⟨h₂, by omega⟩⟩
    · exact .inr ⟨fun h => h₁ h.symm, by omega⟩

/-- Three edges at a vertex are in one of the two cyclic orders. -/
private theorem turn_cycle {y a b c : V} (ha : G.Adj y a) (hb : G.Adj y b) (hc : G.Adj y c)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    turn D y a b + turn D y b c + turn D y c a = 1 ∨
      turn D y a b + turn D y b c + turn D y c a = -1 := by
  rcases turn_spec D ha hb hab with ⟨h₁, ⟨s₁, t₁⟩ | ⟨s₁, t₁⟩⟩ | ⟨h₁, t₁⟩ <;>
  rcases turn_spec D hb hc hbc with ⟨h₂, ⟨s₂, t₂⟩ | ⟨s₂, t₂⟩⟩ | ⟨h₂, t₂⟩ <;>
  rcases turn_spec D hc ha hca with ⟨h₃, ⟨s₃, t₃⟩ | ⟨s₃, t₃⟩⟩ | ⟨h₃, t₃⟩ <;>
  first
  | omega
  | exact absurd (s₁.trans (s₂.trans s₃)) (lt_irrefl _)
  | exact absurd (s₃.trans (s₂.trans s₁)) (lt_irrefl _)
  | (exfalso; tauto)

/-- Seen from a vertex `v` at least as high as `a` and `b`, the edge `a b` is below. -/
private theorem side_of_top {v a b : V} (hab : G.Adj a b) (ha : D.y a ≤ D.y v)
    (hb : D.y b ≤ D.y v) :
    tick (D.x b ≤ D.x v) - tick (D.x a ≤ D.x v) = side D a b v := by
  have key : ∀ {a b : V}, G.Adj a b → D.y a ≤ D.y v → D.y b ≤ D.y v → D.x a ≤ D.x v →
      D.x v < D.x b → ¬D.y v < D.height a b (D.x v) := by
    intro a b hab ha hb h₁ h₂
    obtain ⟨s, h0, h1, -, hy⟩ := D.height_mem_segment (h₁.trans_lt h₂) h₁ h₂.le
    have hy' : D.height a b (D.x v) = D.y a + s * (D.y b - D.y a) := hy
    rw [hy', not_lt]
    nlinarith
  have hray : rayEdge D a b (D.x v) (D.y v) = 0 := by
    by_cases h₁ : D.x a ≤ D.x v <;> by_cases h₂ : D.x b ≤ D.x v
    · simp [rayEdge, tick, h₁, h₂]
    · simp [rayEdge, tick, key hab ha hb h₁ (not_le.1 h₂)]
    · have := key hab.symm hb ha h₂ (not_le.1 h₁)
      rw [D.height_symm hab.ne'] at this
      simp [rayEdge, tick, this]
    · simp [rayEdge, tick, h₁, h₂]
  rw [side, gap, hray]
  ring

/-! ### Marked vertices -/

/-- The marked vertex `u` comes before `w` for the potentials `p`. -/
private def Before (p : V → V → ℤ) (u w : V) : Prop := p u w - p w u = 1

/-- A stage of the sweep. The vertices outside `S` have been removed, and `W` consists of marked
vertices of `S`. For `u ∈ W`, the potential `p u` counts the signed crossings of vertical rays with
a curve that comes from above the drawing through removed vertices and ends at `u`. -/
private structure Sweep (S W : Finset V) (p : V → V → ℤ) : Prop where
  sub : W ⊆ S
  edge : ∀ u ∈ W, ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → u ≠ a → u ≠ b → p u b - p u a = side D a b u
  star : ∀ u ∈ W, ∀ a ∈ S, ∀ b ∈ S, G.Adj u a → G.Adj u b → a ≠ b →
    p u b - p u a + turn D u a b = 1 ∨ p u b - p u a + turn D u a b = -1
  total : ∀ u ∈ W, ∀ w ∈ W, u ≠ w → Before p u w ∨ Before p w u
  trans : ∀ u ∈ W, ∀ v ∈ W, ∀ w ∈ W, Before p u v → Before p v w → Before p u w

omit D in
private theorem Before.asymm {p : V → V → ℤ} {u w : V} (h : Before p u w) : ¬Before p w u := by
  unfold Before at *
  omega

omit D in
private theorem Before.ne {p : V → V → ℤ} {u w : V} (h : Before p u w) : u ≠ w := by
  rintro rfl
  exact h.asymm h

/-- A highest vertex can be marked when no vertex is. -/
private theorem sweep_top {S : Finset V} {v : V} (hv : v ∈ S) (htop : ∀ z ∈ S, D.y z ≤ D.y v) :
    Sweep D S {v} fun u z => tick (D.x z ≤ D.x u) where
  sub := by simpa using hv
  edge u hu a ha b hb hab _ _ := by
    obtain rfl := Finset.mem_singleton.1 hu
    exact side_of_top D hab (htop a ha) (htop b hb)
  star u hu a _ b _ hua hub hab := by
    have hx (w : V) (hw : G.Adj u w) : tick (D.x w ≤ D.x u) = 1 - tick (D.x u < D.x w) := by
      by_cases h : D.x u < D.x w
      · simp [tick, h, not_le.2 h]
      · simp [tick, h, not_lt.1 h]
    simp only [hx a hua, hx b hub]
    rcases turn_spec D hua hub hab with ⟨h₁, ⟨-, h₂⟩ | ⟨-, h₂⟩⟩ | ⟨h₁, h₂⟩
    · exact .inr (by simp [h₂, h₁])
    · exact .inl (by simp [h₂, h₁])
    · by_cases ha : D.x u < D.x a <;> by_cases hb : D.x u < D.x b
      · exact absurd (iff_of_true ha hb) h₁
      · simp [tick, h₂, ha, hb]
      · simp [tick, h₂, ha, hb]
      · exact absurd (iff_of_false ha hb) h₁
  total u hu w hw h := by simp_all
  trans u hu v hv w hw h₁ h₂ := by
    obtain rfl := Finset.mem_singleton.1 hu
    obtain rfl := Finset.mem_singleton.1 hv
    exact absurd rfl h₁.ne

section Step

variable {D} {S W : Finset V} {p : V → V → ℤ} (h : Sweep D S W p)

include h in
/-- Two edges between marked vertices do not cross in the order of the marked vertices. -/
private theorem Sweep.not_cross {a b c w : V} (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) (hw : w ∈ W)
    (hab : G.Adj a b) (hcw : G.Adj c w) (hac : Before p a c) (hcb : Before p c b) (hwa : w ≠ a)
    (hwb : w ≠ b) : Before p a w ∧ Before p w b := by
  have e₁ := h.edge c hc a (h.sub ha) b (h.sub hb) hab hac.ne.symm hcb.ne
  have e₂ := h.edge w hw a (h.sub ha) b (h.sub hb) hab hwa hwb
  have e₃ := h.edge a ha c (h.sub hc) w (h.sub hw) hcw hac.ne hwa.symm
  have e₄ := h.edge b hb c (h.sub hc) w (h.sub hw) hcw hcb.ne.symm hwb.symm
  have e₅ := side_exchange D hab hcw hac.ne hwa.symm hcb.ne.symm hwb.symm
  have t₁ := h.total a ha w hw hwa.symm
  have t₂ := h.total b hb w hw hwb.symm
  unfold Before at *
  omega

/-- No marked vertex lies strictly between `y` and a marked neighbour of `y`. -/
private def Free (G : SimpleGraph V) (W : Finset V) (p : V → V → ℤ) (y : V) : Prop :=
  ∀ w ∈ W, G.Adj y w → ∀ u ∈ W, ¬(Before p y u ∧ Before p u w) ∧ ¬(Before p w u ∧ Before p u y)

open scoped Classical in
include h in
private theorem Sweep.exists_free_between (n : ℕ) : ∀ a ∈ W, ∀ b ∈ W, G.Adj a b →
    ∀ c ∈ W, Before p a c → Before p c b →
      ((W.filter fun u => Before p a u ∧ Before p u b).card ≤ n) → ∃ y ∈ W, Free G W p y := by
  induction n with
  | zero =>
    intro a _ b _ _ c hc hac hcb hn
    rw [Nat.le_zero, Finset.card_eq_zero] at hn
    exact absurd (Finset.mem_filter.2 ⟨hc, hac, hcb⟩) (hn ▸ Finset.notMem_empty c)
  | succ n ih =>
    intro a ha b hb hab c hc hac hcb hn
    by_cases hfree : Free G W p c
    · exact ⟨c, hc, hfree⟩
    simp only [Free, not_forall] at hfree
    obtain ⟨w, hw, hcw, u, hu, huw⟩ := hfree
    -- the neighbour `w` lies between `a` and `b`, one of them allowed
    have hin : (w = a ∨ Before p a w) ∧ (w = b ∨ Before p w b) := by
      by_cases h₁ : w = a
      · subst h₁
        exact ⟨.inl rfl, .inr (h.trans _ ha _ hc _ hb hac hcb)⟩
      by_cases h₂ : w = b
      · subst h₂
        exact ⟨.inr (h.trans _ ha _ hc _ hb hac hcb), .inl rfl⟩
      have := h.not_cross ha hb hc hw hab hcw hac hcb h₁ h₂
      exact ⟨.inr this.1, .inr this.2⟩
    have hlt : ∀ T : Finset V, T ⊆ (W.filter fun u => Before p a u ∧ Before p u b) → c ∉ T →
        T.card ≤ n := by
      intro T hT hcT
      have hss : T ⊂ (W.filter fun u => Before p a u ∧ Before p u b) :=
        ⟨hT, fun hs => hcT (hs (Finset.mem_filter.2 ⟨hc, hac, hcb⟩))⟩
      have := Finset.card_lt_card hss
      omega
    rw [not_and_or, not_not, not_not] at huw
    rcases huw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · refine ih c hc w hw hcw u hu h₁ h₂ (hlt _ ?_ ?_)
      · intro z hz
        obtain ⟨hz, hz₁, hz₂⟩ := Finset.mem_filter.1 hz
        refine Finset.mem_filter.2 ⟨hz, h.trans _ ha _ hc _ hz hac hz₁, ?_⟩
        rcases hin.2 with rfl | hwb
        · exact hz₂
        · exact h.trans _ hz _ hw _ hb hz₂ hwb
      · intro hc'
        exact (Finset.mem_filter.1 hc').2.1.ne rfl
    · refine ih w hw c hc hcw.symm u hu h₁ h₂ (hlt _ ?_ ?_)
      · intro z hz
        obtain ⟨hz, hz₁, hz₂⟩ := Finset.mem_filter.1 hz
        refine Finset.mem_filter.2 ⟨hz, ?_, h.trans _ hz _ hc _ hb hz₂ hcb⟩
        rcases hin.1 with rfl | hwa
        · exact hz₁
        · exact h.trans _ ha _ hw _ hz hwa hz₁
      · intro hc'
        exact (Finset.mem_filter.1 hc').2.2.ne rfl

include h in
private theorem Sweep.exists_free (hW : W.Nonempty) : ∃ y ∈ W, Free G W p y := by
  obtain ⟨y, hy⟩ := hW
  by_cases hfree : Free G W p y
  · exact ⟨y, hy, hfree⟩
  simp only [Free, not_forall] at hfree
  obtain ⟨w, hw, hyw, u, hu, huw⟩ := hfree
  rw [not_and_or, not_not, not_not] at huw
  rcases huw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact h.exists_free_between _ y hy w hw hyw u hu h₁ h₂ le_rfl
  · exact h.exists_free_between _ w hw y hy hyw.symm u hu h₁ h₂ le_rfl

open scoped Classical in
/-- The marked vertices after the removal of `y`: its neighbours are marked. -/
private noncomputable def nextMarked (G : SimpleGraph V) (S W : Finset V) (y : V) : Finset V :=
  (S.erase y).filter fun u => u ∈ W ∨ G.Adj y u

open scoped Classical in
/-- The potentials after the removal of `y`: a new marked vertex continues the curve of `y`. -/
private noncomputable def nextPot (D : Drawing G) (W : Finset V) (p : V → V → ℤ) (y : V) :
    V → V → ℤ :=
  fun u z => if u ∈ W then p u z else p y z + side D y u z

private theorem nextPot_old {y u : V} (hu : u ∈ W) (z : V) : nextPot D W p y u z = p u z :=
  ite_eq_left hu

private theorem nextPot_new {y u : V} (hu : u ∉ W) (z : V) :
    nextPot D W p y u z = p y z + side D y u z :=
  ite_eq_right hu

private theorem before_old {y u w : V} (hu : u ∈ W) (hw : w ∈ W) :
    Before (nextPot D W p y) u w ↔ Before p u w := by
  rw [Before, Before, nextPot_old hu, nextPot_old hw]

include h in
private theorem Sweep.before_new {y u w : V} (hy : y ∈ W) (hu : u ∉ W) (huS : u ∈ S)
    (hyu : G.Adj y u) (hw : w ∈ W) (hwy : w ≠ y) :
    (Before (nextPot D W p y) u w ↔ Before p y w) ∧
      (Before (nextPot D W p y) w u ↔ Before p w y) := by
  have e := h.edge w hw y (h.sub hy) u huS hyu hwy (fun h => hu (h ▸ hw))
  unfold Before
  rw [nextPot_new hu, nextPot_old hw]
  omega

open scoped Classical in
include h in
private theorem Sweep.next {y : V} (hy : y ∈ W) :
    Sweep D (S.erase y) (nextMarked G S W y) (nextPot D W p y) := by
  have mem {u : V} (hu : u ∈ nextMarked G S W y) :
      u ≠ y ∧ u ∈ S ∧ (u ∉ W → G.Adj y u) := by
    simp only [nextMarked, Finset.mem_filter, Finset.mem_erase] at hu
    exact ⟨hu.1.1, hu.1.2, fun h => hu.2.resolve_left h⟩
  have both {u w : V} (hu : u ∉ W) (hw : w ∉ W) (huS : u ∈ S) (hwS : w ∈ S) (hyu : G.Adj y u)
      (hyw : G.Adj y w) (huw : u ≠ w) :
      nextPot D W p y u w - nextPot D W p y w u = p y w - p y u + turn D y u w := by
    rw [nextPot_new hu, nextPot_new hw, turn]
    ring
  have total : ∀ u ∈ nextMarked G S W y, ∀ w ∈ nextMarked G S W y, u ≠ w →
      Before (nextPot D W p y) u w ∨ Before (nextPot D W p y) w u := by
    intro u hu w hw huw
    obtain ⟨huy, huS, hu'⟩ := mem hu
    obtain ⟨hwy, hwS, hw'⟩ := mem hw
    by_cases h₁ : u ∈ W <;> by_cases h₂ : w ∈ W
    · rw [before_old h₁ h₂, before_old h₂ h₁]
      exact h.total u h₁ w h₂ huw
    · obtain ⟨e₁, e₂⟩ := h.before_new hy h₂ hwS (hw' h₂) h₁ huy
      rw [e₁, e₂]
      exact h.total u h₁ y hy huy
    · obtain ⟨e₁, e₂⟩ := h.before_new hy h₁ huS (hu' h₁) h₂ hwy
      rw [e₁, e₂]
      exact h.total y hy w h₂ hwy.symm
    · have e := both h₁ h₂ huS hwS (hu' h₁) (hw' h₂) huw
      have s := h.star y hy u huS w hwS (hu' h₁) (hw' h₂) huw
      unfold Before
      omega
  refine ⟨fun u hu => Finset.mem_erase.2 ⟨(mem hu).1, (mem hu).2.1⟩, ?_, ?_, total, ?_⟩
  · intro u hu a ha b hb hab hua hub
    obtain ⟨huy, huS, hu'⟩ := mem hu
    obtain ⟨hay, haS⟩ := Finset.mem_erase.1 ha
    obtain ⟨hby, hbS⟩ := Finset.mem_erase.1 hb
    by_cases h₁ : u ∈ W
    · rw [nextPot_old h₁, nextPot_old h₁]
      exact h.edge u h₁ a haS b hbS hab hua hub
    · rw [nextPot_new h₁, nextPot_new h₁]
      have e₁ := h.edge y hy a haS b hbS hab hay.symm hby.symm
      have e₂ := side_exchange D hab (hu' h₁) hay hua.symm hby hub.symm
      omega
  · intro u hu a ha b hb hua hub hab
    obtain ⟨huy, huS, hu'⟩ := mem hu
    obtain ⟨hay, haS⟩ := Finset.mem_erase.1 ha
    obtain ⟨hby, hbS⟩ := Finset.mem_erase.1 hb
    by_cases h₁ : u ∈ W
    · rw [nextPot_old h₁, nextPot_old h₁]
      exact h.star u h₁ a haS b hbS hua hub hab
    · rw [nextPot_new h₁, nextPot_new h₁]
      have hyu := hu' h₁
      have e₁ := h.edge y hy u huS a haS hua huy.symm hay.symm
      have e₂ := h.edge y hy u huS b hbS hub huy.symm hby.symm
      have e₃ := turn_cycle D hua hub hyu.symm hab hby hay.symm
      have r₁ := side_rev D hyu.ne a
      have r₂ := side_rev D hyu.ne b
      unfold turn at e₃ ⊢
      omega
  · intro u hu v hv w hw huv hvw
    obtain ⟨huy, huS, hu'⟩ := mem hu
    obtain ⟨hvy, hvS, hv'⟩ := mem hv
    obtain ⟨hwy, hwS, hw'⟩ := mem hw
    have irr {a b : V} (h : Before (nextPot D W p y) a b) (h' : Before (nextPot D W p y) b a) :
        False := h.asymm h'
    by_cases h₁ : u ∈ W <;> by_cases h₂ : v ∈ W <;> by_cases h₃ : w ∈ W
    · rw [before_old h₁ h₂] at huv
      rw [before_old h₂ h₃] at hvw
      rw [before_old h₁ h₃]
      exact h.trans u h₁ v h₂ w h₃ huv hvw
    · rw [before_old h₁ h₂] at huv
      rw [(h.before_new hy h₃ hwS (hw' h₃) h₂ hvy).2] at hvw
      rw [(h.before_new hy h₃ hwS (hw' h₃) h₁ huy).2]
      exact h.trans u h₁ v h₂ y hy huv hvw
    · rw [(h.before_new hy h₂ hvS (hv' h₂) h₁ huy).2] at huv
      rw [(h.before_new hy h₂ hvS (hv' h₂) h₃ hwy).1] at hvw
      rw [before_old h₁ h₃]
      exact h.trans u h₁ y hy w h₃ huv hvw
    · rw [(h.before_new hy h₂ hvS (hv' h₂) h₁ huy).2] at huv
      rwa [(h.before_new hy h₃ hwS (hw' h₃) h₁ huy).2]
    · rw [(h.before_new hy h₁ huS (hu' h₁) h₂ hvy).1] at huv
      rw [before_old h₂ h₃] at hvw
      rw [(h.before_new hy h₁ huS (hu' h₁) h₃ hwy).1]
      exact h.trans y hy v h₂ w h₃ huv hvw
    · rw [(h.before_new hy h₁ huS (hu' h₁) h₂ hvy).1] at huv
      rw [(h.before_new hy h₃ hwS (hw' h₃) h₂ hvy).2] at hvw
      exact absurd hvw huv.asymm
    · rw [(h.before_new hy h₂ hvS (hv' h₂) h₃ hwy).1] at hvw
      rwa [(h.before_new hy h₁ huS (hu' h₁) h₃ hwy).1]
    · have huw : u ≠ w := by
        rintro rfl
        exact irr huv hvw
      have c := turn_cycle D (hu' h₁) (hv' h₂) (hw' h₃) huv.ne hvw.ne huw.symm
      have e₁ := both h₁ h₂ huS hvS (hu' h₁) (hv' h₂) huv.ne
      have e₂ := both h₂ h₃ hvS hwS (hv' h₂) (hw' h₃) hvw.ne
      have e₃ := both h₁ h₃ huS hwS (hu' h₁) (hw' h₃) huw
      have r := turn_rev D y u w
      have t := total u hu w hw huw
      unfold Before at *
      omega

/-! ### Three vertex orders -/

omit h in
/-- One of the three maps is larger at `z` than at both `a` and `b`. -/
private def Above {α : Type} [LT α] (t₁ t₂ t₃ : V → α) (a b z : V) : Prop :=
  (t₁ a < t₁ z ∧ t₁ b < t₁ z) ∨ (t₂ a < t₂ z ∧ t₂ b < t₂ z) ∨ (t₃ a < t₃ z ∧ t₃ b < t₃ z)

/-- Three orders of `S` that fit the marked vertices `W`: along the marked vertices the second one
increases and the third one decreases, and no vertex is below a marked one in both of them. -/
private structure Orders (G : SimpleGraph V) (S W : Finset V) (p : V → V → ℤ)
    (t₁ t₂ t₃ : V → ℝ) : Prop where
  edge : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∀ z ∈ S, z ≠ a → z ≠ b → Above t₁ t₂ t₃ a b z
  pair : ∀ a ∈ S, ∀ z ∈ S, z ≠ a → Above t₁ t₂ t₃ a a z
  mark : ∀ u ∈ W, ∀ z ∈ S, z ≠ u → t₂ u < t₂ z ∨ t₃ u < t₃ z
  mono : ∀ u ∈ W, ∀ w ∈ W, Before p u w → t₂ u < t₂ w ∧ t₃ w < t₃ u

/-- There is room just above the values of `f` on `L`. -/
private theorem exists_slot (T L : Finset V) (f : V → ℝ) : ∃ c, ∀ z ∈ T,
    ((∃ u ∈ L, f z ≤ f u) ∧ f z < c) ∨ ((∀ u ∈ L, f u < f z) ∧ c < f z) := by
  classical
  obtain ⟨c, h₁, h₂⟩ := Order.exists_between_finsets
    ((T.filter fun z => ∃ u ∈ L, f z ≤ f u).image f)
    ((T.filter fun z => ∀ u ∈ L, f u < f z).image f) (by
      simp only [Finset.mem_image, Finset.mem_filter]
      rintro _ ⟨z, ⟨-, u, hu, hz⟩, rfl⟩ _ ⟨w, ⟨-, hw⟩, rfl⟩
      exact hz.trans_lt (hw u hu))
  refine ⟨c, fun z hz => ?_⟩
  by_cases h : ∃ u ∈ L, f z ≤ f u
  · exact .inl ⟨h, h₁ _ (Finset.mem_image_of_mem f (Finset.mem_filter.2 ⟨hz, h⟩))⟩
  · have h' : ∀ u ∈ L, f u < f z := fun u hu => not_le.1 fun hle => h ⟨u, hu, hle⟩
    exact .inr ⟨h', h₂ _ (Finset.mem_image_of_mem f (Finset.mem_filter.2 ⟨hz, h'⟩))⟩

open scoped Classical in
include h in
/-- The orders of the next stage extend to `y`: it is last in the first order, just after its marked
predecessors in the second one and just after its marked successors in the third one. -/
private theorem Sweep.extend {y : V} (hy : y ∈ W) (hfree : Free G W p y) {t₁ t₂ t₃ : V → ℝ}
    (ho : Orders G (S.erase y) (nextMarked G S W y) (nextPot D W p y) t₁ t₂ t₃) :
    ∃ s₁ s₂ s₃, Orders G S W p s₁ s₂ s₃ := by
  obtain ⟨c₁, hc₁⟩ := exists_slot (S.erase y) (S.erase y) t₁
  obtain ⟨c₂, hc₂⟩ := exists_slot (S.erase y) (W.filter fun u => Before p u y) t₂
  obtain ⟨c₃, hc₃⟩ := exists_slot (S.erase y) (W.filter fun u => Before p y u) t₃
  have top : ∀ z ∈ S.erase y, t₁ z < c₁ := fun z hz =>
    (hc₁ z hz).elim (fun h => h.2) fun h => absurd (h.1 z hz) (lt_irrefl _)
  have old {u : V} (hu : u ∈ W) (huy : u ≠ y) : u ∈ nextMarked G S W y :=
    Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨huy, h.sub hu⟩, .inl hu⟩
  have hS {u : V} (hu : u ∈ W) (huy : u ≠ y) : u ∈ S.erase y :=
    Finset.mem_erase.2 ⟨huy, h.sub hu⟩
  have mono {u w : V} (hu : u ∈ W) (hw : w ∈ W) (huy : u ≠ y) (hwy : w ≠ y)
      (huw : Before p u w) : t₂ u < t₂ w ∧ t₃ w < t₃ u :=
    ho.mono u (old hu huy) w (old hw hwy) ((before_old hu hw).2 huw)
  have across {u w : V} (hu : u ∈ W) (hw : w ∈ W) (huy : Before p u y) (hyw : Before p y w) :
      t₂ u < t₂ w ∧ t₃ w < t₃ u :=
    mono hu hw huy.ne hyw.ne.symm (h.trans u hu y hy w hw huy hyw)
  have lo₂ {u : V} (hu : u ∈ W) (huy : Before p u y) : t₂ u < c₂ :=
    (hc₂ u (hS hu huy.ne)).elim (fun h => h.2) fun h =>
      absurd (h.1 u (Finset.mem_filter.2 ⟨hu, huy⟩)) (lt_irrefl _)
  have lo₃ {u : V} (hu : u ∈ W) (hyu : Before p y u) : t₃ u < c₃ :=
    (hc₃ u (hS hu hyu.ne.symm)).elim (fun h => h.2) fun h =>
      absurd (h.1 u (Finset.mem_filter.2 ⟨hu, hyu⟩)) (lt_irrefl _)
  have hi₂ {u : V} (hu : u ∈ W) (hyu : Before p y u) : c₂ < t₂ u := by
    rcases hc₂ u (hS hu hyu.ne.symm) with ⟨⟨v, hv, hle⟩, -⟩ | h'
    · obtain ⟨hv, hvy⟩ := Finset.mem_filter.1 hv
      exact absurd (across hv hu hvy hyu).1 (not_lt.2 hle)
    · exact h'.2
  have hi₃ {u : V} (hu : u ∈ W) (huy : Before p u y) : c₃ < t₃ u := by
    rcases hc₃ u (hS hu huy.ne) with ⟨⟨v, hv, hle⟩, -⟩ | h'
    · obtain ⟨hv, hyv⟩ := Finset.mem_filter.1 hv
      exact absurd (across hu hv huy hyv).2 (not_lt.2 hle)
    · exact h'.2
  -- no vertex is below `y` in both the second and the third order
  have hmark : ∀ z ∈ S.erase y, c₂ < t₂ z ∨ c₃ < t₃ z := by
    intro z hz
    rcases hc₂ z hz with ⟨⟨u, hu, hzu⟩, -⟩ | h₂
    swap
    · exact .inl h₂.2
    rcases hc₃ z hz with ⟨⟨v, hv, hzv⟩, -⟩ | h₃
    swap
    · exact .inr h₃.2
    obtain ⟨hu, huy⟩ := Finset.mem_filter.1 hu
    obtain ⟨hv, hyv⟩ := Finset.mem_filter.1 hv
    have huv := (across hu hv huy hyv).2
    by_cases hne : z = u
    · subst hne
      exact absurd huv (not_lt.2 hzv)
    · rcases ho.mark u (old hu huy.ne) z hz hne with h' | h'
      · exact absurd h' (not_lt.2 hzu)
      · exact absurd (huv.trans h') (not_lt.2 hzv)
  -- the edges at `y`
  have hedge : ∀ b ∈ S.erase y, G.Adj y b → ∀ z ∈ S.erase y, z ≠ b →
      (c₂ < t₂ z ∧ t₂ b < t₂ z) ∨ (c₃ < t₃ z ∧ t₃ b < t₃ z) := by
    intro b hb hyb z hz hzb
    have hb' : b ∈ nextMarked G S W y := Finset.mem_filter.2 ⟨hb, .inr hyb⟩
    have hm := ho.mark b hb' z hz hzb
    by_cases hbW : b ∈ W
    · rcases h.total b hbW y hy hyb.ne' with hby | hyb'
      · rcases hm with h' | h'
        swap
        · exact .inr ⟨(hi₃ hbW hby).trans h', h'⟩
        refine .inl ⟨?_, h'⟩
        rcases hc₂ z hz with ⟨⟨u, hu, hzu⟩, -⟩ | h₂
        swap
        · exact h₂.2
        obtain ⟨hu, huy⟩ := Finset.mem_filter.1 hu
        exfalso
        by_cases hub : u = b
        · subst hub
          exact not_lt.2 hzu h'
        rcases h.total u hu b hbW hub with hlt | hlt
        · exact not_lt.2 hzu ((mono hu hbW huy.ne hby.ne hlt).1.trans h')
        · exact (hfree b hbW hyb u hu).2 ⟨hlt, huy⟩
      · rcases hm with h' | h'
        · exact .inl ⟨(hi₂ hbW hyb').trans h', h'⟩
        refine .inr ⟨?_, h'⟩
        rcases hc₃ z hz with ⟨⟨u, hu, hzu⟩, -⟩ | h₃
        swap
        · exact h₃.2
        obtain ⟨hu, hyu⟩ := Finset.mem_filter.1 hu
        exfalso
        by_cases hub : u = b
        · subst hub
          exact not_lt.2 hzu h'
        rcases h.total u hu b hbW hub with hlt | hlt
        · exact (hfree b hbW hyb u hu).1 ⟨hyu, hlt⟩
        · exact not_lt.2 hzu ((mono hbW hu hyb'.ne.symm hyu.ne.symm hlt).2.trans h')
    · have hbS := (Finset.mem_erase.1 hb).2
      have hb₂ : c₂ < t₂ b := by
        rcases hc₂ b hb with ⟨⟨u, hu, hle⟩, -⟩ | h₂
        swap
        · exact h₂.2
        obtain ⟨hu, huy⟩ := Finset.mem_filter.1 hu
        have := ho.mono u (old hu huy.ne) b hb'
          ((h.before_new hy hbW hbS hyb hu huy.ne).2.2 huy)
        exact absurd this.1 (not_lt.2 hle)
      have hb₃ : c₃ < t₃ b := by
        rcases hc₃ b hb with ⟨⟨u, hu, hle⟩, -⟩ | h₃
        swap
        · exact h₃.2
        obtain ⟨hu, hyu⟩ := Finset.mem_filter.1 hu
        have := ho.mono b hb' u (old hu hyu.ne.symm)
          ((h.before_new hy hbW hbS hyb hu hyu.ne.symm).1.2 hyu)
        exact absurd this.2 (not_lt.2 hle)
      exact hm.imp (fun h' => ⟨hb₂.trans h', h'⟩) fun h' => ⟨hb₃.trans h', h'⟩
  have up (t : V → ℝ) (c : ℝ) {v : V} (hv : v ≠ y) : Function.update t y c v = t v :=
    Function.update_of_ne hv _ _
  have at_y (t : V → ℝ) (c : ℝ) : Function.update t y c y = c := Function.update_self _ _ _
  refine ⟨Function.update t₁ y c₁, Function.update t₂ y c₂, Function.update t₃ y c₃,
    ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab z hz hza hzb
    by_cases hay : a = y
    · subst hay
      have hb' := Finset.mem_erase.2 ⟨hab.ne', hb⟩
      have := hedge b hb' hab z (Finset.mem_erase.2 ⟨hza, hz⟩) hzb
      simp only [Above, at_y, up _ _ hab.ne', up _ _ hza]
      exact .inr this
    by_cases hby : b = y
    · subst hby
      have ha' := Finset.mem_erase.2 ⟨hab.ne, ha⟩
      have := hedge a ha' hab.symm z (Finset.mem_erase.2 ⟨hzb, hz⟩) hza
      simp only [Above, at_y, up _ _ hab.ne, up _ _ hzb]
      exact .inr (this.imp And.symm And.symm)
    by_cases hzy : z = y
    · subst hzy
      simp only [Above, at_y, up _ _ hay, up _ _ hby]
      exact .inl ⟨top a (Finset.mem_erase.2 ⟨hay, ha⟩), top b (Finset.mem_erase.2 ⟨hby, hb⟩)⟩
    · simp only [Above, up _ _ hay, up _ _ hby, up _ _ hzy]
      exact ho.edge a (Finset.mem_erase.2 ⟨hay, ha⟩) b (Finset.mem_erase.2 ⟨hby, hb⟩) hab z
        (Finset.mem_erase.2 ⟨hzy, hz⟩) hza hzb
  · intro a ha z hz hza
    by_cases hay : a = y
    · subst hay
      simp only [Above, at_y, up _ _ hza, and_self]
      exact .inr (hmark z (Finset.mem_erase.2 ⟨hza, hz⟩))
    by_cases hzy : z = y
    · subst hzy
      simp only [Above, at_y, up _ _ hay, and_self]
      exact .inl (top a (Finset.mem_erase.2 ⟨hay, ha⟩))
    · simp only [Above, up _ _ hay, up _ _ hzy]
      exact ho.pair a (Finset.mem_erase.2 ⟨hay, ha⟩) z (Finset.mem_erase.2 ⟨hzy, hz⟩) hza
  · intro u hu z hz hzu
    by_cases huy : u = y
    · subst huy
      simp only [at_y, up _ _ hzu]
      exact hmark z (Finset.mem_erase.2 ⟨hzu, hz⟩)
    by_cases hzy : z = y
    · subst hzy
      simp only [at_y, up _ _ huy]
      exact (h.total u hu z hy huy).imp (lo₂ hu) (lo₃ hu)
    · simp only [up _ _ huy, up _ _ hzy]
      exact ho.mark u (old hu huy) z (Finset.mem_erase.2 ⟨hzy, hz⟩) hzu
  · intro u hu w hw huw
    by_cases huy : u = y
    · subst huy
      simp only [at_y, up _ _ huw.ne.symm]
      exact ⟨hi₂ hw huw, lo₃ hw huw⟩
    by_cases hwy : w = y
    · subst hwy
      simp only [at_y, up _ _ huy]
      exact ⟨lo₂ hu huw, hi₃ hu huw⟩
    · simp only [up _ _ huy, up _ _ hwy]
      exact mono hu hw huy hwy huw

end Step

private theorem exists_orders (n : ℕ) : ∀ (S W : Finset V) (p : V → V → ℤ), S.card ≤ n →
    Sweep D S W p → ∃ t₁ t₂ t₃, Orders G S W p t₁ t₂ t₃ := by
  classical
  have empty (W : Finset V) (p : V → V → ℤ) (h : Sweep D ∅ W p) :
      ∃ t₁ t₂ t₃, Orders G ∅ W p t₁ t₂ t₃ :=
    ⟨0, 0, 0, by simp, by simp, by simp, fun u hu => absurd (h.sub hu) (Finset.notMem_empty u)⟩
  induction n with
  | zero =>
    intro S W p hS h
    obtain rfl := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
    exact empty W p h
  | succ n ih =>
    have main : ∀ (S W : Finset V) (p : V → V → ℤ), S.card ≤ n + 1 → W.Nonempty →
        Sweep D S W p → ∃ t₁ t₂ t₃, Orders G S W p t₁ t₂ t₃ := by
      intro S W p hS hW h
      obtain ⟨y, hy, hf⟩ := h.exists_free hW
      obtain ⟨t₁, t₂, t₃, ho⟩ := ih _ _ _
        (by rw [Finset.card_erase_of_mem (h.sub hy)]; omega) (h.next hy)
      exact h.extend hy hf ho
    intro S W p hS h
    rcases W.eq_empty_or_nonempty with rfl | hW
    · rcases S.eq_empty_or_nonempty with rfl | hne
      · exact empty ∅ p h
      · obtain ⟨v, hv, htop⟩ := S.exists_max_image D.y hne
        obtain ⟨t₁, t₂, t₃, ho⟩ := main S {v} _ hS (Finset.singleton_nonempty v)
          (sweep_top D hv htop)
        exact ⟨t₁, t₂, t₃, ho.edge, ho.pair, by simp, by simp⟩
    · exact main S W p hS hW h

/-- A planar graph has three rankings of its vertices such that, for each edge, every other vertex
is above both endpoints in one of them, and each vertex is above each other one in one of them. -/
private theorem exists_ranks {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.IsPlanar) :
    ∃ r₁ r₂ r₃ : V → ℕ,
      (∀ v, r₁ v ≤ Fintype.card V ∧ r₂ v ≤ Fintype.card V ∧ r₃ v ≤ Fintype.card V) ∧
        (∀ a b, G.Adj a b → ∀ z, z ≠ a → z ≠ b → Above r₁ r₂ r₃ a b z) ∧
          ∀ a z, z ≠ a → Above r₁ r₂ r₃ a a z := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, 0, 0, fun v => (hV.false v).elim, fun v => (hV.false v).elim,
      fun v => (hV.false v).elim⟩
  obtain ⟨D⟩ := drawing_of_planar hG
  obtain ⟨t₁, t₂, t₃, ho⟩ := exists_orders D _ Finset.univ ∅ (fun _ _ => 0) le_rfl
    ⟨by simp, by simp, by simp, by simp, by simp⟩
  let rk (t : V → ℝ) (v : V) : ℕ := (Finset.univ.filter fun u => t u < t v).card
  have hle (t : V → ℝ) (v : V) : rk t v ≤ Fintype.card V :=
    Finset.card_le_univ _
  have hlt (t : V → ℝ) {a z : V} (h : t a < t z) : rk t a < rk t z := by
    refine Finset.card_lt_card ⟨fun u hu => ?_, fun hs => ?_⟩
    · rw [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.trans h⟩
    · exact lt_irrefl _ (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩))).2
  have up {a b z : V} (h : Above t₁ t₂ t₃ a b z) : Above (rk t₁) (rk t₂) (rk t₃) a b z :=
    h.imp (.imp (hlt _) (hlt _)) (.imp (.imp (hlt _) (hlt _)) (.imp (hlt _) (hlt _)))
  exact ⟨rk t₁, rk t₂, rk t₃, fun v => ⟨hle _ v, hle _ v, hle _ v⟩,
    fun a b hab z ha hb => up (ho.edge a (Finset.mem_univ a) b (Finset.mem_univ b) hab z
      (Finset.mem_univ z) ha hb),
    fun a z ha => up (ho.pair a (Finset.mem_univ a) z (Finset.mem_univ z) ha)⟩

end Rays

/-! ### A drawing from three rankings -/

section Realize

variable {V : Type} {r₁ r₂ r₃ : V → ℕ}

private theorem three_mul_pow_le {m n : ℕ} (h : m < n) : 3 * (3 : ℝ) ^ m ≤ 3 ^ n := by
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) h

private theorem coef_le {a b z d α β γ δ : ℝ} (hz : 0 < z) (hd : 0 ≤ d) (ha : 3 * a ≤ z)
    (hb : 3 * b ≤ z) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (h : α * a + β * b = γ * z + δ * d) :
    3 * γ ≤ α + β := by
  have h₁ := mul_le_mul_of_nonneg_left ha hα
  have h₂ := mul_le_mul_of_nonneg_left hb hβ
  have h₃ := mul_nonneg hδ hd
  refine le_of_mul_le_mul_right ?_ hz
  linarith

/-- The point `α a + β b = γ c + δ d` in the coordinates `3 ^ rⱼ`. -/
private def Meet (r₁ r₂ r₃ : V → ℕ) (α β γ δ : ℝ) (a b c d : V) : Prop :=
  α * 3 ^ r₁ a + β * 3 ^ r₁ b = γ * 3 ^ r₁ c + δ * 3 ^ r₁ d ∧
    α * 3 ^ r₂ a + β * 3 ^ r₂ b = γ * 3 ^ r₂ c + δ * 3 ^ r₂ d ∧
      α * 3 ^ r₃ a + β * 3 ^ r₃ b = γ * 3 ^ r₃ c + δ * 3 ^ r₃ d

private theorem Above.coef_le {a b z d : V} {α β γ δ : ℝ} (h : Above r₁ r₂ r₃ a b z)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (e : Meet r₁ r₂ r₃ α β γ δ a b z d) :
    3 * γ ≤ α + β := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ChinesePostmanMixedGraphsPlanarDegreeThree.coef_le (by positivity) (by positivity)
      (three_mul_pow_le h₁) (three_mul_pow_le h₂) hα hβ hδ e.1
  · exact ChinesePostmanMixedGraphsPlanarDegreeThree.coef_le (by positivity) (by positivity)
      (three_mul_pow_le h₁) (three_mul_pow_le h₂) hα hβ hδ e.2.1
  · exact ChinesePostmanMixedGraphsPlanarDegreeThree.coef_le (by positivity) (by positivity)
      (three_mul_pow_le h₁) (three_mul_pow_le h₂) hα hβ hδ e.2.2

private theorem Meet.symm {α β γ δ : ℝ} {a b c d : V} (e : Meet r₁ r₂ r₃ α β γ δ a b c d) :
    Meet r₁ r₂ r₃ γ δ α β c d a b :=
  ⟨e.1.symm, e.2.1.symm, e.2.2.symm⟩

private theorem Meet.swap {α β γ δ : ℝ} {a b c d : V} (e : Meet r₁ r₂ r₃ α β γ δ a b c d) :
    Meet r₁ r₂ r₃ α β δ γ a b d c := by
  obtain ⟨h₁, h₂, h₃⟩ := e
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Edges without a common endpoint do not meet. -/
private theorem Meet.disjoint {α β γ δ : ℝ} {a b c d : V} (e : Meet r₁ r₂ r₃ α β γ δ a b c d)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hc : Above r₁ r₂ r₃ a b c)
    (hd : Above r₁ r₂ r₃ a b d) (ha : Above r₁ r₂ r₃ c d a) (hb : Above r₁ r₂ r₃ c d b) :
    α = 0 ∧ β = 0 := by
  have h₁ := hc.coef_le hα hβ hδ e
  have h₂ := hd.coef_le hα hβ hγ e.swap
  have h₃ := ha.coef_le hγ hδ hβ e.symm
  have h₄ := hb.coef_le hγ hδ hα e.symm.swap
  constructor <;> linarith

private theorem Meet.shared_aux {κ β δ : ℝ} {s a b : V} (e : Meet r₁ r₂ r₃ κ β 0 δ s a s b)
    (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (ha : Above r₁ r₂ r₃ s b a)
    (hb : Above r₁ r₂ r₃ s a b) (hs : Above r₁ r₂ r₃ b b s) : β = 0 ∧ δ = 0 := by
  have h₁ := ha.coef_le le_rfl hδ hκ e.symm.swap
  have h₂ := hb.coef_le hκ hβ le_rfl e.swap
  have h₃ : 3 * κ ≤ δ + 0 := hs.coef_le (d := a) hδ le_rfl hβ (by
    obtain ⟨h₁, h₂, h₃⟩ := e
    exact ⟨by linarith, by linarith, by linarith⟩)
  constructor <;> linarith

/-- Edges with one common endpoint meet only there. -/
private theorem Meet.shared {α β γ δ : ℝ} {s a b : V} (e : Meet r₁ r₂ r₃ α β γ δ s a s b)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (ha : Above r₁ r₂ r₃ s b a) (hb : Above r₁ r₂ r₃ s a b)
    (hsa : Above r₁ r₂ r₃ a a s) (hsb : Above r₁ r₂ r₃ b b s) : β = 0 ∧ δ = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := e
  rcases le_total γ α with h | h
  · exact Meet.shared_aux (κ := α - γ) (s := s) (a := a) (b := b)
      ⟨by linarith, by linarith, by linarith⟩ (sub_nonneg.2 h) hβ hδ ha hb hsb
  · exact (Meet.shared_aux (κ := γ - α) (s := s) (a := b) (b := a)
      ⟨by linarith, by linarith, by linarith⟩ (sub_nonneg.2 h) hδ hβ hb ha hsa).symm

private noncomputable def total (r₁ r₂ r₃ : V → ℕ) (v : V) : ℝ :=
  3 ^ r₁ v + 3 ^ r₂ v + 3 ^ r₃ v

/-- The point of the triangle with barycentric coordinates `3 ^ rⱼ v`, up to scaling. -/
private noncomputable def place (r₁ r₂ r₃ : V → ℕ) (v : V) : ℝ × ℝ :=
  (3 ^ r₁ v / total r₁ r₂ r₃ v, 3 ^ r₂ v / total r₁ r₂ r₃ v)

private theorem total_pos (v : V) : 0 < total r₁ r₂ r₃ v := by
  unfold total
  positivity

private theorem segment_coords {a b : V} {q : ℝ × ℝ}
    (hq : q ∈ Segment (place r₁ r₂ r₃ a) (place r₁ r₂ r₃ b)) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α * 3 ^ r₁ a + β * 3 ^ r₁ b = q.1 ∧
      α * 3 ^ r₂ a + β * 3 ^ r₂ b = q.2 ∧ α * 3 ^ r₃ a + β * 3 ^ r₃ b = 1 - q.1 - q.2 ∧
        (β = 0 → q = place r₁ r₂ r₃ a) ∧ (α = 0 → q = place r₁ r₂ r₃ b) := by
  obtain ⟨t, h0, h1, hx, hy⟩ := hq
  have ha := total_pos (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) a
  have hb := total_pos (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) b
  have ea : (3 : ℝ) ^ r₃ a / total r₁ r₂ r₃ a =
      1 - 3 ^ r₁ a / total r₁ r₂ r₃ a - 3 ^ r₂ a / total r₁ r₂ r₃ a := by
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, ← add_div, ← add_div, div_eq_one_iff_eq ha.ne', total]
    ring
  have eb : (3 : ℝ) ^ r₃ b / total r₁ r₂ r₃ b =
      1 - 3 ^ r₁ b / total r₁ r₂ r₃ b - 3 ^ r₂ b / total r₁ r₂ r₃ b := by
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, ← add_div, ← add_div, div_eq_one_iff_eq hb.ne', total]
    ring
  simp only [place] at hx hy ⊢
  refine ⟨(1 - t) / total r₁ r₂ r₃ a, t / total r₁ r₂ r₃ b, div_nonneg (sub_nonneg.2 h1) ha.le,
    div_nonneg h0 hb.le, ?_, ?_, ?_, fun h => ?_, fun h => ?_⟩
  · rw [hx]
    ring
  · rw [hy]
    ring
  · rw [hx, hy]
    linear_combination (1 - t) * ea + t * eb
  · have ht : t = 0 := (div_eq_zero_iff.1 h).resolve_right hb.ne'
    exact Prod.ext (by simp [hx, ht]) (by simp [hy, ht])
  · have ht : t = 1 := by linarith [(div_eq_zero_iff.1 h).resolve_right ha.ne']
    exact Prod.ext (by simp [hx, ht]) (by simp [hy, ht])

/-- A graph whose edges join vertices of `U` is planar when three rankings of `U` put, for each
edge, every other vertex of `U` above both endpoints in one of them, and each vertex of `U` above
each other one in one of them. The vertices outside `U` are isolated and are placed elsewhere. -/
private theorem planar_of_ranks {G : SimpleGraph V} (U : Set V) (e : V → ℕ)
    (he : Function.Injective e) (hU : ∀ a b, G.Adj a b → a ∈ U)
    (hedge : ∀ a b, G.Adj a b → ∀ z ∈ U, z ≠ a → z ≠ b → Above r₁ r₂ r₃ a b z)
    (hpair : ∀ a ∈ U, ∀ z ∈ U, z ≠ a → Above r₁ r₂ r₃ a a z) : G.IsPlanar := by
  classical
  let f : V → ℝ × ℝ := fun v => if v ∈ U then place r₁ r₂ r₃ v else (2 + (e v : ℝ), 0)
  have hin {v : V} (hv : v ∈ U) : f v = place r₁ r₂ r₃ v := ite_eq_left hv
  have hout {v : V} (hv : v ∉ U) : f v = (2 + (e v : ℝ), 0) := ite_eq_right hv
  have hfst (v : V) : (place r₁ r₂ r₃ v).1 ≤ 1 := by
    refine (div_le_one (total_pos v)).2 ?_
    have h₂ : (0 : ℝ) < 3 ^ r₂ v := by positivity
    have h₃ : (0 : ℝ) < 3 ^ r₃ v := by positivity
    unfold total
    linarith
  have hfar {u v : V} (hu : u ∈ U) (hv : v ∉ U) : f u ≠ f v := by
    intro h
    have h' := congrArg Prod.fst h
    rw [hin hu, hout hv] at h'
    have := hfst u
    have : (0 : ℝ) ≤ e v := Nat.cast_nonneg _
    simp only at h'
    linarith
  have hinj : Function.Injective f := by
    intro u v huv
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
    · by_contra hne
      have hq : f v ∈ Segment (place r₁ r₂ r₃ u) (place r₁ r₂ r₃ u) :=
        ⟨0, le_rfl, zero_le_one, by rw [← huv, hin hu]; ring, by rw [← huv, hin hu]; ring⟩
      have hq' : f v ∈ Segment (place r₁ r₂ r₃ v) (place r₁ r₂ r₃ v) :=
        ⟨0, le_rfl, zero_le_one, by rw [hin hv]; ring, by rw [hin hv]; ring⟩
      obtain ⟨α, β, hα, hβ, h₁, h₂, h₃, -, -⟩ := segment_coords hq
      obtain ⟨γ, δ, hγ, hδ, k₁, k₂, k₃, -, -⟩ := segment_coords hq'
      have m : Meet r₁ r₂ r₃ α β γ δ u u v v :=
        ⟨h₁.trans k₁.symm, h₂.trans k₂.symm, h₃.trans k₃.symm⟩
      obtain ⟨rfl, rfl⟩ := m.disjoint hα hβ hγ hδ (hpair u hu v hv (Ne.symm hne))
        (hpair u hu v hv (Ne.symm hne)) (hpair v hv u hu hne) (hpair v hv u hu hne)
      linarith
    · exact absurd huv (hfar hu hv)
    · exact absurd huv.symm (hfar hv hu)
    · rw [hout hu, hout hv, Prod.mk.injEq] at huv
      exact he (by exact_mod_cast add_left_cancel huv.1)
  refine .inr ⟨f, hinj, fun v w h => hinj.ne h.ne, ?_⟩
  intro v w x y hvw hxy hne q hq
  have hv := hU v w hvw
  have hw := hU w v hvw.symm
  have hx := hU x y hxy
  have hy := hU y x hxy.symm
  rw [hin hv, hin hw, hin hx, hin hy] at hq ⊢
  obtain ⟨α, β, hα, hβ, h₁, h₂, h₃, hβ0, hα0⟩ := segment_coords hq.1
  obtain ⟨γ, δ, hγ, hδ, k₁, k₂, k₃, hδ0, hγ0⟩ := segment_coords hq.2
  have m : Meet r₁ r₂ r₃ α β γ δ v w x y :=
    ⟨h₁.trans k₁.symm, h₂.trans k₂.symm, h₃.trans k₃.symm⟩
  have pair_ne {a b s : V} (h : ({s, a} : Set V) ≠ {s, b}) : a ≠ b := by
    rintro rfl
    exact h rfl
  have go {s a b : V} {α β γ δ : ℝ} (m : Meet r₁ r₂ r₃ α β γ δ s a s b) (hβ : 0 ≤ β)
      (hδ : 0 ≤ δ) (hsa : G.Adj s a) (hsb : G.Adj s b) (hab : a ≠ b) : β = 0 ∧ δ = 0 :=
    m.shared hβ hδ (hedge s b hsb a (hU a s hsa.symm) hsa.ne' hab)
      (hedge s a hsa b (hU b s hsb.symm) hsb.ne' hab.symm)
      (hpair a (hU a s hsa.symm) s (hU s a hsa) hsa.ne)
      (hpair b (hU b s hsb.symm) s (hU s b hsb) hsb.ne)
  by_cases hvx : v = x
  · subst hvx
    obtain ⟨h, h'⟩ := go m hβ hδ hvw hxy (pair_ne hne)
    exact ⟨.inl (hβ0 h), .inl (hδ0 h')⟩
  by_cases hvy : v = y
  · subst hvy
    rw [Set.pair_comm x v] at hne
    obtain ⟨h, h'⟩ := go m.swap hβ hγ hvw hxy.symm (pair_ne hne)
    exact ⟨.inl (hβ0 h), .inr (hγ0 h')⟩
  by_cases hwx : w = x
  · subst hwx
    rw [Set.pair_comm v w] at hne
    obtain ⟨h, h'⟩ := go m.symm.swap.symm hα hδ hvw.symm hxy (pair_ne hne)
    exact ⟨.inr (hα0 h), .inl (hδ0 h')⟩
  by_cases hwy : w = y
  · subst hwy
    rw [Set.pair_comm v w, Set.pair_comm x w] at hne
    obtain ⟨h, h'⟩ := go m.swap.symm.swap.symm hα hγ hvw.symm hxy.symm (pair_ne hne)
    exact ⟨.inr (hα0 h), .inr (hγ0 h')⟩
  obtain ⟨rfl, rfl⟩ := m.disjoint hα hβ hγ hδ (hedge v w hvw x hx (Ne.symm hvx) (Ne.symm hwx))
    (hedge v w hvw y hy (Ne.symm hvy) (Ne.symm hwy)) (hedge x y hxy v hv hvx hvy)
    (hedge x y hxy w hw hwx hwy)
  linarith

end Realize

/-! ### The check -/

section Check

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize polyLengthLe)

/-- An edge with its length. -/
private abbrev Edge := ℕ × ℕ × ℕ

/-- A vertex and its three ranks. -/
private abbrev Entry := ℕ × ℕ × ℕ × ℕ

/-- One of the ranks of `r` is larger than those of `p` and `q`. -/
private def over (p q r : Entry) : Bool :=
  (decide (p.2.1 < r.2.1) && decide (q.2.1 < r.2.1)) ||
    ((decide (p.2.2.1 < r.2.2.1) && decide (q.2.2.1 < r.2.2.1)) ||
      (decide (p.2.2.2 < r.2.2.2) && decide (q.2.2.2 < r.2.2.2)))

/-- The vertex `v` is an endpoint of `e`. -/
private def meets (v : ℕ) (e : Edge) : Bool := decide (e.1 = v) || decide (e.2.1 = v)

/-- All lengths are equal, and every endpoint is an endpoint of at most three edges. -/
private def shapeOk (es : List Edge) : Bool :=
  (es.all fun e => es.all fun f => decide (e.2.2 = f.2.2)) &&
    es.all fun e => decide (es.countP (meets e.1) < 4) && decide (es.countP (meets e.2.1) < 4)

/-- Every endpoint is ranked; each ranked vertex is above each other one in some rank; and for each
edge every ranked vertex that is no endpoint is above both endpoints in some rank. -/
private def rankOk (es : List Edge) (C : List Entry) : Bool :=
  (es.all fun e => (C.any fun p => decide (p.1 = e.1)) && C.any fun p => decide (p.1 = e.2.1)) &&
    ((C.all fun p => C.all fun r => decide (r.1 = p.1) || over p p r) &&
      es.all fun e => C.all fun p => C.all fun q => C.all fun r =>
        !(decide (p.1 = e.1) && decide (q.1 = e.2.1)) || (meets r.1 e || over p q r))

private def check (i : ChinesePostmanMixedGraphsInstance) (C : List Entry) : Bool :=
  shapeOk (i.2.1 ++ i.2.2.1) && rankOk (i.2.1 ++ i.2.2.1) C

/-! ### The check is polynomial-time -/

variable {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]

private theorem polyCountP {h : α → List δ} {f : α → δ → Bool} (hh : PolyRaw h)
    (hf : PolyRaw fun p : α × δ => f p.1 p.2) : PolyRaw fun a => (h a).countP (f a) := by
  have hs : PolyRaw fun p : α × δ => if f p.1 p.2 then [true] else [] :=
    .ite hf (.const [true]) (.const [])
  refine ((PolyRaw.listFlatMap (f := fun a d => if f a d then [true] else []) hh hs).comp
    PolyRaw.length).congr fun a => ?_
  induction h a with
  | nil => rfl
  | cons d l ih => cases hd : f a d <;> simp_all

private theorem polyLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) :=
  (hf.pair hg).comp .natLt

private theorem polyEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) :=
  (hf.pair hg).comp .natEq

private theorem polyNot {f : α → Bool} (hf : PolyRaw f) : PolyRaw fun a => !f a :=
  .boolOp (fun b _ => !b) hf hf

private theorem polyAll {h : α → List δ} {f : α → δ → Bool} (hh : PolyRaw h)
    (hf : PolyRaw fun p : α × δ => f p.1 p.2) : PolyRaw fun a => (h a).all (f a) := by
  refine (polyEq (polyCountP (f := fun a d => !f a d) hh (polyNot hf)) (.const 0)).congr
    fun a => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.countP_eq_zero, List.all_eq_true]
  simp

private theorem polyAny {h : α → List δ} {f : α → δ → Bool} (hh : PolyRaw h)
    (hf : PolyRaw fun p : α × δ => f p.1 p.2) : PolyRaw fun a => (h a).any (f a) := by
  refine (polyLt (.const 0) (polyCountP hh hf)).congr fun a => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.countP_pos_iff, List.any_eq_true]

private theorem polyOver {p q r : α → Entry} (hp : PolyRaw p) (hq : PolyRaw q) (hr : PolyRaw r) :
    PolyRaw fun a => over (p a) (q a) (r a) := by
  have h₁ {s : α → Entry} (hs : PolyRaw s) : PolyRaw fun a => (s a).2.1 := (hs.comp .snd).comp .fst
  have h₂ {s : α → Entry} (hs : PolyRaw s) : PolyRaw fun a => (s a).2.2.1 :=
    ((hs.comp .snd).comp .snd).comp .fst
  have h₃ {s : α → Entry} (hs : PolyRaw s) : PolyRaw fun a => (s a).2.2.2 :=
    ((hs.comp .snd).comp .snd).comp .snd
  exact .boolOp or (.boolOp and (polyLt (h₁ hp) (h₁ hr)) (polyLt (h₁ hq) (h₁ hr)))
    (.boolOp or (.boolOp and (polyLt (h₂ hp) (h₂ hr)) (polyLt (h₂ hq) (h₂ hr)))
      (.boolOp and (polyLt (h₃ hp) (h₃ hr)) (polyLt (h₃ hq) (h₃ hr))))

private theorem polyMeets {v : α → ℕ} {e : α → Edge} (hv : PolyRaw v) (he : PolyRaw e) :
    PolyRaw fun a => meets (v a) (e a) :=
  .boolOp or (polyEq (he.comp .fst) hv) (polyEq ((he.comp .snd).comp .fst) hv)

private theorem polyShapeOk {es : α → List Edge} (hes : PolyRaw es) :
    PolyRaw fun a => shapeOk (es a) := by
  have count {v : α × Edge → ℕ} (hv : PolyRaw v) :
      PolyRaw fun s : α × Edge => decide ((es s.1).countP (meets (v s)) < 4) :=
    polyLt (polyCountP (PolyRaw.fst.comp hes) (polyMeets (PolyRaw.fst.comp hv) .snd)) (.const 4)
  refine .boolOp and (polyAll hes (polyAll (PolyRaw.fst.comp hes) (polyEq ?_ ?_)))
    (polyAll hes (.boolOp and (count (PolyRaw.snd.comp .fst))
      (count ((PolyRaw.snd.comp .snd).comp .fst))))
  · exact ((PolyRaw.fst.comp .snd).comp .snd).comp .snd
  · exact (PolyRaw.snd.comp .snd).comp .snd

private theorem polyRankOk {es : α → List Edge} {C : α → List Entry} (hes : PolyRaw es)
    (hC : PolyRaw C) : PolyRaw fun a => rankOk (es a) (C a) := by
  refine .boolOp and (polyAll hes (.boolOp and (polyAny (PolyRaw.fst.comp hC) (polyEq
      (PolyRaw.snd.comp .fst) ((PolyRaw.fst.comp .snd).comp .fst)))
      (polyAny (PolyRaw.fst.comp hC) (polyEq (PolyRaw.snd.comp .fst)
        (((PolyRaw.fst.comp .snd).comp .snd).comp .fst)))))
    (.boolOp and (polyAll hC (polyAll (PolyRaw.fst.comp hC) (.boolOp or
      (polyEq (PolyRaw.snd.comp .fst) ((PolyRaw.fst.comp .snd).comp .fst))
      (polyOver (PolyRaw.fst.comp .snd) (PolyRaw.fst.comp .snd) .snd)))) ?_)
  refine polyAll hes (polyAll (PolyRaw.fst.comp hC) (polyAll ((PolyRaw.fst.comp .fst).comp hC)
    (polyAll (((PolyRaw.fst.comp .fst).comp .fst).comp hC) ?_)))
  -- the edge and the three entries of the innermost check
  have he : PolyRaw fun s : (((α × Edge) × Entry) × Entry) × Entry => s.1.1.1.2 :=
    ((PolyRaw.fst.comp .fst).comp .fst).comp .snd
  have hp : PolyRaw fun s : (((α × Edge) × Entry) × Entry) × Entry => s.1.1.2 :=
    (PolyRaw.fst.comp .fst).comp .snd
  have hq : PolyRaw fun s : (((α × Edge) × Entry) × Entry) × Entry => s.1.2 := PolyRaw.fst.comp .snd
  exact .boolOp or (polyNot (.boolOp and (polyEq (hp.comp .fst) (he.comp .fst))
    (polyEq (hq.comp .fst) ((he.comp .snd).comp .fst))))
    (.boolOp or (polyMeets (PolyRaw.snd.comp .fst) he) (polyOver hp hq .snd))

private theorem polyCheck :
    PolyRaw fun q : ChinesePostmanMixedGraphsInstance × List Entry => check q.1 q.2 := by
  have hes : PolyRaw fun q : ChinesePostmanMixedGraphsInstance × List Entry =>
      q.1.2.1 ++ q.1.2.2.1 :=
    .append ((PolyRaw.fst.comp .snd).comp .fst) (((PolyRaw.fst.comp .snd).comp .snd).comp .fst)
  exact .boolOp and (polyShapeOk hes) (polyRankOk hes .snd)

/-! ### The check is correct -/

/-- `shapeOk` says that all lengths are equal and all degrees are at most three. -/
private theorem shapeOk_iff {es : List Edge} : shapeOk es = true ↔
    (∃ c, ∀ e ∈ es, e.2.2 = c) ∧
      ∀ v, es.countP (fun e => decide (e.1 = v ∨ e.2.1 = v)) ≤ 3 := by
  have hm (v : ℕ) : (fun e : Edge => decide (e.1 = v ∨ e.2.1 = v)) = meets v :=
    funext fun e => Bool.decide_or _ _
  simp only [shapeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, hm]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, fun v => ?_⟩
    · cases es with
      | nil => exact ⟨0, by simp⟩
      | cons e es => exact ⟨e.2.2, fun f hf => h₁ f hf e List.mem_cons_self⟩
    · rcases Nat.eq_zero_or_pos (es.countP (meets v)) with h | h
      · omega
      · obtain ⟨e, he, hv⟩ := List.countP_pos_iff.1 h
        have := h₂ e he
        simp only [meets, Bool.or_eq_true, decide_eq_true_eq] at hv
        rcases hv with rfl | rfl <;> omega
  · rintro ⟨⟨c, hc⟩, h⟩
    exact ⟨fun e he f hf => (hc e he).trans (hc f hf).symm,
      fun e _ => ⟨Nat.lt_succ_of_le (h _), Nat.lt_succ_of_le (h _)⟩⟩

private theorem over_iff {p q r : Entry} : over p q r = true ↔
    Above (fun s : Entry => s.2.1) (fun s => s.2.2.1) (fun s => s.2.2.2) p q r := by
  simp [over, Above]

private theorem rankOk_iff {es : List Edge} {C : List Entry} : rankOk es C = true ↔
    (∀ e ∈ es, (∃ p ∈ C, p.1 = e.1) ∧ ∃ p ∈ C, p.1 = e.2.1) ∧
      (∀ p ∈ C, ∀ r ∈ C, r.1 ≠ p.1 → over p p r = true) ∧
        ∀ e ∈ es, ∀ p ∈ C, ∀ q ∈ C, ∀ r ∈ C, p.1 = e.1 → q.1 = e.2.1 → r.1 ≠ e.1 → r.1 ≠ e.2.1 →
          over p q r = true := by
  simp only [rankOk, meets, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · refine forall₂_congr fun p _ => forall₂_congr fun r _ => ?_
    exact or_iff_not_imp_left
  · refine forall₂_congr fun e _ => forall₂_congr fun p _ => forall₂_congr fun q _ =>
      forall₂_congr fun r _ => ?_
    rw [ne_eq, ne_eq, eq_comm (a := r.1), eq_comm (a := r.1)]
    tauto

section Correct

variable {i : ChinesePostmanMixedGraphsInstance}

private theorem adj_iff {a b : Fin i.1} : (underlyingGraph i).Adj a b ↔
    a ≠ b ∧ ∃ e ∈ i.2.1 ++ i.2.2.1, (e.1 = a ∧ e.2.1 = b) ∨ (e.1 = b ∧ e.2.1 = a) := by
  simp only [underlyingGraph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    List.mem_map, Prod.mk.injEq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
    · exact ⟨e, he, .inl h⟩
    · exact ⟨e, he, .inr h⟩
  · rintro ⟨e, he, h | h⟩
    · exact .inl ⟨e, he, h⟩
    · exact .inr ⟨e, he, h⟩

/-- The graph of an instance with ranks that pass the check is planar. -/
private theorem planar_of_rankOk {C : List Entry} (h : rankOk (i.2.1 ++ i.2.2.1) C = true) :
    (underlyingGraph i).IsPlanar := by
  classical
  obtain ⟨hcov, hpair, hedge⟩ := rankOk_iff.1 h
  -- an entry of each ranked vertex
  let pick (v : Fin i.1) : Entry := if h : ∃ p ∈ C, p.1 = (v : ℕ) then h.choose else (0, 0, 0, 0)
  have hpick {v : Fin i.1} (hv : ∃ p ∈ C, p.1 = (v : ℕ)) : pick v ∈ C ∧ (pick v).1 = v := by
    simpa only [pick, dite_eq_left hv] using hv.choose_spec
  have hends {a b : Fin i.1} (hab : (underlyingGraph i).Adj a b) :
      ∃ p ∈ C, p.1 = (a : ℕ) := by
    obtain ⟨-, e, he, ⟨h, -⟩ | ⟨-, h⟩⟩ := adj_iff.1 hab
    · exact h ▸ (hcov e he).1
    · exact h ▸ (hcov e he).2
  refine planar_of_ranks (r₁ := fun v => (pick v).2.1) (r₂ := fun v => (pick v).2.2.1)
    (r₃ := fun v => (pick v).2.2.2) {v | ∃ p ∈ C, p.1 = (v : ℕ)} Fin.val Fin.val_injective
    (fun a b hab => hends hab) ?_ ?_
  · intro a b hab z hz hza hzb
    obtain ⟨ha, ha'⟩ := hpick (hends hab)
    obtain ⟨hb, hb'⟩ := hpick (hends hab.symm)
    obtain ⟨hz, hz'⟩ := hpick hz
    have hza : (z : ℕ) ≠ a := Fin.val_injective.ne hza
    have hzb : (z : ℕ) ≠ b := Fin.val_injective.ne hzb
    obtain ⟨-, e, he, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := adj_iff.1 hab
    · exact over_iff.1 (hedge e he _ ha _ hb _ hz (by omega) (by omega) (by omega) (by omega))
    · exact (over_iff.1 (hedge e he _ hb _ ha _ hz (by omega) (by omega) (by omega)
        (by omega))).imp And.symm (.imp And.symm And.symm)
  · intro a ha z hz hza
    obtain ⟨ha, ha'⟩ := hpick ha
    obtain ⟨hz, hz'⟩ := hpick hz
    have hza : (z : ℕ) ≠ a := Fin.val_injective.ne hza
    exact over_iff.1 (hpair _ ha _ hz (by omega))

/-- The size of a list of ranks: at most two entries for each of the `m` edges, with vertices below
`n` and ranks at most `2 * m`. -/
private def Small (n m : ℕ) (C : List Entry) : Prop :=
  C.length ≤ 2 * m ∧ ∀ p ∈ C, p.1 < n ∧ p.2.1 ≤ 2 * m ∧ p.2.2.1 ≤ 2 * m ∧ p.2.2.2 ≤ 2 * m

/-- A planar instance whose edges join two different vertices below `n` has ranks that pass. -/
private theorem exists_rankOk
    (hwf : ∀ e ∈ i.2.1 ++ i.2.2.1, e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1)
    (hp : (underlyingGraph i).IsPlanar) :
    ∃ C, rankOk (i.2.1 ++ i.2.2.1) C = true ∧ Small i.1 (i.2.1 ++ i.2.2.1).length C := by
  classical
  -- the endpoints of the edges, and the graph on them
  let L : List ℕ := (i.2.1 ++ i.2.2.1).map (fun e => e.1) ++ (i.2.1 ++ i.2.2.1).map fun e => e.2.1
  have hL : L.length = 2 * (i.2.1 ++ i.2.2.1).length := by
    simp only [L, List.length_append, List.length_map]
    omega
  have mem₁ {e : Edge} (he : e ∈ i.2.1 ++ i.2.2.1) : e.1 ∈ L :=
    List.mem_append_left _ (List.mem_map_of_mem he)
  have mem₂ {e : Edge} (he : e ∈ i.2.1 ++ i.2.2.1) : e.2.1 ∈ L :=
    List.mem_append_right _ (List.mem_map_of_mem he)
  have hlt : ∀ v ∈ L, v < i.1 := by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv <;> obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
    · exact (hwf e he).1
    · exact (hwf e he).2.1
  let φ : {v // v ∈ L} → Fin i.1 := fun v => ⟨v, hlt v v.2⟩
  have hφ : Function.Injective φ := fun u v h => Subtype.ext (Fin.mk.inj h)
  obtain ⟨r₁, r₂, r₃, hle, hedge, hpair⟩ := exists_ranks (V := {v // v ∈ L})
    (G := (underlyingGraph i).comap φ) (planar_of_injective_hom hp ⟨φ, fun h => h⟩ hφ)
  have hcard : Fintype.card {v // v ∈ L} ≤ 2 * (i.2.1 ++ i.2.2.1).length := by
    rw [Fintype.card_of_subtype L.toFinset fun _ => List.mem_toFinset, ← hL]
    exact List.toFinset_card_le L
  let entry (v : {v // v ∈ L}) : Entry := (v, r₁ v, r₂ v, r₃ v)
  have get {p : Entry} (h : p ∈ L.attach.map entry) : ∃ v, entry v = p := by
    obtain ⟨v, -, h⟩ := List.mem_map.1 h
    exact ⟨v, h⟩
  have put (v : {v // v ∈ L}) : entry v ∈ L.attach.map entry :=
    List.mem_map_of_mem (List.mem_attach _ _)
  refine ⟨L.attach.map entry, rankOk_iff.2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun e he => ⟨⟨_, put ⟨_, mem₁ he⟩, rfl⟩, ⟨_, put ⟨_, mem₂ he⟩, rfl⟩⟩
  · intro p hp r hr hne
    obtain ⟨u, rfl⟩ := get hp
    obtain ⟨w, rfl⟩ := get hr
    exact over_iff.2 (hpair u w fun h => hne (congrArg Subtype.val h))
  · intro e he p hp q hq r hr h₁ h₂ h₃ h₄
    obtain ⟨u, rfl⟩ := get hp
    obtain ⟨v, rfl⟩ := get hq
    obtain ⟨w, rfl⟩ := get hr
    have h₁ : (u : ℕ) = e.1 := h₁
    have h₂ : (v : ℕ) = e.2.1 := h₂
    have h₃ : (w : ℕ) ≠ e.1 := h₃
    have h₄ : (w : ℕ) ≠ e.2.1 := h₄
    refine over_iff.2 (hedge u v (adj_iff.2 ⟨fun h => (hwf e he).2.2 ?_, e, he,
      .inl ⟨h₁.symm, h₂.symm⟩⟩) w ?_ ?_)
    · rw [← h₁, ← h₂]
      exact Fin.mk.inj h
    · rintro rfl
      exact h₃ h₁
    · rintro rfl
      exact h₄ h₂
  · simp [hL]
  · intro p hp
    obtain ⟨v, rfl⟩ := get hp
    exact ⟨hlt v v.2, (hle v).1.trans hcard, (hle v).2.1.trans hcard, (hle v).2.2.trans hcard⟩

/-- An instance with a certificate that passes satisfies the three restrictions. -/
private theorem check_sound {C : List Entry} (h : check i C = true) :
    (∃ c, ∀ e ∈ i.2.1 ++ i.2.2.1, e.2.2 = c) ∧ (underlyingGraph i).IsPlanar ∧
      ∀ v, mixedDegree i v ≤ 3 := by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h
  exact ⟨(shapeOk_iff.1 h₁).1, planar_of_rankOk h₂, (shapeOk_iff.1 h₁).2⟩

/-- A well-formed instance has a small certificate that passes. -/
private theorem check_complete (h : WellFormed i) :
    ∃ C, check i C = true ∧ Small i.1 (i.2.1 ++ i.2.2.1).length C := by
  obtain ⟨⟨hA, -, hE, -, -⟩, hc, hp, hd⟩ := h
  obtain ⟨C, hC, hs⟩ := exists_rankOk (i := i) (fun e he => (List.mem_append.1 he).elim (hA e)
    fun he => ⟨(hE e he).1, (hE e he).2.1, (hE e he).2.2.1⟩) hp
  exact ⟨C, Bool.and_eq_true_iff.2 ⟨shapeOk_iff.2 ⟨hc, hd⟩, hC⟩, hs⟩

end Correct

/-! ### The verifier -/

/-- The verifier: the certificate consists of a certificate for the unrestricted problem, checked by
its verifier `R` with the length bound `p`, and a list of ranks, checked by `check`. -/
private def verify (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (q : List Bool × List Bool) : Bool :=
  (decide ((firstFrame q.2).length ≤ p.eval q.1.length) && R (q.1, firstFrame q.2)) &&
    (bitDecode (α := ChinesePostmanMixedGraphsInstance × List Entry)
      (delimit q.1 ++ afterFrame q.2)).elim false fun s => check s.1 s.2

private theorem polyVerify (p : Polynomial ℕ) {R : List Bool × List Bool → Bool}
    (hR : IsPolyTime R) : IsPolyTime (verify p R) := by
  have hw : PolyRaw fun q : List Bool × List Bool => firstFrame q.2 :=
    PolyRaw.snd.comp (.of_bits polyFirstFrame)
  have hlen : IsPolyTime fun q : List Bool × List Bool =>
      decide ((firstFrame q.2).length ≤ p.eval q.1.length) := by
    have h := ((PolyRaw.fst.comp (.of_bits (polySize p))).pair hw).isPolyTime.comp polyLengthLe
    simpa [Function.comp_def] using h
  have hs : IsPolyTime fun q : List Bool × List Bool => delimit q.1 ++ afterFrame q.2 :=
    (PolyRaw.append (PolyRaw.fst.comp (.of_bits polyDelimit))
      (PolyRaw.snd.comp (.of_bits polyAfterFrame))).isPolyTime
  have cE := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have dE := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hc := polyCanonical_prod (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
    (polyCanonical_list cE) (polyCanonical_prod (polyCanonical_list cE) polyCanonical_nat)))
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat cE))
  have hd := polyDecodable_prod (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    (polyDecodable_list dE) (polyDecodable_prod (polyDecodable_list dE) polyDecodable_nat)))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat dE))
  exact polyCombinePair (polyCombinePair hlen ((PolyRaw.fst.pair hw).isPolyTime.comp hR))
    (hs.comp (PolyRaw.decodeElim hc hd polyCheck false))

private theorem decode_frame (x c : List Bool) :
    bitDecode (α := α × δ) (delimit x ++ c) =
      (bitDecode (α := α) x).bind fun a => (bitDecode (α := δ) c).map (Prod.mk a) := by
  change (match undelimit (delimit x ++ c) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := δ) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  dsimp only
  cases bitDecode (α := α) x <;> cases bitDecode (α := δ) c <;> rfl

/-- A list of ranks for the instance encoded by `x` has at most `62 * (|x| + 1) ^ 2` bits. -/
private theorem Small.length_le {x : List Bool} {i : ChinesePostmanMixedGraphsInstance}
    (hx : bitDecode x = some i) {C : List Entry} (h : Small i.1 (i.2.1 ++ i.2.2.1).length C) :
    (bitEncode C).length ≤ 62 * (x.length + 1) ^ 2 := by
  obtain ⟨n, A, E, B⟩ := i
  obtain ⟨u, r, rfl, hu, hr⟩ := decoded_pair_parts hx
  obtain ⟨a, r, rfl, ha, hr⟩ := decoded_pair_parts hr
  obtain ⟨e, b, rfl, he, -⟩ := decoded_pair_parts hr
  have hn := MinimumEquivalentDigraph.size_decodeNat_le u
  rw [show decodeNat u = n from Option.some.inj hu] at hn
  have ha := decoded_list_length_le ha
  have he := decoded_list_length_le he
  obtain ⟨hlen, hC⟩ := h
  simp only [List.length_append, length_delimit] at hlen hC ⊢
  set Y := 2 * u.length + 1 + (2 * a.length + 1 + (2 * e.length + 1 + b.length)) + 1 with hY
  have size_le (m : ℕ) : m.size ≤ m := Nat.size_le.2 Nat.lt_two_pow_self
  have hentry : ∀ p ∈ C, (bitEncode p).length ≤ 15 * Y := by
    rintro ⟨v, r₁, r₂, r₃⟩ hp
    obtain ⟨h₀, h₁, h₂, h₃⟩ := hC _ hp
    have k₀ := Nat.size_le_size h₀.le
    have k₁ := size_le r₁
    have k₂ := size_le r₂
    have k₃ := size_le r₃
    simp only [PolyRaw.encode_pair, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode] at *
    omega
  refine (MinimumEquivalentDigraph.length_encode_list_le C _ hentry).trans ?_
  calc C.length * (2 * (15 * Y) + 1) ≤ (2 * Y) * (31 * Y) :=
        Nat.mul_le_mul (by omega) (by omega)
    _ = 62 * Y ^ 2 := by ring

/-- **CHINESE POSTMAN FOR MIXED GRAPHS belongs to NP for planar graphs of maximum degree 3 with
equal edge lengths.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem chinesePostmanMixedGraphsPlanarDegreeThree_mem_NP :
    chinesePostmanMixedGraphsPlanarDegreeThreeDec ∈ Cslib.Complexity.NP
    := by
  classical
  obtain ⟨p, R, hR, hs⟩ := ChinesePostmanMixedGraphs.chinesePostmanMixedGraphs_mem_NP
  refine ⟨2 * p + 1 + 62 * (Polynomial.X + 1) ^ 2, verify p R, polyVerify p hR, fun x => ?_⟩
  have hs := hs x
  cases hx : bitDecode (α := ChinesePostmanMixedGraphsInstance) x with
  | none =>
    simp [chinesePostmanMixedGraphsPlanarDegreeThreeDec, hx, verify, decode_frame]
  | some i =>
    simp only [ChinesePostmanMixedGraphs.chinesePostmanMixedGraphsDec, hx,
      decide_eq_true_eq] at hs
    simp only [chinesePostmanMixedGraphsPlanarDegreeThreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, hf⟩
      obtain ⟨w, hw, hv⟩ := hs.1 ⟨hwf.1, hf⟩
      obtain ⟨C, hC, hsmall⟩ := check_complete hwf
      refine ⟨delimit w ++ bitEncode C, ?_, ?_⟩
      · have := hsmall.length_le hx
        simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
        omega
      · simp [verify, decode_frame, hx, hw, hv, hC]
    · rintro ⟨w, -, hv⟩
      simp only [verify, decode_frame, hx, Bool.and_eq_true, decide_eq_true_eq,
        Option.bind_some] at hv
      obtain ⟨⟨hw, hv⟩, hc⟩ := hv
      obtain ⟨hwf, hf⟩ := hs.2 ⟨_, hw, hv⟩
      cases hC : bitDecode (α := List Entry) (afterFrame w) with
      | none => simp [hC] at hc
      | some C => exact ⟨⟨hwf, check_sound (by simpa [hC] using hc)⟩, hf⟩

end Check

end MetaMathlibExt.Complexity.NPComplete.ChinesePostmanMixedGraphsPlanarDegreeThree
