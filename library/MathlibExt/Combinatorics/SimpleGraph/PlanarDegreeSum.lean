/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import all MathlibExt.Combinatorics.Graph.FiveColorTheorem

/-!
# The sharp planar degree-sum bound

In a horizontal sweep each edge owns one of three slots per vertex: an outgoing edge slot,
or one of two slots marking the end of a gap. We reuse the injective charging from the five-color
theorem. To sharpen the count to $3n-6$ we identify six slots which cannot be used.
-/

open Finset SimpleGraph

namespace MetaMathlibExt.FiveColor

variable {V : Type*} [Fintype V] {G : SimpleGraph V} (D : Drawing G)

-- Subtract the affine slope of the baseline. Residual heights on a segment lie between
-- the residual heights of its endpoints, including when the drawing is collinear.
omit [Fintype V] in
private lemma height_interpolates {a b q : V} (hab : D.x a < D.x b)
    (ha : D.x a ≤ D.x q) (hb : D.x q ≤ D.x b) (m : ℝ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, D.height a b (D.x q) - m * D.x q =
      (1 - t) * (D.y a - m * D.x a) + t * (D.y b - m * D.x b) := by
  obtain ⟨t, ht, ht', hx, hy⟩ := D.height_mem_segment hab ha hb
  refine ⟨t, ⟨ht, ht'⟩, ?_⟩
  change D.x q = D.x a + t * (D.x b - D.x a) at hx
  change D.height a b (D.x q) = D.y a + t * (D.y b - D.y a) at hy
  rw [hy, hx]; ring

-- The leftmost vertex cannot be the first stop of a gap. At the rightmost vertex the two
-- endpoints of a putative gap would coincide, so neither stop slot can be used there either.
private lemma endpoint_slots {l r : V} (hl : ∀ a, D.x l ≤ D.x a) (hr : ∀ a, D.x a ≤ D.x r)
    (e : RightEdge D) : charge D e ≠ Sum.inl r ∧
      (∀ b, charge D e ≠ Sum.inr (l, b)) ∧ (∀ b, charge D e ≠ Sum.inr (r, b)) := by
  classical
  unfold charge
  split
  · rename_i h
    let g := nextGap D h
    let s := firstStop D g
    obtain ⟨ha, hb, hc, _, _⟩ := s.stops
    refine ⟨by simp, ?_, ?_⟩
    · intro b he
      have he' : s.vertex = l := congrArg Prod.fst (Sum.inr.inj he)
      rw [he'] at ha
      exact ha.not_ge (hl _)
    · intro b he
      have he' : s.vertex = r := congrArg Prod.fst (Sum.inr.inj he)
      rw [he'] at hb hc
      have h1 := D.xinj (le_antisymm hb (hr _))
      have h2 := D.xinj (le_antisymm hc (hr _))
      have bad := g.above.2.2
      rw [← h1, ← h2] at bad
      exact lt_irrefl _ bad
  · refine ⟨?_, by simp, by simp⟩
    intro he
    have := Sum.inl.inj he
    exact e.2.not_ge (this ▸ hr _)

-- At an upper supporting line the lower boundary cannot meet the vertex; at a lower
-- supporting line it cannot be strictly below the vertex. This rules out one side of a stop.
private lemma support_slot (q : V) (m : ℝ) (high : Bool)
    (h : ∀ a, if high then D.y a - m * D.x a ≤ D.y q - m * D.x q
      else D.y q - m * D.x q ≤ D.y a - m * D.x a) (e : RightEdge D) :
    charge D e ≠ Sum.inr (q, !high) := by
  classical
  unfold charge
  split
  · rename_i hgap
    let g := nextGap D hgap
    let s := firstStop D g
    intro he
    have heq : s.vertex = q := congrArg Prod.fst (Sum.inr.inj he)
    have side : decide (D.height e.1.fst e.1.snd (D.x s.vertex) < D.y s.vertex) = !high :=
      congrArg Prod.snd (Sum.inr.inj he)
    obtain ⟨ha, hb, hc, hlo, hhi⟩ := s.stops
    have width := gap_width D g ha
    rw [heq] at side ha hb hc hlo hhi width
    cases high with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      simp only [Bool.not_false, decide_eq_true_eq] at side
      obtain ⟨t, ht, H⟩ := height_interpolates D e.2 ha.le hb m
      linarith only [H, side, mul_le_mul_of_nonneg_left (h e.1.fst) (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left (h e.1.snd) ht.1]
    | true =>
      simp only [ite_true] at h
      simp only [Bool.not_true, decide_eq_false_iff_not, not_lt] at side
      obtain ⟨t, ht, H⟩ := height_interpolates D g.above.2.1 ha.le hc m
      linarith only [H, side, width, mul_le_mul_of_nonneg_left (h e.1.fst) (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left (h g.upper) ht.1]
  · simp

include D in
private lemma drawing_edge_budget [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) :
    Fintype.card G.Dart + 12 ≤ 6 * Fintype.card V := by
  classical
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let : Fintype (RightEdge D) := Fintype.ofFinite _
  obtain ⟨l, _, hl⟩ := exists_min_image univ D.x univ_nonempty
  obtain ⟨r, _, hr⟩ := exists_max_image univ D.x univ_nonempty
  have low (v : V) := hl v (mem_univ v)
  have high (v : V) := hr v (mem_univ v)
  have hlr : l ≠ r := by
    intro he
    have h (v : V) : v = l := D.xinj ((he.symm ▸ high v).antisymm (low v))
    have : Subsingleton V := ⟨fun v w => (h v).trans (h w).symm⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr this
    omega
  let S := (univ.erase l).erase r
  have hSc : S.card = Fintype.card V - 2 := by
    simp [S, card_erase_of_mem (mem_erase.mpr ⟨hlr.symm, mem_univ r⟩), card_erase_of_mem]
    omega
  have hS : S.Nonempty := card_pos.mp (by omega)
  let m := D.slope l r
  let f (v : V) := D.y v - m * D.x v
  have heq : f l = f r := by
    have he := D.height_right hlr
    change D.y l + (D.x r - D.x l) * m = D.y r at he
    dsimp only [f]; linarith only [he]
  -- Pick a third vertex on a supporting line parallel to the left-to-right chord.
  obtain ⟨q, hq, top, hs⟩ : ∃ q ∈ S, ∃ top : Bool,
      ∀ a, if top then f a ≤ f q else f q ≤ f a := by
    obtain ⟨u, hu, hmax⟩ := exists_max_image S f hS
    by_cases hc : f l ≤ f u
    · refine ⟨u, hu, true, fun a => ?_⟩
      by_cases h1 : a = l <;> by_cases h2 : a = r <;> simp_all [S]
    · obtain ⟨v, hv, hmin⟩ := exists_min_image S f hS
      have hc' : f v ≤ f l := (hmin u hu).trans (le_of_not_ge hc)
      refine ⟨v, hv, false, fun a => ?_⟩
      by_cases h1 : a = l <;> by_cases h2 : a = r <;> simp_all [S]
  have hqr := (mem_erase.mp hq).1
  have hql := (mem_erase.mp (mem_erase.mp hq).2).1
  let missed : Finset (V ⊕ (V × Bool)) := {Sum.inl r, Sum.inr (l, false), Sum.inr (l, true),
    Sum.inr (r, false), Sum.inr (r, true), Sum.inr (q, !top)}
  have hsize : missed.card = 6 := by simp [missed, hlr, hql.symm, hqr.symm]
  have hdis : Disjoint (univ.image (charge D)) missed := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨e, _, rfl⟩ := mem_image.mp hz
    have he := endpoint_slots D low high e
    have hq' := support_slot D q m top hs e
    simp only [missed, mem_insert, mem_singleton] at hz'
    rcases hz' with h | h | h | h | h | h
    exacts [he.1 h, he.2.1 false h, he.2.1 true h, he.2.2 false h, he.2.2 true h, hq' h]
  have hbudget := card_le_univ ((univ.image (charge D)) ∪ missed)
  rw [card_union_of_disjoint hdis, card_image_of_injective _ (charge_injective D), card_univ,
    hsize, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool] at hbudget
  have h := Fintype.card_le_of_injective (orient D) (orient_injective D)
  rw [Fintype.card_prod, Fintype.card_bool] at h
  omega

end MetaMathlibExt.FiveColor

namespace SimpleGraph

/-- **Degree sum in a planar graph.** In a simple straight-line planar graph on $n\ge3$ vertices,
the sum of degrees is at most $6n-12$. The average degree is less than six, and some vertex has
degree at most five.

Sources:
- E. Lehman, F. T. Leighton and A. R. Meyer, *Mathematics for Computer Science* (revised
  6 June 2018), [Theorem 13.4.3, pp. 587–588](https://courses.csail.mit.edu/6.042/spring18/mcs.pdf#page=595):
  a connected planar graph with $v\ge3$ vertices has at most $3v-6$ edges;
  [Lemma 13.6.3, p. 589](https://courses.csail.mit.edu/6.042/spring18/mcs.pdf#page=597): every
  nonempty finite simple planar graph has a vertex of degree at most five. Their drawings use
  smooth curves, of which straight-line drawings are a special case.
- S. Har-Peled, *Geometric Approximation Algorithms*, online chapter “Planar graphs and testing
  for planarity”, Lemma 14.1.5, p. 282, and Lemma 14.1.6 with its proof, p. 283 (for
  $n\ge3$ the degree sum is at most $6n-12$, and some vertex has degree at most five) (not read;
  unverified).
- ETH Zürich, *Computational Geometry* (autumn 2013), Chapter 4, Lemma 4.1 and Exercise 4.3,
  p. 33; Question 12, p. 39 (average vertex degree) (not read; unverified). -/
public theorem IsPlanar.degree_sum_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsPlanar) (hn : 3 ≤ Fintype.card V) :
    (∑ v, G.degree v) ≤ 6 * Fintype.card V - 12 ∧
    ((∑ v, G.degree v : ℕ) : ℚ) / Fintype.card V < 6 ∧ ∃ v, G.degree v ≤ 5 := by
  classical
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨D⟩ := MetaMathlibExt.FiveColor.drawing_of_planar hG
  have h := MetaMathlibExt.FiveColor.drawing_edge_budget D hn
  rw [G.dart_card_eq_sum_degrees] at h
  refine ⟨by omega, (div_lt_iff₀ (by exact_mod_cast (by omega : 0 < Fintype.card V))).mpr ?_, ?_⟩
  · exact_mod_cast (by omega : (∑ v, G.degree v) < 6 * Fintype.card V)
  · simpa only [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree] using
      MetaMathlibExt.FiveColor.exists_small_degree G hG

end SimpleGraph
