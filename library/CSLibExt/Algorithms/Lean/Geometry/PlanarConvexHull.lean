/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.PlanarConvexHullShared
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import CSLibExt.Algorithms.Lean.Geometry.ConvexHull
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Convex hull of a finite planar point set

`planarConvexHull` describes the convex hull of a finite set `P` of at least three points of
`ℝ × ℝ`, not all on one line. The hull vertices of `P` (the points of `P` outside the convex hull
of the other points) are the extreme points of the hull and can be listed once each in
counterclockwise order: as a polygon, the list turns strictly left at every vertex, has the hull
on the left of every edge, and has the frontier of the hull as its boundary. The list splits at
the lexicographically least and greatest vertices into a lower chain and an upper chain, whose
traces (`hullChainTrace`: the union of the closed segments between consecutive points) cover the
frontier and meet only at those two vertices.

The chains come from Andrew's monotone chain scan (`CSLibExt.Algorithms.Lean.Geometry.ConvexHull`):
the lower chain is the scan of the sorted points, and the upper chain is the reflection through the
origin of the scan of the reflected points. From the properties of the scan:

* every chain point is a hull vertex: an inner chain point is a strict corner with the hull on the
  left of both of its edges, and the two ends are lexicographically extreme;
* three distinct hull vertices are never collinear, so the polygon turns strictly left at every
  vertex, including the two vertices where the chains meet;
* a point on the left of every edge lies in the convex hull of the polygon vertices: a linear
  functional separating it would be maximized at a vertex, where the two incident edges bound the
  functional. Hence every hull vertex is a polygon vertex, and the open region cut out by the edges
  is interior to the hull;
* a point of the hull on the line of an edge lies on the closed edge and is not interior.

## Implementation notes

The corner and separation arguments follow the private lemmas of
`CSLibExt.Algorithms.Lean.Geometry.ConvexHullCorrectness`. That module and
`CSLibExt.Algorithms.Lean.Geometry.ConvexHullPolygon` are not imported: their definition
`Cslib.Algorithms.Lean.Geometry.convexHull`, Andrew's algorithm, would shadow Mathlib's
`convexHull` in the statement, which is written inside this namespace.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry

/-- The points traced by the consecutive closed segments of a chain. -/
def hullChainTrace (chain : List (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | ∃ u v, (u, v) ∈ chain.zip chain.tail ∧ p ∈ segment ℝ u v}

/-! ### Orientation algebra -/

private theorem planarTurn_apply (a b c : ℝ × ℝ) :
    planarTurn a b c = (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) := by
  simp [planarTurn, Matrix.det_fin_two]

private theorem planarTurn_eq_cross (a b c : ℝ × ℝ) :
    planarTurn a b c = cross (b - a) (c - a) := by
  rw [planarTurn_apply, cross_apply]
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring

private theorem planarTurn_neg (a b c : ℝ × ℝ) : planarTurn (-a) (-b) (-c) = planarTurn a b c := by
  simp only [planarTurn_apply, Prod.fst_neg, Prod.snd_neg]
  ring

private theorem planarTurn_swap (a b c : ℝ × ℝ) : planarTurn b a c = -planarTurn a b c := by
  simp only [planarTurn_apply]
  ring

private theorem planarTurn_rotate (a b c : ℝ × ℝ) : planarTurn b c a = planarTurn a b c := by
  simp only [planarTurn_apply]
  ring

private theorem planarTurn_self_right (a b : ℝ × ℝ) : planarTurn a b b = 0 := by
  simp only [planarTurn_apply]
  ring

private theorem planarTurn_self_left (a b : ℝ × ℝ) : planarTurn a b a = 0 := by
  simp only [planarTurn_apply]
  ring

private theorem planarTurn_combo (a b x y : ℝ × ℝ) {s t : ℝ} (h : s + t = 1) :
    planarTurn a b (s • x + t • y) = s * planarTurn a b x + t * planarTurn a b y := by
  simp only [planarTurn_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  linear_combination ((b.1 - a.1) * a.2 - (b.2 - a.2) * a.1) * h

private theorem convex_planarTurn_nonneg (a b : ℝ × ℝ) :
    Convex ℝ {x | 0 ≤ planarTurn a b x} := by
  intro x hx y hy s t hs ht hst
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [planarTurn_combo a b x y hst]
  exact add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)

private theorem convex_planarTurn_nonpos (a b : ℝ × ℝ) :
    Convex ℝ {x | planarTurn a b x ≤ 0} := by
  intro x hx y hy s t hs ht hst
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [planarTurn_combo a b x y hst]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs hx) (mul_nonpos_of_nonneg_of_nonpos ht hy)

private theorem continuous_planarTurn (a b : ℝ × ℝ) : Continuous (planarTurn a b) := by
  have e : planarTurn a b = fun c => (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) :=
    funext (planarTurn_apply a b)
  rw [e]
  fun_prop

/-! ### Lexicographic order -/

private theorem fst_le_of_toLex_le {a b : ℝ × ℝ} (h : toLex a ≤ toLex b) : a.1 ≤ b.1 :=
  Prod.Lex.monotone_fst _ _ h

private theorem snd_lt_of_toLex_lt {u v : ℝ × ℝ} (h : toLex u < toLex v) (h1 : u.1 = v.1) :
    u.2 < v.2 := by
  rcases Prod.Lex.toLex_lt_toLex.1 h with h' | h'
  · exact absurd h1 h'.ne
  · exact h'.2

private theorem toLex_neg_lt_neg {p q : ℝ × ℝ} : toLex (-p) < toLex (-q) ↔ toLex q < toLex p := by
  simp only [Prod.Lex.toLex_lt_toLex, Prod.fst_neg, Prod.snd_neg, neg_lt_neg_iff, neg_inj]
  constructor <;> rintro (h | ⟨h1, h2⟩) <;> first | exact Or.inl h | exact Or.inr ⟨h1.symm, h2⟩

/-- Strictly lexicographically larger points form a convex set. -/
private theorem convex_toLex_gt (a : ℝ × ℝ) : Convex ℝ {x : ℝ × ℝ | toLex a < toLex x} := by
  intro x hx y hy s t hs ht hst
  simp only [Set.mem_ofPred_eq, Prod.Lex.toLex_lt_toLex, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
  have e1 : s * x.1 + t * y.1 = a.1 + s * (x.1 - a.1) + t * (y.1 - a.1) := by
    linear_combination a.1 * hst
  have e2 : s * x.2 + t * y.2 = a.2 + s * (x.2 - a.2) + t * (y.2 - a.2) := by
    linear_combination a.2 * hst
  rw [e1, e2]
  have hx1 : 0 ≤ x.1 - a.1 := by
    rcases hx with h | h
    · linarith
    · linarith [h.1]
  have hy1 : 0 ≤ y.1 - a.1 := by
    rcases hy with h | h
    · linarith
    · linarith [h.1]
  rcases hs.eq_or_lt with rfl | hs'
  · have ht1 : t = 1 := by linarith
    subst ht1
    rcases hy with h | ⟨h1, h2⟩
    · left
      linarith
    · right
      constructor <;> linarith
  rcases ht.eq_or_lt with rfl | ht'
  · rcases hx with h | ⟨h1, h2⟩
    · left
      nlinarith
    · right
      constructor <;> nlinarith
  rcases hx with h | ⟨h1, h2⟩
  · left
    nlinarith [mul_pos hs' (sub_pos.2 h), mul_nonneg ht'.le hy1]
  rcases hy with h' | ⟨h1', h2'⟩
  · left
    nlinarith [mul_pos ht' (sub_pos.2 h'), mul_nonneg hs'.le hx1]
  right
  constructor
  · rw [← h1, ← h1']
    ring
  · nlinarith [mul_pos hs' (sub_pos.2 h2), mul_pos ht' (sub_pos.2 h2')]

/-- Strictly lexicographically smaller points form a convex set. -/
private theorem convex_toLex_lt (b : ℝ × ℝ) : Convex ℝ {x : ℝ × ℝ | toLex x < toLex b} := by
  have h := (convex_toLex_gt (-b)).neg
  convert h using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_neg]
  rw [← toLex_neg_lt_neg]

/-! ### Hull vertices -/

private theorem mem_planarHullVertices {P : Finset (ℝ × ℝ)} {p : ℝ × ℝ} :
    p ∈ planarHullVertices P ↔ p ∈ P ∧ p ∉ convexHull ℝ (↑(P.erase p) : Set (ℝ × ℝ)) := by
  classical
  unfold planarHullVertices
  rw [Finset.mem_filter]

/-- An extreme point of the hull that is an input point is a hull vertex. -/
private theorem mem_planarHullVertices_of_mem_extremePoints {P : Finset (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : p ∈ P) (hext : p ∈ (convexHull ℝ (↑P : Set (ℝ × ℝ))).extremePoints ℝ) :
    p ∈ planarHullVertices P := by
  refine mem_planarHullVertices.2 ⟨hp, fun hmem => ?_⟩
  have h := ((convex_convexHull ℝ _).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff).1 hext
  refine h.2 (convexHull_mono ?_ hmem)
  intro q hq
  rw [Finset.mem_coe, Finset.mem_erase] at hq
  exact ⟨subset_convexHull ℝ _ (Finset.mem_coe.2 hq.2), hq.1⟩

/-- The lexicographically least input point is a hull vertex. -/
private theorem mem_planarHullVertices_of_lex_min {P : Finset (ℝ × ℝ)} {a : ℝ × ℝ}
    (ha : a ∈ P) (hmin : ∀ p ∈ P, toLex a ≤ toLex p) : a ∈ planarHullVertices P := by
  refine mem_planarHullVertices.2 ⟨ha, fun hmem => lt_irrefl (toLex a) ?_⟩
  refine convexHull_min (fun q hq => ?_) (convex_toLex_gt a) hmem
  rw [Finset.mem_coe, Finset.mem_erase] at hq
  exact lt_of_le_of_ne (hmin q hq.2) fun e => hq.1 (toLex.injective e).symm

/-- The lexicographically greatest input point is a hull vertex. -/
private theorem mem_planarHullVertices_of_lex_max {P : Finset (ℝ × ℝ)} {b : ℝ × ℝ}
    (hb : b ∈ P) (hmax : ∀ p ∈ P, toLex p ≤ toLex b) : b ∈ planarHullVertices P := by
  refine mem_planarHullVertices.2 ⟨hb, fun hmem => lt_irrefl (toLex b) ?_⟩
  refine convexHull_min (fun q hq => ?_) (convex_toLex_lt b) hmem
  rw [Finset.mem_coe, Finset.mem_erase] at hq
  exact lt_of_le_of_ne (hmax q hq.2) fun e => hq.1 (toLex.injective e)

/-! ### Corners -/

/-- Coordinates of `x - c` in the basis of the two edge directions at a strict left corner. -/
private theorem corner_decomp {p c q : ℝ × ℝ} (h : 0 < planarTurn p c q) (x : ℝ × ℝ) :
    x - c = (planarTurn c q x / planarTurn p c q) • (p - c) +
      (planarTurn p c x / planarTurn p c q) • (q - c) := by
  have h' := h.ne'
  apply Prod.ext <;>
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;>
    field_simp <;>
    simp only [planarTurn_apply] <;> ring

/-- A strict left corner of a set lying left of both corner edges is an extreme point. -/
private theorem mem_extremePoints_of_corner {A : Set (ℝ × ℝ)} {p c q : ℝ × ℝ}
    (h : 0 < planarTurn p c q) (hc : c ∈ A)
    (hside : ∀ x ∈ A, 0 ≤ planarTurn p c x ∧ 0 ≤ planarTurn c q x) :
    c ∈ A.extremePoints ℝ := by
  refine mem_extremePoints_iff_left.2 ⟨hc, fun x hx y hy hseg => ?_⟩
  obtain ⟨s, t, hs, ht, hst, he⟩ := hseg
  have hz {u v : ℝ × ℝ} (h₀ : planarTurn u v c = 0) (hx₀ : 0 ≤ planarTurn u v x)
      (hy₀ : 0 ≤ planarTurn u v y) : planarTurn u v x = 0 := by
    have heq := planarTurn_combo u v x y hst
    rw [he, h₀] at heq
    nlinarith [mul_nonneg ht.le hy₀, mul_nonneg hs.le hx₀]
  have h1 := hz (planarTurn_self_right p c) (hside x hx).1 (hside y hy).1
  have h2 := hz (planarTurn_self_left c q) (hside x hx).2 (hside y hy).2
  have heq := corner_decomp h x
  rw [h1, h2] at heq
  simpa [sub_eq_zero] using heq

/-- A point left of both edges at every corner of a finite set lies in its convex hull. -/
private theorem mem_convexHull_of_corners {S : Finset (ℝ × ℝ)} (hne : S.Nonempty)
    {x : ℝ × ℝ} (hcorner : ∀ c ∈ S, ∃ p ∈ S, ∃ q ∈ S,
      0 < planarTurn p c q ∧ 0 ≤ planarTurn p c x ∧ 0 ≤ planarTurn c q x) :
    x ∈ convexHull ℝ (↑S : Set (ℝ × ℝ)) := by
  by_contra hout
  obtain ⟨f, u, hlt, hxu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (S.finite_toSet.isClosed_convexHull ℝ) hout
  obtain ⟨c, hc, hcmax⟩ := Finset.exists_max_image S f hne
  obtain ⟨p, hp, q, hq, h, hpx, hqx⟩ := hcorner c hc
  have hfx : f x - f c = (planarTurn c q x / planarTurn p c q) * (f p - f c) +
      (planarTurn p c x / planarTurn p c q) * (f q - f c) := by
    simpa only [map_sub, map_add, map_smul, smul_eq_mul] using congrArg f (corner_decomp h x)
  have hle : f x - f c ≤ 0 := hfx ▸ add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hqx h.le) (sub_nonpos.2 (hcmax p hp)))
    (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hpx h.le) (sub_nonpos.2 (hcmax q hq)))
  exact (not_lt_of_ge (sub_nonpos.1 hle))
    ((hlt c (subset_convexHull ℝ _ (Finset.mem_coe.2 hc))).trans hxu)

/-- A point on the line of an edge, left of both neighbouring edges, lies on the edge. -/
private theorem mem_segment_of_corners {p u v q x : ℝ × ℝ} (h1 : 0 < planarTurn p u v)
    (h2 : 0 < planarTurn u v q) (hx : planarTurn u v x = 0) (hpx : 0 ≤ planarTurn p u x)
    (hqx : 0 ≤ planarTurn v q x) : x ∈ segment ℝ u v := by
  obtain ⟨β, hβdef⟩ : ∃ β, β = planarTurn p u x / planarTurn p u v := ⟨_, rfl⟩
  have hβ : 0 ≤ β := hβdef ▸ div_nonneg hpx h1.le
  have he := corner_decomp h1 x
  rw [hx, zero_div, zero_smul, zero_add, ← hβdef, sub_eq_iff_eq_add] at he
  have hxe : x = (1 - β) • u + β • v := by
    rw [he, sub_smul, one_smul, smul_sub]
    abel
  have hq' : planarTurn v q x = (1 - β) * planarTurn u v q := by
    rw [hxe, planarTurn_combo v q u v (by ring), planarTurn_self_left, mul_zero, add_zero,
      planarTurn_rotate]
  have hβ1 : 0 ≤ 1 - β := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg h2
    linarith
  exact ⟨1 - β, β, hβ1, hβ, by ring, hxe.symm⟩

/-- A point on an edge line of a set lying left of that edge is not interior. -/
private theorem notMem_interior_of_planarTurn_eq_zero {A : Set (ℝ × ℝ)} {u v x : ℝ × ℝ}
    (huv : u ≠ v) (hA : ∀ y ∈ A, 0 ≤ planarTurn u v y) (hx : planarTurn u v x = 0) :
    x ∉ interior A := by
  intro hint
  set n : ℝ × ℝ := (v.2 - u.2, -(v.1 - u.1))
  have hpath : Continuous fun t : ℝ => x + t • n := by fun_prop
  have hpre : (fun t : ℝ => x + t • n) ⁻¹' A ∈ nhds (0 : ℝ) := by
    apply hpath.continuousAt.preimage_mem_nhds
    simpa using mem_interior_iff_mem_nhds.1 hint
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
  have hmem : x + (ε / 2) • n ∈ A := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have hge := hA _ hmem
  have hsq : 0 < (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 := by
    by_contra hle
    push Not at hle
    apply huv
    have h1 : v.1 - u.1 = 0 := by nlinarith [sq_nonneg (v.1 - u.1), sq_nonneg (v.2 - u.2)]
    have h2 : v.2 - u.2 = 0 := by nlinarith [sq_nonneg (v.1 - u.1), sq_nonneg (v.2 - u.2)]
    exact Prod.ext (by linarith) (by linarith)
  have hval : planarTurn u v (x + (ε / 2) • n) =
      -(ε / 2) * ((v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2) := by
    rw [planarTurn_apply] at hx ⊢
    simp only [n, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination hx
  rw [hval] at hge
  nlinarith

/-! ### Collinear points -/

/-- A point lexicographically between two others and collinear with them lies between them. -/
private theorem mem_segment_of_planarTurn_eq_zero {x y z : ℝ × ℝ} (h : planarTurn x z y = 0)
    (hxy : toLex x < toLex y) (hyz : toLex y < toLex z) : y ∈ segment ℝ x z := by
  rw [planarTurn_apply] at h
  have hx1 := fst_le_of_toLex_le hxy.le
  have hz1 := fst_le_of_toLex_le hyz.le
  rcases (fst_le_of_toLex_le (hxy.trans hyz).le).lt_or_eq with hlt | heq
  · have hd : 0 < z.1 - x.1 := sub_pos.2 hlt
    refine ⟨1 - (y.1 - x.1) / (z.1 - x.1), (y.1 - x.1) / (z.1 - x.1), ?_,
      div_nonneg (by linarith) hd.le, by ring, ?_⟩
    · rw [sub_nonneg, div_le_one hd]
      linarith
    · apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp
        linear_combination -h
  · have hy1 : y.1 = x.1 := le_antisymm (heq ▸ hz1) hx1
    have hxy2 : x.2 < y.2 := by
      rcases Prod.Lex.toLex_lt_toLex.1 hxy with h' | h'
      · linarith
      · exact h'.2
    have hyz2 : y.2 < z.2 := by
      rcases Prod.Lex.toLex_lt_toLex.1 hyz with h' | h'
      · linarith
      · exact h'.2
    have hd : 0 < z.2 - x.2 := by linarith
    refine ⟨1 - (y.2 - x.2) / (z.2 - x.2), (y.2 - x.2) / (z.2 - x.2), ?_,
      div_nonneg (by linarith) hd.le, by ring, ?_⟩
    · rw [sub_nonneg, div_le_one hd]
      linarith
    · apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [hy1, ← heq]
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp
        ring

/-- A hull vertex is not lexicographically between two collinear input points. -/
private theorem not_between_of_mem_planarHullVertices {P : Finset (ℝ × ℝ)} {x y z : ℝ × ℝ}
    (hx : x ∈ P) (hz : z ∈ P) (hy : y ∈ planarHullVertices P) (h : planarTurn x z y = 0)
    (hxy : toLex x < toLex y) (hyz : toLex y < toLex z) : False := by
  refine (mem_planarHullVertices.1 hy).2 (segment_subset_convexHull ?_ ?_
    (mem_segment_of_planarTurn_eq_zero h hxy hyz))
  · exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => (e ▸ hxy).false, hx⟩)
  · exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => (e ▸ hyz).false, hz⟩)

/-- Three distinct hull vertices are never collinear. -/
private theorem planarTurn_ne_zero_of_mem_planarHullVertices {P : Finset (ℝ × ℝ)}
    {x y z : ℝ × ℝ} (hx : x ∈ planarHullVertices P) (hy : y ∈ planarHullVertices P)
    (hz : z ∈ planarHullVertices P) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    planarTurn x y z ≠ 0 := by
  intro h0
  have hxP := (mem_planarHullVertices.1 hx).1
  have hyP := (mem_planarHullVertices.1 hy).1
  have hzP := (mem_planarHullVertices.1 hz).1
  have e1 : planarTurn x z y = 0 := by linarith [planarTurn_rotate y x z, planarTurn_swap x y z]
  have e2 : planarTurn z y x = 0 := by linarith [planarTurn_swap y z x, planarTurn_rotate x y z]
  have e3 : planarTurn y z x = 0 := by linarith [planarTurn_rotate x y z]
  have e4 : planarTurn y x z = 0 := by linarith [planarTurn_swap x y z]
  have e5 : planarTurn z x y = 0 := by linarith [planarTurn_rotate y z x, planarTurn_rotate x y z]
  have n1 : toLex x ≠ toLex y := fun e => hxy (toLex.injective e)
  have n2 : toLex y ≠ toLex z := fun e => hyz (toLex.injective e)
  have n3 : toLex x ≠ toLex z := fun e => hxz (toLex.injective e)
  rcases n1.lt_or_gt with h1 | h1 <;> rcases n2.lt_or_gt with h2 | h2
  · exact not_between_of_mem_planarHullVertices hxP hzP hy e1 h1 h2
  · rcases n3.lt_or_gt with h3 | h3
    · exact not_between_of_mem_planarHullVertices hxP hyP hz h0 h3 h2
    · exact not_between_of_mem_planarHullVertices hzP hyP hx e2 h3 h1
  · rcases n3.lt_or_gt with h3 | h3
    · exact not_between_of_mem_planarHullVertices hyP hzP hx e3 h1 h3
    · exact not_between_of_mem_planarHullVertices hyP hxP hz e4 h2 h3
  · exact not_between_of_mem_planarHullVertices hzP hxP hy e5 h2 h1

/-- Input points all on the line through two points with distinct `x` coordinates are
collinear. -/
private theorem collinear_of_planarTurn_eq_zero {P : Finset (ℝ × ℝ)} {a b : ℝ × ℝ} (ha : a ∈ P)
    (hab : a.1 < b.1) (h : ∀ p ∈ P, planarTurn a b p = 0) :
    Collinear ℝ (↑P : Set (ℝ × ℝ)) := by
  rw [collinear_iff_of_mem (p₀ := a) (Finset.mem_coe.2 ha)]
  refine ⟨b - a, fun p hp => ⟨(p.1 - a.1) / (b.1 - a.1), ?_⟩⟩
  have hp0 := h p hp
  rw [planarTurn_apply] at hp0
  have hd : b.1 - a.1 ≠ 0 := (sub_pos.2 hab).ne'
  rw [vadd_eq_add]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    field_simp
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    field_simp
    linear_combination hp0

/-! ### Sides of the segment between the extreme points -/

/-- For any real `s`, if `a.1 ≤ c.1 ≤ b.1`, `c.1 < c'.1`, and `s` times the turns of `c c'`
towards `a` and towards `b` are nonnegative, then `s` times the turn of `a b` towards `c` is
nonpositive. -/
private theorem mul_planarTurn_nonpos_of_fst_lt {a b c c' : ℝ × ℝ} (s : ℝ) (hA : a.1 ≤ c.1)
    (hB : c.1 ≤ b.1) (hd : c.1 < c'.1) (ha : 0 ≤ s * planarTurn c c' a)
    (hb : 0 ≤ s * planarTurn c c' b) : s * planarTurn a b c ≤ 0 := by
  have hid : (c'.1 - c.1) * (s * planarTurn a b c) =
      (a.1 - c.1) * (s * planarTurn c c' b) - (b.1 - c.1) * (s * planarTurn c c' a) := by
    simp only [planarTurn_apply]
    ring
  have h1 : (c'.1 - c.1) * (s * planarTurn a b c) ≤ 0 := by
    rw [hid]
    nlinarith [mul_nonneg (sub_nonneg.2 hA) hb, mul_nonneg (sub_nonneg.2 hB) ha]
  nlinarith [sub_pos.2 hd]

/-- The tail of an edge with both extreme points on its left lies on or below their segment. -/
private theorem planarTurn_nonpos_of_lower_edge {a b c c' : ℝ × ℝ} (hcc' : toLex c < toLex c')
    (hac : toLex a ≤ toLex c) (hcb : toLex c ≤ toLex b) (ha : 0 ≤ planarTurn c c' a)
    (hb : 0 ≤ planarTurn c c' b) : planarTurn a b c ≤ 0 := by
  have hA := fst_le_of_toLex_le hac
  have hB := fst_le_of_toLex_le hcb
  rcases (fst_le_of_toLex_le hcc'.le).lt_or_eq with hd | hd
  · have h := mul_planarTurn_nonpos_of_fst_lt 1 hA hB hd (by linarith) (by linarith)
    linarith
  · have hc2 : c.2 < c'.2 := snd_lt_of_toLex_lt hcc' hd
    rw [planarTurn_apply] at hb ⊢
    rw [← hd] at hb
    have hb1 : b.1 = c.1 := le_antisymm (by nlinarith) hB
    have hb2 : c.2 ≤ b.2 := by
      rcases Prod.Lex.toLex_le_toLex.1 hcb with h | h
      · linarith
      · exact h.2
    rw [hb1]
    nlinarith [mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 hb2)]

/-- The tail of an edge with both extreme points on its right lies on or above their segment. -/
private theorem planarTurn_nonneg_of_upper_edge {a b c c' : ℝ × ℝ} (hcc' : toLex c < toLex c')
    (hac : toLex a ≤ toLex c) (hcb : toLex c ≤ toLex b) (ha : planarTurn c c' a ≤ 0)
    (hb : planarTurn c c' b ≤ 0) : 0 ≤ planarTurn a b c := by
  have hA := fst_le_of_toLex_le hac
  have hB := fst_le_of_toLex_le hcb
  rcases (fst_le_of_toLex_le hcc'.le).lt_or_eq with hd | hd
  · have h := mul_planarTurn_nonpos_of_fst_lt (-1) hA hB hd (by linarith) (by linarith)
    linarith
  · have hc2 : c.2 < c'.2 := snd_lt_of_toLex_lt hcc' hd
    rw [planarTurn_apply] at ha ⊢
    rw [← hd] at ha
    have ha1 : a.1 = c.1 := le_antisymm hA (by nlinarith)
    have ha2 : a.2 ≤ c.2 := by
      rcases Prod.Lex.toLex_le_toLex.1 hac with h | h
      · linarith
      · exact h.2
    rw [ha1]
    nlinarith [mul_nonneg (sub_nonneg.2 hB) (sub_nonneg.2 ha2)]

/-! ### Lists -/

private theorem mem_zip_tail {l : List (ℝ × ℝ)} {u v : ℝ × ℝ} :
    (u, v) ∈ l.zip l.tail ↔ ∃ i, ∃ h : i + 1 < l.length, l[i] = u ∧ l[i + 1] = v := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, he⟩
    simp only [List.length_zip, List.length_tail] at hi
    refine ⟨i, by omega, ?_⟩
    simpa only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] using he
  · rintro ⟨i, hi, hu, hv⟩
    have hi' : i < (l.zip l.tail).length := by
      simp only [List.length_zip, List.length_tail]
      omega
    refine ⟨i, hi', ?_⟩
    simp only [List.getElem_zip, List.getElem_tail, hu, hv]

private theorem isChain_iff_forall_mem_zip_tail {R : ℝ × ℝ → ℝ × ℝ → Prop}
    {l : List (ℝ × ℝ)} : l.IsChain R ↔ ∀ u v, (u, v) ∈ l.zip l.tail → R u v := by
  rw [List.isChain_iff_getElem]
  constructor
  · intro h u v huv
    obtain ⟨i, hi, rfl, rfl⟩ := mem_zip_tail.1 huv
    exact h i hi
  · intro h i hi
    exact h _ _ (mem_zip_tail.2 ⟨i, hi, rfl, rfl⟩)

private theorem zip_tail_append : ∀ {X Y : List (ℝ × ℝ)}, X ≠ [] → X.getLast? = Y.head? →
    (X ++ Y.tail).zip (X ++ Y.tail).tail = X.zip X.tail ++ Y.zip Y.tail
  | [], _, hX, _ => absurd rfl hX
  | [x], Y, _, h => by
      rcases Y with _ | ⟨y, Y⟩
      · simp at h
      · simp only [List.getLast?_singleton, List.head?_cons, Option.some.injEq] at h
        subst h
        simp
  | x :: x' :: X, Y, _, h => by
      have ih := zip_tail_append (X := x' :: X) (Y := Y) (List.cons_ne_nil _ _)
        (by rwa [List.getLast?_cons_cons] at h)
      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons] at ih ⊢
      rw [ih]

private theorem mem_zip_tail_reverse {l : List (ℝ × ℝ)} {u v : ℝ × ℝ} :
    (u, v) ∈ l.reverse.zip l.reverse.tail ↔ (v, u) ∈ l.zip l.tail := by
  rw [mem_zip_tail, mem_zip_tail]
  constructor
  · rintro ⟨i, hi, hu, hv⟩
    rw [List.length_reverse] at hi
    refine ⟨l.length - 2 - i, by omega, ?_, ?_⟩
    · rw [← hv, List.getElem_reverse]
      congr 1
      omega
    · rw [← hu, List.getElem_reverse]
      congr 1
      omega
  · rintro ⟨i, hi, hv, hu⟩
    have hi' : l.length - 2 - i + 1 < l.reverse.length := by
      rw [List.length_reverse]
      omega
    refine ⟨l.length - 2 - i, hi', ?_, ?_⟩
    · rw [List.getElem_reverse, ← hu]
      congr 1
      omega
    · rw [List.getElem_reverse, ← hv]
      congr 1
      omega

private theorem getElem_eq_of_getLast? {X : List (ℝ × ℝ)} {b : ℝ × ℝ}
    (hl : X.getLast? = some b) {i : ℕ} (hi : i < X.length) (hi' : ¬ i + 1 < X.length) :
    X[i] = b := by
  rw [List.getLast?_eq_getElem?] at hl
  have hi'' : X.length - 1 = i := by omega
  rw [hi'', List.getElem?_eq_getElem hi] at hl
  exact Option.some.inj hl

private theorem toLex_head_le {X : List (ℝ × ℝ)} (hs : X.Pairwise fun p q => toLex p < toLex q)
    {a : ℝ × ℝ} (ha : X.head? = some a) {p : ℝ × ℝ} (hp : p ∈ X) : toLex a ≤ toLex p := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  have hX0 : X[0] = a := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha
    exact Option.some.inj ha
  rcases i with _ | i
  · rw [hX0]
  · rw [← hX0]
    exact (List.pairwise_iff_getElem.1 hs 0 (i + 1) (by omega) hi (by omega)).le

private theorem toLex_le_getLast {X : List (ℝ × ℝ)}
    (hs : X.Pairwise fun p q => toLex p < toLex q) {b : ℝ × ℝ} (hb : X.getLast? = some b)
    {p : ℝ × ℝ} (hp : p ∈ X) : toLex p ≤ toLex b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  by_cases hi' : i + 1 < X.length
  · rw [← getElem_eq_of_getLast? hb (by omega : X.length - 1 < X.length) (by omega)]
    exact (List.pairwise_iff_getElem.1 hs i (X.length - 1) hi (by omega) (by omega)).le
  · rw [getElem_eq_of_getLast? hb hi hi']

private theorem toLex_lt_of_mem_zip_tail {X : List (ℝ × ℝ)}
    (hs : X.Pairwise fun p q => toLex p < toLex q) {u v : ℝ × ℝ} (h : (u, v) ∈ X.zip X.tail) :
    toLex u < toLex v := by
  obtain ⟨i, hi, rfl, rfl⟩ := mem_zip_tail.1 h
  exact List.pairwise_iff_getElem.1 hs i (i + 1) (by omega) hi (by omega)

private theorem exists_eq_cons_append {X : List (ℝ × ℝ)} {a b : ℝ × ℝ} (hh : X.head? = some a)
    (hl : X.getLast? = some b) (hab : a ≠ b) : ∃ Y, X = a :: (Y ++ [b]) := by
  rcases X with _ | ⟨x, X⟩
  · simp at hh
  · simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rcases List.eq_nil_or_concat X with rfl | ⟨Y, y, rfl⟩
    · simp only [List.getLast?_singleton, Option.some.injEq] at hl
      exact absurd hl hab
    · refine ⟨Y, ?_⟩
      rw [List.concat_eq_append, List.getLast?_cons, List.getLast?_append] at hl
      simp only [List.getLast?_singleton, Option.some_or, Option.getD_some,
        Option.some.injEq] at hl
      rw [List.concat_eq_append, hl]

/-! ### Chains -/

/-- Edge inequalities that hold at every input point hold on the whole convex hull. -/
private theorem isChain_convexHull {P : Finset (ℝ × ℝ)} {X : List (ℝ × ℝ)}
    (he : ∀ p ∈ P, X.IsChain fun u v => 0 ≤ planarTurn u v p) :
    ∀ p ∈ convexHull ℝ (↑P : Set (ℝ × ℝ)), X.IsChain fun u v => 0 ≤ planarTurn u v p := by
  intro p hp
  rw [isChain_iff_forall_mem_zip_tail]
  intro u v huv
  exact convexHull_min (fun q hq => isChain_iff_forall_mem_zip_tail.1 (he q hq) u v huv)
    (convex_planarTurn_nonneg u v) hp

/-- Every point of a strictly left-turning chain whose edges have the hull on their left is a
hull vertex, given that its two ends are. -/
private theorem chain_mem_planarHullVertices {P : Finset (ℝ × ℝ)} {X : List (ℝ × ℝ)}
    (hXP : ∀ x ∈ X, x ∈ P)
    (ht : ∀ i (hi : i + 2 < X.length), 0 < planarTurn X[i] X[i + 1] X[i + 2])
    (he : ∀ p ∈ convexHull ℝ (↑P : Set (ℝ × ℝ)), X.IsChain fun u v => 0 ≤ planarTurn u v p)
    (hh : ∀ x ∈ X.head?, x ∈ planarHullVertices P)
    (hl : ∀ x ∈ X.getLast?, x ∈ planarHullVertices P) :
    ∀ x ∈ X, x ∈ planarHullVertices P := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  rcases i with _ | j
  · exact hh _ (by simp [List.head?_eq_getElem?])
  · by_cases hj : j + 2 < X.length
    · refine mem_planarHullVertices_of_mem_extremePoints (hXP _ (List.getElem_mem _))
        (mem_extremePoints_of_corner (ht j hj)
          (subset_convexHull ℝ _ (hXP _ (List.getElem_mem _))) fun y hy => ?_)
      have hc := List.isChain_iff_getElem.1 (he y hy)
      exact ⟨hc j (by omega), hc (j + 1) hj⟩
    · have hj' : j + 1 = X.length - 1 := by omega
      exact hl _ (by simp [List.getLast?_eq_getElem?, hj'])

/-- The points of a chain from the least to the greatest point whose edges have both on their
left lie on or below the segment between them. -/
private theorem chain_planarTurn_nonpos {P : Finset (ℝ × ℝ)} {X : List (ℝ × ℝ)} {a b : ℝ × ℝ}
    (ha : a ∈ P) (hb : b ∈ P) (hab : ∀ p ∈ P, toLex a ≤ toLex p ∧ toLex p ≤ toLex b)
    (hXP : ∀ x ∈ X, x ∈ P) (hs : X.Pairwise fun p q => toLex p < toLex q)
    (hl : X.getLast? = some b) (he : ∀ p ∈ P, X.IsChain fun u v => 0 ≤ planarTurn u v p) :
    ∀ c ∈ X, planarTurn a b c ≤ 0 := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  by_cases hi' : i + 1 < X.length
  · have hm := hXP _ hc
    exact planarTurn_nonpos_of_lower_edge (List.pairwise_iff_getElem.1 hs i (i + 1) hi hi'
      (by omega)) (hab _ hm).1 (hab _ hm).2 (List.isChain_iff_getElem.1 (he a ha) i hi')
      (List.isChain_iff_getElem.1 (he b hb) i hi')
  · rw [getElem_eq_of_getLast? hl hi hi', planarTurn_self_right]

/-- The points of a chain from the least to the greatest point whose edges have both on their
right lie on or above the segment between them. -/
private theorem chain_planarTurn_nonneg {P : Finset (ℝ × ℝ)} {X : List (ℝ × ℝ)} {a b : ℝ × ℝ}
    (ha : a ∈ P) (hb : b ∈ P) (hab : ∀ p ∈ P, toLex a ≤ toLex p ∧ toLex p ≤ toLex b)
    (hXP : ∀ x ∈ X, x ∈ P) (hs : X.Pairwise fun p q => toLex p < toLex q)
    (hl : X.getLast? = some b) (he : ∀ p ∈ P, X.IsChain fun u v => planarTurn u v p ≤ 0) :
    ∀ c ∈ X, 0 ≤ planarTurn a b c := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  by_cases hi' : i + 1 < X.length
  · have hm := hXP _ hc
    exact planarTurn_nonneg_of_upper_edge (List.pairwise_iff_getElem.1 hs i (i + 1) hi hi'
      (by omega)) (hab _ hm).1 (hab _ hm).2 (List.isChain_iff_getElem.1 (he a ha) i hi')
      (List.isChain_iff_getElem.1 (he b hb) i hi')
  · rw [getElem_eq_of_getLast? hl hi hi', planarTurn_self_right]

private theorem mem_hullChainTrace_of_mem {X : List (ℝ × ℝ)} (h2 : 2 ≤ X.length) {x : ℝ × ℝ}
    (hx : x ∈ X) : x ∈ hullChainTrace X := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  by_cases hi' : i + 1 < X.length
  · exact ⟨X[i], X[i + 1], mem_zip_tail.2 ⟨i, hi', rfl, rfl⟩, left_mem_segment ℝ _ _⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact ⟨X[j], X[j + 1], mem_zip_tail.2 ⟨j, hi, rfl, rfl⟩, right_mem_segment ℝ _ _⟩

private theorem hullChainTrace_subset {X : List (ℝ × ℝ)} {A : Set (ℝ × ℝ)} (hA : Convex ℝ A)
    (hX : ∀ x ∈ X, x ∈ A) : hullChainTrace X ⊆ A := by
  rintro p ⟨u, v, huv, hp⟩
  exact hA.segment_subset (hX u (List.of_mem_zip huv).1)
    (hX v (List.mem_of_mem_tail (List.of_mem_zip huv).2)) hp

/-- A chain of at least three points from `a` to `b` meets a line through `a` and `b` that has
the chain on one side only at `a` and `b`. -/
private theorem eq_or_eq_of_mem_hullChainTrace {X : List (ℝ × ℝ)} {a b : ℝ × ℝ}
    {g : ℝ × ℝ → ℝ}
    (hg : ∀ x y : ℝ × ℝ, ∀ s t : ℝ, s + t = 1 → g (s • x + t • y) = s * g x + t * g y)
    (h3 : 3 ≤ X.length) (hs : X.Pairwise fun p q => toLex p < toLex q)
    (hh : X.head? = some a) (hl : X.getLast? = some b)
    (hpos : ∀ c ∈ X, 0 ≤ g c) (hline : ∀ c ∈ X, g c = 0 → c = a ∨ c = b)
    {x : ℝ × ℝ} (hx : x ∈ hullChainTrace X) (hx0 : g x = 0) : x = a ∨ x = b := by
  obtain ⟨u, v, huv, s, t, hs0, ht0, hst, rfl⟩ := hx
  obtain ⟨i, hi, rfl, rfl⟩ := mem_zip_tail.1 huv
  have hu := hpos _ (List.getElem_mem (Nat.lt_of_succ_lt hi))
  have hv := hpos _ (List.getElem_mem hi)
  rw [hg _ _ _ _ hst] at hx0
  have h1 : s * g X[i] = 0 := by nlinarith [mul_nonneg hs0 hu, mul_nonneg ht0 hv]
  have h2 : t * g X[i + 1] = 0 := by nlinarith [mul_nonneg hs0 hu, mul_nonneg ht0 hv]
  rcases eq_or_ne s 0 with rfl | hs1
  · have ht1 : t = 1 := by linarith
    subst ht1
    rw [zero_smul, one_smul, zero_add]
    exact hline _ (List.getElem_mem hi) (by simpa using h2)
  rcases eq_or_ne t 0 with rfl | ht1
  · have hs2 : s = 1 := by linarith
    subst hs2
    rw [zero_smul, one_smul, add_zero]
    exact hline _ (List.getElem_mem _) (by simpa using h1)
  exfalso
  have hnd : X.Nodup := hs.imp fun h e => (e ▸ h).false
  have hX0 : X[0] = a := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hh
    exact Option.some.inj hh
  have hXl : X[X.length - 1] = b := getElem_eq_of_getLast? hl (by omega) (by omega)
  have hlt := List.pairwise_iff_getElem.1 hs i (i + 1) (by omega) hi (by omega)
  rcases hline _ (List.getElem_mem _) ((mul_eq_zero.1 h1).resolve_left hs1) with hu' | hu'
  · rcases hline _ (List.getElem_mem hi) ((mul_eq_zero.1 h2).resolve_left ht1) with hv' | hv'
    · rw [hu', hv'] at hlt
      exact hlt.false
    · have e1 : i = 0 := (hnd.getElem_inj_iff).1 (hu'.trans hX0.symm)
      have e2 : i + 1 = X.length - 1 := (hnd.getElem_inj_iff).1 (hv'.trans hXl.symm)
      omega
  · have e1 : i = X.length - 1 := (hnd.getElem_inj_iff).1 (hu'.trans hXl.symm)
    omega

/-! ### The chains of the monotone chain algorithm -/

/-- The lower chain of a strictly sorted list, with its turns written through `planarTurn`. -/
private theorem exists_lower_chain (S : List (ℝ × ℝ))
    (hs : S.Pairwise fun p q => toLex p < toLex q) :
    ∃ L : List (ℝ × ℝ), L.Sublist S ∧ L.head? = S.head? ∧ L.getLast? = S.getLast? ∧
      (∀ i (hi : i + 2 < L.length), 0 < planarTurn L[i] L[i + 1] L[i + 2]) ∧
      ∀ p ∈ S, L.IsChain fun u v => 0 ≤ planarTurn u v p := by
  refine ⟨(lowerHull S).ret, lowerHull_sublist S hs, lowerHull_head? S hs,
    lowerHull_getLast? S hs, fun i hi => ?_, fun p hp => ?_⟩
  · rw [planarTurn_eq_cross]
    exact lowerHull_turn_left S hs i hi
  · refine (lowerHull_left_of_edges S hs hp).imp fun _ _ h => ?_
    rwa [planarTurn_eq_cross]

/-- The upper chain, as the reflection of the lower chain of the reflected points: it runs from
the last point to the first and turns left. -/
private theorem exists_upper_chain (S : List (ℝ × ℝ))
    (hs : S.Pairwise fun p q => toLex p < toLex q) :
    ∃ M : List (ℝ × ℝ), M.Sublist S.reverse ∧ M.head? = S.getLast? ∧ M.getLast? = S.head? ∧
      (∀ i (hi : i + 2 < M.length), 0 < planarTurn M[i] M[i + 1] M[i + 2]) ∧
      ∀ p ∈ S, M.IsChain fun u v => 0 ≤ planarTurn u v p := by
  have hs' : (S.reverse.map Neg.neg).Pairwise fun p q => toLex p < toLex q := by
    rw [List.pairwise_map]
    exact List.pairwise_reverse.2 (hs.imp fun h => toLex_neg_lt_neg.2 h)
  obtain ⟨L, hsub, hh, hl, ht, he⟩ := exists_lower_chain _ hs'
  have hnn : (Neg.neg ∘ Neg.neg : ℝ × ℝ → ℝ × ℝ) = id := funext neg_neg
  refine ⟨L.map Neg.neg, ?_, ?_, ?_, fun i hi => ?_, fun p hp => ?_⟩
  · have := hsub.map Neg.neg
    rwa [List.map_map, hnn, List.map_id] at this
  · rw [List.head?_map, hh, List.head?_map, List.head?_reverse, Option.map_map, hnn,
      Option.map_id]
    rfl
  · rw [List.getLast?_map, hl, List.getLast?_map, List.getLast?_reverse, Option.map_map, hnn,
      Option.map_id]
    rfl
  · simp only [List.getElem_map, planarTurn_neg]
    exact ht i (by simpa using hi)
  · rw [List.isChain_map]
    refine (he (-p) (List.mem_map.2 ⟨p, List.mem_reverse.2 hp, rfl⟩)).imp fun u v h => ?_
    have e := planarTurn_neg u v (-p)
    rw [neg_neg] at e
    rwa [e]

/-! ### The closed polygon -/

private theorem val_finRotate {n : ℕ} (i : Fin n) :
    ((finRotate n i : Fin n) : ℕ) = if (i : ℕ) + 1 = n then 0 else (i : ℕ) + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [coe_finRotate]
    by_cases hi : i = Fin.last m
    · subst hi
      simp
    · have hne : (i : ℕ) ≠ m := by
        intro h
        apply hi
        ext
        simp only [Fin.val_last]
        omega
      simp [hi, hne]

private theorem finRotate_ne_self {N : ℕ} (hN : 2 ≤ N) (i : Fin N) : finRotate N i ≠ i := by
  intro e
  have h1 := val_finRotate i
  rw [e] at h1
  have := i.2
  split_ifs at h1 <;> omega

private theorem finRotate_finRotate_ne_self {N : ℕ} (hN : 3 ≤ N) (i : Fin N) :
    finRotate N (finRotate N i) ≠ i := by
  intro e
  have h1 := val_finRotate i
  have h2 := val_finRotate (finRotate N i)
  rw [e] at h2
  have := i.2
  split_ifs at h1 h2 <;> omega

/-- The edges of the closed polygon through the points of `W` are the consecutive pairs of `W`
followed by its first point. -/
private theorem mem_zip_tail_append_head {W : List (ℝ × ℝ)} {a : ℝ × ℝ} (hW : W.head? = some a)
    {u v : ℝ × ℝ} : (u, v) ∈ (W ++ [a]).zip (W ++ [a]).tail ↔
      ∃ i : Fin W.length, W.get i = u ∧ W.get (finRotate W.length i) = v := by
  have hpos : 0 < W.length := by
    rcases W with _ | ⟨x, W⟩
    · simp at hW
    · simp
  have hW0 : W[0] = a := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at hW
    exact Option.some.inj hW
  have key : ∀ i : Fin W.length, ∀ h : (i : ℕ) + 1 < (W ++ [a]).length,
      (W ++ [a])[(i : ℕ) + 1] = W.get (finRotate W.length i) := by
    intro i h
    by_cases hlast : (i : ℕ) + 1 = W.length
    · have hfr : finRotate W.length i = ⟨0, hpos⟩ := by
        apply Fin.ext
        rw [val_finRotate]
        simp [hlast]
      rw [hfr, List.get_eq_getElem, hW0, List.getElem_append_right (by omega)]
      simp [hlast]
    · have hlt : (i : ℕ) + 1 < W.length := by omega
      have hfr : finRotate W.length i = ⟨(i : ℕ) + 1, hlt⟩ := by
        apply Fin.ext
        rw [val_finRotate]
        simp [hlast]
      rw [hfr, List.get_eq_getElem, List.getElem_append_left hlt]
  rw [mem_zip_tail]
  constructor
  · rintro ⟨i, hi, hu, hv⟩
    simp only [List.length_append, List.length_singleton] at hi
    refine ⟨⟨i, by omega⟩, ?_, ?_⟩
    · rw [← hu, List.get_eq_getElem, List.getElem_append_left]
    · rw [← hv, key ⟨i, by omega⟩]
  · rintro ⟨i, rfl, rfl⟩
    refine ⟨i, by simp, ?_, key i _⟩
    rw [List.get_eq_getElem, List.getElem_append_left]

/-! ### Vertical edges -/

private theorem fst_le_of_vertical {A : Set (ℝ × ℝ)} {u v c : ℝ × ℝ} (h1 : u.1 = v.1)
    (h2 : u.2 < v.2) (hA : ∀ p ∈ A, 0 ≤ planarTurn u v p) (hc : c ∈ A) : c.1 ≤ u.1 := by
  have h := hA c hc
  rw [planarTurn_apply, ← h1, sub_self, zero_mul, zero_sub] at h
  nlinarith

private theorem le_fst_of_vertical {A : Set (ℝ × ℝ)} {u v c : ℝ × ℝ} (h1 : u.1 = v.1)
    (h2 : v.2 < u.2) (hA : ∀ p ∈ A, 0 ≤ planarTurn u v p) (hc : c ∈ A) : u.1 ≤ c.1 := by
  have h := hA c hc
  rw [planarTurn_apply, ← h1, sub_self, zero_mul, zero_sub] at h
  nlinarith

/-! ### The theorem -/

open Classical in
/-- **Convex hull of a finite planar point set.** A list of coordinate pairs represents
its underlying finite set, whose cardinality is `n ≥ 3`; the points are not all on one line.
Its convex hull is the set of convex combinations and is a convex polygon. Its `h` vertices
are exactly the input points outside the convex hull of the remaining points. A solution to
the planar convex hull problem lists these vertices once in counterclockwise boundary order,
so it excludes boundary points that are not vertices.

The lexicographic minimum `a` and maximum `b` compare x first and break ties by y. The upper
chain runs clockwise from `a` to `b` above or on the segment `ab`, and the lower chain runs
counterclockwise from `a` to `b` below or on it. They cover the boundary and meet only at their
endpoints. A left vertical edge belongs to the upper chain, a right vertical edge to the lower.
If vertex x coordinates are distinct, `a` and `b` are uniquely leftmost and rightmost.
Counterclockwise edges have the convex hull on their left; clockwise edges have it on their
right. The polygon boundary is the union of its closed edges.

Sources: D. G. Kirkpatrick and R. Seidel, “The ultimate planar convex hull algorithm?”,
SIAM Journal on Computing 15(1) (1986), 287–299, §§1–2,
https://doi.org/10.1137/0215021; R. Seidel, “Convex hull computations”, Handbook of Discrete
and Computational Geometry, 3rd ed. (2017), Chapter 26, introduction,
https://doi.org/10.1201/9781315119601; D. M. Mount, CMSC 754: Computational Geometry,
Spring 2020, Lecture 2,
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf. -/
theorem planarConvexHull (pts : List (ℝ × ℝ)) (n : ℕ)
    (hcard : pts.toFinset.card = n) (hn : 3 ≤ n)
    (hncol : ¬ Collinear ℝ (↑pts.toFinset : Set (ℝ × ℝ))) :
    let P := pts.toFinset
    let K := convexHull ℝ (↑P : Set (ℝ × ℝ))
    let V := planarHullVertices P
    let h := V.card
    ∃ (poly : Polygon (ℝ × ℝ) h) (out lower upper : List (ℝ × ℝ)) (a b : ℝ × ℝ),
      Convex ℝ K ∧
      (∀ p, p ∈ K ↔ ∃ w : (ℝ × ℝ) → ℝ,
        (∀ q ∈ P, 0 ≤ w q) ∧ ∑ q ∈ P, w q = 1 ∧ ∑ q ∈ P, w q • q = p) ∧
      K = convexHull ℝ (↑V : Set (ℝ × ℝ)) ∧
      (↑V : Set (ℝ × ℝ)) = K.extremePoints ℝ ∧
      3 ≤ h ∧
      out = List.ofFn poly.vertices ∧ out.Nodup ∧ out.toFinset = V ∧ out.length = h ∧
      poly.boundary ℝ = frontier K ∧
      (∀ i, 0 < planarTurn (poly i) (poly (finRotate h i))
        (poly (finRotate h (finRotate h i)))) ∧
      (∀ i p, p ∈ K → 0 ≤ planarTurn (poly i) (poly (finRotate h i)) p) ∧
      a ∈ V ∧ b ∈ V ∧ a.1 < b.1 ∧
      (∀ p ∈ V, toLex a ≤ toLex p ∧ toLex p ≤ toLex b) ∧
      lower.head? = some a ∧ lower.getLast? = some b ∧
      upper.head? = some a ∧ upper.getLast? = some b ∧
      lower.Pairwise (fun p q => toLex p < toLex q) ∧
      upper.Pairwise (fun p q => toLex p < toLex q) ∧
      out = lower ++ upper.reverse.tail.dropLast ∧
      frontier K = hullChainTrace upper ∪ hullChainTrace lower ∧
      hullChainTrace upper ∩ hullChainTrace lower = {a, b} ∧
      (∀ u v, (u, v) ∈ lower.zip lower.tail →
        ∀ p ∈ K, 0 ≤ planarTurn u v p) ∧
      (∀ u v, (u, v) ∈ upper.zip upper.tail →
        ∀ p ∈ K, planarTurn u v p ≤ 0) ∧
      (∀ p ∈ hullChainTrace upper, 0 ≤ planarTurn a b p) ∧
      (∀ p ∈ hullChainTrace lower, planarTurn a b p ≤ 0) ∧
      (∀ i, let u := poly i; let v := poly (finRotate h i)
        u.1 = v.1 →
          (u.1 = a.1 ∧ (v, u) ∈ upper.zip upper.tail) ∨
          (u.1 = b.1 ∧ (u, v) ∈ lower.zip lower.tail)) ∧
      ((∀ p ∈ V, ∀ q ∈ V, p.1 = q.1 → p = q) →
        ∀ p ∈ V, (p ≠ a → a.1 < p.1) ∧ (p ≠ b → p.1 < b.1)) := by
  intro P K V h
  have hPcard : P.card = n := hcard
  have hncol' : ¬ Collinear ℝ (↑P : Set (ℝ × ℝ)) := hncol
  -- The input points, sorted strictly in lexicographic order.
  obtain ⟨S, hSP, hSs⟩ : ∃ S : List (ℝ × ℝ), (∀ x, x ∈ S ↔ x ∈ P) ∧
      S.Pairwise fun p q => toLex p < toLex q := by
    refine ⟨P.toList.mergeSort fun p q => decide (toLex p ≤ toLex q), fun x => ?_, ?_⟩
    · rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]
    · have hle := List.pairwise_mergeSort (le := fun p q : ℝ × ℝ => decide (toLex p ≤ toLex q))
        (fun p q r hpq hqr => by
          simp only [decide_eq_true_eq] at hpq hqr ⊢
          exact hpq.trans hqr)
        (fun p q => by simpa using le_total (toLex p) (toLex q)) P.toList
      have hnd := (List.mergeSort_perm P.toList
        fun p q => decide (toLex p ≤ toLex q)).nodup_iff.2 P.nodup_toList
      exact (hle.and hnd).imp fun h1 => lt_of_le_of_ne (by simpa using h1.1)
        fun e => h1.2 (toLex.injective e)
  have hSne : S ≠ [] := by
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < P.card by omega)
    exact List.ne_nil_of_mem ((hSP x).2 hx)
  -- The lexicographically least and greatest points.
  obtain ⟨a, ha⟩ : ∃ a, S.head? = some a := ⟨_, List.head?_eq_some_head hSne⟩
  obtain ⟨b, hb⟩ : ∃ b, S.getLast? = some b := ⟨_, List.getLast?_eq_some_getLast hSne⟩
  have haP : a ∈ P := (hSP a).1 (List.mem_of_mem_head? ha)
  have hbP : b ∈ P := (hSP b).1 (List.mem_of_mem_getLast? hb)
  have hab : ∀ p ∈ P, toLex a ≤ toLex p ∧ toLex p ≤ toLex b := fun p hp =>
    ⟨toLex_head_le hSs ha ((hSP p).2 hp), toLex_le_getLast hSs hb ((hSP p).2 hp)⟩
  have hab1 : a.1 < b.1 := by
    by_contra hle
    push Not at hle
    apply hncol'
    rw [collinear_iff_of_mem (p₀ := a) (Finset.mem_coe.2 haP)]
    refine ⟨(0, 1), fun p hp => ⟨p.2 - a.2, ?_⟩⟩
    have h1 := fst_le_of_toLex_le (hab p hp).1
    have h2 := fst_le_of_toLex_le (hab p hp).2
    rw [vadd_eq_add]
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      ring
  have hab_ne : a ≠ b := fun e => (e ▸ hab1).false
  have haV : a ∈ V := mem_planarHullVertices_of_lex_min haP fun p hp => (hab p hp).1
  have hbV : b ∈ V := mem_planarHullVertices_of_lex_max hbP fun p hp => (hab p hp).2
  -- The lower chain from `a` to `b` and the upper chain `M` from `b` back to `a`.
  obtain ⟨lower, hLsub, hLh, hLl, hLt, hLe⟩ := exists_lower_chain S hSs
  obtain ⟨M, hMsub, hMh, hMl, hMt, hMe⟩ := exists_upper_chain S hSs
  rw [ha] at hLh hMl
  rw [hb] at hLl hMh
  have hLeP : ∀ p ∈ P, lower.IsChain fun u v => 0 ≤ planarTurn u v p :=
    fun p hp => hLe p ((hSP p).2 hp)
  have hMeP : ∀ p ∈ P, M.IsChain fun u v => 0 ≤ planarTurn u v p :=
    fun p hp => hMe p ((hSP p).2 hp)
  have hLeK := isChain_convexHull hLeP
  have hMeK := isChain_convexHull hMeP
  have hLP : ∀ x ∈ lower, x ∈ P := fun x hx => (hSP x).1 (hLsub.subset hx)
  have hMP : ∀ x ∈ M, x ∈ P := fun x hx => (hSP x).1 (List.mem_reverse.1 (hMsub.subset hx))
  have hLs : lower.Pairwise fun p q => toLex p < toLex q := hSs.sublist hLsub
  obtain ⟨upper, hupper⟩ : ∃ upper : List (ℝ × ℝ), upper = M.reverse := ⟨_, rfl⟩
  have hMup : M = upper.reverse := by rw [hupper, List.reverse_reverse]
  have hUs : upper.Pairwise fun p q => toLex p < toLex q := by
    rw [hupper]
    exact hSs.sublist (by simpa using List.reverse_sublist.2 hMsub)
  have hUh : upper.head? = some a := by rw [hupper, List.head?_reverse, hMl]
  have hUl : upper.getLast? = some b := by rw [hupper, List.getLast?_reverse, hMh]
  have hUP : ∀ x ∈ upper, x ∈ P := fun x hx => hMP x (by rwa [hupper, List.mem_reverse] at hx)
  have hUe : ∀ p ∈ P, upper.IsChain fun u v => planarTurn u v p ≤ 0 := by
    intro p hp
    rw [hupper, List.isChain_reverse]
    refine (hMeP p hp).imp fun u v huv => ?_
    rw [planarTurn_swap]
    linarith
  have hMU : ∀ u v, (u, v) ∈ M.zip M.tail ↔ (v, u) ∈ upper.zip upper.tail := by
    intro u v
    rw [hMup]
    exact mem_zip_tail_reverse
  -- Every point of both chains is a hull vertex.
  have hLV : ∀ x ∈ lower, x ∈ V := chain_mem_planarHullVertices hLP hLt hLeK
    (fun x hx => (Option.some.inj (hLh.symm.trans hx)) ▸ haV)
    (fun x hx => (Option.some.inj (hLl.symm.trans hx)) ▸ hbV)
  have hMV : ∀ x ∈ M, x ∈ V := chain_mem_planarHullVertices hMP hMt hMeK
    (fun x hx => (Option.some.inj (hMh.symm.trans hx)) ▸ hbV)
    (fun x hx => (Option.some.inj (hMl.symm.trans hx)) ▸ haV)
  have hUV : ∀ x ∈ upper, x ∈ V := fun x hx => hMV x (by rwa [hupper, List.mem_reverse] at hx)
  -- The lower chain lies on or below the segment `ab`, the upper chain on or above it.
  have hLH : ∀ c ∈ lower, planarTurn a b c ≤ 0 :=
    chain_planarTurn_nonpos haP hbP hab hLP hLs hLl hLeP
  have hUH : ∀ c ∈ upper, 0 ≤ planarTurn a b c :=
    chain_planarTurn_nonneg haP hbP hab hUP hUs hUl hUe
  have hline : ∀ v ∈ V, planarTurn a b v = 0 → v = a ∨ v = b := by
    intro v hv h0
    by_contra hne
    push Not at hne
    have hvP := (mem_planarHullVertices.1 hv).1
    exact not_between_of_mem_planarHullVertices haP hbP hv h0
      (lt_of_le_of_ne (hab v hvP).1 fun e => hne.1 (toLex.injective e).symm)
      (lt_of_le_of_ne (hab v hvP).2 fun e => hne.2 (toLex.injective e))
  -- The vertex list `W`: the lower chain, then the inner points of the upper chain backwards.
  obtain ⟨Li, hLi⟩ := exists_eq_cons_append hLh hLl hab_ne
  obtain ⟨Mi, hMi⟩ := exists_eq_cons_append hMh hMl hab_ne.symm
  obtain ⟨W, hW⟩ : ∃ W : List (ℝ × ℝ), W = lower ++ Mi := ⟨_, rfl⟩
  have hWout : W = lower ++ upper.reverse.tail.dropLast := by
    rw [hW, ← hMup, hMi, List.tail_cons, List.dropLast_concat]
  have hLlen : lower.length = Li.length + 2 := by
    rw [hLi]
    simp
  have hUlen : upper.length = Mi.length + 2 := by
    rw [hupper, List.length_reverse, hMi]
    simp
  have hWlen' : W.length = Li.length + Mi.length + 2 := by
    rw [hW, List.length_append, hLlen]
    omega
  have hLnd : lower.Nodup := hLs.imp fun h e => (e ▸ h).false
  have hMnd : M.Nodup := by
    rw [hMup]
    exact List.nodup_reverse.2 (hUs.imp fun h e => (e ▸ h).false)
  rw [hMi, List.nodup_cons, List.nodup_append] at hMnd
  have hWnd : W.Nodup := by
    rw [hW, List.nodup_append]
    refine ⟨hLnd, hMnd.2.1, ?_⟩
    intro x hx y hy e
    subst e
    have hxM : x ∈ M := by
      rw [hMi]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ hy)
    rcases hline x (hLV x hx) (le_antisymm (hLH x hx) (hUH x (by
      rw [hupper]
      exact List.mem_reverse.2 hxM))) with rfl | rfl
    · exact hMnd.2.2.2 x hy x (List.mem_singleton_self x) rfl
    · exact hMnd.1 (List.mem_append_left _ hy)
  have hWV : ∀ x ∈ W, x ∈ V := by
    intro x hx
    rw [hW, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hLV x hx
    · exact hMV x (by
        rw [hMi]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hx))
  have hWP : ∀ x ∈ W, x ∈ P := fun x hx => (mem_planarHullVertices.1 (hWV x hx)).1
  have hWK : ∀ x ∈ W, x ∈ K := fun x hx => subset_convexHull ℝ _ (hWP x hx)
  have hW3 : 3 ≤ W.length := by
    by_contra hlt
    have hLi0 : Li = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hMi0 : Mi = [] := List.eq_nil_of_length_eq_zero (by omega)
    apply hncol'
    refine collinear_of_planarTurn_eq_zero haP hab1 fun p hp => le_antisymm ?_ ?_
    · have hc := hMeP p hp
      rw [hMi, hMi0] at hc
      have hc' : 0 ≤ planarTurn b a p := by simpa using hc
      rw [planarTurn_swap] at hc'
      linarith
    · have hc := hLeP p hp
      rw [hLi, hLi0] at hc
      simpa using hc
  -- The closed polygon through `W`.
  have hWa : W.head? = some a := by
    rw [hW, hLi]
    rfl
  have hCpairs : ∀ u v, (u, v) ∈ (W ++ [a]).zip (W ++ [a]).tail ↔
      (u, v) ∈ lower.zip lower.tail ∨ (u, v) ∈ M.zip M.tail := by
    intro u v
    have hC : W ++ [a] = lower ++ M.tail := by
      rw [hW, hMi, List.tail_cons, List.append_assoc]
    rw [hC, zip_tail_append (by simp [hLi]) (by rw [hLl, hMh]), List.mem_append]
  have hedge : ∀ i : Fin W.length,
      (W.get i, W.get (finRotate W.length i)) ∈ lower.zip lower.tail ∨
        (W.get i, W.get (finRotate W.length i)) ∈ M.zip M.tail := fun i =>
    (hCpairs _ _).1 ((mem_zip_tail_append_head hWa).2 ⟨i, rfl, rfl⟩)
  have hedge' : ∀ u v, ((u, v) ∈ lower.zip lower.tail ∨ (u, v) ∈ M.zip M.tail) →
      ∃ i : Fin W.length, W.get i = u ∧ W.get (finRotate W.length i) = v := fun u v huv =>
    (mem_zip_tail_append_head hWa).1 ((hCpairs u v).2 huv)
  -- Every edge has the hull on its left, and every corner turns strictly left.
  have hleft : ∀ i : Fin W.length, ∀ p ∈ K,
      0 ≤ planarTurn (W.get i) (W.get (finRotate W.length i)) p := by
    intro i p hp
    rcases hedge i with h' | h'
    · exact isChain_iff_forall_mem_zip_tail.1 (hLeK p hp) _ _ h'
    · exact isChain_iff_forall_mem_zip_tail.1 (hMeK p hp) _ _ h'
  have hinj : Function.Injective W.get := List.nodup_iff_injective_get.1 hWnd
  have hturn : ∀ i : Fin W.length, 0 < planarTurn (W.get i) (W.get (finRotate W.length i))
      (W.get (finRotate W.length (finRotate W.length i))) := by
    intro i
    refine lt_of_le_of_ne (hleft i _ (hWK _ (List.get_mem _ _))) (Ne.symm ?_)
    refine planarTurn_ne_zero_of_mem_planarHullVertices (hWV _ (List.get_mem _ _))
      (hWV _ (List.get_mem _ _)) (hWV _ (List.get_mem _ _)) ?_ ?_ ?_
    · exact fun e => finRotate_ne_self (by omega) i (hinj e).symm
    · exact fun e => finRotate_ne_self (by omega) _ (hinj e).symm
    · exact fun e => finRotate_finRotate_ne_self hW3 i (hinj e).symm
  -- A point on the left of every edge lies in the hull of `W`.
  have hregion : ∀ x, (∀ i : Fin W.length,
      0 ≤ planarTurn (W.get i) (W.get (finRotate W.length i)) x) →
      x ∈ convexHull ℝ (↑W.toFinset : Set (ℝ × ℝ)) := by
    intro x hx
    refine mem_convexHull_of_corners ⟨a, List.mem_toFinset.2 (List.mem_of_mem_head? hWa)⟩
      fun c hc => ?_
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 (List.mem_toFinset.1 hc)
    refine ⟨W.get ((finRotate W.length).symm j), List.mem_toFinset.2 (List.get_mem _ _),
      W.get (finRotate W.length j), List.mem_toFinset.2 (List.get_mem _ _), ?_, ?_, hx j⟩
    · have h1 := hturn ((finRotate W.length).symm j)
      rwa [Equiv.apply_symm_apply] at h1
    · have h1 := hx ((finRotate W.length).symm j)
      rwa [Equiv.apply_symm_apply] at h1
  have hWK' : convexHull ℝ (↑W.toFinset : Set (ℝ × ℝ)) ⊆ K :=
    convexHull_mono fun x hx => hWP x (List.mem_toFinset.1 hx)
  have hKW : K ⊆ convexHull ℝ (↑W.toFinset : Set (ℝ × ℝ)) :=
    fun x hx => hregion x fun i => hleft i x hx
  -- Hence the hull vertices are exactly the points of `W`.
  have hVW : ∀ v ∈ V, v ∈ W := by
    intro v hv
    by_contra hvW
    obtain ⟨hvP, hvnot⟩ := mem_planarHullVertices.1 hv
    apply hvnot
    refine convexHull_mono (fun w hw => ?_) (hKW (subset_convexHull ℝ _ hvP))
    rw [Finset.mem_coe, List.mem_toFinset] at hw
    rw [Finset.mem_coe, Finset.mem_erase]
    exact ⟨fun e => hvW (e ▸ hw), hWP w hw⟩
  have hVeq : W.toFinset = V := by
    ext x
    rw [List.mem_toFinset]
    exact ⟨hWV x, hVW x⟩
  have hWlen : W.length = h := by
    change W.length = V.card
    rw [← hVeq, List.toFinset_card_of_nodup hWnd]
  have hKeq : K = convexHull ℝ (↑V : Set (ℝ × ℝ)) := by
    apply Set.Subset.antisymm
    · rw [← hVeq]
      exact hKW
    · exact convexHull_mono fun x hx => (mem_planarHullVertices.1 hx).1
  have hext : (↑V : Set (ℝ × ℝ)) = K.extremePoints ℝ := by
    apply Set.Subset.antisymm
    · intro v hv
      obtain ⟨j, rfl⟩ := List.mem_iff_get.1 (hVW v hv)
      have h1 := hturn ((finRotate W.length).symm j)
      rw [Equiv.apply_symm_apply] at h1
      refine mem_extremePoints_of_corner h1 (hWK _ (List.get_mem _ _))
        fun x hx => ⟨?_, hleft j x hx⟩
      have h2 := hleft ((finRotate W.length).symm j) x hx
      rwa [Equiv.apply_symm_apply] at h2
    · rw [hKeq]
      exact extremePoints_convexHull_subset
  -- The frontier of the hull is the union of the closed edges.
  have hfr : frontier K =
      ⋃ i : Fin W.length, segment ℝ (W.get i) (W.get (finRotate W.length i)) := by
    rw [(P.finite_toSet.isClosed_convexHull ℝ).frontier_eq]
    apply Set.Subset.antisymm
    · rintro x ⟨hxK, hxint⟩
      obtain ⟨i, hi⟩ : ∃ i : Fin W.length,
          planarTurn (W.get i) (W.get (finRotate W.length i)) x = 0 := by
        by_contra hall
        push Not at hall
        have hopen : IsOpen (⋂ i : Fin W.length,
            {y | 0 < planarTurn (W.get i) (W.get (finRotate W.length i)) y}) :=
          isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_planarTurn _ _)
        refine hxint (interior_maximal (fun y hy => hWK' (hregion y fun i =>
          (show (0 : ℝ) < _ from Set.mem_iInter.1 hy i).le)) hopen ?_)
        exact Set.mem_iInter.2 fun i => lt_of_le_of_ne (hleft i x hxK) (hall i).symm
      refine Set.mem_iUnion.2 ⟨i, ?_⟩
      have h1 := hturn ((finRotate W.length).symm i)
      rw [Equiv.apply_symm_apply] at h1
      have h3 := hleft ((finRotate W.length).symm i) x hxK
      rw [Equiv.apply_symm_apply] at h3
      exact mem_segment_of_corners h1 (hturn i) hi h3 (hleft (finRotate W.length i) x hxK)
    · intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      refine ⟨(convex_convexHull ℝ _).segment_subset (hWK _ (List.get_mem _ _))
        (hWK _ (List.get_mem _ _)) hi, ?_⟩
      refine notMem_interior_of_planarTurn_eq_zero
        (fun e => finRotate_ne_self (by omega) i (hinj e).symm) (hleft i) ?_
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := hi
      rw [planarTurn_combo _ _ _ _ hst, planarTurn_self_left, planarTurn_self_right]
      ring
  have hbd : (⟨W.get⟩ : Polygon (ℝ × ℝ) W.length).boundary ℝ = frontier K := by
    rw [hfr]
    simp only [Polygon.boundary, Polygon.edgeSet, affineSegment_eq_segment]
  have htrace : frontier K = hullChainTrace upper ∪ hullChainTrace lower := by
    rw [hfr]
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      rcases hedge i with h' | h'
      · exact Or.inr ⟨_, _, h', hi⟩
      · exact Or.inl ⟨_, _, (hMU _ _).1 h', by rwa [segment_symm]⟩
    · rintro x (⟨u, v, huv, hx⟩ | ⟨u, v, huv, hx⟩)
      · obtain ⟨i, hu, hv⟩ := hedge' v u (Or.inr ((hMU v u).2 huv))
        exact Set.mem_iUnion.2 ⟨i, by rwa [hu, hv, segment_symm]⟩
      · obtain ⟨i, hu, hv⟩ := hedge' u v (Or.inl huv)
        exact Set.mem_iUnion.2 ⟨i, by rwa [hu, hv]⟩
  -- The two chains meet only at `a` and `b`.
  have hinter : hullChainTrace upper ∩ hullChainTrace lower = {a, b} := by
    have hL2 : 2 ≤ lower.length := by omega
    have hU2 : 2 ≤ upper.length := by omega
    have haL : a ∈ lower := List.mem_of_mem_head? hLh
    have hbL : b ∈ lower := List.mem_of_mem_getLast? hLl
    have haU : a ∈ upper := List.mem_of_mem_head? hUh
    have hbU : b ∈ upper := List.mem_of_mem_getLast? hUl
    apply Set.Subset.antisymm
    · rintro x ⟨hxU, hxL⟩
      have h1 : 0 ≤ planarTurn a b x :=
        hullChainTrace_subset (convex_planarTurn_nonneg a b) hUH hxU
      have h2 : planarTurn a b x ≤ 0 :=
        hullChainTrace_subset (convex_planarTurn_nonpos a b) hLH hxL
      have h0 : planarTurn a b x = 0 := le_antisymm h2 h1
      have hor : x = a ∨ x = b := by
        rcases le_or_gt 3 upper.length with hU3 | hU3
        · exact eq_or_eq_of_mem_hullChainTrace (fun x y s t hst => planarTurn_combo a b x y hst)
            hU3 hUs hUh hUl hUH (fun c hc => hline c (hUV c hc)) hxU h0
        · refine eq_or_eq_of_mem_hullChainTrace (g := fun c => -planarTurn a b c)
            (fun x y s t hst => by linear_combination -planarTurn_combo a b x y hst) (by omega)
            hLs hLh hLl (fun c hc => neg_nonneg.2 (hLH c hc))
            (fun c hc hc0 => hline c (hLV c hc) (neg_eq_zero.1 hc0)) hxL (by simp [h0])
      rcases hor with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl
    · rintro x (rfl | rfl)
      · exact ⟨mem_hullChainTrace_of_mem hU2 haU, mem_hullChainTrace_of_mem hL2 haL⟩
      · exact ⟨mem_hullChainTrace_of_mem hU2 hbU, mem_hullChainTrace_of_mem hL2 hbL⟩
  -- Vertical edges sit at the two ends.
  have hvert : ∀ i : Fin W.length, (W.get i).1 = (W.get (finRotate W.length i)).1 →
      ((W.get i).1 = a.1 ∧ (W.get (finRotate W.length i), W.get i) ∈ upper.zip upper.tail) ∨
        ((W.get i).1 = b.1 ∧ (W.get i, W.get (finRotate W.length i)) ∈ lower.zip lower.tail) := by
    intro i h1
    have hiP := hWP _ (List.get_mem W i)
    rcases hedge i with h' | h'
    · refine Or.inr ⟨le_antisymm (fst_le_of_toLex_le (hab _ hiP).2) ?_, h'⟩
      exact fst_le_of_vertical h1 (snd_lt_of_toLex_lt (toLex_lt_of_mem_zip_tail hLs h') h1)
        (hleft i) (subset_convexHull ℝ _ hbP)
    · have h'' := (hMU _ _).1 h'
      refine Or.inl ⟨le_antisymm ?_ (fst_le_of_toLex_le (hab _ hiP).1), h''⟩
      exact le_fst_of_vertical h1
        (snd_lt_of_toLex_lt (toLex_lt_of_mem_zip_tail hUs h'') h1.symm) (hleft i)
        (subset_convexHull ℝ _ haP)
  have hdist : (∀ p ∈ V, ∀ q ∈ V, p.1 = q.1 → p = q) →
      ∀ p ∈ V, (p ≠ a → a.1 < p.1) ∧ (p ≠ b → p.1 < b.1) := by
    intro hd p hp
    have hpP := (mem_planarHullVertices.1 hp).1
    exact ⟨fun hpa => lt_of_le_of_ne (fst_le_of_toLex_le (hab p hpP).1)
        fun e => hpa (hd p hp a haV e.symm),
      fun hpb => lt_of_le_of_ne (fst_le_of_toLex_le (hab p hpP).2)
        fun e => hpb (hd p hp b hbV e)⟩
  rw [← hWlen]
  refine ⟨⟨W.get⟩, W, lower, upper, a, b, convex_convexHull ℝ _, fun p => Finset.mem_convexHull',
    hKeq, hext, hW3, (List.ofFn_get W).symm, hWnd, hVeq, rfl, hbd, hturn, hleft, haV, hbV, hab1,
    fun p hp => hab p (mem_planarHullVertices.1 hp).1, hLh, hLl, hUh, hUl, hLs, hUs, hWout,
    htrace, hinter, fun u v huv p hp => isChain_iff_forall_mem_zip_tail.1 (hLeK p hp) u v huv,
    fun u v huv p hp => ?_, fun p hp => hullChainTrace_subset (convex_planarTurn_nonneg a b) hUH hp,
    fun p hp => hullChainTrace_subset (convex_planarTurn_nonpos a b) hLH hp, hvert, hdist⟩
  have h1 := isChain_iff_forall_mem_zip_tail.1 (hMeK p hp) v u ((hMU v u).2 huv)
  rw [planarTurn_swap] at h1
  linarith

end Cslib.Algorithms.Lean.Geometry
