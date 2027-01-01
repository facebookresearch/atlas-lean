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

private theorem planarTurn_neg (a b c : ℝ × ℝ) : planarTurn (-a) (-b) (-c) = planarTurn a b c := by
  simp only [planarTurn_apply, Prod.fst_neg, Prod.snd_neg]
  ring

private theorem planarTurn_swap (a b c : ℝ × ℝ) : planarTurn b a c = -planarTurn a b c := by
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

private theorem continuous_planarTurn (a b : ℝ × ℝ) : Continuous (planarTurn a b) := by
  rw [funext (planarTurn_apply a b)]
  fun_prop

/-! ### Hull vertices -/

/-- Strictly lexicographically larger points form a convex set. -/
private theorem convex_toLex_gt (a : ℝ × ℝ) : Convex ℝ {x : ℝ × ℝ | toLex a < toLex x} := by
  refine convex_iff_forall_pos.2 fun x hx y hy s t hs ht hst => ?_
  obtain rfl : t = 1 - s := by linarith
  simp only [Set.mem_ofPred_eq, Prod.Lex.toLex_lt_toLex, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
  rcases hx with hx | ⟨hx, hx'⟩ <;> rcases hy with hy | ⟨hy, hy'⟩
  · left; nlinarith
  · left; nlinarith
  · left; nlinarith
  · right; constructor <;> nlinarith

private theorem toLex_neg_lt_neg {p q : ℝ × ℝ} : toLex (-p) < toLex (-q) ↔ toLex q < toLex p := by
  simp only [Prod.Lex.toLex_lt_toLex, Prod.fst_neg, Prod.snd_neg, neg_lt_neg_iff, neg_inj, eq_comm]

private theorem mem_planarHullVertices {P : Finset (ℝ × ℝ)} {p : ℝ × ℝ} :
    p ∈ planarHullVertices P ↔ p ∈ P ∧ p ∉ convexHull ℝ (↑(P.erase p) : Set (ℝ × ℝ)) := by
  classical
  unfold planarHullVertices
  rw [Finset.mem_filter]

/-- A point of a finite planar set that is lexicographically least or greatest is a hull vertex. -/
private theorem mem_planarHullVertices_of_lex {P : Finset (ℝ × ℝ)} {a : ℝ × ℝ} (ha : a ∈ P)
    (h : (∀ p ∈ P, toLex a ≤ toLex p) ∨ ∀ p ∈ P, toLex p ≤ toLex a) :
    a ∈ planarHullVertices P := by
  refine mem_planarHullVertices.2 ⟨ha, fun hmem => ?_⟩
  rcases h with h | h
  · refine lt_irrefl (toLex a) (convexHull_min (fun q hq => ?_) (convex_toLex_gt a) hmem)
    obtain ⟨hne, hq⟩ := Finset.mem_erase.1 hq
    exact (h q hq).lt_of_ne fun e => hne (toLex.injective e).symm
  · refine lt_irrefl (toLex (-a)) (convexHull_min (fun q hq => ?_) (convex_toLex_gt (-a)).neg hmem)
    obtain ⟨hne, hq⟩ := Finset.mem_erase.1 hq
    exact toLex_neg_lt_neg.2 ((h q hq).lt_of_ne fun e => hne (toLex.injective e))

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
  have heq := corner_decomp h x
  rw [hz (planarTurn_self_right p c) (hside x hx).1 (hside y hy).1,
    hz (planarTurn_self_left c q) (hside x hx).2 (hside y hy).2] at heq
  simpa [sub_eq_zero] using heq

/-- A point `x` lies in the convex hull of a nonempty finite planar set `S` if for each `c` in
`S` there are `p, q` in `S` making a strict left turn `pcq` with `x` on or left of `pc` and `cq`. -/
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
  have h1 := mul_nonneg (div_nonneg hqx h.le) (sub_nonneg.2 (hcmax p hp))
  have h2 := mul_nonneg (div_nonneg hpx h.le) (sub_nonneg.2 (hcmax q hq))
  have h3 := hlt c (subset_convexHull ℝ _ (Finset.mem_coe.2 hc))
  linarith

/-- If the planar chain `p,u,v,q` turns strictly left at `u` and `v`, a point on the line
through `u` and `v` lying on or left of `pu` and `vq` belongs to the closed segment `uv`. -/
private theorem mem_segment_of_corners {p u v q x : ℝ × ℝ} (h1 : 0 < planarTurn p u v)
    (h2 : 0 < planarTurn u v q) (hx : planarTurn u v x = 0) (hpx : 0 ≤ planarTurn p u x)
    (hqx : 0 ≤ planarTurn v q x) : x ∈ segment ℝ u v := by
  obtain ⟨β, hβdef⟩ : ∃ β, β = planarTurn p u x / planarTurn p u v := ⟨_, rfl⟩
  have he := corner_decomp h1 x
  rw [hx, zero_div, zero_smul, zero_add, ← hβdef, sub_eq_iff_eq_add] at he
  have hxe : (1 - β) • u + β • v = x := by
    rw [he]
    module
  have hq' : planarTurn v q x = (1 - β) * planarTurn u v q := by
    rw [← hxe, planarTurn_combo v q u v (by ring), planarTurn_self_left]
    simp only [planarTurn_apply]
    ring
  exact ⟨1 - β, β, by nlinarith, hβdef ▸ div_nonneg hpx h1.le, by ring, hxe⟩

/-- If some point lies strictly left of the directed edge `uv` and the planar set `A` lies on
or left of it, then no point on the line through `u` and `v` belongs to the interior of `A`. -/
private theorem notMem_interior_of_planarTurn_eq_zero {A : Set (ℝ × ℝ)} {u v w x : ℝ × ℝ}
    (hw : 0 < planarTurn u v w) (hA : ∀ y ∈ A, 0 ≤ planarTurn u v y) (hx : planarTurn u v x = 0) :
    x ∉ interior A := by
  intro hint
  have hpath : Continuous fun t : ℝ => (1 + t) • x + (-t) • w := by fun_prop
  have hev := (hpath.tendsto' 0 x (by simp)).eventually (mem_interior_iff_mem_nhds.1 hint)
  obtain ⟨t, htA, ht⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  have := hA _ htA
  rw [planarTurn_combo _ _ _ _ (by ring), hx] at this
  nlinarith [mul_pos (Set.mem_Ioi.1 ht) hw]

/-! ### Collinear points -/

/-- A planar set containing `a` and lying on the line through `a` and `b ≠ a` is collinear. -/
private theorem collinear_of_planarTurn_eq_zero {A : Set (ℝ × ℝ)} {a b : ℝ × ℝ} (ha : a ∈ A)
    (hab : a ≠ b) (h : ∀ p ∈ A, planarTurn a b p = 0) : Collinear ℝ A := by
  have hd : (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 ≠ 0 := fun h0 => hab (Prod.ext
    (by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)])
    (by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]))
  rw [collinear_iff_of_mem ha]
  refine ⟨b - a, fun p hp => ⟨((p.1 - a.1) * (b.1 - a.1) + (p.2 - a.2) * (b.2 - a.2)) /
    ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2), ?_⟩⟩
  have hp0 := h p hp
  rw [planarTurn_apply] at hp0
  rw [vadd_eq_add]
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Prod.snd_add,
    Prod.smul_snd, Prod.snd_sub, smul_eq_mul] <;> field_simp
  · linear_combination -(b.2 - a.2) * hp0
  · linear_combination (b.1 - a.1) * hp0

/-- Three distinct hull vertices are never collinear. -/
private theorem planarTurn_ne_zero_of_mem_planarHullVertices {P : Finset (ℝ × ℝ)}
    {x y z : ℝ × ℝ} (hx : x ∈ planarHullVertices P) (hy : y ∈ planarHullVertices P)
    (hz : z ∈ planarHullVertices P) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    planarTurn x y z ≠ 0 := by
  have key {x y z : ℝ × ℝ} (hx : x ∈ planarHullVertices P) (hy : y ∈ planarHullVertices P)
      (hz : z ∈ planarHullVertices P) (hxy : x ≠ y) (hzy : z ≠ y) (h : Wbtw ℝ x y z) : False := by
    have hmem {w : ℝ × ℝ} (hw : w ∈ planarHullVertices P) (hwy : w ≠ y) :
        w ∈ (↑(P.erase y) : Set (ℝ × ℝ)) :=
      Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hwy, (mem_planarHullVertices.1 hw).1⟩)
    refine (mem_planarHullVertices.1 hy).2
      (segment_subset_convexHull (𝕜 := ℝ) (hmem hx hxy) (hmem hz hzy) ?_)
    rwa [← affineSegment_eq_segment]
  intro h0
  have hc : Collinear ℝ {x, y, z} := collinear_of_planarTurn_eq_zero (a := x) (b := y) (by simp) hxy
    (by simp [h0, planarTurn_self_left, planarTurn_self_right])
  rcases hc.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact key hx hy hz hxy hyz.symm h
  · exact key hy hz hx hyz hxz h
  · exact key hz hx hy hxz.symm hxy.symm h

/-- Suppose `a ≤ c ≤ b` and `c < c'` in lexicographic order. If `a` and `b` lie on or left
of the directed edge from `c` to `c'`, the turn from `a` through `b` to `c` is nonpositive. -/
private theorem planarTurn_nonpos_of_edge {a b c c' : ℝ × ℝ} (hcc' : toLex c < toLex c')
    (hac : toLex a ≤ toLex c) (hcb : toLex c ≤ toLex b) (ha : 0 ≤ planarTurn c c' a)
    (hb : 0 ≤ planarTurn c c' b) : planarTurn a b c ≤ 0 := by
  have hA : a.1 ≤ c.1 := Prod.Lex.monotone_fst _ _ hac
  have hB : c.1 ≤ b.1 := Prod.Lex.monotone_fst _ _ hcb
  rw [planarTurn_apply] at ha hb ⊢
  rcases Prod.Lex.toLex_lt_toLex.1 hcc' with hd | ⟨hd, hd'⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 hA) hb, mul_nonneg (sub_nonneg.2 hB) ha]
  · have hb1 : b.1 = c.1 := le_antisymm (by rw [hd] at hb ⊢; nlinarith) hB
    have hb2 := (Prod.Lex.toLex_le_toLex'.1 hcb).2 hb1.symm
    rw [hb1]
    nlinarith [mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 hb2)]

/-- If the turns from `a` through `b` to both ends of a closed segment are nonnegative, a point
of the segment with zero turn must be an end with zero turn, or both ends have zero turn. -/
private theorem eq_end_of_planarTurn_eq_zero {a b u v x : ℝ × ℝ} (hu : 0 ≤ planarTurn a b u)
    (hv : 0 ≤ planarTurn a b v) (hx : x ∈ segment ℝ u v) (h0 : planarTurn a b x = 0) :
    (x = u ∧ planarTurn a b u = 0) ∨ (x = v ∧ planarTurn a b v = 0) ∨
      planarTurn a b u = 0 ∧ planarTurn a b v = 0 := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  rw [planarTurn_combo _ _ _ _ hst] at h0
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg hs hu) (mul_nonneg ht hv)).1 h0
  rcases mul_eq_zero.1 h1 with rfl | hu
  · obtain rfl : t = 1 := by linarith
    exact Or.inr (Or.inl ⟨by simp, by simpa using h2⟩)
  · rcases mul_eq_zero.1 h2 with rfl | hv
    · obtain rfl : s = 1 := by linarith
      exact Or.inl ⟨by simp, hu⟩
    · exact Or.inr (Or.inr ⟨hu, hv⟩)

/-! ### Lists -/

private theorem mem_zip_tail {l : List (ℝ × ℝ)} {u v : ℝ × ℝ} :
    (u, v) ∈ l.zip l.tail ↔ ∃ i, ∃ h : i + 1 < l.length, l[i] = u ∧ l[i + 1] = v := by
  simp only [List.mem_iff_getElem, List.getElem_zip, List.getElem_tail, Prod.mk.injEq]
  grind

private theorem toLex_lt_of_mem_zip_tail {X : List (ℝ × ℝ)}
    (hs : X.Pairwise fun p q => toLex p < toLex q) {u v : ℝ × ℝ} (h : (u, v) ∈ X.zip X.tail) :
    toLex u < toLex v := by
  obtain ⟨i, hi, rfl, rfl⟩ := mem_zip_tail.1 h
  exact hs.isChain.getElem i hi

private theorem mem_zip_tail_reverse {l : List (ℝ × ℝ)} {u v : ℝ × ℝ} :
    (u, v) ∈ l.reverse.zip l.reverse.tail ↔ (v, u) ∈ l.zip l.tail := by
  have key (l : List (ℝ × ℝ)) (u v : ℝ × ℝ) : (u, v) ∈ l.zip l.tail ↔ [u, v] <:+: l := by
    induction l with
    | nil => simp
    | cons x l ih => cases l <;> simp_all [List.infix_cons_iff, @eq_comm _ u, @eq_comm _ v]
  rw [key, key, ← List.reverse_infix, List.reverse_reverse]
  rfl

private theorem zip_tail_append (X Y : List (ℝ × ℝ)) (y : ℝ × ℝ) :
    (X ++ y :: Y).zip (X ++ y :: Y).tail =
      (X ++ [y]).zip (X ++ [y]).tail ++ (y :: Y).zip Y := by
  induction X with
  | nil => simp
  | cons x X ih => cases X <;> simp_all

private theorem exists_eq_cons_append {X : List (ℝ × ℝ)} {a b : ℝ × ℝ} (hh : X.head? = some a)
    (hl : X.getLast? = some b) (hab : a ≠ b) : ∃ Y, X = a :: (Y ++ [b]) := by
  obtain ⟨Y, rfl⟩ := List.head?_eq_some_iff.1 hh
  rcases List.eq_nil_or_concat Y with rfl | ⟨Y, y, rfl⟩ <;>
    simp_all [List.getLast?_cons]

/-! ### The chains of the monotone chain algorithm -/

/-- Let a chain of points from a finite planar set start and end at hull vertices and turn
strictly left at every inner point. If the set lies on or left of every chain edge, so does
its convex hull, and every chain point is a hull vertex. -/
private theorem chain_spec {P : Finset (ℝ × ℝ)} {X : List (ℝ × ℝ)} {a b : ℝ × ℝ}
    (hXP : ∀ x ∈ X, x ∈ P)
    (ht : ∀ i (hi : i + 2 < X.length), 0 < planarTurn X[i] X[i + 1] X[i + 2])
    (he : ∀ p ∈ P, ∀ u v, (u, v) ∈ X.zip X.tail → 0 ≤ planarTurn u v p)
    (hh : X.head? = some a) (ha : a ∈ planarHullVertices P)
    (hl : X.getLast? = some b) (hb : b ∈ planarHullVertices P) :
    (∀ u v, (u, v) ∈ X.zip X.tail → ∀ p ∈ convexHull ℝ (↑P : Set (ℝ × ℝ)),
      0 ≤ planarTurn u v p) ∧ ∀ x ∈ X, x ∈ planarHullVertices P := by
  have hK : ∀ u v, (u, v) ∈ X.zip X.tail → ∀ p ∈ convexHull ℝ (↑P : Set (ℝ × ℝ)),
      0 ≤ planarTurn u v p := fun u v huv _ hp =>
    convexHull_min (fun q hq => he q hq u v huv) (convex_planarTurn_nonneg u v) hp
  refine ⟨hK, fun x hx => ?_⟩
  rw [List.head?_eq_getElem?] at hh
  rw [List.getLast?_eq_getElem?] at hl
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  rcases i with _ | j
  · grind
  by_cases hj : j + 2 < X.length
  · have hext := mem_extremePoints_of_corner (ht j hj) (subset_convexHull ℝ _ (hXP _ hx))
      fun y hy => ⟨hK _ _ (mem_zip_tail.2 ⟨j, hi, rfl, rfl⟩) y hy,
        hK _ _ (mem_zip_tail.2 ⟨j + 1, hj, rfl, rfl⟩) y hy⟩
    refine mem_planarHullVertices.2 ⟨hXP _ hx, fun hmem => ?_⟩
    refine (((convex_convexHull ℝ _).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff).1 hext).2
      (convexHull_mono (fun q hq => ?_) hmem)
    exact ⟨subset_convexHull ℝ _ (Finset.mem_of_mem_erase hq), (Finset.mem_erase.1 hq).1⟩
  · grind

/-- For a finite planar set with lexicographic minimum `a` and maximum `b`, there is a strictly
increasing chain of its points from `a` to `b` on or right of `ab`. It turns strictly left at
each inner point and keeps the whole set on or left of each edge. -/
private theorem exists_lower_chain {P : Finset (ℝ × ℝ)} {a b : ℝ × ℝ} (ha : a ∈ P) (hb : b ∈ P)
    (hab : ∀ p ∈ P, toLex a ≤ toLex p ∧ toLex p ≤ toLex b) :
    ∃ L : List (ℝ × ℝ), (∀ x ∈ L, x ∈ P) ∧ (L.Pairwise fun p q => toLex p < toLex q) ∧
      L.head? = some a ∧ L.getLast? = some b ∧
      (∀ i (hi : i + 2 < L.length), 0 < planarTurn L[i] L[i + 1] L[i + 2]) ∧
      (∀ p ∈ P, ∀ u v, (u, v) ∈ L.zip L.tail → 0 ≤ planarTurn u v p) ∧
      ∀ c ∈ L, planarTurn a b c ≤ 0 := by
  have hcross (a b c : ℝ × ℝ) : planarTurn a b c = cross (b - a) (c - a) := by
    simp [planarTurn_apply, cross_apply, mul_comm]
  obtain ⟨S, hSP, hs⟩ : ∃ S : List (ℝ × ℝ), (∀ x, x ∈ S ↔ x ∈ P) ∧
      S.Pairwise fun p q => toLex p < toLex q := by
    refine ⟨(P.map toLex.toEmbedding).sort.map ofLex, fun x => ?_, ?_⟩
    · simp
    · exact List.pairwise_map.2 (Finset.sortedLT_sort _).pairwise
  have hne := List.ne_nil_of_mem ((hSP a).2 ha)
  have hle : S.Pairwise fun p q => toLex p ≤ toLex q := hs.imp fun h => h.le
  have hh : S.head? = some a := by
    rw [List.head?_eq_some_head hne]
    refine congrArg some (toLex.injective (le_antisymm ?_ ?_))
    · exact hle.rel_head_of_rel_head_head ((hSP a).2 ha) le_rfl
    · exact (hab _ ((hSP _).1 (List.head_mem hne))).1
  have hl : S.getLast? = some b := by
    rw [List.getLast?_eq_some_getLast hne]
    refine congrArg some (toLex.injective (le_antisymm ?_ ?_))
    · exact (hab _ ((hSP _).1 (List.getLast_mem hne))).2
    · exact hle.rel_getLast_of_rel_getLast_getLast ((hSP b).2 hb) le_rfl
  have hsub := lowerHull_sublist S hs
  have he (p) (hp : p ∈ P) (u v) (huv : (u, v) ∈ (lowerHull S).ret.zip (lowerHull S).ret.tail) :
      0 ≤ planarTurn u v p := by
    obtain ⟨i, hi, rfl, rfl⟩ := mem_zip_tail.1 huv
    rw [hcross]
    exact (lowerHull_left_of_edges S hs ((hSP p).2 hp)).getElem i hi
  have hl' := (lowerHull_getLast? S hs).trans hl
  refine ⟨(lowerHull S).ret, fun x hx => (hSP x).1 (hsub.subset hx), hs.sublist hsub,
    (lowerHull_head? S hs).trans hh, hl', fun i hi => ?_, he, fun c hc => ?_⟩
  · rw [hcross]
    exact lowerHull_turn_left S hs i hi
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    by_cases hi' : i + 1 < (lowerHull S).ret.length
    · have hedge := mem_zip_tail.2 ⟨i, hi', rfl, rfl⟩
      have hm := hab _ ((hSP _).1 (hsub.subset hc))
      exact planarTurn_nonpos_of_edge (toLex_lt_of_mem_zip_tail (hs.sublist hsub) hedge)
        hm.1 hm.2 (he a ha _ _ hedge) (he b hb _ _ hedge)
    · rw [show (lowerHull S).ret[i] = b by grind, planarTurn_self_right]

/-- For a finite planar set with lexicographic minimum `a` and maximum `b`, there is a strictly
decreasing chain of its points from `b` to `a` on or left of `ab`. It turns strictly left at
each inner point and keeps the whole set on or left of each edge. -/
private theorem exists_upper_chain {P : Finset (ℝ × ℝ)} {a b : ℝ × ℝ} (ha : a ∈ P) (hb : b ∈ P)
    (hab : ∀ p ∈ P, toLex a ≤ toLex p ∧ toLex p ≤ toLex b) :
    ∃ M : List (ℝ × ℝ), (∀ x ∈ M, x ∈ P) ∧ (M.reverse.Pairwise fun p q => toLex p < toLex q) ∧
      M.head? = some b ∧ M.getLast? = some a ∧
      (∀ i (hi : i + 2 < M.length), 0 < planarTurn M[i] M[i + 1] M[i + 2]) ∧
      (∀ p ∈ P, ∀ u v, (u, v) ∈ M.zip M.tail → 0 ≤ planarTurn u v p) ∧
      ∀ c ∈ M, 0 ≤ planarTurn a b c := by
  have hle {p q : ℝ × ℝ} (h : toLex p ≤ toLex q) : toLex (-q) ≤ toLex (-p) :=
    not_lt.1 (mt toLex_neg_lt_neg.1 h.not_gt)
  obtain ⟨L, hP, hs, hh, hl, ht, he, hH⟩ := exists_lower_chain (P := P.image Neg.neg)
    (Finset.mem_image_of_mem _ hb) (Finset.mem_image_of_mem _ ha)
    (Finset.forall_mem_image.2 fun p hp => ⟨hle (hab p hp).2, hle (hab p hp).1⟩)
  refine ⟨L.map Neg.neg, List.forall_mem_map.2 fun x hx => ?_, ?_, by simp [hh], by simp [hl],
    fun i hi => ?_, fun p hp u v huv => ?_, List.forall_mem_map.2 fun c hc => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (hP x hx)
    rwa [neg_neg]
  · rw [List.pairwise_reverse, List.pairwise_map]
    exact hs.imp toLex_neg_lt_neg.2
  · simp only [List.getElem_map, planarTurn_neg]
    exact ht i (by simpa using hi)
  · obtain ⟨i, hi, rfl, rfl⟩ := mem_zip_tail.1 huv
    simp only [List.getElem_map]
    rw [← neg_neg p, planarTurn_neg]
    exact he _ (Finset.mem_image_of_mem _ hp) _ _ (mem_zip_tail.2 ⟨i, by simpa using hi, rfl, rfl⟩)
  · have := hH c hc
    rw [← planarTurn_neg, neg_neg, neg_neg, planarTurn_swap] at this
    linarith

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

/-! ### The closed polygon -/

private theorem val_finRotate {n : ℕ} (i : Fin n) :
    ((finRotate n i : Fin n) : ℕ) = if (i : ℕ) + 1 = n then 0 else (i : ℕ) + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ m => simp [Fin.val_add_one, Fin.ext_iff]

private theorem finRotate_ne_self {N : ℕ} (hN : 2 ≤ N) (i : Fin N) : finRotate N i ≠ i := by
  grind [val_finRotate i]

private theorem finRotate_finRotate_ne_self {N : ℕ} (hN : 3 ≤ N) (i : Fin N) :
    finRotate N (finRotate N i) ≠ i := by
  grind [val_finRotate i, val_finRotate (finRotate N i)]

/-- The edges of the closed polygon through the points of `W` are the consecutive pairs of `W`
followed by its first point. -/
private theorem mem_zip_tail_append_head {W : List (ℝ × ℝ)} {a : ℝ × ℝ} (hW : W.head? = some a)
    {u v : ℝ × ℝ} : (u, v) ∈ (W ++ [a]).zip (W ++ [a]).tail ↔
      ∃ i : Fin W.length, W.get i = u ∧ W.get (finRotate W.length i) = v := by
  rw [List.head?_eq_getElem?] at hW
  have key (i : ℕ) (hi : i < W.length) : (W ++ [a])[i + 1]'(by simpa) =
      W[if i + 1 = W.length then 0 else i + 1]'(by grind) := by
    split <;> grind
  simp only [mem_zip_tail, List.get_eq_getElem, Fin.exists_iff, val_finRotate]
  grind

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
  have hK : Convex ℝ K := convex_convexHull ℝ _
  have hne : P.Nonempty := Finset.card_pos.1 (by change 0 < pts.toFinset.card; omega)
  -- The lexicographically least and greatest points.
  obtain ⟨a, haP, ha⟩ := P.exists_min_image toLex hne
  obtain ⟨b, hbP, hb⟩ := P.exists_max_image toLex hne
  have hab : ∀ p ∈ P, toLex a ≤ toLex p ∧ toLex p ≤ toLex b := fun p hp => ⟨ha p hp, hb p hp⟩
  have hfst : ∀ p ∈ P, a.1 ≤ p.1 ∧ p.1 ≤ b.1 := fun p hp =>
    ⟨Prod.Lex.monotone_fst _ _ (ha p hp), Prod.Lex.monotone_fst _ _ (hb p hp)⟩
  have hab1 : a.1 < b.1 := by
    by_contra hle
    refine hncol (collinear_of_planarTurn_eq_zero (b := a + (0, 1)) (Finset.mem_coe.2 haP)
      (by simp) fun p hp => ?_)
    have := hfst p hp
    have hp1 : p.1 = a.1 := by linarith
    simp [planarTurn_apply, hp1]
  have hab_ne : a ≠ b := fun e => (e ▸ hab1).false
  have haV : a ∈ V := mem_planarHullVertices_of_lex haP (Or.inl ha)
  have hbV : b ∈ V := mem_planarHullVertices_of_lex hbP (Or.inr hb)
  -- The lower chain from `a` to `b` and the upper chain `M` from `b` back to `a`.
  obtain ⟨lower, hLP, hLs, hLh, hLl, hLt, hLe, hLH⟩ := exists_lower_chain haP hbP hab
  obtain ⟨M, hMP, hUs, hMh, hMl, hMt, hMe, hMH⟩ := exists_upper_chain haP hbP hab
  obtain ⟨hLeK, hLV⟩ := chain_spec hLP hLt hLe hLh haV hLl hbV
  obtain ⟨hMeK, hMV⟩ := chain_spec hMP hMt hMe hMh hbV hMl haV
  have hline : ∀ v ∈ V, planarTurn a b v = 0 → v = a ∨ v = b := by
    intro v hv h0
    by_contra! hne
    exact planarTurn_ne_zero_of_mem_planarHullVertices haV hbV hv hab_ne hne.2.symm hne.1.symm h0
  -- The vertex list `W`: the lower chain, then the inner points of the upper chain backwards.
  obtain ⟨Li, hLi⟩ := exists_eq_cons_append hLh hLl hab_ne
  obtain ⟨Mi, hMi⟩ := exists_eq_cons_append hMh hMl hab_ne.symm
  obtain ⟨W, hW⟩ : ∃ W : List (ℝ × ℝ), W = lower ++ Mi := ⟨_, rfl⟩
  have hWnd : W.Nodup := by
    have hLnd : lower.Nodup := hLs.imp fun h e => (e ▸ h).false
    have hMnd : M.Nodup := List.nodup_reverse.1 (hUs.imp fun h e => (e ▸ h).false)
    rw [hMi, List.nodup_cons, List.nodup_append] at hMnd
    refine hW ▸ List.nodup_append.2 ⟨hLnd, hMnd.2.1, fun x hx y hy e => ?_⟩
    subst e
    rcases hline x (hLV x hx) (le_antisymm (hLH x hx) (hMH x (by simp [hMi, hy]))) with rfl | rfl
    · exact hMnd.2.2.2 x hy x (List.mem_singleton_self x) rfl
    · exact hMnd.1 (List.mem_append_left _ hy)
  have hWV : ∀ x ∈ W, x ∈ V := fun x hx => (List.mem_append.1 (hW ▸ hx)).elim (hLV x)
    fun hx => hMV x (by simp [hMi, hx])
  have hWP : ∀ x ∈ W, x ∈ P := fun x hx => (mem_planarHullVertices.1 (hWV x hx)).1
  have hWK : ∀ i, W.get i ∈ K := fun i => subset_convexHull ℝ _ (hWP _ (List.get_mem W i))
  have hW3 : 3 ≤ W.length := by
    by_contra hlt
    have hlen : W.length = Li.length + Mi.length + 2 := by
      simp only [hW, hLi, List.length_append, List.length_cons, List.length_nil]
      omega
    obtain rfl : Li = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain rfl : Mi = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine hncol (collinear_of_planarTurn_eq_zero (Finset.mem_coe.2 haP) hab_ne
      fun p hp => le_antisymm ?_ (hLe p hp a b (by simp [hLi])))
    have := hMe p hp b a (by simp [hMi])
    rw [planarTurn_swap] at this
    linarith
  -- The closed polygon through `W`.
  have hedge : ∀ u v, (∃ i : Fin W.length, W.get i = u ∧ W.get (finRotate W.length i) = v) ↔
      (u, v) ∈ lower.zip lower.tail ∨ (u, v) ∈ M.zip M.tail := by
    intro u v
    rw [← mem_zip_tail_append_head (a := a) (by simp [hW, hLi]),
      show W ++ [a] = (a :: Li) ++ b :: (Mi ++ [a]) by simp [hW, hLi], zip_tail_append,
      List.mem_append, hLi, hMi]
    rfl
  -- Every edge has the hull on its left, and every corner turns strictly left.
  have hleft : ∀ i : Fin W.length, ∀ p ∈ K,
      0 ≤ planarTurn (W.get i) (W.get (finRotate W.length i)) p := fun i =>
    ((hedge _ _).1 ⟨i, rfl, rfl⟩).elim (hLeK _ _) (hMeK _ _)
  have hinj : Function.Injective W.get := List.nodup_iff_injective_get.1 hWnd
  have hturn : ∀ i : Fin W.length, 0 < planarTurn (W.get i) (W.get (finRotate W.length i))
      (W.get (finRotate W.length (finRotate W.length i))) := fun i =>
    (hleft i _ (hWK _)).lt_of_ne' (planarTurn_ne_zero_of_mem_planarHullVertices
      (hWV _ (List.get_mem _ _)) (hWV _ (List.get_mem _ _)) (hWV _ (List.get_mem _ _))
      (hinj.ne (finRotate_ne_self (by omega) i).symm)
      (hinj.ne (finRotate_ne_self (by omega) _).symm)
      (hinj.ne (finRotate_finRotate_ne_self hW3 i).symm))
  -- A point on the left of every edge lies in the hull of `W`.
  have hregion : ∀ x, (∀ i : Fin W.length,
      0 ≤ planarTurn (W.get i) (W.get (finRotate W.length i)) x) →
      x ∈ convexHull ℝ (↑W.toFinset : Set (ℝ × ℝ)) := by
    intro x hx
    refine mem_convexHull_of_corners ⟨a, by simp [hW, hLi]⟩ fun c hc => ?_
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 (List.mem_toFinset.1 hc)
    obtain ⟨i, rfl⟩ := (finRotate W.length).surjective j
    exact ⟨_, List.mem_toFinset.2 (List.get_mem W i), _, List.mem_toFinset.2 (List.get_mem W _),
      hturn i, hx i, hx _⟩
  -- Hence the hull vertices are exactly the points of `W`.
  have hVeq : W.toFinset = V := by
    ext v
    rw [List.mem_toFinset]
    refine ⟨hWV v, fun hv => ?_⟩
    by_contra hvW
    obtain ⟨hvP, hvnot⟩ := mem_planarHullVertices.1 hv
    refine hvnot (convexHull_mono (fun w hw => ?_)
      (hregion v fun i => hleft i v (subset_convexHull ℝ _ hvP)))
    have hw := List.mem_toFinset.1 (Finset.mem_coe.1 hw)
    exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => hvW (e ▸ hw), hWP w hw⟩)
  have hWlen : W.length = h :=
    (List.toFinset_card_of_nodup hWnd).symm.trans (congrArg Finset.card hVeq)
  have hKeq : K = convexHull ℝ (↑V : Set (ℝ × ℝ)) :=
    Set.Subset.antisymm (fun x hx => hVeq ▸ hregion x fun i => hleft i x hx)
      (convexHull_mono fun x hx => (mem_planarHullVertices.1 hx).1)
  have hext : (↑V : Set (ℝ × ℝ)) = K.extremePoints ℝ := by
    refine Set.Subset.antisymm (fun v hv => ?_) (hKeq ▸ extremePoints_convexHull_subset)
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 (List.mem_toFinset.1 (hVeq ▸ Finset.mem_coe.1 hv))
    obtain ⟨i, rfl⟩ := (finRotate W.length).surjective j
    exact mem_extremePoints_of_corner (hturn i) (hWK _) fun x hx => ⟨hleft i x hx, hleft _ x hx⟩
  -- The frontier of the hull is the union of the closed edges.
  have hfr : frontier K =
      ⋃ i : Fin W.length, segment ℝ (W.get i) (W.get (finRotate W.length i)) := by
    rw [(P.finite_toSet.isClosed_convexHull ℝ).frontier_eq]
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨hxK, hxint⟩
      obtain ⟨i, hi⟩ : ∃ i : Fin W.length,
          planarTurn (W.get i) (W.get (finRotate W.length i)) x = 0 := by
        by_contra! hall
        refine hxint (mem_interior.2 ⟨⋂ i : Fin W.length,
          {y | 0 < planarTurn (W.get i) (W.get (finRotate W.length i)) y}, fun y hy => ?_,
          isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_planarTurn _ _),
          Set.mem_iInter.2 fun i => (hleft i x hxK).lt_of_ne' (hall i)⟩)
        change y ∈ K
        rw [hKeq, ← hVeq]
        exact hregion y fun i => (show (0 : ℝ) < _ from Set.mem_iInter.1 hy i).le
      obtain ⟨j, rfl⟩ := (finRotate W.length).surjective i
      exact ⟨_, mem_segment_of_corners (hturn j) (hturn _) hi (hleft j x hxK) (hleft _ x hxK)⟩
    · rintro ⟨i, hi⟩
      refine ⟨hK.segment_subset (hWK _) (hWK _) hi,
        notMem_interior_of_planarTurn_eq_zero (hturn i) (hleft i) ?_⟩
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := hi
      rw [planarTurn_combo _ _ _ _ hst, planarTurn_self_left, planarTurn_self_right]
      ring
  have hbd : (⟨W.get⟩ : Polygon (ℝ × ℝ) W.length).boundary ℝ = frontier K := by
    rw [hfr]
    simp only [Polygon.boundary, Polygon.edgeSet, affineSegment_eq_segment]
  have htrace : frontier K = hullChainTrace M.reverse ∪ hullChainTrace lower := by
    rw [hfr]
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      rcases (hedge _ _).1 ⟨i, rfl, rfl⟩ with h' | h'
      · exact Or.inr ⟨_, _, h', hi⟩
      · exact Or.inl ⟨_, _, mem_zip_tail_reverse.2 h', by rwa [segment_symm]⟩
    · rintro (⟨u, v, huv, hx⟩ | ⟨u, v, huv, hx⟩)
      · obtain ⟨i, rfl, rfl⟩ := (hedge _ _).2 (Or.inr (mem_zip_tail_reverse.1 huv))
        exact ⟨i, by rwa [segment_symm]⟩
      · obtain ⟨i, rfl, rfl⟩ := (hedge _ _).2 (Or.inl huv)
        exact ⟨i, hx⟩
  -- The upper chain lies on or above the segment `ab` and the lower chain on or below it, so they
  -- meet only at `a` and `b`.
  have hUT : ∀ p ∈ hullChainTrace M.reverse, 0 ≤ planarTurn a b p :=
    hullChainTrace_subset (convex_planarTurn_nonneg a b) fun c hc => hMH c (List.mem_reverse.1 hc)
  have hLH' : ∀ c ∈ lower, 0 ≤ planarTurn b a c := fun c hc => by
    rw [planarTurn_swap]
    linarith [hLH c hc]
  have hLT : ∀ p ∈ hullChainTrace lower, planarTurn a b p ≤ 0 := fun p hp => by
    have : 0 ≤ planarTurn b a p := hullChainTrace_subset (convex_planarTurn_nonneg b a) hLH' hp
    rw [planarTurn_swap] at this
    linarith
  have hinter : hullChainTrace M.reverse ∩ hullChainTrace lower = {a, b} := by
    have hends {u v : ℝ × ℝ} (hu : u ∈ V) (hv : v ∈ V) (hu0 : planarTurn a b u = 0)
        (hv0 : planarTurn a b v = 0) (huv : toLex u < toLex v) : u = a ∧ v = b := by
      rcases hline u hu hu0 with rfl | rfl <;> rcases hline v hv hv0 with rfl | rfl
      · exact absurd huv (lt_irrefl _)
      · exact ⟨rfl, rfl⟩
      · exact absurd huv (ha _ hbP).not_gt
      · exact absurd huv (lt_irrefl _)
    refine Set.Subset.antisymm ?_ ?_
    · rintro x ⟨hxU, hxL⟩
      have h0 := le_antisymm (hLT x hxL) (hUT x hxU)
      have hswap (p : ℝ × ℝ) : planarTurn b a p = 0 ↔ planarTurn a b p = 0 := by
        rw [planarTurn_swap, neg_eq_zero]
      obtain ⟨u, v, huv, hxU⟩ := hxU
      obtain ⟨u', v', huv', hxL⟩ := hxL
      have huv₂ := mem_zip_tail_reverse.1 huv
      have hv := (List.of_mem_zip huv₂).1
      have hu := List.mem_of_mem_tail (List.of_mem_zip huv₂).2
      have hu' := (List.of_mem_zip huv').1
      have hv' := List.mem_of_mem_tail (List.of_mem_zip huv').2
      rcases eq_end_of_planarTurn_eq_zero (hMH u hu) (hMH v hv) hxU h0 with
        ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h, h₂⟩
      · exact hline _ (hMV _ hu) h
      · exact hline _ (hMV _ hv) h
      rcases eq_end_of_planarTurn_eq_zero (hLH' u' hu') (hLH' v' hv') hxL ((hswap x).2 h0) with
        ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨h', h₂'⟩
      · exact hline _ (hLV _ hu') ((hswap _).1 h')
      · exact hline _ (hLV _ hv') ((hswap _).1 h')
      -- Otherwise both chains are the segment `ab`, and the polygon has only two edges.
      obtain ⟨rfl, rfl⟩ := hends (hMV u hu) (hMV v hv) h h₂ (toLex_lt_of_mem_zip_tail hUs huv)
      obtain ⟨rfl, rfl⟩ := hends (hLV u' hu') (hLV v' hv') ((hswap _).1 h') ((hswap _).1 h₂')
        (toLex_lt_of_mem_zip_tail hLs huv')
      obtain ⟨i, hi, hi'⟩ := (hedge _ _).2 (Or.inr huv₂)
      obtain ⟨j, hj, hj'⟩ := (hedge _ _).2 (Or.inl huv')
      obtain rfl := hinj (hi'.trans hj.symm)
      exact absurd (hinj (hj'.trans hi.symm)) (finRotate_finRotate_ne_self hW3 i)
    · have hL2 : 2 ≤ lower.length := by simp [hLi]
      have hU2 : 2 ≤ M.reverse.length := by simp [hMi]
      rintro x (rfl | rfl)
      · exact ⟨mem_hullChainTrace_of_mem hU2 (by simp [hMi]),
          mem_hullChainTrace_of_mem hL2 (by simp [hLi])⟩
      · exact ⟨mem_hullChainTrace_of_mem hU2 (by simp [hMi]),
          mem_hullChainTrace_of_mem hL2 (by simp [hLi])⟩
  -- Vertical edges sit at the two ends.
  have hvert : ∀ i : Fin W.length, (W.get i).1 = (W.get (finRotate W.length i)).1 →
      ((W.get i).1 = a.1 ∧
        (W.get (finRotate W.length i), W.get i) ∈ M.reverse.zip M.reverse.tail) ∨
        ((W.get i).1 = b.1 ∧ (W.get i, W.get (finRotate W.length i)) ∈ lower.zip lower.tail) := by
    intro i h1
    have hi := hfst _ (hWP _ (List.get_mem W i))
    rcases (hedge _ _).1 ⟨i, rfl, rfl⟩ with h' | h'
    · have hlt := (Prod.Lex.toLex_lt_toLex'.1 (toLex_lt_of_mem_zip_tail hLs h')).2 h1
      have hb := hleft i b (subset_convexHull ℝ _ hbP)
      rw [planarTurn_apply, ← h1] at hb
      exact Or.inr ⟨le_antisymm hi.2 (by nlinarith), h'⟩
    · have h'' := mem_zip_tail_reverse.2 h'
      have hlt := (Prod.Lex.toLex_lt_toLex'.1 (toLex_lt_of_mem_zip_tail hUs h'')).2 h1.symm
      have ha := hleft i a (subset_convexHull ℝ _ haP)
      rw [planarTurn_apply, ← h1] at ha
      exact Or.inl ⟨le_antisymm (by nlinarith) hi.1, h''⟩
  rw [← hWlen]
  refine ⟨⟨W.get⟩, W, lower, M.reverse, a, b, hK, fun p => Finset.mem_convexHull',
    hKeq, hext, hW3, (List.ofFn_get W).symm, hWnd, hVeq, rfl, hbd, hturn, hleft, haV, hbV, hab1,
    fun p hp => hab p (mem_planarHullVertices.1 hp).1, hLh, hLl, by simp [hMl], by simp [hMh],
    hLs, hUs, by simp [hW, hMi], htrace, hinter, hLeK, fun u v huv p hp => ?_, hUT, hLT, hvert,
    fun hd p hp => ?_⟩
  · have := hMeK v u (mem_zip_tail_reverse.1 huv) p hp
    rw [planarTurn_swap] at this
    linarith
  · have hpP := hfst p (mem_planarHullVertices.1 hp).1
    exact ⟨fun hpa => hpP.1.lt_of_ne fun e => hpa (hd p hp a haV e.symm),
      fun hpb => hpP.2.lt_of_ne fun e => hpb (hd p hp b hbV e)⟩

end Cslib.Algorithms.Lean.Geometry
