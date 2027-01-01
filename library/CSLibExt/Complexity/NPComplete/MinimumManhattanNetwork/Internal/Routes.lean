/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumManhattanNetworkDefs
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Finset.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RealSegments
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shortest rectilinear routes and the length of networks

Shortest rectilinear routes in a set of points of the plane (`ShortestRoute`), and networks given as
lists of segments, with their union and their length (`netUnion`, `netLength`). Two general facts:

* If every two points of a finite set whose rectangle contains no third point of the set are joined
  by a shortest route, every two points of the set are (`shortestRoute_of_emptyRect`).
* A network is at least as long as the widths of finitely many cells add up to, if the cells do not
  overlap and the network crosses them in the sense of `sum_cells_le_netLength`.
-/

/-!
## Shortest rectilinear routes

Shortest rectilinear routes in a set of points of the plane, for the paths of
`CSLibExt.Complexity.NPComplete.MinimumManhattanNetworkDefs`. Two routes compose at a point of the
rectangle spanned by their outer ends, and a route can be reversed. The first step of a route stays
in the rectangle of its ends, and the rest of it is a shortest route again (`shortest_cons_cons`). A
route between two points with different abscissae crosses every abscissa between them along a
horizontal step, and a set with a shortest route between two different points of one horizontal line
contains the segment that joins them. The same holds with the two axes exchanged.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

open Set RectilinearPlanarity
open FlipDistancePointSetTriangulation.Internal.Geometry (segment_eq_segment)

/-- The union of a network: the set of all points on the closed segments that join the two points of
each pair in the list `N` of pairs of points of the real plane. -/
@[expose] public def netUnion (N : List ((ℝ × ℝ) × (ℝ × ℝ))) : Set (ℝ × ℝ) :=
  ⋃ s ∈ N, segment ℝ s.1 s.2

/-- The length of a network: the sum over its segments, overlapping ones included, of the `L₁`
distance of their two ends. -/
@[expose] public noncomputable def netLength (N : List ((ℝ × ℝ) × (ℝ × ℝ))) : ℝ :=
  (N.map fun s => l1Dist s.1 s.2).sum

/-- The point `z` lies in the closed axis-parallel rectangle with opposite corners `p` and `q`. -/
@[expose] public def InRect (p z q : ℝ × ℝ) : Prop :=
  z.1 ∈ uIcc p.1 q.1 ∧ z.2 ∈ uIcc p.2 q.2

/-- The set `U` contains a shortest rectilinear route from `p` to `q`: a list of points from `p` to
`q`, consecutive ones sharing a coordinate and joined by a segment inside `U`, whose total length is
the `L₁` distance of `p` and `q` (for `p = q` the one-point list is such a route, even if `p` is not
in `U`). -/
@[expose] public def ShortestRoute (U : Set (ℝ × ℝ)) (p q : ℝ × ℝ) : Prop :=
  ∃ w : List (ℝ × ℝ), (p :: w).getLast? = some q ∧ IsRectilinearPathIn U (p :: w) ∧
    pathLength (p :: w) = l1Dist p q

/-! ### Distances on the line and in the plane -/

theorem mem_uIcc_iff_wbtw {a b c : ℝ} : b ∈ uIcc a c ↔ Wbtw ℝ a b c := by
  rw [← segment_eq_uIcc, mem_segment_iff_wbtw]

theorem abs_sub_add_abs_sub_eq_iff {a b c : ℝ} :
    |a - b| + |b - c| = |a - c| ↔ b ∈ uIcc a c := by
  rw [mem_uIcc_iff_wbtw, ← dist_add_dist_eq_iff, Real.dist_eq, Real.dist_eq, Real.dist_eq]

@[simp] theorem l1Dist_self (a : ℝ × ℝ) : l1Dist a a = 0 := by
  simp [l1Dist]

theorem l1Dist_triangle (a b c : ℝ × ℝ) : l1Dist a c ≤ l1Dist a b + l1Dist b c := by
  unfold l1Dist
  linarith [abs_sub_le a.1 b.1 c.1, abs_sub_le a.2 b.2 c.2]

theorem l1Dist_add_eq_iff {p z q : ℝ × ℝ} :
    l1Dist p z + l1Dist z q = l1Dist p q ↔ InRect p z q := by
  unfold l1Dist InRect
  constructor
  · intro h
    have h₁ := abs_sub_le p.1 z.1 q.1
    have h₂ := abs_sub_le p.2 z.2 q.2
    exact ⟨abs_sub_add_abs_sub_eq_iff.mp (by linarith),
      abs_sub_add_abs_sub_eq_iff.mp (by linarith)⟩
  · rintro ⟨h₁, h₂⟩
    rw [← abs_sub_add_abs_sub_eq_iff.mpr h₁, ← abs_sub_add_abs_sub_eq_iff.mpr h₂]
    ring

/-! ### Rectangles -/

/-- The corner `p` lies in the closed rectangle with opposite corners `p` and `q`. -/
public theorem inRect_left (p q : ℝ × ℝ) : InRect p p q :=
  ⟨left_mem_uIcc, left_mem_uIcc⟩

/-- The corner `q` lies in the closed rectangle with opposite corners `p` and `q`. -/
public theorem inRect_right (p q : ℝ × ℝ) : InRect p q q :=
  ⟨right_mem_uIcc, right_mem_uIcc⟩

theorem InRect.symm {p z q : ℝ × ℝ} (h : InRect p z q) : InRect q z p :=
  ⟨uIcc_comm p.1 q.1 ▸ h.1, uIcc_comm p.2 q.2 ▸ h.2⟩

theorem mem_uIcc_shift {a b c d : ℝ} (hb : b ∈ uIcc a c) (hc : c ∈ uIcc a d) :
    c ∈ uIcc b d :=
  mem_uIcc_iff_wbtw.mpr ((mem_uIcc_iff_wbtw.mp hc).trans_left_right (mem_uIcc_iff_wbtw.mp hb))

/-- If `r` lies in the closed rectangle with opposite corners `p` and `z`, and `z` in that of `p`
and `q`, then `r` lies in that of `p` and `q`. -/
public theorem InRect.trans {p r z q : ℝ × ℝ} (hr : InRect p r z) (hz : InRect p z q) :
    InRect p r q :=
  ⟨uIcc_subset_uIcc left_mem_uIcc hz.1 hr.1, uIcc_subset_uIcc left_mem_uIcc hz.2 hr.2⟩

/-- If `r` lies in the closed rectangle with opposite corners `p` and `z`, and `z` in that of `p`
and `q`, then `z` lies in that of `r` and `q`. -/
public theorem InRect.shift {p r z q : ℝ × ℝ} (hr : InRect p r z) (hz : InRect p z q) :
    InRect r z q :=
  ⟨mem_uIcc_shift hr.1 hz.1, mem_uIcc_shift hr.2 hz.2⟩

/-- If `a` and `b` lie in the closed rectangle with opposite corners `p` and `q`, so does every
point `z` of the one of `a` and `b`. -/
public theorem InRect.mono {p q a b z : ℝ × ℝ} (ha : InRect p a q) (hb : InRect p b q)
    (hz : InRect a z b) : InRect p z q :=
  ⟨uIcc_subset_uIcc ha.1 hb.1 hz.1, uIcc_subset_uIcc ha.2 hb.2 hz.2⟩

/-! ### Axis-parallel segments -/

/-- If `a` and `b` have the same ordinate, a point lies on the segment from `a` to `b` exactly when
it has this ordinate and its abscissa lies between those of `a` and `b`, ends included. -/
public theorem mem_segment_of_snd_eq {a b z : ℝ × ℝ} (hab : a.2 = b.2) :
    z ∈ segment ℝ a b ↔ z.2 = a.2 ∧ z.1 ∈ uIcc a.1 b.1 := by
  rw [← segment_eq_segment, axis_segment (.inr hab), uIcc_prod_eq, mem_prod, ← hab, uIcc_self,
    mem_singleton_iff, and_comm]

/-- If `a` and `b` have the same abscissa, a point lies on the segment from `a` to `b` exactly when
it has this abscissa and its ordinate lies between those of `a` and `b`, ends included. -/
public theorem mem_segment_of_fst_eq {a b z : ℝ × ℝ} (hab : a.1 = b.1) :
    z ∈ segment ℝ a b ↔ z.1 = a.1 ∧ z.2 ∈ uIcc a.2 b.2 := by
  rw [← segment_eq_segment, axis_segment (.inl hab), uIcc_prod_eq, mem_prod, ← hab, uIcc_self,
    mem_singleton_iff]

/-! ### Paths -/

@[simp] theorem pathLength_singleton (a : ℝ × ℝ) : pathLength [a] = 0 := rfl

-- The length of a path of at least two points is the `L₁` distance of the first two plus the length
-- of the path without the first point.
theorem pathLength_cons_cons (a b : ℝ × ℝ) (w : List (ℝ × ℝ)) :
    pathLength (a :: b :: w) = l1Dist a b + pathLength (b :: w) := by
  simp [pathLength]

-- A list of one point is a rectilinear path in every set.
theorem isRectilinearPathIn_singleton (U : Set (ℝ × ℝ)) (a : ℝ × ℝ) :
    IsRectilinearPathIn U [a] :=
  List.isChain_singleton a

/-- A path of at least two points is rectilinear in `U` exactly when its first two points share a
coordinate and are joined by a segment inside `U`, and the path without the first point is
rectilinear in `U`. -/
public theorem isRectilinearPathIn_cons_cons {U : Set (ℝ × ℝ)} {a b : ℝ × ℝ} {w : List (ℝ × ℝ)} :
    IsRectilinearPathIn U (a :: b :: w) ↔
      ((a.1 = b.1 ∨ a.2 = b.2) ∧ segment ℝ a b ⊆ U) ∧ IsRectilinearPathIn U (b :: w) :=
  List.isChain_cons_cons

theorem IsRectilinearPathIn.mono {U V : Set (ℝ × ℝ)} (hUV : U ⊆ V) {w : List (ℝ × ℝ)}
    (h : IsRectilinearPathIn U w) : IsRectilinearPathIn V w :=
  List.IsChain.imp (fun _ _ hab => ⟨hab.1, hab.2.trans hUV⟩) h

theorem l1Dist_le_pathLength : ∀ (p q : ℝ × ℝ) (w : List (ℝ × ℝ)),
    (p :: w).getLast? = some q → l1Dist p q ≤ pathLength (p :: w)
  | p, q, [], h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    simp
  | p, q, r :: w, h => by
    rw [pathLength_cons_cons]
    have := l1Dist_le_pathLength r q w (by simpa using h)
    linarith [l1Dist_triangle p r q]

/-- If the length of a path `p, r, …, q` is the `L₁` distance of `p` and `q`, then `r` lies in the
closed rectangle with opposite corners `p` and `q`, and the length of the rest `r, …, q` is the `L₁`
distance of `r` and `q`. -/
public theorem shortest_cons_cons {p r q : ℝ × ℝ} {w : List (ℝ × ℝ)}
    (hl : (p :: r :: w).getLast? = some q) (hd : pathLength (p :: r :: w) = l1Dist p q) :
    InRect p r q ∧ pathLength (r :: w) = l1Dist r q := by
  have h₁ := l1Dist_le_pathLength r q w (by simpa using hl)
  have h₂ := l1Dist_triangle p r q
  rw [pathLength_cons_cons] at hd
  refine ⟨l1Dist_add_eq_iff.mp (by linarith), by linarith⟩

/-! ### Routes -/

/-- Every set contains a shortest route from a point to itself. -/
public theorem ShortestRoute.refl (U : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ShortestRoute U p p :=
  ⟨[], rfl, isRectilinearPathIn_singleton U p, by simp⟩

/-- If `p` and `q` share a coordinate and `U` contains the segment that joins them, then `U`
contains a shortest route from `p` to `q`. -/
public theorem ShortestRoute.of_segment {U : Set (ℝ × ℝ)} {p q : ℝ × ℝ} (h : p.1 = q.1 ∨ p.2 = q.2)
    (hs : segment ℝ p q ⊆ U) : ShortestRoute U p q :=
  ⟨[q], rfl, isRectilinearPathIn_cons_cons.mpr ⟨⟨h, hs⟩, isRectilinearPathIn_singleton U q⟩,
    by rw [pathLength_cons_cons, pathLength_singleton, add_zero]⟩

/-- If `U ⊆ V` and `U` contains a shortest route from `p` to `q`, so does `V`. -/
public theorem ShortestRoute.mono {U V : Set (ℝ × ℝ)} (hUV : U ⊆ V) {p q : ℝ × ℝ}
    (h : ShortestRoute U p q) : ShortestRoute V p q := by
  obtain ⟨w, hl, hw, hd⟩ := h
  exact ⟨w, hl, IsRectilinearPathIn.mono hUV hw, hd⟩

/-- If `U` contains shortest routes from `p` to `z` and from `z` to `q`, and `z` lies in the closed
rectangle with opposite corners `p` and `q`, then `U` contains one from `p` to `q`. -/
public theorem ShortestRoute.trans {U : Set (ℝ × ℝ)} {p z q : ℝ × ℝ} (h₁ : ShortestRoute U p z)
    (h₂ : ShortestRoute U z q) (hz : InRect p z q) : ShortestRoute U p q := by
  obtain ⟨w, hl, hw, hd⟩ := h₁
  induction w generalizing p with
  | nil =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    exact h₂
  | cons r w ih =>
    obtain ⟨hpr, hrw⟩ := isRectilinearPathIn_cons_cons.mp hw
    obtain ⟨hr, hlen⟩ := shortest_cons_cons hl hd
    obtain ⟨v, hvl, hvw, hvd⟩ := ih (hr.shift hz) (by simpa using hl) hrw hlen
    refine ⟨r :: v, by simpa using hvl, isRectilinearPathIn_cons_cons.mpr ⟨hpr, hvw⟩, ?_⟩
    rw [pathLength_cons_cons, hvd]
    exact l1Dist_add_eq_iff.mpr (hr.trans hz)

/-- If `U` contains a shortest route from `p` to `q`, it contains one from `q` to `p`. -/
public theorem ShortestRoute.symm {U : Set (ℝ × ℝ)} {p q : ℝ × ℝ} (h : ShortestRoute U p q) :
    ShortestRoute U q p := by
  obtain ⟨w, hl, hw, hd⟩ := h
  induction w generalizing p with
  | nil =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    exact ShortestRoute.refl U p
  | cons r w ih =>
    obtain ⟨⟨hax, hseg⟩, hrw⟩ := isRectilinearPathIn_cons_cons.mp hw
    obtain ⟨hr, hlen⟩ := shortest_cons_cons hl hd
    have h₁ : ShortestRoute U q r := ih (by simpa using hl) hrw hlen
    have h₂ : ShortestRoute U r p :=
      ShortestRoute.of_segment (hax.imp Eq.symm Eq.symm) (by rwa [segment_symm])
    exact h₁.trans h₂ hr.symm

-- A route between points with different abscissae crosses each abscissa `x` between them along a
-- horizontal step: there are two points `a`, `b` of the rectangle of its ends, at one height and
-- with different abscissae, such that `x` lies between these and the segment from `a` to `b` lies
-- in `U`.
theorem ShortestRoute.exists_horizontal {U : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (h : ShortestRoute U p q) {x : ℝ} (hx : x ∈ uIcc p.1 q.1) (hne : p.1 ≠ q.1) :
    ∃ a b : ℝ × ℝ, InRect p a q ∧ InRect p b q ∧ a.2 = b.2 ∧ a.1 ≠ b.1 ∧
      x ∈ uIcc a.1 b.1 ∧ segment ℝ a b ⊆ U := by
  obtain ⟨w, hl, hw, hd⟩ := h
  induction w generalizing p with
  | nil =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    exact absurd (congrArg Prod.fst hl) hne
  | cons r w ih =>
    obtain ⟨⟨hax, hseg⟩, hrw⟩ := isRectilinearPathIn_cons_cons.mp hw
    obtain ⟨hr, hlen⟩ := shortest_cons_cons hl hd
    by_cases hstep : p.1 ≠ r.1 ∧ x ∈ uIcc p.1 r.1
    · exact ⟨p, r, inRect_left p q, hr, hax.resolve_left hstep.1, hstep.1, hstep.2, hseg⟩
    · have hx' : x ∈ uIcc r.1 q.1 := by
        by_cases hpr : p.1 = r.1
        · rwa [← hpr]
        · have hxr : x ∉ uIcc p.1 r.1 := fun h' => hstep ⟨hpr, h'⟩
          rcases uIcc_subset_uIcc_union_uIcc (b := r.1) hx with h' | h'
          · exact absurd h' hxr
          · exact h'
      have hne' : r.1 ≠ q.1 := by
        intro hrq
        by_cases hpr : p.1 = r.1
        · exact hne (hpr.trans hrq)
        · rw [hrq, uIcc_self, mem_singleton_iff] at hx'
          exact hstep ⟨hpr, hx' ▸ hrq ▸ right_mem_uIcc⟩
      obtain ⟨a, b, ha, hb, hab⟩ := ih hx' hne' (by simpa using hl) hrw hlen
      exact ⟨a, b, InRect.mono hr (inRect_right p q) ha,
        InRect.mono hr (inRect_right p q) hb, hab⟩

-- The same with the two axes exchanged: a route between points with different ordinates crosses
-- each ordinate `y` between them along a vertical step.
theorem ShortestRoute.exists_vertical {U : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (h : ShortestRoute U p q) {y : ℝ} (hy : y ∈ uIcc p.2 q.2) (hne : p.2 ≠ q.2) :
    ∃ a b : ℝ × ℝ, InRect p a q ∧ InRect p b q ∧ a.1 = b.1 ∧ a.2 ≠ b.2 ∧
      y ∈ uIcc a.2 b.2 ∧ segment ℝ a b ⊆ U := by
  obtain ⟨w, hl, hw, hd⟩ := h
  induction w generalizing p with
  | nil =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    exact absurd (congrArg Prod.snd hl) hne
  | cons r w ih =>
    obtain ⟨⟨hax, hseg⟩, hrw⟩ := isRectilinearPathIn_cons_cons.mp hw
    obtain ⟨hr, hlen⟩ := shortest_cons_cons hl hd
    by_cases hstep : p.2 ≠ r.2 ∧ y ∈ uIcc p.2 r.2
    · exact ⟨p, r, inRect_left p q, hr, hax.resolve_right hstep.1, hstep.1, hstep.2, hseg⟩
    · have hy' : y ∈ uIcc r.2 q.2 := by
        by_cases hpr : p.2 = r.2
        · rwa [← hpr]
        · have hyr : y ∉ uIcc p.2 r.2 := fun h' => hstep ⟨hpr, h'⟩
          rcases uIcc_subset_uIcc_union_uIcc (b := r.2) hy with h' | h'
          · exact absurd h' hyr
          · exact h'
      have hne' : r.2 ≠ q.2 := by
        intro hrq
        by_cases hpr : p.2 = r.2
        · exact hne (hpr.trans hrq)
        · rw [hrq, uIcc_self, mem_singleton_iff] at hy'
          exact hstep ⟨hpr, hy' ▸ hrq ▸ right_mem_uIcc⟩
      obtain ⟨a, b, ha, hb, hab⟩ := ih hy' hne' (by simpa using hl) hrw hlen
      exact ⟨a, b, InRect.mono hr (inRect_right p q) ha,
        InRect.mono hr (inRect_right p q) hb, hab⟩

/-- If `U` contains a shortest route between two different points with the same ordinate, it
contains the segment that joins them. -/
public theorem ShortestRoute.segment_subset_of_snd_eq {U : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (h : ShortestRoute U p q) (hy : p.2 = q.2) (hne : p ≠ q) : segment ℝ p q ⊆ U := by
  have hx : p.1 ≠ q.1 := fun hx => hne (Prod.ext hx hy)
  intro z hz
  rw [mem_segment_of_snd_eq hy] at hz
  obtain ⟨a, b, ha, -, hab, -, hxa, hs⟩ := h.exists_horizontal hz.2 hx
  apply hs
  rw [mem_segment_of_snd_eq hab]
  refine ⟨?_, hxa⟩
  have := ha.2
  rw [hy, uIcc_self, mem_singleton_iff] at this
  rw [hz.1, this, hy]

/-- If `U` contains a shortest route between two different points with the same abscissa, it
contains the segment that joins them. -/
public theorem ShortestRoute.segment_subset_of_fst_eq {U : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (h : ShortestRoute U p q) (hx : p.1 = q.1) (hne : p ≠ q) : segment ℝ p q ⊆ U := by
  have hy : p.2 ≠ q.2 := fun hy => hne (Prod.ext hx hy)
  intro z hz
  rw [mem_segment_of_fst_eq hx] at hz
  obtain ⟨a, b, ha, -, hab, -, hya, hs⟩ := h.exists_vertical hz.2 hy
  apply hs
  rw [mem_segment_of_fst_eq hab]
  refine ⟨?_, hya⟩
  have := ha.1
  rw [hx, uIcc_self, mem_singleton_iff] at this
  rw [hz.1, this, hx]

/-! ### Routes in networks -/

-- Let a network of axis-parallel segments contain a shortest route between points with different
-- abscissae. For every abscissa `x` between them that is not the abscissa of a vertical segment of
-- the network, some horizontal segment of the network, at a height between the ordinates of the
-- ends, contains a point of abscissa `x`.
theorem ShortestRoute.exists_horizontal_segment {N : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hN : ∀ s ∈ N, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2) {p q : ℝ × ℝ}
    (h : ShortestRoute (netUnion N) p q) {x : ℝ} (hx : x ∈ uIcc p.1 q.1) (hne : p.1 ≠ q.1)
    (hv : ∀ s ∈ N, s.1.1 = s.2.1 → s.1.1 ≠ x) :
    ∃ s ∈ N, s.1.2 = s.2.2 ∧ s.1.2 ∈ uIcc p.2 q.2 ∧ x ∈ uIcc s.1.1 s.2.1 := by
  obtain ⟨a, b, ha, -, hab, -, hxa, hs⟩ := h.exists_horizontal hx hne
  have hz : ((x, a.2) : ℝ × ℝ) ∈ segment ℝ a b := (mem_segment_of_snd_eq hab).mpr ⟨rfl, hxa⟩
  obtain ⟨s, hsN, hzs⟩ := mem_iUnion₂.mp (hs hz)
  rcases hN s hsN with hver | hhor
  · exact absurd ((mem_segment_of_fst_eq hver).mp hzs).1.symm (hv s hsN hver)
  · obtain ⟨h₂, h₁⟩ := (mem_segment_of_snd_eq hhor).mp hzs
    exact ⟨s, hsN, hhor, h₂ ▸ ha.2, h₁⟩

-- Let a network of axis-parallel segments contain a shortest route between points with different
-- ordinates. For every ordinate `y` between them that is not the ordinate of a horizontal segment
-- of the network, some vertical segment of the network, at an abscissa between those of the ends,
-- contains a point of ordinate `y`.
theorem ShortestRoute.exists_vertical_segment {N : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hN : ∀ s ∈ N, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2) {p q : ℝ × ℝ}
    (h : ShortestRoute (netUnion N) p q) {y : ℝ} (hy : y ∈ uIcc p.2 q.2) (hne : p.2 ≠ q.2)
    (hh : ∀ s ∈ N, s.1.2 = s.2.2 → s.1.2 ≠ y) :
    ∃ s ∈ N, s.1.1 = s.2.1 ∧ s.1.1 ∈ uIcc p.1 q.1 ∧ y ∈ uIcc s.1.2 s.2.2 := by
  obtain ⟨a, b, ha, -, hab, -, hya, hs⟩ := h.exists_vertical hy hne
  have hz : ((a.1, y) : ℝ × ℝ) ∈ segment ℝ a b := (mem_segment_of_fst_eq hab).mpr ⟨rfl, hya⟩
  obtain ⟨s, hsN, hzs⟩ := mem_iUnion₂.mp (hs hz)
  rcases hN s hsN with hver | hhor
  · obtain ⟨h₁, h₂⟩ := (mem_segment_of_fst_eq hver).mp hzs
    exact ⟨s, hsN, hver, h₁ ▸ ha.1, h₂⟩
  · exact absurd ((mem_segment_of_snd_eq hhor).mp hzs).1.symm (hh s hsN hhor)

/-! ### Building networks -/

/-- The union of a network contains each of its segments. -/
public theorem segment_subset_netUnion {N : List ((ℝ × ℝ) × (ℝ × ℝ))} {s : (ℝ × ℝ) × (ℝ × ℝ)}
    (hs : s ∈ N) : segment ℝ s.1 s.2 ⊆ netUnion N :=
  subset_iUnion₂ (s := fun (t : (ℝ × ℝ) × (ℝ × ℝ)) (_ : t ∈ N) => segment ℝ t.1 t.2) s hs

/-- The union of the concatenation of two networks is the union of their two unions. -/
public theorem netUnion_append (N M : List ((ℝ × ℝ) × (ℝ × ℝ))) :
    netUnion (N ++ M) = netUnion N ∪ netUnion M := by
  simp only [netUnion, List.mem_append]
  exact biUnion_union {s | s ∈ N} {s | s ∈ M} fun s => segment ℝ s.1 s.2

/-- The length of the concatenation of two networks is the sum of their lengths. -/
public theorem netLength_append (N M : List ((ℝ × ℝ) × (ℝ × ℝ))) :
    netLength (N ++ M) = netLength N + netLength M := by
  simp [netLength]

/-- The point `(x + σ a, y + σ b)` for a point `(a, b)` with natural coordinates, that is, its copy
with scale `σ` and origin `(x, y)`. -/
@[expose] public def place (x y : ℝ) (σ : ℝ) (a : ℕ × ℕ) : ℝ × ℝ := (x + σ * a.1, y + σ * a.2)

/-- The copy, with scale `σ` and origin `(x, y)`, of a network whose segments have ends with natural
coordinates. -/
@[expose] public def placeNet (x y σ : ℝ) (F : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  F.map fun t => (place x y σ t.1, place x y σ t.2)

/-- If `U` contains the horizontal segment from `p` to the corner with the abscissa of `q` and the
ordinate of `p`, and the vertical segment from this corner to `q`, then `U` contains a shortest
route from `p` to `q`. -/
public theorem ShortestRoute.of_hv {U : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (h₁ : segment ℝ p (q.1, p.2) ⊆ U) (h₂ : segment ℝ (q.1, p.2) q ⊆ U) :
    ShortestRoute U p q := by
  have r₁ : ShortestRoute U p (q.1, p.2) := ShortestRoute.of_segment (Or.inr rfl) h₁
  have r₂ : ShortestRoute U (q.1, p.2) q := ShortestRoute.of_segment (Or.inl rfl) h₂
  exact r₁.trans r₂ ⟨right_mem_uIcc, left_mem_uIcc⟩

/-- If `U` contains the vertical segment from `p` to the corner with the abscissa of `p` and the
ordinate of `q`, and the horizontal segment from this corner to `q`, then `U` contains a shortest
route from `p` to `q`. -/
public theorem ShortestRoute.of_vh {U : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (h₁ : segment ℝ p (p.1, q.2) ⊆ U) (h₂ : segment ℝ (p.1, q.2) q ⊆ U) :
    ShortestRoute U p q := by
  have r₁ : ShortestRoute U p (p.1, q.2) := ShortestRoute.of_segment (Or.inl rfl) h₁
  have r₂ : ShortestRoute U (p.1, q.2) q := ShortestRoute.of_segment (Or.inr rfl) h₂
  exact r₁.trans r₂ ⟨left_mem_uIcc, right_mem_uIcc⟩

/-- If `U` contains a shortest route from `p` to a different point `q`, then `q` lies in `U`. -/
public theorem ShortestRoute.mem_of_ne {U : Set (ℝ × ℝ)} {p q : ℝ × ℝ} (h : ShortestRoute U p q)
    (hpq : p ≠ q) : q ∈ U := by
  obtain ⟨w, hl, hw, -⟩ := h
  induction w generalizing p with
  | nil =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    exact absurd hl hpq
  | cons r w ih =>
    obtain ⟨⟨-, hseg⟩, hrw⟩ := isRectilinearPathIn_cons_cons.mp hw
    by_cases hrq : r = q
    · subst hrq; exact hseg (right_mem_segment ℝ p r)
    · exact ih hrq (by simpa using hl) hrw

/-! ### Maps of the plane that carry shortest routes to shortest routes -/

theorem l1Dist_map {f : ℝ × ℝ → ℝ × ℝ} (hf : ∀ a b, l1Dist (f a) (f b) = l1Dist a b) :
    ∀ w : List (ℝ × ℝ), pathLength (w.map f) = pathLength w
  | [] => rfl
  | [_] => rfl
  | a :: b :: w => by
    rw [List.map_cons, List.map_cons, pathLength_cons_cons, ← List.map_cons,
      l1Dist_map hf (b :: w), hf, pathLength_cons_cons]

theorem isRectilinearPathIn_map {f : ℝ × ℝ → ℝ × ℝ}
    (hax : ∀ a b : ℝ × ℝ, (a.1 = b.1 ∨ a.2 = b.2) → ((f a).1 = (f b).1 ∨ (f a).2 = (f b).2))
    (hs : ∀ a b, segment ℝ (f a) (f b) ⊆ f '' segment ℝ a b) {U : Set (ℝ × ℝ)} :
    ∀ v : List (ℝ × ℝ), IsRectilinearPathIn U v → IsRectilinearPathIn (f '' U) (v.map f)
  | [], _ => List.isChain_nil
  | [a], _ => isRectilinearPathIn_singleton _ _
  | a :: b :: v, hv => by
    obtain ⟨⟨hab, hseg⟩, hrest⟩ := isRectilinearPathIn_cons_cons.mp hv
    rw [List.map_cons, List.map_cons]
    refine isRectilinearPathIn_cons_cons.mpr ⟨⟨hax a b hab, ?_⟩, ?_⟩
    · exact (hs a b).trans (Set.image_mono hseg)
    · have := isRectilinearPathIn_map hax hs (b :: v) hrest
      rwa [List.map_cons] at this

/-- If a map `f` of the plane preserves `L₁` distances, sends points sharing a coordinate to points
sharing a coordinate, and sends every segment onto a set that contains the segment between the
images of its ends, and if `U` contains a shortest route from `p` to `q`, then the image of `U`
contains one from `f p` to `f q`. -/
public theorem ShortestRoute.map {f : ℝ × ℝ → ℝ × ℝ} (hd : ∀ a b, l1Dist (f a) (f b) = l1Dist a b)
    (hax : ∀ a b : ℝ × ℝ, (a.1 = b.1 ∨ a.2 = b.2) → ((f a).1 = (f b).1 ∨ (f a).2 = (f b).2))
    (hs : ∀ a b, segment ℝ (f a) (f b) ⊆ f '' segment ℝ a b) {U : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (h : ShortestRoute U p q) : ShortestRoute (f '' U) (f p) (f q) := by
  obtain ⟨w, hl, hw, hlen⟩ := h
  refine ⟨w.map f, ?_, ?_, ?_⟩
  · rw [← List.map_cons, List.getLast?_map, hl]; rfl
  · have := isRectilinearPathIn_map hax hs (p :: w) hw
    rwa [List.map_cons] at this
  · rw [← List.map_cons, l1Dist_map hd, hlen, hd]

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

/-! ## Feasibility in terms of routes -/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

open Set

/-- The `L₁` distance of two points is not negative. -/
public theorem l1Dist_nonneg (a b : ℝ × ℝ) : 0 ≤ l1Dist a b :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- An instance is feasible exactly when some network of axis-parallel segments that is no longer
than the bound contains a shortest route between any two terminals. -/
public theorem minimumManhattanNetworkFeasible_iff (i : MinimumManhattanNetworkInstance) :
    MinimumManhattanNetworkFeasible i ↔ ∃ N : List ((ℝ × ℝ) × (ℝ × ℝ)),
      (∀ s ∈ N, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2) ∧ netLength N ≤ i.2 ∧
        ∀ p ∈ points i, ∀ q ∈ points i, ShortestRoute (netUnion N) p q := by
  unfold MinimumManhattanNetworkFeasible
  refine exists_congr fun N => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  refine forall₂_congr fun p _ => forall₂_congr fun q _ => ?_
  constructor
  · rintro ⟨w, hh, hl, hw, hd⟩
    cases w with
    | nil => simp at hh
    | cons r w =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      exact ⟨w, hl, hw, hd⟩
  · rintro ⟨w, hl, hw, hd⟩
    exact ⟨p :: w, rfl, hl, hw, hd⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

/-!
## Empty rectangles suffice

If every two points of a finite set whose rectangle contains no third point of the set are joined
by a shortest route, then every two points of the set are (`shortestRoute_of_emptyRect`): a third
point in the rectangle splits a pair into two pairs with smaller rectangles, and the two routes
compose.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

open Set

theorem eq_of_inRect_of_inRect {p q r : ℝ × ℝ} (h₁ : InRect p q r) (h₂ : InRect p r q) :
    q = r :=
  Prod.ext (eq_of_mem_uIcc_of_mem_uIcc' h₁.1 h₂.1) (eq_of_mem_uIcc_of_mem_uIcc' h₁.2 h₂.2)

/-- If `U` contains a shortest route between any two points of a finite set `T` whose closed
rectangle contains no third point of `T`, then `U` contains one between any two points of `T`. -/
public theorem shortestRoute_of_emptyRect {U : Set (ℝ × ℝ)} (T : Finset (ℝ × ℝ))
    (h : ∀ p ∈ T, ∀ q ∈ T, (∀ r ∈ T, InRect p r q → r = p ∨ r = q) → ShortestRoute U p q) :
    ∀ p ∈ T, ∀ q ∈ T, ShortestRoute U p q := by
  classical
  suffices key : ∀ n : ℕ, ∀ p ∈ T, ∀ q ∈ T, (T.filter fun r => InRect p r q).card ≤ n →
      ShortestRoute U p q by
    intro p hp q hq
    exact key _ p hp q hq le_rfl
  intro n
  induction n with
  | zero =>
    intro p hp q hq hn
    have hmem : p ∈ T.filter fun r => InRect p r q :=
      Finset.mem_filter.mpr ⟨hp, inRect_left p q⟩
    have := Finset.card_pos.mpr ⟨p, hmem⟩
    omega
  | succ n ih =>
    intro p hp q hq hn
    by_cases hemp : ∀ r ∈ T, InRect p r q → r = p ∨ r = q
    · exact h p hp q hq hemp
    simp only [not_forall, not_or] at hemp
    obtain ⟨r, hr, hrin, hrp, hrq⟩ := hemp
    have h₁ : (T.filter fun z => InRect p z r).card ≤ n := by
      have hsub : (T.filter fun z => InRect p z r) ⊂ T.filter fun z => InRect p z q := by
        refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨q, ?_, ?_⟩
        · intro z hz
          obtain ⟨hz₁, hz₂⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hz₁, hz₂.trans hrin⟩
        · exact Finset.mem_filter.mpr ⟨hq, inRect_right p q⟩
        · intro hmem
          exact hrq (eq_of_inRect_of_inRect (Finset.mem_filter.mp hmem).2 hrin).symm
      have := Finset.card_lt_card hsub
      omega
    have h₂ : (T.filter fun z => InRect r z q).card ≤ n := by
      have hsub : (T.filter fun z => InRect r z q) ⊂ T.filter fun z => InRect p z q := by
        refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨p, ?_, ?_⟩
        · intro z hz
          obtain ⟨hz₁, hz₂⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hz₁, InRect.mono hrin (inRect_right p q) hz₂⟩
        · exact Finset.mem_filter.mpr ⟨hp, inRect_left p q⟩
        · intro hmem
          have hpr : InRect q p r := (Finset.mem_filter.mp hmem).2.symm
          exact hrp (eq_of_inRect_of_inRect hpr hrin.symm).symm
      have := Finset.card_lt_card hsub
      omega
    exact (ih p hp r hr h₁).trans (ih r hr q hq h₂) hrin

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

/-!
## Lower bounds on network length

A network's length is the sum of the horizontal and the vertical extents of its segments. Take
finitely many cells, each an open interval of abscissae together with a set of heights, such that
two cells sharing a height have disjoint intervals. If all but countably many abscissae of the
interval of each cell lie on a horizontal segment of the network at a height of the cell, then the
horizontal extents of the segments add up to at least the total width of the cells
(`sum_width_le_sum_horizontal`). The same holds for vertical segments, and the two bounds add up
(`sum_cells_le_netLength`). Such segments come from the routes in the network
(`ShortestRoute.stab_horizontal`, `ShortestRoute.stab_vertical`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

open Set MeasureTheory

/-- The length of a network is the sum, over its segments, of the distances of the abscissae of the
two ends, plus the sum of the distances of their ordinates. -/
public theorem netLength_eq (N : List ((ℝ × ℝ) × (ℝ × ℝ))) :
    netLength N = (N.map fun s => |s.1.1 - s.2.1|).sum + (N.map fun s => |s.1.2 - s.2.2|).sum := by
  simp only [netLength, l1Dist, List.sum_map_add]

/-! ### Sums of lists in `ℝ≥0∞` -/

theorem ofReal_list_sum_le {α : Type*} (L : List α) (f : α → ℝ) :
    ENNReal.ofReal (L.map f).sum ≤ (L.map fun a => ENNReal.ofReal (f a)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

theorem ofReal_list_sum_of_nonneg {α : Type*} (L : List α) (f : α → ℝ)
    (hf : ∀ a ∈ L, 0 ≤ f a) :
    ENNReal.ofReal (L.map f).sum = (L.map fun a => ENNReal.ofReal (f a)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ENNReal.ofReal_add (hf a (by simp))
      (List.sum_nonneg fun x hx => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
        exact hf b (List.mem_cons_of_mem a hb)),
      ih fun b hb => hf b (List.mem_cons_of_mem a hb)]

theorem list_sum_comm {α β M : Type*} [AddCommMonoid M] (A : List α) (B : List β)
    (f : α → β → M) :
    (A.map fun a => (B.map fun b => f a b).sum).sum =
      (B.map fun b => (A.map fun a => f a b).sum).sum := by
  simpa only [Multiset.map_coe, Multiset.sum_coe] using
    Multiset.sum_map_sum_map (A : Multiset α) (B : Multiset β) (f := f)

/-! ### Unions of intervals -/

theorem volume_biUnion_list_le (L : List (Set ℝ)) :
    volume (⋃ A ∈ L, A) ≤ (L.map fun A => volume A).sum := by
  induction L with
  | nil => simp
  | cons A L ih =>
    have e : (⋃ B ∈ A :: L, B) = A ∪ ⋃ B ∈ L, B := by
      ext x
      simp
    rw [e, List.map_cons, List.sum_cons]
    exact (measure_union_le _ _).trans (add_le_add le_rfl ih)

theorem volume_biUnion_list_of_pairwise {α : Type*} (L : List α) (B : α → Set ℝ)
    (hB : ∀ a ∈ L, MeasurableSet (B a)) (hd : L.Pairwise fun a b => Disjoint (B a) (B b)) :
    volume (⋃ a ∈ L, B a) = (L.map fun a => volume (B a)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨hda, hdL⟩ := List.pairwise_cons.mp hd
    have e : (⋃ b ∈ a :: L, B b) = B a ∪ ⋃ b ∈ L, B b := by
      ext x
      simp
    have hdisj : Disjoint (B a) (⋃ b ∈ L, B b) :=
      Set.disjoint_iUnion₂_right.mpr fun b hb => hda b hb
    have hmeas : MeasurableSet (⋃ b ∈ L, B b) :=
      MeasurableSet.biUnion (L.finite_toSet.countable) fun b hb =>
        hB b (List.mem_cons_of_mem a hb)
    rw [e, measure_union hdisj hmeas, List.map_cons, List.sum_cons,
      ih (fun b hb => hB b (List.mem_cons_of_mem a hb)) hdL]

/-! ### Horizontal and vertical extents -/

-- The part of the shadow on the first axis of a horizontal segment `s` that lies in the interval of
-- the cell `c` when the height of `s` is a height of `c`, and the empty set otherwise.
def hPiece (c : (ℝ × ℝ) × Set ℝ) (s : (ℝ × ℝ) × (ℝ × ℝ)) : Set ℝ :=
  uIcc s.1.1 s.2.1 ∩ Ioo c.1.1 c.1.2 ∩ {_x | s.1.2 = s.2.2 ∧ s.1.2 ∈ c.2}

theorem measurableSet_hPiece (c : (ℝ × ℝ) × Set ℝ) (s : (ℝ × ℝ) × (ℝ × ℝ)) :
    MeasurableSet (hPiece c s) :=
  (measurableSet_uIcc.inter measurableSet_Ioo).inter (MeasurableSet.const _)

-- Horizontal stabbing bound. Let `C` be a finite list of cells, each an open interval `(u, v)` of
-- abscissae with a set `Y` of heights, such that any two cells (at different positions of the list)
-- have disjoint intervals or disjoint sets of heights. If every abscissa of the interval of each
-- cell, outside a countable set, lies on a horizontal segment of `N` whose height is a height of
-- the cell, then the widths `v - u` of the cells add up to at most the sum of the horizontal
-- extents of the segments of `N`.
theorem sum_width_le_sum_horizontal (N : List ((ℝ × ℝ) × (ℝ × ℝ)))
    (C : List ((ℝ × ℝ) × Set ℝ))
    (hdisj : C.Pairwise fun c d => Disjoint (Ioo c.1.1 c.1.2) (Ioo d.1.1 d.1.2) ∨ Disjoint c.2 d.2)
    {F : Set ℝ} (hF : F.Countable)
    (hcov : ∀ c ∈ C, ∀ x ∈ Ioo c.1.1 c.1.2, x ∉ F →
      ∃ s ∈ N, s.1.2 = s.2.2 ∧ s.1.2 ∈ c.2 ∧ x ∈ uIcc s.1.1 s.2.1) :
    (C.map fun c => c.1.2 - c.1.1).sum ≤ (N.map fun s => |s.1.1 - s.2.1|).sum := by
  -- Each cell is covered, up to the countable set, by its pieces.
  have hcell : ∀ c ∈ C, ENNReal.ofReal (c.1.2 - c.1.1) ≤
      (N.map fun s => volume (hPiece c s)).sum := by
    intro c hc
    rw [← Real.volume_Ioo, ← measure_sdiff_null (hF.measure_zero volume)]
    refine (measure_mono ?_).trans (volume_biUnion_list_le (N.map (hPiece c))) |>.trans_eq ?_
    · intro x ⟨hx, hxF⟩
      obtain ⟨s, hs, hh, hy, hxs⟩ := hcov c hc x hx hxF
      exact mem_iUnion₂.mpr ⟨hPiece c s, List.mem_map_of_mem hs, ⟨⟨hxs, hx⟩, hh, hy⟩⟩
    · simp [Function.comp_def]
  -- The pieces of one segment in different cells are disjoint.
  have hseg : ∀ s ∈ N, (C.map fun c => volume (hPiece c s)).sum ≤
      ENNReal.ofReal |s.1.1 - s.2.1| := by
    intro s _
    rw [← volume_biUnion_list_of_pairwise C (fun c => hPiece c s)
      (fun c _ => measurableSet_hPiece c s) ?_, abs_sub_comm, ← Real.volume_interval]
    · exact measure_mono (iUnion₂_subset fun c _ => fun x hx => hx.1.1)
    · refine hdisj.imp fun {c d} h => ?_
      rcases h with h | h
      · exact Set.disjoint_left.mpr fun x hc hd =>
          Set.disjoint_left.mp h hc.1.2 hd.1.2
      · exact Set.disjoint_left.mpr fun x hc hd =>
          Set.disjoint_left.mp h hc.2.2 hd.2.2
  have hmain : ENNReal.ofReal (C.map fun c => c.1.2 - c.1.1).sum ≤
      ENNReal.ofReal (N.map fun s => |s.1.1 - s.2.1|).sum := by
    calc ENNReal.ofReal (C.map fun c => c.1.2 - c.1.1).sum
        ≤ (C.map fun c => ENNReal.ofReal (c.1.2 - c.1.1)).sum := ofReal_list_sum_le _ _
      _ ≤ (C.map fun c => (N.map fun s => volume (hPiece c s)).sum).sum := List.sum_le_sum hcell
      _ = (N.map fun s => (C.map fun c => volume (hPiece c s)).sum).sum := list_sum_comm _ _ _
      _ ≤ (N.map fun s => ENNReal.ofReal |s.1.1 - s.2.1|).sum := List.sum_le_sum hseg
      _ = ENNReal.ofReal (N.map fun s => |s.1.1 - s.2.1|).sum :=
          (ofReal_list_sum_of_nonneg N _ fun s _ => abs_nonneg _).symm
  exact (ENNReal.ofReal_le_ofReal_iff (List.sum_nonneg fun x hx => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _)).mp hmain

-- Vertical stabbing bound. The statement of `sum_width_le_sum_horizontal` with the two axes
-- exchanged: cells are open intervals of ordinates with sets of abscissae, and they are stabbed by
-- vertical segments.
theorem sum_width_le_sum_vertical (N : List ((ℝ × ℝ) × (ℝ × ℝ)))
    (C : List ((ℝ × ℝ) × Set ℝ))
    (hdisj : C.Pairwise fun c d => Disjoint (Ioo c.1.1 c.1.2) (Ioo d.1.1 d.1.2) ∨ Disjoint c.2 d.2)
    {F : Set ℝ} (hF : F.Countable)
    (hcov : ∀ c ∈ C, ∀ y ∈ Ioo c.1.1 c.1.2, y ∉ F →
      ∃ s ∈ N, s.1.1 = s.2.1 ∧ s.1.1 ∈ c.2 ∧ y ∈ uIcc s.1.2 s.2.2) :
    (C.map fun c => c.1.2 - c.1.1).sum ≤ (N.map fun s => |s.1.2 - s.2.2|).sum := by
  have h := sum_width_le_sum_horizontal (N.map fun s => (s.1.swap, s.2.swap)) C hdisj hF
    (fun c hc y hy hyF => by
      obtain ⟨s, hs, h₁, h₂, h₃⟩ := hcov c hc y hy hyF
      exact ⟨(s.1.swap, s.2.swap), List.mem_map_of_mem hs, h₁, h₂, h₃⟩)
  simpa [Function.comp_def] using h

/-! ### First contact with a closed set -/

theorem mem_uIcc_of_mem_of_mem_shift {a b c d : ℝ} (hb : b ∈ uIcc a d) (hc : c ∈ uIcc b d) :
    b ∈ uIcc a c :=
  mem_uIcc_iff_wbtw.mpr ((mem_uIcc_iff_wbtw.mp hb).trans_right_left (mem_uIcc_iff_wbtw.mp hc))

theorem InRect.of_shift {p r z q : ℝ × ℝ} (hr : InRect p r q) (hz : InRect r z q) :
    InRect p r z :=
  ⟨mem_uIcc_of_mem_of_mem_shift hr.1 hz.1, mem_uIcc_of_mem_of_mem_shift hr.2 hz.2⟩

/-- Every point of the segment from `a` to `b` lies in the closed rectangle with opposite corners
`a` and `b`. -/
public theorem inRect_of_mem_segment {a b z : ℝ × ℝ} (hz : z ∈ segment ℝ a b) : InRect a z b := by
  simpa only [InRect, Set.mem_prod, segment_eq_uIcc] using Prod.segment_subset (𝕜 := ℝ) a b hz

theorem axis_of_mem_segment {a b z : ℝ × ℝ} (hab : a.1 = b.1 ∨ a.2 = b.2)
    (hz : z ∈ segment ℝ a b) : a.1 = z.1 ∨ a.2 = z.2 := by
  rcases hab with h | h
  · exact Or.inl ((mem_segment_of_fst_eq h).mp hz).1.symm
  · exact Or.inr ((mem_segment_of_snd_eq h).mp hz).1.symm

/-- If two closed sets `U` and `V` cover the segment from `p` to `r`, and `V` contains some point of
it but not `p`, then for some point `z` of `V` on this segment the whole segment from `p` to `z`
lies in `U`. -/
public theorem segment_first_mem {U V : Set (ℝ × ℝ)} (hU : IsClosed U) (hV : IsClosed V)
    {p r : ℝ × ℝ} (hcov : segment ℝ p r ⊆ U ∪ V) (hp : p ∉ V) (hm : (segment ℝ p r ∩ V).Nonempty) :
    ∃ z ∈ segment ℝ p r, z ∈ V ∧ segment ℝ p z ⊆ U := by
  let f : ℝ → ℝ × ℝ := fun t => p + t • (r - p)
  have hf : Continuous f := by fun_prop
  have hseg : segment ℝ p r = f '' Icc (0 : ℝ) 1 := segment_eq_image' ℝ p r
  let T := Icc (0 : ℝ) 1 ∩ f ⁻¹' V
  have hT : IsClosed T := isClosed_Icc.inter (hV.preimage hf)
  obtain ⟨z₀, hz₀s, hz₀V⟩ := hm
  rw [hseg] at hz₀s
  obtain ⟨t₁, ht₁, rfl⟩ := hz₀s
  have hne : T.Nonempty := ⟨t₁, ht₁, hz₀V⟩
  have hbdd : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
  have ht₀ := hT.csInf_mem hne hbdd
  set t₀ := sInf T with ht₀def
  have hlow : ∀ t ∈ Icc (0 : ℝ) 1, t < t₀ → f t ∉ V := fun t ht hlt hV' =>
    absurd (csInf_le hbdd ⟨ht, hV'⟩) (not_le.mpr hlt)
  have hpos : 0 < t₀ := by
    rcases ht₀.1.1.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hp
      have : f t₀ = p := by rw [← h]; simp [f]
      exact this ▸ ht₀.2
  refine ⟨f t₀, hseg ▸ ⟨t₀, ht₀.1, rfl⟩, ht₀.2, ?_⟩
  -- The segment from `p` to `f t₀` is the image of `[0, 1]` under `s ↦ f (s * t₀)`.
  let g : ℝ → ℝ × ℝ := fun s => p + s • (f t₀ - p)
  have hg : Continuous g := by fun_prop
  have hgf : ∀ s, g s = f (s * t₀) := fun s => by
    simp only [g, f, add_sub_cancel_left, smul_smul]
  have hS : IsClosed (Icc (0 : ℝ) 1 ∩ g ⁻¹' U) := isClosed_Icc.inter (hU.preimage hg)
  have hIco : Ico (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ∩ g ⁻¹' U := by
    intro s hs
    refine ⟨Ico_subset_Icc_self hs, ?_⟩
    have hst : s * t₀ ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hs.1 hpos.le, by nlinarith [hs.2, ht₀.1.2, hs.1]⟩
    have hlt : s * t₀ < t₀ := by nlinarith [hs.2, hpos]
    have hmem : f (s * t₀) ∈ segment ℝ p r := hseg ▸ ⟨s * t₀, hst, rfl⟩
    rcases hcov hmem with hu | hv
    · simp only [mem_preimage, hgf]; exact hu
    · exact absurd hv (hlow _ hst hlt)
  have hcl : Icc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ∩ g ⁻¹' U := by
    have e : closure (Ico (0 : ℝ) 1) = Icc 0 1 := closure_Ico (zero_ne_one' ℝ)
    calc Icc (0 : ℝ) 1 = closure (Ico (0 : ℝ) 1) := e.symm
      _ ⊆ Icc (0 : ℝ) 1 ∩ g ⁻¹' U := closure_minimal hIco hS
  rw [segment_eq_image']
  rintro _ ⟨s, hs, rfl⟩
  exact (hcl hs).2

/-- If `U` and `V` are closed and `U ∪ V` contains a shortest route from `p` to a point `q` of `V`,
then for some point `z` of `V` in the closed rectangle with opposite corners `p` and `q` the set `U`
contains a shortest route from `p` to `z`. -/
public theorem ShortestRoute.first_contact {U V : Set (ℝ × ℝ)} (hU : IsClosed U) (hV : IsClosed V)
    {p q : ℝ × ℝ} (h : ShortestRoute (U ∪ V) p q) (hq : q ∈ V) :
    ∃ z ∈ V, InRect p z q ∧ ShortestRoute U p z := by
  obtain ⟨w, hl, hw, hd⟩ := h
  induction w generalizing p with
  | nil =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    exact ⟨p, hq, inRect_left p p, ShortestRoute.refl U p⟩
  | cons r w ih =>
    by_cases hpV : p ∈ V
    · exact ⟨p, hpV, inRect_left p q, ShortestRoute.refl U p⟩
    obtain ⟨⟨hax, hseg⟩, hrw⟩ := isRectilinearPathIn_cons_cons.mp hw
    obtain ⟨hr, hlen⟩ := shortest_cons_cons hl hd
    by_cases hm : (segment ℝ p r ∩ V).Nonempty
    · obtain ⟨z, hzs, hzV, hpz⟩ := segment_first_mem hU hV hseg hpV hm
      exact ⟨z, hzV, (inRect_of_mem_segment hzs).trans hr,
        ShortestRoute.of_segment (axis_of_mem_segment hax hzs) hpz⟩
    · have hsub : segment ℝ p r ⊆ U := fun z hz =>
        ((hseg hz).resolve_right fun hzV => hm ⟨z, hz, hzV⟩)
      obtain ⟨z, hzV, hrz, hroute⟩ := ih (by simpa using hl) hrw hlen
      exact ⟨z, hzV, InRect.mono hr (inRect_right p q) hrz,
        (ShortestRoute.of_segment hax hsub).trans hroute (hr.of_shift hrz)⟩

/-- The union of a network is closed. -/
public theorem isClosed_netUnion (N : List ((ℝ × ℝ) × (ℝ × ℝ))) : IsClosed (netUnion N) := by
  unfold netUnion
  apply Set.Finite.isClosed_biUnion (List.finite_toSet _)
  intro s _
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

/-! ### Cells stabbed by routes -/

/-- The set of the abscissae of the vertical segments of a network, segments of length zero
included. -/
@[expose] public def vAbscissae (N : List ((ℝ × ℝ) × (ℝ × ℝ))) : Set ℝ :=
  {x | ∃ s ∈ N, s.1.1 = s.2.1 ∧ s.1.1 = x}

/-- The set of the ordinates of the horizontal segments of a network, segments of length zero
included. -/
@[expose] public def hOrdinates (N : List ((ℝ × ℝ) × (ℝ × ℝ))) : Set ℝ :=
  {y | ∃ s ∈ N, s.1.2 = s.2.2 ∧ s.1.2 = y}

theorem vAbscissae_countable (N : List ((ℝ × ℝ) × (ℝ × ℝ))) : (vAbscissae N).Countable := by
  refine ((N.map fun s => s.1.1).finite_toSet.subset ?_).countable
  rintro x ⟨s, hs, -, rfl⟩
  exact List.mem_map_of_mem (f := fun s : (ℝ × ℝ) × (ℝ × ℝ) => s.1.1) hs

theorem hOrdinates_countable (N : List ((ℝ × ℝ) × (ℝ × ℝ))) : (hOrdinates N).Countable := by
  refine ((N.map fun s => s.1.2).finite_toSet.subset ?_).countable
  rintro y ⟨s, hs, -, rfl⟩
  exact List.mem_map_of_mem (f := fun s : (ℝ × ℝ) × (ℝ × ℝ) => s.1.2) hs

/-- If all segments of `N` are axis-parallel, their union contains a shortest route from `p` to `q`,
and `x` lies strictly between the abscissae of `p` and `q` but is not the abscissa of a vertical
segment of `N`, then some horizontal segment of `N` at a height between the ordinates of `p` and
`q`, ends included, contains a point of abscissa `x`. -/
public theorem ShortestRoute.stab_horizontal {N : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hN : ∀ s ∈ N, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2) {p q : ℝ × ℝ}
    (h : ShortestRoute (netUnion N) p q) {x : ℝ} (hx : x ∈ Ioo (min p.1 q.1) (max p.1 q.1))
    (hxv : x ∉ vAbscissae N) :
    ∃ s ∈ N, s.1.2 = s.2.2 ∧ s.1.2 ∈ uIcc p.2 q.2 ∧ x ∈ uIcc s.1.1 s.2.1 := by
  have hne : p.1 ≠ q.1 := by
    intro he
    rw [he, min_self, max_self] at hx
    exact (lt_irrefl _ (hx.1.trans hx.2))
  exact h.exists_horizontal_segment hN (Ioo_subset_Icc_self hx) hne
    fun s hs hv he => hxv ⟨s, hs, hv, he⟩

/-- If all segments of `N` are axis-parallel, their union contains a shortest route from `p` to `q`,
and `y` lies strictly between the ordinates of `p` and `q` but is not the ordinate of a horizontal
segment of `N`, then some vertical segment of `N` at an abscissa between those of `p` and `q`, ends
included, contains a point of ordinate `y`. -/
public theorem ShortestRoute.stab_vertical {N : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hN : ∀ s ∈ N, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2) {p q : ℝ × ℝ}
    (h : ShortestRoute (netUnion N) p q) {y : ℝ} (hy : y ∈ Ioo (min p.2 q.2) (max p.2 q.2))
    (hyh : y ∉ hOrdinates N) :
    ∃ s ∈ N, s.1.1 = s.2.1 ∧ s.1.1 ∈ uIcc p.1 q.1 ∧ y ∈ uIcc s.1.2 s.2.2 := by
  have hne : p.2 ≠ q.2 := by
    intro he
    rw [he, min_self, max_self] at hy
    exact (lt_irrefl _ (hy.1.trans hy.2))
  exact h.exists_vertical_segment hN (Ioo_subset_Icc_self hy) hne
    fun s hs hh he => hyh ⟨s, hs, hh, he⟩

/-- A lower bound for the length of a network `N`. A horizontal cell is an open interval `(u, v)` of
abscissae with a set of heights; a vertical cell is an open interval `(u, v)` of ordinates with a
set of abscissae. Given a list of cells of each kind, suppose that any two cells of one list have
disjoint intervals or disjoint sets. Suppose also that for every `x` in the interval of a horizontal
cell, other than the abscissae of the vertical segments of `N`, some horizontal segment of `N` with
its height in the set of the cell contains a point of abscissa `x`, and that the same holds for the
vertical cells with the two coordinates exchanged. Then the numbers `v - u` of all cells add up to
at most the length of `N`. -/
public theorem sum_cells_le_netLength (N : List ((ℝ × ℝ) × (ℝ × ℝ)))
    (Ch Cv : List ((ℝ × ℝ) × Set ℝ))
    (hdh : Ch.Pairwise fun c d => Disjoint (Ioo c.1.1 c.1.2) (Ioo d.1.1 d.1.2) ∨ Disjoint c.2 d.2)
    (hdv : Cv.Pairwise fun c d => Disjoint (Ioo c.1.1 c.1.2) (Ioo d.1.1 d.1.2) ∨ Disjoint c.2 d.2)
    (hh : ∀ c ∈ Ch, ∀ x ∈ Ioo c.1.1 c.1.2, x ∉ vAbscissae N →
      ∃ s ∈ N, s.1.2 = s.2.2 ∧ s.1.2 ∈ c.2 ∧ x ∈ uIcc s.1.1 s.2.1)
    (hv : ∀ c ∈ Cv, ∀ y ∈ Ioo c.1.1 c.1.2, y ∉ hOrdinates N →
      ∃ s ∈ N, s.1.1 = s.2.1 ∧ s.1.1 ∈ c.2 ∧ y ∈ uIcc s.1.2 s.2.2) :
    (Ch.map fun c => c.1.2 - c.1.1).sum + (Cv.map fun c => c.1.2 - c.1.1).sum ≤ netLength N := by
  rw [netLength_eq]
  exact add_le_add (sum_width_le_sum_horizontal N Ch hdh (vAbscissae_countable N) hh)
    (sum_width_le_sum_vertical N Cv hdv (hOrdinates_countable N) hv)

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal
