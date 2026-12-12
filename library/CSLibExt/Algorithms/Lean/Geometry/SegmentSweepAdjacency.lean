/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.AnySegmentsIntersect
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finset.Max

/-!
# Sweep-line adjacency before a crossing

For finitely many closed segments in the real plane, suppose none is vertical, no endpoint lies
on another segment, no three segments pass through a common point, and distinct event points
have distinct abscissas. At every sweep position strictly between a crossing and its preceding
event, the two crossing segments are active and consecutive in bottom-to-top order.

A segment strictly between the crossing pair would have to stay active up to the crossing.
Neither of its two height comparisons could reverse strictly without creating an earlier event,
so at the crossing all three heights would agree.

## References

* David M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
  Lecture 4, pp. 23 and 26, Figs. 20 and 23 and the adjacent-segment lemma:
  <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>.
  Here we use the page's hypotheses: horizontal and disjoint collinear segments are allowed.
* Utrecht University, *Computational Geometry*, Lecture 2: Line segment intersection for map
  overlay, 2023, slide 46 (the neighbor lemma for a top-to-bottom sweep):
  <https://ics-websites.science.uu.nl/docs/vakken/ga/2023/slides/slides2a.pdf>.
* `CSLibExt.Algorithms.Lean.Geometry.AnySegmentsIntersect`: `mem_segment_iff_lineY` and
  `exists_mem_inter_of_cross` give the segment geometry used here. The affine-height argument
  for ruling out two intersections uses `lineY_sub`, as in `exists_leftmost_mem_inter`.
-/

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

open AnySegments

local notation "seg[" S ", " i "]" => segment ℝ (S i).1 (S i).2

/-- **Events of a segment sweep.** For finitely many closed segments in the real plane, this is
 the set of all their endpoints and all points on two segments with different indices. Endpoints
 can be supplied in either order. Coincident points are a single set element; for an empty family
 the set is empty. This definition does not require general position. -/
def segmentSweepEvents {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | (∃ i, p = (S i).1 ∨ p = (S i).2) ∨ ∃ i j, i ≠ j ∧ p ∈ seg[S, i] ∩ seg[S, j]}

/- Membership interface for the set of sweep events. -/
theorem mem_segmentSweepEvents_iff {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} {p : ℝ × ℝ} :
    p ∈ segmentSweepEvents S ↔
      (∃ i, p = (S i).1 ∨ p = (S i).2) ∨ ∃ i j, i ≠ j ∧ p ∈ seg[S, i] ∩ seg[S, j] :=
  Iff.rfl

variable {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}

private theorem sweep_endpoint_abscissas (i : Fin n) :
    (left S i).1 = min (S i).1.1 (S i).2.1 ∧
      (right S i).1 = max (S i).1.1 (S i).2.1 := by
  let f := (LinearMap.fst ℝ ℝ ℝ).toAffineMap
  have h := congrArg (fun t : Set (ℝ × ℝ) => f '' t) (segment_left_right (S := S) i)
  rw [image_segment, image_segment] at h
  change segment ℝ (left S i).1 (right S i).1 = segment ℝ (S i).1.1 (S i).2.1 at h
  rw [segment_eq_Icc (left_fst_le (S := S) i), segment_eq_Icc'] at h
  exact (Set.Icc_eq_Icc_iff (left_fst_le (S := S) i)).mp h

private theorem sweep_left_lt_of_mem_inter
    (hv : ∀ i, (left S i).1 < (right S i).1)
    (hend : ∀ ⦃i j⦄, i ≠ j → (S i).1 ∉ seg[S, j] ∧ (S i).2 ∉ seg[S, j])
    {i j : Fin n} (hij : i ≠ j) {p : ℝ × ℝ} (hpi : p ∈ seg[S, i]) (hpj : p ∈ seg[S, j]) :
    (left S i).1 < p.1 := by
  have hmem (z : ℝ × ℝ) (hz : z ∈ seg[S, i]) :=
    (mem_segment_iff_lineY (hv i)).mp ((segment_left_right (S := S) i).symm ▸ hz)
  refine lt_of_le_of_ne (hmem p hpi).1 fun h => ?_
  have eq_endpoint (z : ℝ × ℝ) (hz : z ∈ seg[S, i]) (hx : z.1 = (left S i).1) : z = p :=
    Prod.ext (hx.trans h) (by rw [(hmem z hz).2.2, hx, h, ← (hmem p hpi).2.2])
  have hl := (sweep_endpoint_abscissas (S := S) i).1
  rcases min_choice (S i).1.1 (S i).2.1 with hl' | hl'
  · have he := eq_endpoint (S i).1 (left_mem_segment _ _ _) (hl.trans hl').symm
    exact (hend hij).1 (he.symm ▸ hpj)
  · have he := eq_endpoint (S i).2 (right_mem_segment _ _ _) (hl.trans hl').symm
    exact (hend hij).2 (he.symm ▸ hpj)

private theorem sweep_inter_subsingleton
    (hv : ∀ i, (left S i).1 < (right S i).1)
    (hend : ∀ ⦃i j⦄, i ≠ j → (S i).1 ∉ seg[S, j] ∧ (S i).2 ∉ seg[S, j])
    {i j : Fin n} (hij : i ≠ j) : (seg[S, i] ∩ seg[S, j]).Subsingleton := by
  intro p hp q hq
  have hmem (k : Fin n) (z : ℝ × ℝ) (hz : z ∈ seg[S, k]) :=
    (mem_segment_iff_lineY (hv k)).mp ((segment_left_right (S := S) k).symm ▸ hz)
  have hi := hmem i p hp.1
  have hj := hmem j p hp.2
  have hqi := hmem i q hq.1
  have hqj := hmem j q hq.2
  suffices hx : p.1 = q.1 by exact Prod.ext hx (hi.2.2.trans (hx ▸ hqi.2.2).symm)
  by_contra hne
  -- Two shared abscissas would make the affine height difference vanish identically.
  let slope (k : Fin n) := ((right S k).2 - (left S k).2) / ((right S k).1 - (left S k).1)
  have hd (x : ℝ) : lineY (left S i) (right S i) x - lineY (left S j) (right S j) x =
      (x - p.1) * (slope i - slope j) := by
    dsimp only [slope]
    linear_combination lineY_sub (left S i) (right S i) x p.1 -
      lineY_sub (left S j) (right S j) x p.1 - hi.2.2 + hj.2.2
  have hzero : slope i - slope j = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
    rw [← hd, ← hqi.2.2, ← hqj.2.2, sub_self]
  let x := max (left S i).1 (left S j).1
  have hxij := sub_eq_zero.mp (by rw [hd, hzero, mul_zero] :
    lineY (left S i) (right S i) x - lineY (left S j) (right S j) x = 0)
  let r := (x, lineY (left S i) (right S i) x)
  have hxp : x ≤ p.1 := max_le hi.1 hj.1
  have hri : r ∈ seg[S, i] := segment_left_right (S := S) i ▸
    (mem_segment_iff_lineY (hv i)).mpr ⟨le_max_left _ _, hxp.trans hi.2.1, rfl⟩
  have hrj : r ∈ seg[S, j] := segment_left_right (S := S) j ▸
    (mem_segment_iff_lineY (hv j)).mpr ⟨le_max_right _ _, hxp.trans hj.2.1, hxij⟩
  have hn := max_lt (sweep_left_lt_of_mem_inter hv hend hij hri hrj)
    (sweep_left_lt_of_mem_inter hv hend hij.symm hrj hri)
  exact (lt_irrefl x) hn

private theorem segmentSweepEvents_finite
    (hv : ∀ i, (left S i).1 < (right S i).1)
    (hend : ∀ ⦃i j⦄, i ≠ j → (S i).1 ∉ seg[S, j] ∧ (S i).2 ∉ seg[S, j]) :
    (segmentSweepEvents S).Finite := by
  let crossings := ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j), seg[S, i] ∩ seg[S, j]
  have hf : crossings.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    Set.finite_iUnion fun hij => (sweep_inter_subsingleton hv hend hij).finite
  refine (((Set.finite_range fun i => (S i).1).union
    (Set.finite_range fun i => (S i).2)).union hf).subset ?_
  intro z hz
  rcases mem_segmentSweepEvents_iff.mp hz with ⟨i, rfl | rfl⟩ | ⟨i, j, hij, hz⟩
  · exact Or.inl (Or.inl (Set.mem_range_self i))
  · exact Or.inl (Or.inr (Set.mem_range_self i))
  · exact Or.inr (Set.mem_iUnion_of_mem i (Set.mem_iUnion_of_mem j (Set.mem_iUnion_of_mem hij hz)))

/-- **Intersecting segments are adjacent before they meet.** Let $S$ be a finite family of closed
segments in the real plane, given by their endpoints in either order. Assume that no segment is
vertical, no endpoint lies on another segment, no three distinct segments contain a common point,
and no two distinct event points (endpoints or intersections of different segments) share an
abscissa. If two distinct segments $i,j$ meet at $p$, there is a unique event point $q$ whose
abscissa is greatest among those strictly less than $p_x$. For every $q_x < x < p_x$, both segments
meet the vertical line at distinct heights and no active segment has height strictly between them.
Thus they are consecutive in bottom-to-top order throughout the open interval; no order at $q$
or $p$ is asserted.

Sources: David M. Mount, *CMSC 754: Computational Geometry*, Lecture 4, pp. 23 and 26, Figs. 20
and 23 and the adjacent-segment lemma; Utrecht University, *Computational Geometry*, Lecture 2:
Line segment intersection for map overlay, slide 46 (the top-to-bottom version). -/
theorem crossing_segments_adjacent_before_meeting (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (hnonvertical : ∀ i, (S i).1.1 ≠ (S i).2.1)
    (hend : ∀ ⦃i j⦄, i ≠ j → (S i).1 ∉ seg[S, j] ∧ (S i).2 ∉ seg[S, j])
    (htriple : ∀ ⦃i j k⦄, i ≠ j → j ≠ k → i ≠ k → seg[S, i] ∩ seg[S, j] ∩ seg[S, k] = ∅)
    (hevents : Set.InjOn Prod.fst (segmentSweepEvents S))
    {i j : Fin n} (hij : i ≠ j) {p : ℝ × ℝ} (hp : p ∈ seg[S, i] ∩ seg[S, j]) :
    ∃! q, q ∈ segmentSweepEvents S ∧
      IsGreatest (Prod.fst '' segmentSweepEvents S ∩ Set.Iio p.1) q.1 ∧
      ∀ x ∈ Set.Ioo q.1 p.1, ∃ yi yj, (x, yi) ∈ seg[S, i] ∧ (x, yj) ∈ seg[S, j] ∧ yi ≠ yj ∧
        ∀ k y, (x, y) ∈ seg[S, k] → y ∉ Set.Ioo (min yi yj) (max yi yj) := by
  classical
  have hv (k : Fin n) := left_fst_lt (hnonvertical k)
  let E := Prod.fst '' segmentSweepEvents S
  have hleft (k : Fin n) : (left S k).1 ∈ E := by
    rw [(sweep_endpoint_abscissas (S := S) k).1]
    rcases min_choice (S k).1.1 (S k).2.1 with h | h
    · exact ⟨(S k).1, mem_segmentSweepEvents_iff.mpr (Or.inl ⟨k, Or.inl rfl⟩), h.symm⟩
    · exact ⟨(S k).2, mem_segmentSweepEvents_iff.mpr (Or.inl ⟨k, Or.inr rfl⟩), h.symm⟩
  have hright (k : Fin n) : (right S k).1 ∈ E := by
    rw [(sweep_endpoint_abscissas (S := S) k).2]
    rcases max_choice (S k).1.1 (S k).2.1 with h | h
    · exact ⟨(S k).1, mem_segmentSweepEvents_iff.mpr (Or.inl ⟨k, Or.inl rfl⟩), h.symm⟩
    · exact ⟨(S k).2, mem_segmentSweepEvents_iff.mpr (Or.inl ⟨k, Or.inr rfl⟩), h.symm⟩
  have hcross {a b : Fin n} {z : ℝ × ℝ} (hab : a ≠ b) (hza : z ∈ seg[S, a])
      (hzb : z ∈ seg[S, b]) : z.1 ∈ E :=
    ⟨z, mem_segmentSweepEvents_iff.mpr (Or.inr ⟨a, b, hab, hza, hzb⟩), rfl⟩
  have hfinite : (E ∩ Set.Iio p.1).Finite :=
    ((segmentSweepEvents_finite hv hend).image _).inter_of_left _
  have hilt := sweep_left_lt_of_mem_inter hv hend hij hp.1 hp.2
  obtain ⟨qx, hqx, hmax⟩ := hfinite.toFinset.exists_max_image id
    ⟨(left S i).1, by simpa using And.intro (hleft i) hilt⟩
  have hgreat : IsGreatest (E ∩ Set.Iio p.1) qx :=
    ⟨by simpa using hqx, fun x hx => hmax x (by simpa using hx)⟩
  obtain ⟨q, hq, rfl⟩ := hgreat.1.1
  refine ⟨q, ⟨hq, hgreat, ?_⟩, fun r hr => hevents hr.1 hq (hr.2.1.unique hgreat)⟩
  intro x hx
  have noEvent {t : ℝ} (ht : q.1 < t) (htp : t < p.1) : t ∉ E :=
    fun he => ht.not_ge (hgreat.2 ⟨he, htp⟩)
  let Y (k : Fin n) (t : ℝ) := lineY (left S k) (right S k) t
  have hmem (k : Fin n) (z : ℝ × ℝ) :
      z ∈ seg[S, k] ↔ (left S k).1 ≤ z.1 ∧ z.1 ≤ (right S k).1 ∧ z.2 = Y k z.1 := by
    rw [← segment_left_right (S := S) k]
    exact mem_segment_iff_lineY (hv k)
  have hi := (hmem i p).mp hp.1
  have hj := (hmem j p).mp hp.2
  have before {a b : Fin n} (hab : a ≠ b) (ha : p ∈ seg[S, a]) (hb : p ∈ seg[S, b]) :
      (left S a).1 ≤ x :=
    (hgreat.2 ⟨hleft a, sweep_left_lt_of_mem_inter hv hend hab ha hb⟩).trans hx.1.le
  have hai := before hij hp.1 hp.2
  have haj := before hij.symm hp.2 hp.1
  have hxi := (hmem i (x, Y i x)).mpr ⟨hai, hx.2.le.trans hi.2.1, rfl⟩
  have hxj := (hmem j (x, Y j x)).mpr ⟨haj, hx.2.le.trans hj.2.1, rfl⟩
  refine ⟨Y i x, Y j x, hxi, hxj, fun h => noEvent hx.1 hx.2
    (hcross hij hxi ((congrArg (x, ·) h).symm ▸ hxj)), ?_⟩
  intro k y hxy hbetween
  obtain ⟨hlk, hrk, hy⟩ := (hmem k (x, y)).mp hxy
  change y = Y k x at hy
  subst y
  have hkp : p.1 ≤ (right S k).1 := le_of_not_gt fun h =>
    noEvent (hx.1.trans_le hrk) h (hright k)
  -- A strict reversal before reaching p would give an intersection inside the event-free slab.
  have preserve {a b : Fin n} (ha : (left S a).1 ≤ x ∧ p.1 ≤ (right S a).1)
      (hb : (left S b).1 ≤ x ∧ p.1 ≤ (right S b).1) (h : Y a x < Y b x) :
      Y a p.1 ≤ Y b p.1 := by
    have hab : a ≠ b := fun h' => by subst b; exact lt_irrefl _ h
    by_contra! hrev
    obtain ⟨z, ⟨hza, hzb⟩, hxz, -, hzp⟩ := exists_mem_inter_of_cross (hv a) (hv b) hx.2
      ha.1 ha.2 hb.1 hb.2 h hrev.le
    rw [segment_left_right] at hza hzb
    exact noEvent (hx.1.trans hxz) (hzp hrev) (hcross hab hza hzb)
  have hbounds : (Y i x < Y k x ∧ Y k x < Y j x) ∨ (Y j x < Y k x ∧ Y k x < Y i x) := by
    rcases le_total (Y i x) (Y j x) with h | h
    · exact Or.inl (by simpa only [Set.mem_Ioo, min_eq_left h, max_eq_right h] using hbetween)
    · exact Or.inr (by simpa only [Set.mem_Ioo, min_eq_right h, max_eq_left h] using hbetween)
  have ht (a b : Fin n) (h : Y a x < Y b x) : a ≠ b := fun h' => by subst b; exact lt_irrefl _ h
  have habi : (left S i).1 ≤ x ∧ p.1 ≤ (right S i).1 := ⟨hai, hi.2.1⟩
  have habj : (left S j).1 ≤ x ∧ p.1 ≤ (right S j).1 := ⟨haj, hj.2.1⟩
  have habk : (left S k).1 ≤ x ∧ p.1 ≤ (right S k).1 := ⟨hlk, hkp⟩
  have hfalse (hik : i ≠ k) (hjk : j ≠ k) (hy : p.2 = Y k p.1) : False := by
    have hk := (hmem k p).mpr ⟨hlk.trans hx.2.le, hkp, hy⟩
    exact (Set.eq_empty_iff_forall_notMem.mp (htriple hij hjk hik)) p ⟨hp, hk⟩
  rcases hbounds with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hlo := preserve habi habk h₁
    have hhi := preserve habk habj h₂
    rw [← hi.2.2] at hlo
    rw [← hj.2.2] at hhi
    exact hfalse (ht _ _ h₁) (ht _ _ h₂).symm (le_antisymm hlo hhi)
  · have hlo := preserve habj habk h₁
    have hhi := preserve habk habi h₂
    rw [← hj.2.2] at hlo
    rw [← hi.2.2] at hhi
    exact hfalse (ht _ _ h₂).symm (ht _ _ h₁) (le_antisymm hlo hhi)

end Cslib.Algorithms.Lean.Geometry
