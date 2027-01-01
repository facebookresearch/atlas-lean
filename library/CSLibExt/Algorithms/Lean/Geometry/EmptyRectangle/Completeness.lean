/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.EmptyRectangle.Strips

/-!
# Every positive real empty rectangle fits a scanned strip gap

Round the two horizontal coordinates first. Strict tests against every point abscissa
are unchanged in the newly added open bands. Then round the vertical coordinates on
the smaller grid of *active* heights. Since the input rectangle is empty, the two
rounded heights are necessarily consecutive in that grid.
-/

public section
namespace Cslib.Algorithms.Lean.EmptyRectangle
open Finset AxisRectangle

/-- **The finite strip search dominates the continuum by rectangle inclusion.** Given
any positive real rectangle inside the bounding box that has no input point in its interior,
some scanned rational rectangle contains it. This includes competitors with irrational sides and
does not require unique abscissas, unique ordinates or points in general position.

Source: rational rounding and consecutive-level argument proved here for the planar
problem in T. M. Chan, *Faster Algorithms for Largest Empty Rectangles and Boxes*,
arXiv:2103.08043v1 (2021), §1, p. 1, https://arxiv.org/abs/2103.08043v1. -/
theorem strip_complete {B P R} (ok : Feasible B P R) (width : R.1.1 < R.1.2)
    (height : R.2.1 < R.2.2) : ∃ l ∈ columns B P, ∃ r ∈ columns B P, l < r ∧
      ∃ T ∈ strip B P l r, Encloses (lift T) R := by
  obtain ⟨_,⟨left,right,bottom,top⟩,empty⟩ := ok
  have xl : B.1.1 ∈ columns B P := by simp [columns]
  have xr : B.1.2 ∈ columns B P := by simp [columns]
  obtain ⟨l,ml,r,mr,bl,ll,rr,rb,outX⟩ := (columns B P).rational_outward xl xr left right
  have lr : l < r := by exact_mod_cast ll.trans_lt (width.trans_le rr)
  have active {p : ℚ × ℚ} (m : p ∈ P) (lo : l < p.1) (hi : p.1 < r) :
      R.1.1 < (p.1 : ℝ) ∧ (p.1 : ℝ) < R.1.2 := by
    have inGrid : p.1 ∈ columns B P := mem_union_right _ (mem_filter.mpr
      ⟨mem_image_of_mem _ m,bl.trans lo.le,hi.le.trans rb⟩)
    exact ⟨(outX _ inGrid).1 lo,(outX _ inGrid).2 hi⟩
  let E := levels B P l r
  have low : B.2.1 ∈ E := mem_levels.mpr (.inl rfl)
  have high : B.2.2 ∈ E := mem_levels.mpr (.inr (.inl rfl))
  obtain ⟨b,mb,t,mt,_,bb,tt,_,outY⟩ := E.rational_outward low high bottom top
  have bt : b < t := by exact_mod_cast bb.trans_lt (height.trans_le tt)
  have gap : (b,t) ∈ E.consecutiveGaps := by
    apply mem_consecutiveGaps.mpr; refine ⟨mb,mt,bt,?_⟩; intro q mq bq qt
    have lo := (outY _ mq).1 bq; have hi := (outY _ mq).2 qt
    rcases mem_levels.mp mq with wall|wall|⟨_,p,hp,pl,pr,rfl⟩
    · subst q; exact lo.not_ge bottom
    · subst q; exact hi.not_ge top
    · obtain ⟨x,y⟩ := active hp pl pr; exact empty _ hp ⟨x,y,lo,hi⟩
  exact ⟨l,ml,r,mr,lr,((l,r),(b,t)),List.mem_map.mpr ⟨_,gap,rfl⟩,ll,rr,bb,tt⟩

/-- **Every positive real area maximizer has scanned rational sides.** Equality of
positive area forces the enclosing strip candidate to have exactly the original four
side coordinates. This does not assert uniqueness of a maximizing rectangle.

Source: equality case of outward rounding and area monotonicity proved here. -/
theorem rational_maximizer {B P R} (valid : Ordered B) (ok : Feasible B P R)
    (width : R.1.1 < R.1.2) (height : R.2.1 < R.2.2)
    (greatest : ∀ T, Feasible B P T → area T ≤ area R) :
    ∃ l ∈ columns B P, ∃ r ∈ columns B P, l < r ∧ ∃ T ∈ strip B P l r, R = lift T := by
  obtain ⟨l,ml,r,mr,lr,T,m,inc⟩ := strip_complete ok width height
  refine ⟨l,ml,r,mr,lr,T,m,eq_of_area_eq width height inc ?_⟩
  exact le_antisymm (area_mono ok.1 inc) (greatest _ (strip_sound valid ml mr lr m))

end Cslib.Algorithms.Lean.EmptyRectangle
