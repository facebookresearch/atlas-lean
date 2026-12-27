/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.CircularCover.Arcs
import Mathlib.Tactic.Linarith

/-!
# Closed arcs as images of ordinary real intervals

The chart used for computation has a seam at zero, but the geometry is independent of
that cut. A proper arc is the quotient image of one connected closed interval on the
real line, ending one period later exactly when the supplied coordinates wrap around.
-/

public section
namespace Cslib.Algorithms.Lean.CircularCover

private theorem chart_at (x : ℝ) (lo : 0 ≤ x) (hi : x < 1) :
    ((AddCircle.equivIco (1:ℝ) 0 (x : AddCircle (1:ℝ))).val) = x := by
  have mem : x ∈ Set.Ico (0:ℝ) (0+1) := ⟨lo,by simpa⟩
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq mem)

private theorem span_at (a b : ℚ) (x : ℝ) (hx : 0 ≤ x) (h1 : x < 1) :
    (x : AddCircle (1:ℝ)) ∈ (Arc.span a b).region ↔
      if b<a then x ≤ (b : ℝ) ∨ (a : ℝ) ≤ x else (a : ℝ) ≤ x ∧ x ≤ (b : ℝ) := by
  change (∃ q ∈ (Arc.span a b).pieces, _ ∧ _) ↔ _
  rw [chart_at _ hx h1]; by_cases w : b < a <;>
    simp [Arc.pieces,Arc.seam,Arc.start,Arc.stop,w,hx,h1.le]

/-- **The full-turn constructor denotes every point.** In contrast, an ordinary span
with coinciding endpoints in `[0,1)` represents one point. Without validity it can be empty.

Source: computed directly from Mathlib's real unit-circle chart. -/
theorem whole_region : Arc.whole.region = Set.univ := by
  ext z; simp only [Set.mem_univ,iff_true]; let x := AddCircle.equivIco (1:ℝ) 0 z
  refine ⟨(0,1),by simp [Arc.pieces,Arc.seam,Arc.start,Arc.stop],?_,?_⟩
  · simpa using x.property.1
  · simpa using x.property.2.le

/-- **A valid arc is the quotient image of a single real closed interval.** A wrapping
arc lifts from `a` to `b+1`. For equal endpoints the lift has length zero, not one. In
particular the two pieces of a seam arc are not independently purchasable arcs.

Source: quotient-image characterization proved here using `AddCircle.equivIco_coe_eq`. -/
theorem span_region_image (a b : ℚ) (ha : 0 ≤ a ∧ a < 1) (hb : 0 ≤ b ∧ b < 1) :
    (Arc.span a b).region = (fun x : ℝ => (x : AddCircle (1:ℝ))) ''
      Set.Icc (a : ℝ) ((b : ℝ) + if b<a then 1 else 0) := by
  have a0 : (0:ℝ) ≤ a := by exact_mod_cast ha.1
  have a1 : (a:ℝ) < 1 := by exact_mod_cast ha.2
  have b0 : (0:ℝ) ≤ b := by exact_mod_cast hb.1
  have b1 : (b:ℝ) < 1 := by exact_mod_cast hb.2
  ext z; let v := AddCircle.equivIco (1:ℝ) 0 z; let x := v.val
  have lo : 0 ≤ x := v.property.1; have hi : x < 1 := by simpa [x] using v.property.2
  have coe : (x : AddCircle (1:ℝ)) = z := AddCircle.coe_equivIco
  constructor
  · rw [← coe,span_at _ _ _ lo hi]; by_cases wrap : b<a
    · rw [ite_eq_left wrap]; rintro (front|back)
      · exact ⟨x+1,⟨by linarith,by simp [wrap]; linarith⟩,AddCircle.coe_add_period ..⟩
      · exact ⟨x,⟨back,by simp [wrap]; linarith⟩,rfl⟩
    · rw [ite_eq_right wrap]; intro h; exact ⟨x,by simpa [wrap] using h,rfl⟩
  · rintro ⟨y,⟨ay,yb⟩,rfl⟩; have y0 := a0.trans ay
    by_cases wrap : b<a
    · rw [ite_eq_left wrap] at yb; by_cases low : y < 1
      · exact (span_at _ _ _ y0 low).mpr (by simp [wrap,ay])
      · have shifted : ((y-1 : ℝ) : AddCircle (1:ℝ)) = y := by
          simp
        change (y : AddCircle (1:ℝ)) ∈ (Arc.span a b).region
        rw [← shifted,span_at _ _ _ (by linarith) (by linarith),ite_eq_left wrap]
        exact .inl (by linarith)
    · simp only [ite_eq_right wrap,add_zero] at yb
      exact (span_at _ _ _ y0 (yb.trans_lt b1)).mpr (by simp [wrap,ay,yb])

end Cslib.Algorithms.Lean.CircularCover
