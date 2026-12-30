/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.ContinuousSubharmonic
import MathlibExt.Analysis.Complex.SeveralVariables.PlurisubharmonicHull
import Mathlib.Analysis.Normed.Module.RCLike.Real

open MathlibExt.SeveralComplexVariables Metric Set

variable {n : ℕ} {U K : Set (Fin n → ℂ)}

-- A slice may be identically minus infinity, but a test cannot take the value plus infinity.
example (hU : IsOpen U) : IsPlurisubharmonicOn (fun _ => ⊥) U where
  isOpen := hU
  ne_top := fun _ _ => bot_ne_top
  upperSemicontinuousOn := upperSemicontinuousOn_const
  le_on_ball := by intros; exact bot_le

example (hU : U.Nonempty) : ¬ IsPlurisubharmonicOn (fun _ => ⊤) U := by
  obtain ⟨z, hz⟩ := hU
  exact fun h => h.ne_top z hz rfl

-- For a finite constant the line test reduces to continuous subharmonicity on the plane.
example (hU : IsOpen U) (s : ℝ) : IsPlurisubharmonicOn (fun _ => s) U where
  isOpen := hU
  ne_top := fun _ _ => EReal.coe_ne_top s
  upperSemicontinuousOn := upperSemicontinuousOn_const
  le_on_ball := by
    intro a b c r g _ hg hc hbd t ht
    have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.1 ht)
    exact EReal.coe_le_coe ((Complex.isContinuousSubharmonicOn_const s isOpen_univ).2.2 c r g hr
      (subset_univ _) hg hc (fun w hw => EReal.coe_le_coe_iff.mp (hbd w hw)) t ht)

-- A line disc lies in the hull of any subset of U containing its boundary. A separating
-- real constant would contradict disc comparison, even when the boundary supremum is ⊥.
example (a b : Fin n → ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r) (hK : K ⊆ U)
    (hU : MapsTo (fun t : ℂ => a + t • b) (closedBall c r) U)
    (hbd : MapsTo (fun t : ℂ => a + t • b) (sphere c r) K) :
    MapsTo (fun t : ℂ => a + t • b) (closedBall c r) (plurisubharmonicHull U K) := by
  intro t ht
  rcases lt_or_eq_of_le (mem_closedBall.mp ht) with ht' | ht'
  · obtain ⟨w, hw⟩ := NormedSpace.sphere_nonempty (x := c) |>.mpr hr.le
    refine ⟨hU ht, ⟨_, hbd hw⟩, fun u hu => ?_⟩
    by_contra! h
    obtain ⟨s, hs, hs'⟩ := EReal.exists_between_coe_real h
    exact hs'.not_ge (hu.le_on_ball a b c r (fun _ => s) hU
      (InnerProductSpace.harmonicOnNhd_const s) continuousOn_const
      (fun _ hx => (le_biSup u (hbd hx)).trans hs.le) t (mem_ball.mpr ht'))
  · exact subset_plurisubharmonicHull hK (hbd (mem_sphere.mpr ht'))

-- Relative compactness in the empty open set only tests the empty hull.
example : IsPlurisubharmonicallyConvex (∅ : Set (Fin n → ℂ)) := by
  refine ⟨isOpen_empty, fun K _ hK => ?_⟩
  have h : K = ∅ := subset_empty_iff.mp (subset_closure.trans hK)
  simp [h]
