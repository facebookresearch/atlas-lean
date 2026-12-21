/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Mul
import MathlibExt.Analysis.Calculus.MixedPartialRectangle

open Set MeasureTheory

-- The pure second derivative of g is deliberately not assumed to exist.
example {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    {G : Set (ℝ × ℝ)} (hG : IsOpen G) {u v : ℝ × ℝ → ℝ}
    (hu : ∀ z ∈ G, HasDerivAt (fun y ↦ g' z.1 + y) (u z) z.2)
    (hv : ∀ z ∈ G, HasDerivAt id (v z) z.1) (hcu : ContinuousOn u G) (hcv : ContinuousOn v G) :
    EqOn u v G := by
  apply Real.mixedPartial_comm_of_continuousOn (f := fun z ↦ g z.1 + z.1 * z.2)
    (p := fun z ↦ g' z.1 + z.2) (q := Prod.fst) hG _ _ hu hv
    ((hg'.comp continuous_fst).add continuous_snd).continuousOn continuous_fst.continuousOn hcu hcv
  · intro z _
    simpa [Pi.add_def] using (hg z.1).add ((hasDerivAt_id z.1).mul_const z.2)
  · intro z _
    simpa using ((hasDerivAt_id z.2).const_mul z.1).const_add (g z.1)

-- Check the signs and the order of the endpoints with a non-square rectangle.
example : ∫ _z in Icc (1 : ℝ) 3 ×ˢ Icc (4 : ℝ) 7, (1 : ℝ) = 6 := by
  have h := Real.integral_mixedPartial_eq_corner_sub (f := fun z ↦ z.1 * z.2)
    (p := Prod.snd) (u := fun _ ↦ (1 : ℝ)) (show (1 : ℝ) ≤ 3 by norm_num)
    (show (4 : ℝ) ≤ 7 by norm_num)
    (fun z _ ↦ by simpa using (hasDerivAt_id z.1).mul_const z.2)
    (fun z _ ↦ hasDerivAt_id z.2) continuous_snd.continuousOn continuousOn_const
  norm_num at h ⊢
  exact h
