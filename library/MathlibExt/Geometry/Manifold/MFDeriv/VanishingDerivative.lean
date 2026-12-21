/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Topology.LocallyConstant.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Maps with vanishing derivative on a manifold are locally constant

Let `M` be a `C¹` manifold, possibly with boundary or corners, modelled on
`I : ModelWithCorners 𝕜 E H` over `𝕜` with `IsRCLikeNormedField 𝕜` (e.g. `ℝ` or `ℂ`), and let
`f : M → F` be a map to a normed space over `𝕜`. If `f` is
differentiable with vanishing manifold derivative `mfderiv I 𝓘(𝕜, F) f` on a neighbourhood of a
point, then `f` is constant on a neighbourhood of that point. Consequently a map that is
differentiable with vanishing derivative everywhere is locally constant, hence constant on a
preconnected manifold, and a map that is differentiable with vanishing derivative on an open
preconnected set is constant on that set.

The proof works in the extended chart at the point: the map read in the chart has vanishing
derivative within the intersection of a small ball with the closed convex set `range I`, and the
mean value inequality on this convex set shows that it is constant there.

## Main declarations

* `eventually_apply_eq_of_eventually_mfderiv_eq_zero`: the local statement.
* `isLocallyConstant_of_mfderiv_eq_zero`: vanishing derivative everywhere gives a locally
  constant map.
* `is_const_of_mfderiv_eq_zero`: on a preconnected manifold, such a map is constant.
* `IsOpen.is_const_of_mfderiv_eq_zero`: the version on an open preconnected subset.
* `IsLocallyConstant.mfderiv_eq_zero`: conversely, a locally constant map has vanishing
  derivative.

These are the manifold versions of `isLocallyConstant_of_fderiv_eq_zero`,
`is_const_of_fderiv_eq_zero` and `IsOpen.is_const_of_fderiv_eq_zero`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Proposition 11.22 (both directions:
  `isLocallyConstant_of_mfderiv_eq_zero` and `IsLocallyConstant.mfderiv_eq_zero`).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter Function
open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M → F}

/-- Let `M` be a `C¹` manifold modelled on `I` over `𝕜` with `IsRCLikeNormedField 𝕜` (e.g. `ℝ` or
`ℂ`), possibly with boundary or corners, and `f : M → F` a map to a normed space. If, on a
neighbourhood of `z`, `f` is differentiable with vanishing derivative `mfderiv I 𝓘(𝕜, F) f`,
then `f y = f z` for all `y` in a neighbourhood of `z`. -/
theorem eventually_apply_eq_of_eventually_mfderiv_eq_zero {z : M}
    (hf : ∀ᶠ y in 𝓝 z, MDifferentiableAt I 𝓘(𝕜, F) f y)
    (h0 : ∀ᶠ y in 𝓝 z, mfderiv I 𝓘(𝕜, F) f y = 0) :
    ∀ᶠ y in 𝓝 z, f y = f z := by
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  set e := extChartAt I z
  set N := {y | MDifferentiableAt I 𝓘(𝕜, F) f y ∧ mfderiv I 𝓘(𝕜, F) f y = 0}
  have hN : N ∈ 𝓝 z := hf.and h0
  -- Pull the good neighbourhood back to the model space, within `range I`.
  have hN' : e.symm ⁻¹' N ∩ e.target ∈ 𝓝[range I] (e z) := by
    refine inter_mem ?_ (extChartAt_target_mem_nhdsWithin z)
    rw [← map_extChartAt_symm_nhdsWithin_range (I := I) z] at hN
    exact hN
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hN'
  set S := Metric.ball (e z) r ∩ range I
  have hS : Convex ℝ S := (convex_ball _ _).inter I.convex_range
  -- The map read in the chart has zero derivative within `S`.
  have hderiv : ∀ q ∈ S, HasFDerivWithinAt (f ∘ e.symm) (0 : E →L[𝕜] F) S q := by
    intro q hq
    obtain ⟨⟨hfq, h0q⟩, hqt⟩ := hsub hq
    have h := hfq.hasMFDerivAt.comp_hasMFDerivWithinAt q
      (mdifferentiableWithinAt_extChartAt_symm hqt).hasMFDerivWithinAt
    rw [h0q, ContinuousLinearMap.zero_comp] at h
    exact h.hasFDerivWithinAt.mono inter_subset_right
  have hconst : ∀ u ∈ S, (f ∘ e.symm) u = (f ∘ e.symm) (e z) := by
    intro u hu
    have h := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le (f' := fun _ ↦ 0) (C := 0) hderiv
      (fun _ _ ↦ by simp) ⟨Metric.mem_ball_self hr, mem_range_self _⟩ hu
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    exact h
  -- Push back to `M`.
  have hV : e.source ∩ e ⁻¹' Metric.ball (e z) r ∈ 𝓝 z :=
    inter_mem (extChartAt_source_mem_nhds z)
      ((continuousAt_extChartAt z).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  filter_upwards [hV] with y ⟨hys, hyb⟩
  have hyS : e y ∈ S := ⟨hyb, extChartAt_target_subset_range z (e.map_source hys)⟩
  have h := hconst _ hyS
  simp only [comp_apply, e.left_inv hys, e, extChartAt_to_inv] at h
  exact h

/-- Let `M` be a `C¹` manifold modelled on `I` over `𝕜` with `IsRCLikeNormedField 𝕜` (e.g. `ℝ` or
`ℂ`), possibly with boundary or corners, and `f : M → F` a map to a normed space. If `f` is
differentiable with vanishing derivative `mfderiv I 𝓘(𝕜, F) f` at every point, then `f` is
locally constant. -/
theorem isLocallyConstant_of_mfderiv_eq_zero (hf : MDifferentiable I 𝓘(𝕜, F) f)
    (h0 : ∀ x, mfderiv I 𝓘(𝕜, F) f x = 0) : IsLocallyConstant f :=
  (IsLocallyConstant.iff_eventually_eq f).2 fun _ ↦
    eventually_apply_eq_of_eventually_mfderiv_eq_zero (Eventually.of_forall hf)
      (Eventually.of_forall h0)

/-- Let `M` be a preconnected `C¹` manifold modelled on `I` over `𝕜` with `IsRCLikeNormedField 𝕜`
(e.g. `ℝ` or `ℂ`), possibly with boundary or corners, and `f : M → F` a map to a normed space. If
`f` is differentiable with vanishing derivative `mfderiv I 𝓘(𝕜, F) f` at every point, then `f`
is constant. -/
theorem is_const_of_mfderiv_eq_zero [PreconnectedSpace M] (hf : MDifferentiable I 𝓘(𝕜, F) f)
    (h0 : ∀ x, mfderiv I 𝓘(𝕜, F) f x = 0) (x y : M) : f x = f y :=
  (isLocallyConstant_of_mfderiv_eq_zero hf h0).apply_eq_of_preconnectedSpace x y

/-- Let `M` be a `C¹` manifold modelled on `I` over `𝕜` with `IsRCLikeNormedField 𝕜` (e.g. `ℝ` or
`ℂ`), possibly with boundary or corners, `U` an open preconnected subset of `M`, and
`f : M → F` a map to a normed space. If `f` is differentiable on `U` with vanishing derivative
`mfderiv I 𝓘(𝕜, F) f` at every point of `U`, then `f` is constant on `U`. -/
theorem IsOpen.is_const_of_mfderiv_eq_zero {U : Set M} (hU : IsOpen U) (hU' : IsPreconnected U)
    (hf : MDifferentiableOn I 𝓘(𝕜, F) f U) (h0 : ∀ x ∈ U, mfderiv I 𝓘(𝕜, F) f x = 0)
    {x y : M} (hx : x ∈ U) (hy : y ∈ U) : f x = f y := by
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU'
  have hloc : IsLocallyConstant (U.domRestrict f) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun z ↦ ?_
    have hz : U ∈ 𝓝 (z : M) := hU.mem_nhds z.2
    have h := eventually_apply_eq_of_eventually_mfderiv_eq_zero (z := (z : M))
      (Filter.mem_of_superset hz fun y hy ↦ hf.mdifferentiableAt (hU.mem_nhds hy))
      (Filter.mem_of_superset hz fun y hy ↦ h0 y hy)
    exact (continuous_subtype_val.tendsto z).eventually h
  exact hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

omit [IsRCLikeNormedField 𝕜] [IsManifold I 1 M] in
/-- Conversely, a locally constant map `f : M → F` from a manifold modelled on `I` has vanishing
derivative `mfderiv I 𝓘(𝕜, F) f x` at every point `x`. -/
theorem IsLocallyConstant.mfderiv_eq_zero (hf : IsLocallyConstant f) (x : M) :
    mfderiv I 𝓘(𝕜, F) f x = 0 :=
  ((hasMFDerivAt_const (f x) x).congr_of_eventuallyEq (hf.eventually_eq x)).mfderiv
