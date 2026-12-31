/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Differentiability of ray travel time

Travel time varies differentiably along an affine perturbation of a regular path.

## i. Overview

The optical integrand at position `x` and velocity `v` is `‖v‖ / c x`. For a positive
`C¹` speed field this function is `C¹` wherever the velocity is nonzero. Compactness
gives one parameter neighborhood on which the integrand remains smooth at every
perturbed position and velocity. The parameter derivative is then jointly continuous
in the parameter and time, which justifies differentiation under the integral.

## ii. Key results

* `differentiableAt_travel_time` proves differentiability at zero for continuous
  position, velocity and variation data on a compact time interval.

## iii. Table of contents

* A. Differentiating integrals along affine perturbations
* B. Travel time in a positive speed field

## iv. References

* [L. Demanet, *Topics in Applied Mathematics: Waves and Imaging*
  (Chapter 2, §§2.1–2.2, pp. 43–49)][demanet2015waves2] gives the ray model and
  the travel-time functional. The analytic justification below is independent.
-/

namespace PhyslibExt.Optics.EikonalRays

open Set
open scoped Topology

/-! ## A. Differentiating integrals along affine perturbations -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A compact family of base points and directions admits a common range of parameters
on which a function that is `C¹` at each base point stays `C¹`. -/
private lemma smooth_parameters {K : Set ℝ} (hK : IsCompact K) {P W : ℝ → V}
    (hP : ContinuousOn P K) (hW : ContinuousOn W K) {L : V → ℝ}
    (hL : ∀ t ∈ K, ContDiffAt ℝ 1 L (P t)) :
    ∃ u ∈ 𝓝 (0 : ℝ), ∀ t ∈ K, ∀ ε ∈ u, ContDiffAt ℝ 1 L (P t + ε • W t) := by
  let A : ℝ × V × V → V := fun q => q.2.1 + q.1 • q.2.2
  have hA : Continuous A :=
    continuous_snd.fst.add (continuous_fst.smul continuous_snd.snd)
  have ho : IsOpen {x | ContDiffAt ℝ 1 L x} :=
    isOpen_iff_mem_nhds.mpr fun _ hx => ContDiffAt.eventually hx (by simp)
  have hs : ({0} : Set ℝ) ×ˢ ((fun t => (P t, W t)) '' K) ⊆
      A ⁻¹' {x | ContDiffAt ℝ 1 L x} := by
    rintro ⟨ε, p⟩ ⟨(rfl : ε = 0), t, ht, rfl⟩
    simpa [A] using hL t ht
  obtain ⟨u, d, hu, _, h0, hd, hud⟩ := generalized_tube_lemma isCompact_singleton
    (hK.image_of_continuousOn (hP.prodMk hW)) (ho.preimage hA) hs
  refine ⟨u, hu.mem_nhds (singleton_subset_iff.mp h0), fun t ht ε hε => ?_⟩
  exact hud (mk_mem_prod hε (hd (mem_image_of_mem _ ht)))

/-- For continuous data on a compact time interval, it suffices that the integrand is
`C¹` at each unperturbed value to differentiate its integral along an affine variation. -/
private lemma differentiableAt_integral_affine {T : ℝ} (hT : 0 < T) {P W : ℝ → V}
    (hP : ContinuousOn P (Icc 0 T)) (hW : ContinuousOn W (Icc 0 T)) {L : V → ℝ}
    (hL : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 L (P t)) :
    DifferentiableAt ℝ (fun ε : ℝ => ∫ t in (0 : ℝ)..T, L (P t + ε • W t)) 0 := by
  obtain ⟨u, hu, hs⟩ := smooth_parameters isCompact_Icc hP hW hL
  let S := u ×ˢ Icc (0 : ℝ) T
  let Y : ℝ × ℝ → V := fun q => P q.2 + q.1 • W q.2
  let D : V ≃L[ℝ] (ℝ →L[ℝ] V) := ContinuousLinearMap.toSpanSingletonCLE
  have hP' : ContinuousOn (fun q : ℝ × ℝ => P q.2) S :=
    hP.comp' continuousOn_snd fun _ hq => hq.2
  have hW' : ContinuousOn (fun q : ℝ × ℝ => W q.2) S :=
    hW.comp' continuousOn_snd fun _ hq => hq.2
  have hY : ContinuousOn Y S := hP'.add (continuousOn_fst.smul hW')
  have hLY : ∀ q ∈ S, ContDiffAt ℝ 1 L (Y q) :=
    fun q hq => hs q.2 hq.2 q.1 hq.1
  have hdiff (t : ℝ) (ht : t ∈ Icc 0 T) (ε : ℝ) (hε : ε ∈ u) :
      HasFDerivAt (fun e : ℝ => L (P t + e • W t))
        ((fderiv ℝ L (Y (ε, t))).comp (D (W t))) ε := by
    have hline : HasFDerivAt (fun e : ℝ => P t + e • W t) (D (W t)) ε :=
      (D (W t)).hasFDerivAt.const_add (P t)
    exact (hs t ht ε hε).differentiableAt_one.hasFDerivAt.comp ε hline
  refine (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (f := fun ε t => L (P t + ε • W t)) (𝕜 := ℝ) hu ?_ ?_ ?_).differentiableAt
  · rw [uIcc_of_le hT.le]
    exact fun q hq => (hLY q hq).continuousAt.comp_continuousWithinAt (hY q hq)
  · rw [uIcc_of_le hT.le]
    exact fun t ht ε hε => (hdiff t ht ε hε).differentiableAt.differentiableWithinAt
  · rw [uIcc_of_le hT.le]
    have hdf : ContinuousOn (fun q => fderiv ℝ L (Y q)) S :=
      fun q hq => ((hLY q hq).continuousAt_fderiv one_ne_zero).comp_continuousWithinAt
        (hY q hq)
    exact (hdf.clm_comp (D.continuous.comp_continuousOn hW')).congr
      fun q hq => (hdiff q.2 hq.2 q.1 hq.1).fderiv

/-! ## B. Travel time in a positive speed field -/

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- For a positive `C¹` speed field and continuous data on `[0,T]` with `T > 0`, the
travel-time integral is differentiable at zero under simultaneous affine variations
of position and velocity, provided the original velocity never vanishes.

Source: [L. Demanet, *Topics in Applied Mathematics: Waves and Imaging*
(Chapter 2, §§2.1–2.2, pp. 43–49)][demanet2015waves2] motivates the functional.
This differentiability statement allows independent position and velocity data. -/
public lemma differentiableAt_travel_time {T : ℝ} (hT : 0 < T) {c : E → ℝ}
    (hc : ContDiff ℝ 1 c) (hcpos : ∀ x, 0 < c x) {X v h w : ℝ → E}
    (hX : ContinuousOn X (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hh : ContinuousOn h (Icc 0 T)) (hw : ContinuousOn w (Icc 0 T))
    (hvne : ∀ t ∈ Icc 0 T, v t ≠ 0) :
    DifferentiableAt ℝ (fun ε : ℝ => ∫ t in (0 : ℝ)..T,
      ‖v t + ε • w t‖ / c (X t + ε • h t)) 0 := by
  let L : E × E → ℝ := fun p => ‖p.1‖ / c p.2
  refine differentiableAt_integral_affine hT (hv.prodMk hX) (hw.prodMk hh) (L := L) ?_
  intro t ht
  exact (contDiffAt_fst.norm ℝ (hvne t ht)).div
    (hc.contDiffAt.comp (v t, X t) contDiffAt_snd) (hcpos (X t)).ne'

end PhyslibExt.Optics.EikonalRays
