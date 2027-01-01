/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fermat's principle for eikonal rays

A smooth eikonal branch makes the first variation of travel time vanish along its rays.

## i. Overview

For any nearby path `Y`, Cauchy–Schwarz gives `dτ(Y') ≤ ‖Y'‖/c(Y)`. Integrating the left side
gives the same endpoint difference for every variation. The ray attains this lower bound.
Compactness keeps the varied paths inside the branch domain and their velocities away from
zero, so the integral is differentiable in the variation parameter. This argument avoids
differentiating the eikonal equation.

## ii. Key results

* `Optics.fermat_eikonal_rays` proves stationarity under fixed-endpoint variations.

## iii. Table of contents

* A. Differentiating the travel-time integral
* B. Stationarity along a ray

## iv. References

* [L. Demanet, *Topics in Applied Mathematics: Waves and Imaging* (MIT 18.325, Fall 2015,
  Chapter 2, §§2.1–2.2)][demanet2015wavesimaging] (not read; unverified).
* [Lord Rayleigh, *The Theory of Sound* (vol. II, 2nd ed., 1896,
  §286, p. 126)][rayleigh1896soundII] (not read; unverified).
-/

public section

open Set Filter MeasureTheory
open scoped Topology Gradient ContDiff RealInnerProductSpace

namespace Optics

local notation "R³" => EuclideanSpace ℝ (Fin 3)

/-! ## A. Differentiating the travel-time integral -/

-- The position and velocity vary together. Only continuity in time is needed here.
private lemma travelTime_differentiable {c : R³ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hcpos : ∀ x, 0 < c x) {T : ℝ} (hT : 0 < T) {U W : ℝ → R³ × R³}
    (hU : ContinuousOn U (Icc 0 T)) (hW : ContinuousOn W (Icc 0 T))
    (hreg : ∀ᶠ ε : ℝ in 𝓝 0, ∀ t ∈ Icc 0 T, (U t + ε • W t).2 ≠ 0) :
    DifferentiableAt ℝ (fun ε : ℝ => ∫ t in (0 : ℝ)..T,
      ‖(U t + ε • W t).2‖ / c (U t + ε • W t).1) 0 := by
  let L (z : R³ × R³) := ‖z.2‖ / c z.1
  let Z (ε t : ℝ) := U t + ε • W t
  let F (ε t : ℝ) := L (Z ε t)
  let G (ε t : ℝ) := fderiv ℝ L (Z ε t) (W t)
  have hL (z : R³ × R³) (hz : z.2 ≠ 0) : ContDiffAt ℝ 1 L z :=
    (contDiffAt_snd.norm ℝ hz).div
      ((hc.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt.comp z contDiffAt_fst) (hcpos z.1).ne'
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hreg
  let J := Metric.closedBall (0 : ℝ) r
  have hj : J ∈ 𝓝 (0 : ℝ) := Metric.closedBall_mem_nhds _ hr
  have hj₀ : (0 : ℝ) ∈ J := mem_of_mem_nhds hj
  have hproj : MapsTo Prod.snd (J ×ˢ Icc 0 T) (Icc 0 T) := fun _ h => h.2
  have hW' := hW.comp continuous_snd.continuousOn hproj
  have hZ : ContinuousOn (Function.uncurry Z) (J ×ˢ Icc 0 T) :=
    (hU.comp continuous_snd.continuousOn hproj).add (continuous_fst.continuousOn.smul hW')
  have hF : ContinuousOn (Function.uncurry F) (J ×ˢ Icc 0 T) := fun p hp =>
    (hL (Function.uncurry Z p) (hr' hp.1 p.2 hp.2)).continuousAt.comp_continuousWithinAt (hZ p hp)
  have hG : ContinuousOn (Function.uncurry G) (J ×ˢ Icc 0 T) := by
    have hd : ContinuousOn (fderiv ℝ L ∘ Function.uncurry Z) (J ×ˢ Icc 0 T) := by
      intro p hp
      have h := hL (Function.uncurry Z p) (hr' hp.1 p.2 hp.2)
      exact (h.continuousAt_fderiv one_ne_zero).comp_continuousWithinAt (hZ p hp)
    exact hd.clm_apply hW'
  obtain ⟨B, hB⟩ := ((isCompact_closedBall 0 r).prod isCompact_Icc).exists_bound_of_continuousOn hG
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (μ := volume.restrict (Icc 0 T)) (bound := fun _ => B) hj
    (eventually_of_mem hj fun ε hε => (hF.uncurry_left ε hε).aestronglyMeasurable measurableSet_Icc)
    (hF.uncurry_left 0 hj₀).integrableOn_Icc
    ((hG.uncurry_left 0 hj₀).aestronglyMeasurable measurableSet_Icc)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht ε hε using hB (ε, t) ⟨hε, ht⟩)
    ((continuousOn_const (c := B)).integrableOn_Icc) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht ε hε
      have hz : HasDerivAt (fun e => Z e t) (W t) ε := by
        simpa only [one_smul] using ((hasDerivAt_id' ε).smul_const (W t)).const_add (U t)
      exact (hL _ (hr' hε t ht)).differentiableAt_one.hasFDerivAt.comp_hasDerivAt ε hz)
  change DifferentiableAt ℝ (fun ε => ∫ t in (0 : ℝ)..T, F ε t) 0
  simp_rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
  exact hd.2.differentiableAt

/-! ## B. Stationarity along a ray -/

/-- **Fermat's principle for eikonal rays.** In a stationary isotropic medium without dispersion,
let `c` be a smooth positive speed on Euclidean three-space. Suppose `τ` is C² on an open
region `D` and `‖∇τ‖ = 1/c` there. Let `T > 0` and let `X` be a C¹ path in `D` on `[0,T]`
with `X' = c(X)² ∇τ(X)`. For any C¹ variation `h` vanishing at both ends, the paths
`Y = X + εh` stay in `D` for sufficiently small `ε`. The derivative at zero of their
travel time `∫₀ᵀ ‖Y'‖ / c(Y) dt` vanishes. This statement is derived here.

The functions represent their restrictions to the indicated sets. `derivWithin` takes the
one-sided path derivatives at the endpoints. Derivatives and gradients default to zero where
undefined, division by zero gives zero, and the interval integral uses the totalised Lebesgue
integral. The regularity, positivity and compact interval ensure that none of those defaults
is needed near zero.

Source: [L. Demanet, *Topics in Applied Mathematics: Waves and Imaging* (MIT 18.325, Fall 2015,
Chapter 2, §2.1, (2.3), pp. 43–46 and §2.2, (2.7), rays and travel time,
pp. 47–49)][demanet2015wavesimaging] (not read; unverified).
[Lord Rayleigh, *The Theory of Sound* (vol. II, 2nd ed., §286, first variation for refraction,
p. 126)][rayleigh1896soundII] (not read; unverified). -/
theorem fermat_eikonal_rays {c τ : R³ → ℝ} {D : Set R³} (hc : ContDiff ℝ ∞ c)
    (hcpos : ∀ x, 0 < c x) (hD : IsOpen D) (hτ : ContDiffOn ℝ 2 τ D)
    (heik : ∀ x ∈ D, ‖∇ τ x‖ = 1 / c x) {T : ℝ} (hT : 0 < T)
    {X : ℝ → R³} (hX : ContDiffOn ℝ 1 X (Icc 0 T)) (hXD : MapsTo X (Icc 0 T) D)
    (hray : ∀ t ∈ Icc 0 T, derivWithin X (Icc 0 T) t = c (X t) ^ 2 • ∇ τ (X t))
    (h : ℝ → R³) (hh : ContDiffOn ℝ 1 h (Icc 0 T)) (h₀ : h 0 = 0) (h₁ : h T = 0) :
    let Y (ε t : ℝ) := X t + ε • h t
    (∀ᶠ ε in 𝓝 0, MapsTo (Y ε) (Icc 0 T) D) ∧
      HasDerivAt (fun ε => ∫ t in (0 : ℝ)..T, ‖derivWithin (Y ε) (Icc 0 T) t‖ / c (Y ε t)) 0 0 := by
  intro Y
  let S := Icc 0 T
  let U (t : ℝ) := (X t, derivWithin X S t)
  let W (t : ℝ) := (h t, derivWithin h S t)
  let V (ε t : ℝ) := (U t + ε • W t).2
  have hu := uniqueDiffOn_Icc hT
  have hU : ContinuousOn U S := hX.continuousOn.prodMk (hX.continuousOn_derivWithin hu le_rfl)
  have hW : ContinuousOn W S := hh.continuousOn.prodMk (hh.continuousOn_derivWithin hu le_rfl)
  have hspeed (t : ℝ) (ht : t ∈ S) : ‖(U t).2‖ = c (X t) := by
    change ‖derivWithin X S t‖ = _
    rw [hray t ht, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), heik _ (hXD ht)]
    have := hcpos (X t)
    field_simp
  -- A compact family of initial data gives one neighbourhood for the whole interval.
  have hadm : ∀ᶠ ε : ℝ in 𝓝 0, ∀ t ∈ S, Y ε t ∈ D ∧ V ε t ≠ 0 := by
    let K := (fun t => (U t, W t)) '' S
    have hK : IsCompact K := isCompact_Icc.image_of_continuousOn (hU.prodMk hW)
    have hev := hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun ε z => (z.1 + ε • z.2).1 ∈ D ∧ (z.1 + ε • z.2).2 ≠ 0) (by
        rintro _ ⟨t, ht, rfl⟩
        have hne : (U t).2 ≠ 0 := norm_pos_iff.mp ((hspeed t ht).symm ▸ hcpos (X t))
        have hz : Continuous (fun z : ℝ × (R³ × R³) × (R³ × R³) => z.2.1 + z.1 • z.2.2) := by
          fun_prop
        exact ((hD.preimage hz.fst).inter (isOpen_ne_fun hz.snd continuous_const)).eventually_mem
          (by simpa only [zero_smul, add_zero, mem_inter_iff, mem_preimage, mem_ofPred_eq] using
            And.intro (hXD ht) hne))
    exact hev.mono fun _ hε t ht => hε _ ⟨t, ht, rfl⟩
  refine ⟨hadm.mono fun _ hε _ ht => (hε _ ht).1, ?_⟩
  have hV (ε t : ℝ) (ht : t ∈ S) : HasDerivWithinAt (Y ε) (V ε t) S t :=
    (hX.differentiableOn_one t ht).hasDerivWithinAt.fun_add
      ((hh.differentiableOn_one t ht).hasDerivWithinAt.const_smul ε)
  let F (ε t : ℝ) := ‖V ε t‖ / c (Y ε t)
  let J (ε : ℝ) := ∫ t in (0 : ℝ)..T, F ε t
  have hd : DifferentiableAt ℝ J 0 := travelTime_differentiable hc hcpos hT hU hW
    (hadm.mono fun _ hε t ht => (hε t ht).2)
  have hY (ε : ℝ) : ContinuousOn (Y ε) S := fun t ht => (hV ε t ht).continuousWithinAt
  have hVc (ε : ℝ) : ContinuousOn (V ε) S :=
    (hU.add ((continuousOn_const (c := ε)).smul hW)).snd
  -- The line integral of dτ is fixed by the endpoints.
  let G (ε t : ℝ) := fderiv ℝ τ (Y ε t) (V ε t)
  have hcal (ε : ℝ) (hε : MapsTo (Y ε) S D) :
      IntervalIntegrable (G ε) volume 0 T ∧ (∫ t in (0 : ℝ)..T, G ε t) = τ (X T) - τ (X 0) := by
    have hy := hY ε
    have hv := hVc ε
    have hg : ContinuousOn (G ε) S :=
      ((hτ.continuousOn_fderiv_of_isOpen hD (by norm_num)).comp hy hε).clm_apply hv
    have hi : IntervalIntegrable (G ε) volume 0 T := hg.intervalIntegrable_of_Icc hT.le
    refine ⟨hi, ?_⟩
    have hct : ContinuousOn (τ ∘ Y ε) S := hτ.continuousOn.comp hy hε
    have hder (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt (τ ∘ Y ε) (G ε t) t := by
      have ht' := Ioo_subset_Icc_self ht
      exact ((hτ.contDiffAt (hD.mem_nhds (hε ht'))).differentiableAt (by norm_num)).hasFDerivAt
        |>.comp_hasDerivAt t ((hV ε t ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hct hder hi]
    simp [Y, h₀, h₁]
  have heq : J 0 = τ (X T) - τ (X 0) := by
    rw [← (hcal 0 (by simpa [Y] using hXD)).2]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT.le]
    intro t ht
    have hv : V 0 t = (U t).2 := by simp [V]
    have hy : Y 0 t = X t := by simp [Y]
    unfold F G
    rw [hv, hy, hspeed t ht, ← inner_gradient_left]
    change _ = ⟪∇ τ (X t), derivWithin X S t⟫
    rw [hray t ht, real_inner_smul_right, real_inner_self_eq_norm_sq, heik _ (hXD ht)]
    have := hcpos (X t)
    field_simp
  have hmin : IsLocalMin J 0 := by
    filter_upwards [hadm] with ε hε
    have hy := hY ε
    have hv := hVc ε
    have hf : ContinuousOn (F ε) S := hv.norm.div (hc.continuous.comp_continuousOn hy)
      (fun t _ => (hcpos (Y ε t)).ne')
    obtain ⟨hi, hval⟩ := hcal ε fun t ht => (hε t ht).1
    rw [heq, ← hval]
    apply intervalIntegral.integral_mono_on hT.le hi (hf.intervalIntegrable_of_Icc hT.le)
    intro t ht
    unfold G F
    rw [← inner_gradient_left]
    refine (real_inner_le_norm _ _).trans_eq ?_
    rw [heik _ (hε t ht).1]
    ring
  have hstat := hd.hasDerivAt
  rw [hmin.hasDerivAt_eq_zero hstat] at hstat
  apply hstat.congr_of_eventuallyEq
  filter_upwards with ε
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hT.le]
  intro t ht
  change ‖derivWithin (Y ε) S t‖ / c (Y ε t) = ‖V ε t‖ / c (Y ε t)
  rw [(hV ε t ht).derivWithin (hu t ht)]

end Optics
