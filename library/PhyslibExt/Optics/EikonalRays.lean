/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PhyslibExt.Optics.RayTravelTime

/-!
# Fermat's principle for eikonal rays

A ray of a smooth travel-time branch has stationary travel time under fixed-endpoint variations.

## i. Overview

In a stationary isotropic medium let `c` be the positive propagation speed. On an open region
the eikonal equation gives the travel-time gradient length `1 / c`. Along any path there,
the rate of change of travel time is bounded by the path speed divided by `c`. A ray with
velocity `c² ∇τ` attains the bound. Compactness keeps small variations in the region, so the
travel-time integral has a local minimum at zero variation.

## ii. Key results

* `eikonal_ray_stationary` proves that the first variation
  of the travel-time integral vanishes.

## iii. Table of contents

* A. Comparing travel times on one branch
* B. Fixed-endpoint variations

## iv. References

* [L. Demanet, *Topics in Applied Mathematics: Waves and Imaging*
  (Chapter 2, §§2.1–2.2, pp. 43–49)][demanet2015waves2] gives the physical model.
-/

namespace PhyslibExt.Optics.EikonalRays

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-! ## A. Comparing travel times on one branch -/

/-- The travel time bounds the endpoint increment of the phase from above.
A path with ray velocity also satisfies the reverse bound. -/
private lemma travel_time_bounds {T : ℝ} (hT : 0 < T) {c : E → ℝ} (hc : Continuous c)
    (hcpos : ∀ x, 0 < c x) {D : Set E} {τ : E → ℝ} {g : E → E}
    (hτ : ∀ x ∈ D, HasGradientAt τ (g x) x) (heik : ∀ x ∈ D, ‖g x‖ = 1 / c x)
    {Y V : ℝ → E} (hY : ContinuousOn Y (Icc 0 T)) (hV : ContinuousOn V (Icc 0 T))
    (hdY : ∀ t ∈ Ioo 0 T, HasDerivAt Y (V t) t) (hYD : ∀ t ∈ Icc 0 T, Y t ∈ D) :
    τ (Y T) - τ (Y 0) ≤ (∫ t in (0 : ℝ)..T, ‖V t‖ / c (Y t)) ∧
      ((∀ t ∈ Icc 0 T, V t = c (Y t) ^ 2 • g (Y t)) →
        (∫ t in (0 : ℝ)..T, ‖V t‖ / c (Y t)) ≤ τ (Y T) - τ (Y 0)) := by
  have hcont := (HasGradientAt.continuousOn hτ).comp hY (show MapsTo Y (Icc 0 T) D from hYD)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivWithinAt (τ ∘ Y) ⟪g (Y t), V t⟫ (Ioi t) t := by
    have hgrad := hτ _ (hYD t (Ioo_subset_Icc_self ht))
    exact (hgrad.hasFDerivAt.comp_hasDerivAt t (hdY t ht)).hasDerivWithinAt
  have hint : IntegrableOn (fun t => ‖V t‖ / c (Y t)) (Icc 0 T) :=
    (hV.norm.div (hc.comp_continuousOn hY) fun _ _ => (hcpos _).ne').integrableOn_Icc
  constructor
  · refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hT.le hcont hd hint ?_
    intro t ht
    calc
      ⟪g (Y t), V t⟫ ≤ ‖g (Y t)‖ * ‖V t‖ := real_inner_le_norm _ _
      _ = ‖V t‖ / c (Y t) := by
        rw [heik _ (hYD t (Ioo_subset_Icc_self ht)), one_div, inv_mul_eq_div]
  · intro hray
    refine intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hT.le hcont hd hint ?_
    intro t ht
    have hmem := Ioo_subset_Icc_self ht
    apply le_of_eq
    rw [hray t hmem, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (sq_nonneg _), heik _ (hYD t hmem), one_div, div_eq_mul_inv,
      mul_assoc, sq (c (Y t))⁻¹]

/-! ## B. Fixed-endpoint variations -/

/-- The whole varied path stays on the same branch for sufficiently small parameters. -/
private lemma eventually_maps_inside {T : ℝ} {D : Set E} (hD : IsOpen D)
    {X h : ℝ → E} (hX : ContinuousOn X (Icc 0 T)) (hh : ContinuousOn h (Icc 0 T))
    (hXD : ∀ t ∈ Icc 0 T, X t ∈ D) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ t ∈ Icc 0 T, X t + ε • h t ∈ D := by
  have hcont : Continuous (fun p : ℝ × Icc 0 T => X p.2 + p.1 • h p.2) :=
    ((continuousOn_iff_continuous_domRestrict.mp hX).comp continuous_snd).add
      (continuous_fst.smul ((continuousOn_iff_continuous_domRestrict.mp hh).comp continuous_snd))
  suffices ∀ᶠ ε : ℝ in 𝓝 0, ∀ t ∈ (univ : Set (Icc 0 T)), X t + ε • h t ∈ D from
    this.mono fun _ he t ht => he ⟨t, ht⟩ (mem_univ _)
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro t _
  exact hcont.continuousAt.eventually (hD.eventually_mem (by simpa using hXD _ t.property))

/-- **Fermat's principle for eikonal rays.** Let `c` be a positive, time-independent speed
of class `C¹` in three-dimensional Euclidean space. Suppose a travel-time function `τ` has
gradient `g` of norm `1 / c` on an open region `D`. A ray `X` in `D` with velocity
`v = c(X)² g(X)` on `[0,T]`, `T > 0`, has zero first variation of travel time under
every fixed-endpoint variation `X + ε h` with `h(0) = h(T) = 0`.

The paths `X` and `h` are continuous on the closed interval. Their derivatives on the
interior extend to continuous velocities `v` and `w` on that interval. In particular, the
result applies to a smooth speed and a `C²` travel-time branch. The proof compares the
integral with the change in `τ` on this one branch.

Source: [L. Demanet, *Topics in Applied Mathematics: Waves and Imaging*
(Chapter 2, §2.1, (2.3), p. 44, §2.2, (2.7), p. 47 and the action integral on
p. 49)][demanet2015waves2] for the eikonal equation, ray law and fixed-endpoint functional. -/
public theorem eikonal_ray_stationary {T : ℝ} (hT : 0 < T)
    {c : E → ℝ} (hc : ContDiff ℝ 1 c) (hcpos : ∀ x, 0 < c x)
    {D : Set E} (hD : IsOpen D) {τ : E → ℝ} {g : E → E}
    (hτ : ∀ x ∈ D, HasGradientAt τ (g x) x)
    (heik : ∀ x ∈ D, ‖g x‖ = 1 / c x)
    {X v h w : ℝ → E}
    (hX : ContinuousOn X (Set.Icc 0 T)) (hv : ContinuousOn v (Set.Icc 0 T))
    (hdX : ∀ t ∈ Set.Ioo 0 T, HasDerivAt X (v t) t)
    (hXD : ∀ t ∈ Set.Icc 0 T, X t ∈ D)
    (hray : ∀ t ∈ Set.Icc 0 T, v t = c (X t) ^ 2 • g (X t))
    (hh : ContinuousOn h (Set.Icc 0 T)) (hw : ContinuousOn w (Set.Icc 0 T))
    (hdh : ∀ t ∈ Set.Ioo 0 T, HasDerivAt h (w t) t)
    (h0 : h 0 = 0) (hend : h T = 0) :
    HasDerivAt (fun ε : ℝ => ∫ t in (0 : ℝ)..T, ‖v t + ε • w t‖ / c (X t + ε • h t)) 0 0 := by
  have hvne (t : ℝ) (ht : t ∈ Icc 0 T) : v t ≠ 0 := by
    have hg : g (X t) ≠ 0 := by
      rw [← norm_pos_iff, heik _ (hXD t ht)]
      exact one_div_pos.mpr (hcpos _)
    rw [hray t ht]
    exact smul_ne_zero (pow_ne_zero _ (hcpos _).ne') hg
  let time (ε : ℝ) := ∫ t in (0 : ℝ)..T, ‖v t + ε • w t‖ / c (X t + ε • h t)
  have hmin : IsLocalMin time 0 := by
    apply (eventually_maps_inside hD hX hh hXD).mono
    intro ε hε
    refine le_trans (b := τ (X T) - τ (X 0)) ?_ ?_
    · simpa [time] using (travel_time_bounds hT hc.continuous hcpos hτ heik hX hv hdX hXD).2 hray
    · have hd (t : ℝ) (ht : t ∈ Ioo 0 T) :
          HasDerivAt (fun s => X s + ε • h s) (v t + ε • w t) t :=
        (hdX t ht).add ((hdh t ht).const_smul ε)
      have hcmp := travel_time_bounds hT hc.continuous hcpos hτ heik
        (Y := fun t => X t + ε • h t) (V := fun t => v t + ε • w t)
        (hX.add ((continuousOn_const (c := ε)).smul hh))
        (hv.add ((continuousOn_const (c := ε)).smul hw)) hd hε
      simpa [h0, hend, time] using hcmp.1
  have hdiff : DifferentiableAt ℝ time 0 :=
    differentiableAt_travel_time hT hc hcpos hX hv hh hw hvne
  have hd := hdiff.hasDerivAt
  rw [hmin.deriv_eq_zero] at hd
  exact hd

end PhyslibExt.Optics.EikonalRays
