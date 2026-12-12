/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.KermackMcKendrickDoseThreshold
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The final size curve of an epidemic with distributed dose resistance

In the Kermack–McKendrick epidemic with dose-threshold resistance
(`Domains.Biology.Epidemiology.KermackMcKendrickDoseThreshold`), take the resistance
distributed with a continuous density `σ` on `[0, ∞)` of total mass `1`, and let `R` be the
basic reproduction number without resistance. With `f y = 1 - exp (-y)` the cumulative
incidence response, the final cumulative force of infection `z` and that of the initial
infectives `x` are linked by

`z = F z + x`,  `F y = R * ∫_0^y σ m * f (y - m) dm`.

The page's four clauses describe the curve `x ↦ z`: its quadratic behaviour at small initial
dose, the smooth branch where `F' < 1`, the jump where `F'` exceeds `1` somewhere, and its
convexity and concavity.

## Main definitions

* `forceResponse R σ y`: the function `F` above.
* `forceResponseDeriv R σ y`: the expression `R * ∫_0^y σ m * exp (m - y) dm`, which the
  source computes as `F' y`.
* `IsFinalSize R σ x z`: the final-size relation `z = F z + x` for a nonnegative pair.
* `IsFinalSizeCurve R σ z`: a function `x ↦ z x` on `[0, ∞)` giving the least solution of the
  relation at every initial dose, which is the source's final size.

## Main results

* `forceResponse_zero`, `forceResponseDeriv_zero`: `F 0 = 0` and `F' 0 = 0`.
* `forceResponse_nonneg`, `forceResponseDeriv_nonneg`: both are nonnegative for a
  nonnegative density and `R ≥ 0`.
* `isFinalSize_zero_zero`: the relation holds at `x = z = 0`.
* `excess`, `isFinalSize_iff_excess`: for `x, z ≥ 0`, the point `z` is a final size at
  initial dose `x` exactly when the excess `E z = z - F z` equals `x`.
* `forceResponse_eq_split`: `F y = R (∫_0^y σ - e^{-y} ∫_0^y σ(m) e^m)`.
* `hasDerivWithinAt_forceResponse`: `F` is differentiable from the right on `[0, ∞)` with
  derivative `forceResponseDeriv`.

The four clauses of the page are stated in
`WantedExt.Biology.Epidemiology.FinalSizeDistributedResistanceWanted`.

## References

* Joan Ponce and Horst R. Thieme, "A Kermack–McKendrick type epidemic model with double
  threshold phenomenon (and a possible application to Covid-19)", *Journal of Mathematical
  Biology* 92 (2026), 33, <https://doi.org/10.1007/s00285-026-02348-8>; numbering as in
  arXiv:2409.17278, Section 6 (the final size curve with distributed resistance; the
  existence and uniqueness of the minimal final size are Theorem 5.1 and the paragraph after
  it).
-/

open MeasureTheory Set Filter
open scoped Topology

open WantedExt.Biology.KermackMcKendrickDoseThresholdWanted (doseResponse
  IsDistributedResistance)

@[expose] public section

namespace Domains.Biology.Epidemiology.FinalSizeDistributedResistance

/-- **The force response** `F y = R ∫_0^y σ(m) f(y - m) dm`, the convolution of the
resistance density with the dose response, scaled by the basic reproduction number without
resistance.

Source: J. Ponce and H. R. Thieme, *J. Math. Biol.* 92 (2026), 33, Section 6, Lemma 6.1 and
(6.1)–(6.6) (numbering as in arXiv:2409.17278). -/
noncomputable def forceResponse (R : ℝ) (σ : ℝ → ℝ) (y : ℝ) : ℝ :=
  R * ∫ m in (0 : ℝ)..y, σ m * doseResponse (y - m)

/-- **The derivative of the force response**, `R ∫_0^y σ(m) exp(m - y) dm`, as the source
computes it.

Source: J. Ponce and H. R. Thieme, *J. Math. Biol.* 92 (2026), 33, Section 6, Lemma 6.1
(numbering as in arXiv:2409.17278). -/
noncomputable def forceResponseDeriv (R : ℝ) (σ : ℝ → ℝ) (y : ℝ) : ℝ :=
  R * ∫ m in (0 : ℝ)..y, σ m * Real.exp (m - y)

/-- **The final-size relation** `z = F z + x` between the final cumulative force of
infection `z` and that of the initial infectives `x`, both nonnegative.

Source: J. Ponce and H. R. Thieme, *J. Math. Biol.* 92 (2026), 33, Section 6 (numbering as in
arXiv:2409.17278). -/
def IsFinalSize (R : ℝ) (σ : ℝ → ℝ) (x z : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ z ∧ z = forceResponse R σ z + x

/-- **A final-size curve**: a function assigning to every nonnegative initial dose the
**least** final cumulative force of infection solving the relation, which is the source's
final size.

Source: J. Ponce and H. R. Thieme, *J. Math. Biol.* 92 (2026), 33, Section 6 (numbering as in
arXiv:2409.17278). -/
def IsFinalSizeCurve (R : ℝ) (σ : ℝ → ℝ) (z : ℝ → ℝ) : Prop :=
  ∀ x ∈ Ici (0 : ℝ), IsFinalSize R σ x (z x) ∧
    ∀ w : ℝ, IsFinalSize R σ x w → z x ≤ w

/-- **The force response vanishes at the origin.** -/
@[simp] theorem forceResponse_zero (R : ℝ) (σ : ℝ → ℝ) : forceResponse R σ 0 = 0 := by
  simp [forceResponse]

/-- **Its derivative vanishes at the origin**, the source's `F'(0) = 0`. -/
@[simp] theorem forceResponseDeriv_zero (R : ℝ) (σ : ℝ → ℝ) :
    forceResponseDeriv R σ 0 = 0 := by
  simp [forceResponseDeriv]

/-- **Both vanish at the origin**, where the integral is empty. -/
theorem forceResponse_forceResponseDeriv_zero (R : ℝ) (σ : ℝ → ℝ) :
    forceResponse R σ 0 = 0 ∧ forceResponseDeriv R σ 0 = 0 :=
  ⟨forceResponse_zero R σ, forceResponseDeriv_zero R σ⟩

/-- **The dose response is nonnegative** on the nonnegative half-line. -/
theorem doseResponse_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ doseResponse y := by
  have : Real.exp (-y) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  simpa [doseResponse] using this

/-- **The force response is nonnegative** for a nonnegative reproduction number, a
nonnegative density and a nonnegative argument. -/
theorem forceResponse_nonneg {R y : ℝ} {σ : ℝ → ℝ} (hR : 0 ≤ R) (hy : 0 ≤ y)
    (hσ : ∀ m ∈ Icc (0 : ℝ) y, 0 ≤ σ m) : 0 ≤ forceResponse R σ y := by
  refine mul_nonneg hR (intervalIntegral.integral_nonneg hy fun m hm => ?_)
  exact mul_nonneg (hσ m hm) (doseResponse_nonneg (by linarith [hm.2]))

/-- **The derivative expression is nonnegative** under the same hypotheses. -/
theorem forceResponseDeriv_nonneg {R y : ℝ} {σ : ℝ → ℝ} (hR : 0 ≤ R) (hy : 0 ≤ y)
    (hσ : ∀ m ∈ Icc (0 : ℝ) y, 0 ≤ σ m) : 0 ≤ forceResponseDeriv R σ y := by
  refine mul_nonneg hR (intervalIntegral.integral_nonneg hy fun m hm => ?_)
  exact mul_nonneg (hσ m hm) (Real.exp_nonneg _)

/-- **The relation holds at the origin**: no initial dose, no epidemic. -/
theorem isFinalSize_zero_zero (R : ℝ) (σ : ℝ → ℝ) : IsFinalSize R σ 0 0 :=
  ⟨le_refl 0, le_refl 0, by simp⟩

/-- **The excess function** `E z = z - F z`, whose nonnegative solutions of `E z = x` give
final sizes for `x ≥ 0`. The source’s existence and uniqueness of the minimal final size
rest on it being continuous with
`E 0 = 0` and `E z ≥ z - R`.

Source: J. Ponce and H. R. Thieme, *J. Math. Biol.* 92 (2026), 33, Section 5, Theorem 5.1 and
the paragraph after it (numbering as in arXiv:2409.17278). -/
noncomputable def excess (R : ℝ) (σ : ℝ → ℝ) (z : ℝ) : ℝ := z - forceResponse R σ z

/-- **The excess vanishes at the origin.** -/
@[simp] theorem excess_zero (R : ℝ) (σ : ℝ → ℝ) : excess R σ 0 = 0 := by
  rw [excess, forceResponse_zero]; ring

/-- **For `x, z ≥ 0`, `z` is a final size at `x` exactly when the excess there equals `x`.** -/
theorem isFinalSize_iff_excess {R x z : ℝ} {σ : ℝ → ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    IsFinalSize R σ x z ↔ excess R σ z = x := by
  constructor
  · rintro ⟨-, -, hrel⟩
    rw [excess]; linarith
  · intro h
    exact ⟨hx, hz, by rw [excess] at h; linarith⟩


/-- **The split of the force response.** Because `f(y - m) = 1 - e^{m - y}`,
`F y = R (∫_0^y σ - e^{-y} ∫_0^y σ(m) e^m dm)`.

Source: J. Ponce and H. R. Thieme, *J. Math. Biol.* 92 (2026), 33, Section 6, Lemma 6.1
(numbering as in arXiv:2409.17278); the rearrangement is done here. -/
theorem forceResponse_eq_split {R y : ℝ} {σ : ℝ → ℝ} (hσc : ContinuousOn σ (Ici 0))
    (hy : 0 ≤ y) :
    forceResponse R σ y =
      R * ((∫ m in (0 : ℝ)..y, σ m) -
        Real.exp (-y) * ∫ m in (0 : ℝ)..y, σ m * Real.exp m) := by
  have hsub : Icc (0 : ℝ) y ⊆ Ici 0 := fun m hm => hm.1
  have hσI : IntervalIntegrable σ volume 0 y :=
    (hσc.mono hsub).intervalIntegrable_of_Icc hy
  have hconstI :
      IntervalIntegrable (fun m => Real.exp (-y) * (σ m * Real.exp m)) volume 0 y :=
    (((hσc.mono hsub).mul Real.continuous_exp.continuousOn).intervalIntegrable_of_Icc
      hy).const_mul _
  have hpt : ∀ m, σ m * doseResponse (y - m) =
      σ m - Real.exp (-y) * (σ m * Real.exp m) := by
    intro m
    rw [doseResponse]
    have : Real.exp (-(y - m)) = Real.exp m * Real.exp (-y) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; ring
  rw [forceResponse, intervalIntegral.integral_congr (fun m _ => hpt m),
    intervalIntegral.integral_sub hσI hconstI, intervalIntegral.integral_const_mul]

/-- **For continuous `σ` on the nonnegative half-line, the force response is right
differentiable there**, with right derivative `forceResponseDeriv`.

Source: J. Ponce and H. R. Thieme, *J. Math. Biol.* 92 (2026), 33, Section 6, Lemma 6.1 with
(6.1)–(6.6) (numbering as in arXiv:2409.17278); `F'` is derived here. -/
theorem hasDerivWithinAt_forceResponse {R y : ℝ} {σ : ℝ → ℝ} (hσc : ContinuousOn σ (Ici 0))
    (hy : 0 ≤ y) :
    HasDerivWithinAt (forceResponse R σ) (forceResponseDeriv R σ y) (Ici y) y := by
  have hIci : Ici y ⊆ Ici (0 : ℝ) := fun m hm => le_trans hy hm
  have hsub : Icc (0 : ℝ) y ⊆ Ici 0 := fun m hm => hm.1
  have hσI : IntervalIntegrable σ volume 0 y :=
    (hσc.mono hsub).intervalIntegrable_of_Icc hy
  have hσexpI : IntervalIntegrable (fun m => σ m * Real.exp m) volume 0 y :=
    ((hσc.mono hsub).mul Real.continuous_exp.continuousOn).intervalIntegrable_of_Icc hy
  have hcwIoi : ContinuousWithinAt σ (Ioi y) y :=
    ((hσc.mono hIci) y (le_refl y)).mono Ioi_subset_Ici_self
  have hcwexpIoi : ContinuousWithinAt (fun m => σ m * Real.exp m) (Ioi y) y :=
    (((hσc.mono hIci) y (le_refl y)).mul Real.continuous_exp.continuousWithinAt).mono
      Ioi_subset_Ici_self
  have hmemIci : Ici y ∈ nhdsWithin y (Ioi y) :=
    Filter.mem_of_superset self_mem_nhdsWithin Ioi_subset_Ici_self
  have hmeas : StronglyMeasurableAtFilter σ (nhdsWithin y (Ioi y)) :=
    ⟨Ici y, hmemIci, (hσc.mono hIci).aestronglyMeasurable measurableSet_Ici⟩
  have hmeasexp : StronglyMeasurableAtFilter (fun m => σ m * Real.exp m)
      (nhdsWithin y (Ioi y)) :=
    ⟨Ici y, hmemIci,
      ((hσc.mono hIci).mul Real.continuous_exp.continuousOn).aestronglyMeasurable
        measurableSet_Ici⟩
  have hG : HasDerivWithinAt (fun u => ∫ m in (0 : ℝ)..u, σ m) (σ y) (Ici y) y :=
    intervalIntegral.integral_hasDerivWithinAt_right hσI hmeas hcwIoi
  have hH : HasDerivWithinAt (fun u => ∫ m in (0 : ℝ)..u, σ m * Real.exp m)
      (σ y * Real.exp y) (Ici y) y := by
    simpa using
      intervalIntegral.integral_hasDerivWithinAt_right hσexpI hmeasexp hcwexpIoi
  have hexp : HasDerivWithinAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-y)) (Ici y) y := by
    have h1 : HasDerivWithinAt (fun u : ℝ => -u) (-1) (Ici y) y :=
      (hasDerivWithinAt_id y (Ici y)).neg
    have := (Real.hasDerivAt_exp (-y)).comp_hasDerivWithinAt y h1
    simpa only [Function.comp_def, mul_neg_one] using this
  have hprod : HasDerivWithinAt
      (fun u => Real.exp (-u) * ∫ m in (0 : ℝ)..u, σ m * Real.exp m)
      (-Real.exp (-y) * (∫ m in (0 : ℝ)..y, σ m * Real.exp m) +
        Real.exp (-y) * (σ y * Real.exp y)) (Ici y) y :=
    hexp.mul hH
  have hcomb : HasDerivWithinAt (forceResponse R σ)
      (R * (σ y - (-Real.exp (-y) * (∫ m in (0 : ℝ)..y, σ m * Real.exp m) +
        Real.exp (-y) * (σ y * Real.exp y)))) (Ici y) y := by
    have hsplit : (fun u => forceResponse R σ u) =ᶠ[nhdsWithin y (Ici y)]
        fun u => R * ((∫ m in (0 : ℝ)..u, σ m) -
          Real.exp (-u) * ∫ m in (0 : ℝ)..u, σ m * Real.exp m) := by
      filter_upwards [self_mem_nhdsWithin] with u hu using
        forceResponse_eq_split hσc (le_trans hy hu)
    refine HasDerivWithinAt.congr_of_eventuallyEq ((hG.sub hprod).const_mul R) hsplit
      (forceResponse_eq_split hσc hy)
  have hval : R * (σ y - (-Real.exp (-y) * (∫ m in (0 : ℝ)..y, σ m * Real.exp m) +
      Real.exp (-y) * (σ y * Real.exp y))) = forceResponseDeriv R σ y := by
    rw [forceResponseDeriv]
    have hpull : (∫ m in (0 : ℝ)..y, σ m * Real.exp (m - y)) =
        Real.exp (-y) * ∫ m in (0 : ℝ)..y, σ m * Real.exp m := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro m _
      simp only
      have he : Real.exp (m - y) = Real.exp m * Real.exp (-y) := by
        rw [← Real.exp_add]; ring_nf
      rw [he]; ring
    rw [hpull]
    have hee : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    linear_combination (-(R * σ y)) * hee
  rw [← hval]
  exact hcomb

end Domains.Biology.Epidemiology.FinalSizeDistributedResistance
