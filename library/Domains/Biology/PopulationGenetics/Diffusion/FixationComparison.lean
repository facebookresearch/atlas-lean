/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.GeneralDiffusion
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Defs
import Mathlib.Analysis.Convex.Deriv

open Set

/-!
# Fixation comparison with neutrality

Target module: `Domains.Biology.PopulationGenetics.Diffusion.FixationComparison`.

This module compares the analytic fixation ratio `S p / S 1` of a regular
diffusion on `(0, 1)` with the neutral diagonal `p`, according to the sign of
the drift-to-variance ratio `b / a` at fixed variance `a`.

The scale density `ψ` satisfies `ψ' x = -(2 * b x / a x) * ψ x` on `(0, 1)`
with `ψ > 0`. A nonnegative ratio makes `ψ` antitone, hence the scale function
`S` concave, so the Dirichlet ratio lies on or above the diagonal; a
nonpositive ratio reverses the comparison. Neutrality (`b = 0`) gives `ψ = 1`
and ratio `p` for every variance function `a`, so this is a genuine comparison
with neutrality at fixed `a`. For frequency-dependent selection with
Wright-Fisher variance, the sign of `b / a` is the sign of the local selection
pressure.

`fixationProb` is the analytic Dirichlet ratio `S p / S 1`. It is a hitting
probability only under Feller boundary accessibility, which regular diffusion
does not imply, so no process-level claim is made here. Only weak inequalities
are stated.

References: Karlin and Taylor (1981), Chapter 15; Ewens (2004), Chapter 4.
-/

@[expose] public section
namespace MathlibExt.Biology.PopulationGenetics.Diffusion

/-- Scale density is antitone when the drift-to-variance ratio is nonnegative.

Mathematics: `ψ' x = -(2 * b x / a x) * ψ x` on `(0, 1)` with `ψ > 0`, so a
nonnegative pointwise ratio gives a nonpositive derivative and `ψ` is antitone
on the closed interval by continuity.
Conventions: `b / a` is the pointwise drift-to-variance ratio and `h` is the
regular-diffusion hypothesis on `(0, 1)`.
Not claimed: strict antitonicity, or any process-level hitting probability.
See Karlin and Taylor (1981), Chapter 15, and Ewens (2004), Chapter 4. -/
theorem scaleDensity_antitoneOn_of_nonneg (b a : ℝ → ℝ)
    (h : IsRegularDiffusion b a)
    (hdrift : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ b x / a x) :
    AntitoneOn (scaleDensity b a) (Icc 0 1) := by
  have hI : interior (Icc (0 : ℝ) 1) = Ioo 0 1 := interior_Icc
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    h.continuousOn_scaleDensity
    (f' := fun x => -(2 * b x / a x) * scaleDensity b a x) ?_ ?_
  · intro x hx
    rw [hI] at hx
    exact (h.hasDerivAt_scaleDensity hx).hasDerivWithinAt
  · intro x hx
    rw [hI] at hx
    have hr : 0 ≤ 2 * b x / a x := by
      rw [mul_div_assoc]
      exact mul_nonneg (by norm_num) (hdrift x hx)
    have hψ : 0 ≤ scaleDensity b a x := (scaleDensity_pos b a x).le
    have hnn : 0 ≤ (2 * b x / a x) * scaleDensity b a x :=
      mul_nonneg hr hψ
    calc -(2 * b x / a x) * scaleDensity b a x
        = -((2 * b x / a x) * scaleDensity b a x) := neg_mul _ _
      _ ≤ 0 := neg_nonpos.mpr hnn

/-- Scale density is monotone when the drift-to-variance ratio is nonpositive.

Mathematics: `ψ' x = -(2 * b x / a x) * ψ x` on `(0, 1)` with `ψ > 0`, so a
nonpositive pointwise ratio gives a nonnegative derivative and `ψ` is monotone
on the closed interval by continuity.
Conventions: `b / a` is the pointwise drift-to-variance ratio and `h` is the
regular-diffusion hypothesis on `(0, 1)`.
Not claimed: strict monotonicity, or any process-level hitting probability.
See Karlin and Taylor (1981), Chapter 15, and Ewens (2004), Chapter 4. -/
theorem scaleDensity_monotoneOn_of_nonpos (b a : ℝ → ℝ)
    (h : IsRegularDiffusion b a)
    (hdrift : ∀ x ∈ Ioo (0 : ℝ) 1, b x / a x ≤ 0) :
    MonotoneOn (scaleDensity b a) (Icc 0 1) := by
  have hI : interior (Icc (0 : ℝ) 1) = Ioo 0 1 := interior_Icc
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    h.continuousOn_scaleDensity
    (f' := fun x => -(2 * b x / a x) * scaleDensity b a x) ?_ ?_
  · intro x hx
    rw [hI] at hx
    exact (h.hasDerivAt_scaleDensity hx).hasDerivWithinAt
  · intro x hx
    rw [hI] at hx
    have hr : 2 * b x / a x ≤ 0 := by
      rw [mul_div_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hdrift x hx)
    have hψ : 0 ≤ scaleDensity b a x := (scaleDensity_pos b a x).le
    have hnp : (2 * b x / a x) * scaleDensity b a x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hr hψ
    calc 0 ≤ -((2 * b x / a x) * scaleDensity b a x) :=
          neg_nonneg.mpr hnp
      _ = -(2 * b x / a x) * scaleDensity b a x := (neg_mul _ _).symm

/-- For a regular diffusion, the scale function is differentiable on the interior
of `[0, 1]`, and its derivative there equals the scale density. -/
private theorem differentiableOn_scaleFunction_and_eqOn_deriv {b a : ℝ → ℝ}
    (h : IsRegularDiffusion b a) :
    DifferentiableOn ℝ (scaleFunction b a) (interior (Icc 0 1)) ∧
      EqOn (deriv (scaleFunction b a)) (scaleDensity b a) (interior (Icc 0 1)) := by
  rw [interior_Icc]
  exact ⟨fun x hx => (h.hasDerivAt_scaleFunction hx).differentiableAt.differentiableWithinAt,
    fun x hx => (h.hasDerivAt_scaleFunction hx).deriv⟩

/-- The analytic fixation ratio lies on or above the neutral diagonal when the
drift-to-variance ratio is nonnegative.

Mathematics: an antitone scale density makes the scale function `S` concave
with `S 0 = 0`, so the Dirichlet ratio `S p / S 1` dominates `p` on `[0, 1]`.
Conventions: comparison with neutrality at fixed variance `a`; neutral drift
`b = 0` gives ratio exactly `p`.
Not claimed: strict inequality, or any process-level hitting probability
(which needs Feller boundary accessibility).
See Karlin and Taylor (1981), Chapter 15, and Ewens (2004), Chapter 4. -/
theorem le_fixationProb_of_nonneg (b a : ℝ → ℝ) (p : ℝ)
    (h : IsRegularDiffusion b a)
    (hdrift : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ b x / a x)
    (hp : p ∈ Icc (0 : ℝ) 1) :
    p ≤ fixationProb b a p := by
  have hanti := scaleDensity_antitoneOn_of_nonneg b a h hdrift
  obtain ⟨hdiff, hderiv⟩ := differentiableOn_scaleFunction_and_eqOn_deriv h
  have hconc : ConcaveOn ℝ (Icc 0 1) (scaleFunction b a) :=
    AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1) h.continuousOn_scaleFunction hdiff
      ((hanti.mono interior_subset).congr hderiv.symm)
  show p ≤ scaleFunction b a p / scaleFunction b a 1
  rw [le_div_iff₀ h.scaleFunction_one_pos]
  have hchord := hconc.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (sub_nonneg.2 hp.2) hp.1 (sub_add_cancel 1 p)
  simpa [scaleFunction_zero] using hchord

/-- The analytic fixation ratio lies on or below the neutral diagonal when the
drift-to-variance ratio is nonpositive.

Mathematics: a monotone scale density makes the scale function `S` convex with
`S 0 = 0`, so the Dirichlet ratio `S p / S 1` is dominated by `p` on `[0, 1]`.
Conventions: comparison with neutrality at fixed variance `a`; neutral drift
`b = 0` gives ratio exactly `p`.
Not claimed: strict inequality, or any process-level hitting probability
(which needs Feller boundary accessibility).
See Karlin and Taylor (1981), Chapter 15, and Ewens (2004), Chapter 4. -/
theorem fixationProb_le_of_nonpos (b a : ℝ → ℝ) (p : ℝ)
    (h : IsRegularDiffusion b a)
    (hdrift : ∀ x ∈ Ioo (0 : ℝ) 1, b x / a x ≤ 0)
    (hp : p ∈ Icc (0 : ℝ) 1) :
    fixationProb b a p ≤ p := by
  have hmono := scaleDensity_monotoneOn_of_nonpos b a h hdrift
  obtain ⟨hdiff, hderiv⟩ := differentiableOn_scaleFunction_and_eqOn_deriv h
  have hconv : ConvexOn ℝ (Icc 0 1) (scaleFunction b a) :=
    MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) h.continuousOn_scaleFunction hdiff
      ((hmono.mono interior_subset).congr hderiv.symm)
  show scaleFunction b a p / scaleFunction b a 1 ≤ p
  rw [div_le_iff₀ h.scaleFunction_one_pos]
  have hchord := hconv.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (sub_nonneg.2 hp.2) hp.1 (sub_add_cancel 1 p)
  simpa [scaleFunction_zero] using hchord

end MathlibExt.Biology.PopulationGenetics.Diffusion
