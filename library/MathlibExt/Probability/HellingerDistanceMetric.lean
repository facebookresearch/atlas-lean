/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.HellingerDistance
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Hellinger distance is a metric on finite measures

`MathlibExt.Probability.HellingerDistance` defines the Hellinger distance `hellingerDist` and
proves that it is nonnegative, symmetric and zero from a measure to itself. This file proves the
two remaining metric axioms on finite measures (`hellingerDist_triangle_and_eq_of_eq_zero`): the
triangle inequality, and that distance zero forces equality.

## Implementation notes

For finite measures `μ`, `ν` and `ρ`, all three have densities against the finite measure
`ζ = μ + ν + ρ`, and `hellingerDist_withDensity` writes each distance as `1/√2` times the `L²(ζ)`
distance of the square roots of the densities. These square roots lie in `L²(ζ)`, as their squares
integrate to the finite total masses. The triangle inequality is then that of the norm of
`L²(ζ)`, and distance zero makes the square roots, hence the densities, equal `ζ`-almost
everywhere.
-/

@[expose] public section

namespace MathlibExt.Probability.HellingerDistance

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

-- For finite measures with densities against a finite measure `ζ`, the Hellinger distance is
-- computed from the densities against `ζ`.
private theorem hellingerDist_eq_rnDeriv {ζ μ ν : Measure Ω} [IsFiniteMeasure ζ]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ ≪ ζ) (hν : ν ≪ ζ) :
    hellingerDist μ ν = √((1 / 2 : ℝ) *
      ∫ x, (√((μ.rnDeriv ζ x).toReal) - √((ν.rnDeriv ζ x).toReal)) ^ 2 ∂ζ) := by
  have h := hellingerDist_withDensity (Measure.measurable_rnDeriv μ ζ)
    (Measure.measurable_rnDeriv ν ζ) (Measure.rnDeriv_ne_top μ ζ) (Measure.rnDeriv_ne_top ν ζ)
  rwa [Measure.withDensity_rnDeriv_eq μ ζ hμ, Measure.withDensity_rnDeriv_eq ν ζ hν] at h

-- The square root of the density of a finite measure against `ζ` lies in `L²(ζ)`.
private theorem memLp_sqrt_rnDeriv (μ ζ : Measure Ω) [IsFiniteMeasure μ] :
    MemLp (fun x => √((μ.rnDeriv ζ x).toReal)) 2 ζ := by
  refine (memLp_two_iff_integrable_sq
    (Measure.measurable_rnDeriv μ ζ).ennreal_toReal.sqrt.aestronglyMeasurable).2 ?_
  simpa only [Real.sq_sqrt ENNReal.toReal_nonneg] using Measure.integrable_toReal_rnDeriv

-- The square of the `L²` norm of a square-integrable real function is the integral of its square.
private theorem sq_norm_toLp {ζ : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 ζ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂ζ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- **Triangle inequality and definiteness of the Hellinger distance.** Let $\mu$, $\nu$ and
$\rho$ be finite measures on a measurable space, and let
$$d(\mu, \nu) = \Big(\frac12 \int \Big(\sqrt{\tfrac{d\mu}{d\zeta}} -
  \sqrt{\tfrac{d\nu}{d\zeta}}\Big)^2 \, d\zeta\Big)^{1/2}, \qquad \zeta = \mu + \nu,$$
be the Hellinger distance. Then:

1. $d(\mu, \rho) \le d(\mu, \nu) + d(\nu, \rho)$;
2. if $d(\mu, \nu) = 0$, then $\mu = \nu$.

Source: derived here. -/
theorem hellingerDist_triangle_and_eq_of_eq_zero (μ ν ρ : Measure Ω) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    hellingerDist μ ρ ≤ hellingerDist μ ν + hellingerDist ν ρ ∧
      (hellingerDist μ ν = 0 → μ = ν) := by
  set ζ := μ + ν + ρ
  have hμ : μ ≪ ζ := Measure.absolutelyContinuous_of_le
    ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl))
  have hν : ν ≪ ζ := Measure.absolutelyContinuous_of_le
    ((Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl))
  have hρ : ρ ≪ ζ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  set a : Ω → ℝ := fun x => √((μ.rnDeriv ζ x).toReal)
  set b : Ω → ℝ := fun x => √((ν.rnDeriv ζ x).toReal)
  set c : Ω → ℝ := fun x => √((ρ.rnDeriv ζ x).toReal)
  have ha : MemLp a 2 ζ := memLp_sqrt_rnDeriv μ ζ
  have hb : MemLp b 2 ζ := memLp_sqrt_rnDeriv ν ζ
  have hc : MemLp c 2 ζ := memLp_sqrt_rnDeriv ρ ζ
  -- each distance is `1/√2` times an `L²(ζ)` norm
  have hdist : ∀ {f g : Ω → ℝ} (hfg : MemLp (f - g) 2 ζ),
      √((1 / 2 : ℝ) * ∫ x, (f x - g x) ^ 2 ∂ζ) = √(1 / 2 : ℝ) * ‖hfg.toLp (f - g)‖ := by
    intro f g hfg
    rw [Real.sqrt_mul (by norm_num), ← Real.sqrt_sq (norm_nonneg (hfg.toLp (f - g))),
      sq_norm_toLp hfg]
    rfl
  have hμν := hellingerDist_eq_rnDeriv hμ hν
  refine ⟨?_, fun h0 => ?_⟩
  · rw [hμν, hellingerDist_eq_rnDeriv hμ hρ, hellingerDist_eq_rnDeriv hν hρ]
    rw [hdist (ha.sub hc), hdist (ha.sub hb), hdist (hb.sub hc), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have hsplit : a - c = (a - b) + (b - c) := by abel
    have hAC : (ha.sub hc).toLp (a - c) = ((ha.sub hb).add (hb.sub hc)).toLp ((a - b) + (b - c)) :=
      MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq hsplit)
    rw [hAC, MemLp.toLp_add]
    exact norm_add_le _ _
  · -- distance zero: the square roots of the densities agree almost everywhere
    rw [hμν, Real.sqrt_eq_zero'] at h0
    have hint : Integrable (fun x => (a x - b x) ^ 2) ζ := (ha.sub hb).integrable_sq
    have hnn : 0 ≤ ∫ x, (a x - b x) ^ 2 ∂ζ := integral_nonneg fun x => sq_nonneg _
    have hzero : ∫ x, (a x - b x) ^ 2 ∂ζ = 0 := by linarith
    have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint).1 hzero
    have heq : μ.rnDeriv ζ =ᵐ[ζ] ν.rnDeriv ζ := by
      filter_upwards [hae, Measure.rnDeriv_ne_top μ ζ, Measure.rnDeriv_ne_top ν ζ]
        with x hx hμx hνx
      have hab : a x = b x := by
        have : (a x - b x) ^ 2 = 0 := hx
        nlinarith [sq_nonneg (a x - b x)]
      have hsq := congrArg (· ^ 2) hab
      simp only [a, b, Real.sq_sqrt ENNReal.toReal_nonneg] at hsq
      exact (ENNReal.toReal_eq_toReal_iff' hμx hνx).1 hsq
    rw [← Measure.withDensity_rnDeriv_eq μ ζ hμ, ← Measure.withDensity_rnDeriv_eq ν ζ hν]
    exact withDensity_congr_ae heq

end MathlibExt.Probability.HellingerDistance
