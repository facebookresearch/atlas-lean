/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The Doppler-broadened line profile

An atom whose line-of-sight velocity component is `v` interacts with light of frequency
`ν₀ * (1 + v / c)` (the first-order Doppler shift). When that velocity component is a random
variable with the centred Gaussian law of variance `s`, the frequency is the affine image
`ν₀ + (ν₀ / c) * v` of it, so it has the Gaussian law of mean `ν₀` and variance
`(ν₀ / c) ^ 2 * s`; this holds for all real `ν₀` and `c` (with `x / 0 = 0`) and every `s ≥ 0`.

For positive `k`, `T`, `M`, `ν₀` and `c` and `s = k * T / M`, write
`σ = (ν₀ / c) * √(k * T / M)`. The density of a Gaussian law of mean `μ` and nonzero variance `r`
is at least half of its value at `μ` exactly on the closed interval of half-width
`√(2 * r * log 2)` centred at `μ`; with `r = σ ^ 2` this gives the full width at half maximum
`2 * √(2 * log 2) * σ = (ν₀ / c) * √(8 * k * T * log 2 / M)`.

## Main results

* `Domains.Physics.hasLaw_doppler_shift`: the Gaussian law of the Doppler-shifted frequency, for
  every measure, every real `ν₀` and `c`, and every variance of the velocity component.
* `WantedExt.Physics.doppler_broadened_line`: for positive parameters and a probability measure,
  the Gaussian law of the Doppler-shifted frequency, the interval on which its density is at
  least half of its maximum, and the two forms of the full width at half maximum.
-/

open MeasureTheory ProbabilityTheory Set

namespace Domains.Physics

/-- **Gaussian law of the first-order Doppler-shifted frequency.** Let $V$ be a real function on
a measure space $(\Omega, P)$ that is almost everywhere measurable and whose image measure under
$P$ is the centred normal law of variance $s \ge 0$ (for an atom, its line-of-sight velocity
component), and let $\nu_0$ and $c$ be real numbers (the rest-frame transition frequency and the
speed of light). Then the frequency $\nu = \nu_0 (1 + V/c)$ given by the first-order Doppler shift
is almost everywhere measurable and its image measure under $P$ is the normal law of mean $\nu_0$
and variance $(\nu_0/c)^2 s$. Here $x/0$ is read as $0$, and the normal law of variance $0$ is the
Dirac mass at its mean.

Source: derived here. -/
public theorem hasLaw_doppler_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → ℝ} {s : NNReal} (hV : HasLaw V (gaussianReal 0 s) P) (ν₀ c : ℝ) :
    HasLaw (fun ω => ν₀ * (1 + V ω / c))
      (gaussianReal ν₀ (.mk ((ν₀ / c) ^ 2) (sq_nonneg _) * s)) P := by
  convert gaussianReal_const_add (gaussianReal_const_mul hV (ν₀ / c)) ν₀ using 2 <;> ring

end Domains.Physics

namespace WantedExt.Physics

open Real

-- The density of a Gaussian law with mean `μ` and nonzero variance `r` is at least half of its
-- value at `μ` exactly on the closed interval of half-width `√(2 * r * log 2)` centred at `μ`.
private lemma setOf_half_peak_le_gaussianPDFReal (μ : ℝ) {r : NNReal} (hr : r ≠ 0) :
    {x : ℝ | (1 / 2) * gaussianPDFReal μ r μ ≤ gaussianPDFReal μ r x} =
      Icc (μ - √(2 * r * log 2)) (μ + √(2 * r * log 2)) := by
  ext x
  have hr' : (0 : ℝ) < r := by positivity
  have hpeak : 0 < (√(2 * π * r))⁻¹ := by positivity
  simp only [mem_ofPred_eq, mem_Icc, gaussianPDFReal, sub_self]
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num, neg_zero, zero_div, exp_zero, mul_one, mul_comm (1 / 2),
    mul_le_mul_iff_of_pos_left hpeak, ← log_le_iff_le_exp (by norm_num), one_div, log_inv,
    neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity),
    show log 2 * (2 * (r : ℝ)) = 2 * r * log 2 by ring, sq_le (by positivity)]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

-- The probability-measure instance is not used: the law of the frequency holds under every
-- measure (`Domains.Physics.hasLaw_doppler_shift`), and the other two clauses do not involve
-- the measure.
/-- Let atoms of mass `M > 0` in a gas at temperature `T > 0` have line-of-sight velocity component
`V`, a random variable on a probability space `(Ω, P)` with the centred normal law of variance
`k * T / M` (the one-dimensional Maxwell–Boltzmann law), where `k > 0` is Boltzmann's constant. An
atom with velocity component `v` interacts with light of frequency `ν = ν₀ * (1 + v / c)`
(first-order Doppler shift), where `ν₀ > 0` is the rest-frame transition frequency and `c > 0`
the speed of light. Then `ν` is normally distributed with mean `ν₀` and variance
`σ² = (ν₀ / c) ^ 2 * (k * T / M)`; the line profile is the Gaussian density of this law,
`gaussianPDFReal ν₀ σ²`, which is proportional to `exp (-(x - ν₀) ^ 2 / (2 * σ²))` in the
frequency `x`; and the set of frequencies at which the profile is at least half of its maximum is
the interval centred at `ν₀` whose full width at half maximum is
`Δν = 2 * √(2 * log 2) * σ = (ν₀ / c) * √(8 * k * T * log 2 / M)`.

The statement neglects natural, pressure and transit-time broadening and the second-order Doppler
shift, and does not give the numerical coefficient `7.16e-7` of the width for atomic mass in
unified atomic mass units (the numerical form of the width in Eq. (1) of the MIT guide below).

Sources: J. B. Tatum, [*Stellar Atmospheres*][tatum], §10.2 "Thermal Broadening" (the Gaussian law
of the line-of-sight velocity, the first-order shift, the Gaussian profile and its full width at
half maximum); MIT Department of Physics, *Doppler-Free Spectroscopy* (Junior Lab guide, 8.13–8.14),
Eq. (1) and the worked rubidium example, for the numerical form of the width.

[tatum]: https://phys.libretexts.org/Bookshelves/Astronomy__Cosmology/Stellar_Atmospheres_%28Tatum%29/10%3A_Line_Profiles/10.02%3A_Thermal_Broadening -/
@[nolint unusedArguments]
public theorem doppler_broadened_line {k T M ν₀ c : ℝ} (hk : 0 < k) (hT : 0 < T)
    (hM : 0 < M) (hν₀ : 0 < ν₀) (hc : 0 < c) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (V : Ω → ℝ) (hV : HasLaw V (gaussianReal 0 (k * T / M).toNNReal) P) :
    let ν : Ω → ℝ := fun ω => ν₀ * (1 + V ω / c)
    let σ : ℝ := ν₀ / c * √(k * T / M)
    HasLaw ν (gaussianReal ν₀ (σ ^ 2).toNNReal) P ∧
    {x : ℝ | (1 / 2) * gaussianPDFReal ν₀ (σ ^ 2).toNNReal ν₀ ≤
        gaussianPDFReal ν₀ (σ ^ 2).toNNReal x} =
      Icc (ν₀ - ν₀ / c * √(8 * k * T * log 2 / M) / 2)
        (ν₀ + ν₀ / c * √(8 * k * T * log 2 / M) / 2) ∧
    ν₀ / c * √(8 * k * T * log 2 / M) = 2 * √(2 * log 2) * σ := by
  intro ν σ
  have hwidth : ν₀ / c * √(8 * k * T * log 2 / M) = 2 * √(2 * log 2) * σ := by
    rw [show 8 * k * T * log 2 / M = 2 ^ 2 * (2 * log 2) * (k * T / M) by ring,
      sqrt_mul (by positivity), sqrt_mul (by positivity), sqrt_sq (by norm_num)]
    ring
  have hσ : 0 < σ := by positivity
  refine ⟨?_, ?_, hwidth⟩
  · -- The variances agree because `k * T / M > 0`.
    convert Domains.Physics.hasLaw_doppler_shift hV ν₀ c using 2
    ext
    simp only [Real.coe_toNNReal', NNReal.coe_mul, NNReal.coe_mk, σ]
    rw [mul_pow, sq_sqrt (by positivity), max_eq_left (by positivity),
      max_eq_left (by positivity)]
  · have hr : (σ ^ 2).toNNReal ≠ 0 := by
      rw [Ne, Real.toNNReal_eq_zero, not_le]
      positivity
    rw [setOf_half_peak_le_gaussianPDFReal ν₀ hr, hwidth, Real.coe_toNNReal _ (by positivity),
      show 2 * σ ^ 2 * log 2 = 2 * log 2 * σ ^ 2 by ring, sqrt_mul (by positivity),
      sqrt_sq hσ.le]
    congr 1 <;> ring

end WantedExt.Physics
