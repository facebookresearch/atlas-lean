/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.Diffusion.AlleleAge
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Shares of trait variance under pleiotropic scaling

The Gaussian second moment contributes a factor of `1 + σ ^ 2` to the variance spectrum.
This factor cancels in the normalized spectrum. At exponent zero the trait effect is
independent of selection strength. For Gamma-distributed strengths the theorem bounds
the nearly-neutral share and compares shapes at exponent zero. At exponent one, rare
frequencies and strengths above one carry a majority of the variance for large means.

Scope note: the exponent-one majority theorem is proved for Gamma shape `1/5`, with a large-mean threshold depending on the frequency cutoff.
-/

@[expose] public section

namespace WantedExt.Biology.PleiotropicScalingWanted

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

/-- The fitness $1 - n s$ of the genotype with $n$ mutant copies, $n = 0, 1, 2$, for a mutation of
scaled strength $S$ in a population of effective size $N_e$, where $s = S / (4 N_e)$ (so
$S = 4 N_e s$ when $N_e \neq 0$; for $N_e = 0$ the definition gives $s = 0$): fitnesses $1$,
$1 - s$, $1 - 2s$, as in Eyre-Walker (2010). -/
noncomputable def genotypeFitness (Nₑ S : ℝ) (n : Fin 3) : ℝ :=
  1 - (n.val : ℝ) * (S / (4 * Nₑ))

/-- The per-copy trait effect $z = \delta S^{\tau} (1 + \varepsilon)$ of a mutation of scaled
strength $S$, with sign $\delta$, noise $\varepsilon$ and scaling exponent $\tau$ (real power
$S^{\tau}$), Eyre-Walker (2010), Eq. 1. -/
noncomputable def traitEffect (τ S δ ε : ℝ) : ℝ :=
  δ * Real.rpow S τ * (1 + ε)

/-- The fitness case has sign `+1`; otherwise the two signs have equal mass. -/
noncomputable def signLaw (fitness : Bool) : Measure ℝ :=
  if fitness then Measure.dirac 1 else
    (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

/-- For the flag $\mathit{fitness}$ (true in the fitness case) and a noise scale $\sigma$: the
product of $\mathrm{signLaw}(\mathit{fitness})$ (the law of the sign $\delta$) and the centred
Gaussian law of $\varepsilon$ with variance $\sigma^2$ (standard deviation $|\sigma|$; the point
mass at $0$ when $\sigma = 0$): $\delta$ and $\varepsilon$ are independent. -/
noncomputable def effectNoise (fitness : Bool) (σ : ℝ) : Measure (ℝ × ℝ) :=
  (signLaw fitness).prod (gaussianReal 0 (Real.toNNReal (σ ^ 2)))

/-- Independent selection strength, sign and noise, with density `g` on positive strengths. -/
noncomputable def modelLaw (g : ℝ → ℝ) (fitness : Bool) (σ : ℝ) :
    Measure (ℝ × (ℝ × ℝ)) :=
  ((volume.restrict (Ioi 0)).withDensity (fun S => ENNReal.ofReal (g S))).prod
    (effectNoise fitness σ)

/-- The conditional second moment at strength `S`, computed from the noise law. -/
noncomputable def effectSecondMoment (fitness : Bool) (τ σ S : ℝ) : ℝ :=
  ∫ w, traitEffect τ S w.1 w.2 ^ 2 ∂effectNoise fitness σ

/-- New-mutation entrance density per unit initial frequency, in `2 Nₑ` generations.
The deleterious diffusion parameter is `-S / 2`. The right limit, rather than substitution
at initial frequency zero, preserves the nonzero mutation input. -/
noncomputable def mutationSojourn (S x : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun p =>
    MathlibExt.Biology.PopulationGenetics.Diffusion.selectionGreen (-S / 2) p x / p)

/-- The variance weight $\mathrm{mutationSojourn}(S, x) \cdot 2x(1 - x) \cdot S^{2\tau}$ (real
power) of mutations of scaled strength $S$ at frequency $x$, for scaling exponent $\tau$, before
averaging over $S$ and the noise. -/
noncomputable def varianceWeight (τ S x : ℝ) : ℝ :=
  mutationSojourn S x * (2 * x * (1 - x)) * Real.rpow S (2 * τ)

/-- The variance density at frequency $x$ without the noise factor $1 + \sigma^2$ (with $\sigma$ the
noise standard deviation) and the scale:
$\int_{(0, \infty)} g(S)\, \mathrm{varianceWeight}(\tau, S, x)\, dS$, where $g$ is the function
standing for the density of $S$ and $\tau$ is the scaling exponent. -/
noncomputable def baseSpectrum (g : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  ∫ S in Ioi 0, g S * varianceWeight τ S x

noncomputable def baseTotal (g : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ x in Ioo 0 1, baseSpectrum g τ x

/-- The variance density in the trait at frequency $x$: $c \int_{(0, \infty)} g(S)\,
\mathrm{mutationSojourn}(S, x)\, 2x(1 - x)\, \mathrm{effectSecondMoment}(\mathit{fitness}, \tau,
\sigma, S)\, dS$, Eyre-Walker (2010), Eq. 3, with the Gamma law of $S$ replaced by a function $g$.
The factor $c$ stands for the mutation input and the time-unit conversion; $\tau$ is the scaling
exponent, $\sigma$ the noise scale and $\mathit{fitness}$ the flag selecting the fitness case. -/
noncomputable def traitSpectrum (g : ℝ → ℝ) (c τ σ x : ℝ)
    (fitness : Bool) : ℝ :=
  c * ∫ S in Ioi 0, g S * mutationSojourn S x * (2 * x * (1 - x)) *
    effectSecondMoment fitness τ σ S

noncomputable def traitTotal (g : ℝ → ℝ) (c τ σ : ℝ) (fitness : Bool) : ℝ :=
  ∫ x in Ioo 0 1, traitSpectrum g c τ σ x fitness

noncomputable def normalizedSpectrum (g : ℝ → ℝ) (c τ σ x : ℝ)
    (fitness : Bool) : ℝ :=
  traitSpectrum g c τ σ x fitness / traitTotal g c τ σ fitness

/-- Gamma shape `β` and mean `m`: the rate is `β / m`. -/
noncomputable def selectionGamma (β m : ℝ) : ℝ → ℝ :=
  gammaPDFReal β (β / m)

/-- Fraction of total variance in frequency region `A` and strength region `B`.
Both regions are intersected with their biological domains. -/
noncomputable def varianceShare (g : ℝ → ℝ) (τ : ℝ) (A B : Set ℝ) : ℝ :=
  (∫ x in A ∩ Ioo 0 1, ∫ S in B ∩ Ioi 0, g S * varianceWeight τ S x) /
    baseTotal g τ

open MathlibExt.Biology.PopulationGenetics.Diffusion

private theorem sojourn_limit (S : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun p => selectionGreen (-S / 2) p x / p) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * (1 - kimuraFixation (-S / 2) x) /
        (x * (1 - x) * Real.exp (S * x)))) := by
  let s := -S / 2
  let A := 2 * (1 - kimuraFixation s x) /
    (x * (1 - x) * (kimuraSlope s * Real.exp (-2 * s * x)))
  have hd : HasDerivAt (fun p => A * kimuraFixation s p) (A * kimuraSlope s) 0 := by
    simpa using ((hasDerivAt_kimuraFixation s 0).const_mul A)
  have hlim : Tendsto (fun p => A * kimuraFixation s p / p) (𝓝[>] (0 : ℝ))
      (𝓝 (A * kimuraSlope s)) := by
    simpa [div_eq_inv_mul] using hd.tendsto_slope_zero_right
  have he : A * kimuraSlope s =
      2 * (1 - kimuraFixation s x) / (x * (1 - x) * Real.exp (S * x)) := by
    unfold A
    have hs : -2 * s * x = S * x := by dsimp [s]; ring
    rw [hs]
    field_simp [kimuraSlope_ne_zero s, hx.1.ne', (sub_pos.mpr hx.2).ne',
      (Real.exp_pos (S * x)).ne']
  rw [he] at hlim
  apply hlim.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.1)] with p hp
  rw [selectionGreen, min_eq_left hp.le, max_eq_right hp.le]
  unfold A
  ring

private theorem sojourn_eq {S x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    mutationSojourn S x = 2 * (1 - kimuraFixation (-S / 2) x) /
      (x * (1 - x) * Real.exp (S * x)) :=
  (sojourn_limit S hx).limUnder_eq

private theorem sojourn_pos_strength {S x : ℝ} (hS : 0 < S) (hx : x ∈ Ioo (0 : ℝ) 1) :
    mutationSojourn S x =
      2 * (Real.exp (-S * x) - Real.exp (-S)) /
        ((1 - Real.exp (-S)) * x * (1 - x)) := by
  have hne : -S / 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hS.ne') two_ne_zero
  rw [sojourn_eq hx, kimuraFixation, ite_eq_right hne]
  have hS' : -2 * (-S / 2) = S := by ring
  rw [hS']
  have he : Real.exp S ≠ 1 := (Real.one_lt_exp_iff.mpr hS).ne'
  have hn : Real.exp (-S) ≠ 1 := (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hS)).ne
  rw [neg_mul, Real.exp_neg, Real.exp_neg]
  have ep := (Real.exp_pos (S * x)).ne'
  have es := (Real.exp_pos S).ne'
  have he' : 1 - Real.exp S ≠ 0 := sub_ne_zero.mpr he.symm
  have hn' : 1 - (Real.exp S)⁻¹ ≠ 0 := by simpa [Real.exp_neg] using sub_ne_zero.mpr hn.symm
  field_simp [he', hn', ep, es, hx.1.ne', (sub_pos.mpr hx.2).ne']
  ring

private theorem sojourn_neutral {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    mutationSojourn 0 x = 2 / x := by
  rw [sojourn_eq hx]
  simp only [neg_zero, zero_div, kimuraFixation_neutral, zero_mul, Real.exp_zero, mul_one]
  field_simp [(sub_pos.mpr hx.2).ne']

private theorem gaussian_shifted_second (σ : ℝ) :
    ∫ y, (1 + y) ^ 2 ∂gaussianReal 0 (Real.toNNReal (σ ^ 2)) = 1 + σ ^ 2 := by
  let ν := gaussianReal 0 (Real.toNNReal (σ ^ 2))
  have hv := variance_eq_integral (μ := ν) measurable_id.aemeasurable
  have hs : (∫ y, y ^ 2 ∂ν) = σ ^ 2 := by
    simpa [ν, variance_id_gaussianReal, integral_id_gaussianReal, Real.coe_toNNReal,
      sq_nonneg] using hv.symm
  have hi : Integrable (fun y : ℝ => y) ν :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hi₂ : Integrable (fun y : ℝ => y ^ 2) ν :=
    (memLp_id_gaussianReal 2).integrable_sq
  change (∫ y, (1 + y) ^ 2 ∂ν) = _
  calc
    _ = ∫ y, (1 + 2 * y) + y ^ 2 ∂ν := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by ring
    _ = _ := by
      have h₁ : Integrable (fun _ : ℝ => (1 : ℝ)) ν := integrable_const _
      have ha := integral_add (h₁.add (hi.const_mul 2)) hi₂
      have hb := integral_add h₁ (hi.const_mul 2)
      simp only [Pi.add_apply] at ha hb
      rw [ha, hb, integral_const_mul, hs]
      simp [ν, integral_id_gaussianReal]

private theorem sign_square_integral (fitness : Bool) : ∫ z, z ^ 2 ∂signLaw fitness = 1 := by
  have h (k : ℝ) : Integrable (fun z : ℝ => z ^ 2) (Measure.dirac k) :=
    integrable_dirac (by simp)
  cases fitness
  · simp only [signLaw, Bool.false_eq_true, ite_false]
    rw [integral_add_measure ((h (-1)).smul_measure (by simp)) ((h 1).smul_measure (by simp))]
    norm_num [integral_smul_measure, integral_dirac]
  · simp [signLaw, integral_dirac]

private theorem signLaw_probability (fitness : Bool) : IsProbabilityMeasure (signLaw fitness) := by
  constructor
  cases fitness
  · norm_num [signLaw, smul_apply]
    rw [← two_mul, ENNReal.mul_inv_cancel] <;> norm_num
  · simp [signLaw]

private theorem moment_eq (fitness : Bool) (τ σ S : ℝ) (hS : 0 < S) :
    effectSecondMoment fitness τ σ S = (1 + σ ^ 2) * Real.rpow S (2 * τ) := by
  have instSign := signLaw_probability fitness
  have hr : S ^ (2 * τ) = (S ^ τ) ^ 2 := by
    rw [show 2 * τ = τ + τ by ring, Real.rpow_add hS, pow_two]
  change effectSecondMoment fitness τ σ S = (1 + σ ^ 2) * S ^ (2 * τ)
  unfold effectSecondMoment effectNoise
  calc
    _ = ∫ z : ℝ × ℝ, z.1 ^ 2 * ((1 + z.2) ^ 2 * S ^ (2 * τ))
        ∂(signLaw fitness).prod (gaussianReal 0 (Real.toNNReal (σ ^ 2))) := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        dsimp [traitEffect]
        rw [hr]
        ring
    _ = _ := by
      rw [integral_prod_mul (f := fun z : ℝ => z ^ 2)
          (g := fun y : ℝ => (1 + y) ^ 2 * S ^ (2 * τ)),
        sign_square_integral, one_mul, integral_mul_const, gaussian_shifted_second]

private theorem traitSpectrum_eq (g : ℝ → ℝ) (c τ σ x : ℝ) (fitness : Bool) :
    traitSpectrum g c τ σ x fitness = c * (1 + σ ^ 2) * baseSpectrum g τ x := by
  unfold traitSpectrum baseSpectrum
  rw [mul_assoc c (1 + σ ^ 2)]
  apply congrArg (c * ·)
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro S hS
  dsimp only
  rw [moment_eq _ _ _ _ hS, varianceWeight]
  ring

private theorem traitTotal_eq (g : ℝ → ℝ) (c τ σ : ℝ) (fitness : Bool) :
    traitTotal g c τ σ fitness = c * (1 + σ ^ 2) * baseTotal g τ := by
  simp only [traitTotal, traitSpectrum_eq, baseTotal, integral_const_mul]

private theorem normalizedSpectrum_eq (g : ℝ → ℝ) (c τ σ x : ℝ) (fitness : Bool)
    (hc : 0 < c) :
    normalizedSpectrum g c τ σ x fitness = baseSpectrum g τ x / baseTotal g τ := by
  rw [normalizedSpectrum, traitSpectrum_eq, traitTotal_eq, mul_div_mul_left]
  positivity

private theorem zero_effect (S δ ε : ℝ) : traitEffect 0 S δ ε = δ * (1 + ε) := by
  simp [traitEffect]

private theorem zero_effect_independent (g : ℝ → ℝ) (fitness : Bool) (σ : ℝ)
    (_hg : Measurable g) (hgNonneg : ∀ S ∈ Ioi (0 : ℝ), 0 ≤ g S)
    (hgMass : ∫ S in Ioi (0 : ℝ), g S = 1) (hgIntegrable : IntegrableOn g (Ioi 0)) :
    IndepFun (fun w : ℝ × (ℝ × ℝ) => w.1)
      (fun w : ℝ × (ℝ × ℝ) => traitEffect 0 w.1 w.2.1 w.2.2) (modelLaw g fitness σ) := by
  simp only [zero_effect]
  let μ := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun S => ENNReal.ofReal (g S))
  have instStrength : IsProbabilityMeasure μ := by
    constructor
    rw [show μ = _ from rfl, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgIntegrable, hgMass, ENNReal.ofReal_one]
    exact (ae_restrict_mem measurableSet_Ioi).mono fun S hS => hgNonneg S hS
  have instSign := signLaw_probability fitness
  have instNoise : IsProbabilityMeasure (effectNoise fitness σ) := by
    unfold effectNoise
    infer_instance
  exact indepFun_prod (μ := μ) (ν := effectNoise fitness σ)
    (X := id) (Y := fun z : ℝ × ℝ => z.1 * (1 + z.2)) measurable_id (by fun_prop)

private noncomputable def frequencyKernel (S x : ℝ) : ℝ :=
  (Real.exp (-S * x) - Real.exp (-S)) / (1 - Real.exp (-S))

private theorem continuous_frequencyKernel (S : ℝ) : Continuous (frequencyKernel S) := by
  unfold frequencyKernel
  fun_prop

private theorem measurable_frequencyKernel :
    Measurable (fun q : ℝ × ℝ => frequencyKernel q.1 q.2) := by
  unfold frequencyKernel
  fun_prop

private theorem varianceWeight_eq {τ S x : ℝ} (hS : 0 < S) (hx : x ∈ Ioo (0 : ℝ) 1) :
    varianceWeight τ S x = 4 * Real.rpow S (2 * τ) * frequencyKernel S x := by
  have he : Real.exp (-S) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hS)
  rw [varianceWeight, sojourn_pos_strength hS hx, frequencyKernel]
  field_simp [(sub_pos.mpr he).ne', hx.1.ne', (sub_pos.mpr hx.2).ne']
  ring

private theorem frequencyKernel_nonneg {S x : ℝ} (hS : 0 < S) (hx : x ≤ 1) :
    0 ≤ frequencyKernel S x := by
  have he : Real.exp (-S) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hS)
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) (sub_pos.mpr he).le

private theorem frequencyKernel_le_one {S x : ℝ} (hS : 0 < S) (hx : 0 ≤ x) :
    frequencyKernel S x ≤ 1 := by
  have he : Real.exp (-S) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hS)
  exact (div_le_one (sub_pos.mpr he)).2
    (sub_le_sub_right (Real.exp_le_one_iff.mpr (by nlinarith)) _)

private theorem frequencyKernel_pos {S x : ℝ} (hS : 0 < S) (hx : x < 1) :
    0 < frequencyKernel S x := by
  have he : Real.exp (-S) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hS)
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))) (sub_pos.mpr he)

private noncomputable def kernelMass (S : ℝ) : ℝ :=
  1 / S - Real.exp (-S) / (1 - Real.exp (-S))

private theorem integral_frequencyKernel {S : ℝ} (hS : 0 < S) :
    (∫ x in Ioo (0 : ℝ) 1, frequencyKernel S x) = kernelMass S := by
  have he : Real.exp (-S) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hS)
  change (∫ x in Ioo (0 : ℝ) 1,
    (Real.exp (-S * x) - Real.exp (-S)) / (1 - Real.exp (-S))) = _
  have hprimitive : (∫ x in (0 : ℝ)..1, Real.exp (-S * x)) =
      Real.exp (-S * 1) / (-S) - Real.exp (-S * 0) / (-S) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => Real.exp (-S * x) / (-S))
    · intro x _
      convert (hasDerivAt_exp_mul (-S) x).div_const (-S) using 1
      field_simp
    · exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (-S * x))).intervalIntegrable _ _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_div, intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun x : ℝ => Real.exp (-S * x))).intervalIntegrable _ _)
      intervalIntegrable_const, hprimitive]
  simp only [mul_one, mul_zero, Real.exp_zero, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, one_mul, kernelMass]
  field_simp [hS.ne', (sub_pos.mpr he).ne']
  ring

private theorem kernelMass_eq {S : ℝ} (hS : 0 < S) :
    kernelMass S = 1 / S - 1 / (Real.exp S - 1) := by
  have he : 0 < Real.exp S - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hS)
  have hn : 0 < 1 - Real.exp (-S) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hS))
  rw [kernelMass, Real.exp_neg] at *
  congr 1
  field_simp [(Real.exp_pos S).ne', he.ne', hn.ne']

private theorem inv_add_le_kernelMass {S : ℝ} (hS : 0 < S) :
    1 / (S + 2) ≤ kernelMass S := by
  have he : 0 < Real.exp S - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hS)
  have hd : 0 < S + S ^ 2 / 2 := by positivity
  have hb : S + S ^ 2 / 2 ≤ Real.exp S - 1 := by
    linarith [Real.quadratic_le_exp_of_nonneg hS.le]
  have hi := one_div_le_one_div_of_le hd hb
  rw [kernelMass_eq hS]
  have h : 1 / S - 1 / (S + S ^ 2 / 2) = 1 / (S + 2) := by
    field_simp [hS.ne', hd.ne', show S + 2 ≠ 0 by positivity]
    ring
  linarith

private theorem kernelMass_le_inv {S : ℝ} (hS : 0 < S) : kernelMass S ≤ 1 / S := by
  rw [kernelMass_eq hS]
  have : 0 ≤ 1 / (Real.exp S - 1) :=
    one_div_nonneg.mpr (sub_nonneg.mpr (Real.one_lt_exp_iff.mpr hS).le)
  linarith

private theorem frequencyKernel_le_exp {S x : ℝ} (hS : 0 < S) (hx : 0 ≤ x) :
    frequencyKernel S x ≤ Real.exp (-S * x) := by
  have he : Real.exp (-S) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hS)
  refine (div_le_iff₀ (sub_pos.mpr he)).2 ?_
  have h : Real.exp (-S * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_right h (Real.exp_pos (-S)).le]

private noncomputable def strengthWeight (b r S : ℝ) : ℝ :=
  S ^ (b - 1) * Real.exp (-(r * S))

private theorem strengthWeight_pos (b r : ℝ) {S : ℝ} (hS : 0 < S) :
    0 < strengthWeight b r S :=
  mul_pos (Real.rpow_pos_of_pos hS _) (Real.exp_pos _)

private theorem integrableOn_strengthWeight {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    IntegrableOn (strengthWeight b r) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  change (∫ S in Ioi 0, S ^ (b - 1) * Real.exp (-(r * S))) ≠ 0
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hb hr]
  have := Real.Gamma_pos_of_pos hb
  positivity

private noncomputable def kernelIntegral (A : Set ℝ) (S : ℝ) : ℝ :=
  ∫ x in A, frequencyKernel S x

private theorem kernelIntegral_nonneg {A : Set ℝ} (hA : MeasurableSet A)
    (hAsub : A ⊆ Icc (0 : ℝ) 1) {S : ℝ} (hS : 0 < S) :
    0 ≤ kernelIntegral A S :=
  setIntegral_nonneg hA fun _ hx => frequencyKernel_nonneg hS (hAsub hx).2

private theorem kernel_joint_integrable {b r : ℝ} (hb : 0 < b) (hr : 0 < r) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAsub : A ⊆ Icc 0 1)
    (hBsub : B ⊆ Ioi 0) :
    Integrable (fun q : ℝ × ℝ => strengthWeight b r q.1 * frequencyKernel q.1 q.2)
      ((volume.restrict B).prod (volume.restrict A)) := by
  let instFinite : IsFiniteMeasure (volume.restrict A) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (μ := volume) hAsub).trans_lt measure_Icc_lt_top⟩
  have hnorm : Integrable (fun q : ℝ × ℝ => strengthWeight b r q.1 * (1 : ℝ))
      ((volume.restrict B).prod (volume.restrict A)) :=
    ((integrableOn_strengthWeight hb hr).mono_set hBsub).mul_prod (integrable_const _)
  apply hnorm.mono' (by unfold strengthWeight frequencyKernel; fun_prop)
  rw [Measure.ae_prod_iff_ae_ae (by
    apply measurableSet_le <;> simp only [strengthWeight, frequencyKernel] <;> fun_prop)]
  filter_upwards [ae_restrict_mem hB] with S hS
  filter_upwards [ae_restrict_mem hA] with x hx
  have hp := strengthWeight_pos b r (hBsub hS)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp.le
    (frequencyKernel_nonneg (hBsub hS) (hAsub hx).2))]
  exact mul_le_mul_of_nonneg_left (frequencyKernel_le_one (hBsub hS) (hAsub hx).1) hp.le

private theorem kernel_fubini {b r : ℝ} (hb : 0 < b) (hr : 0 < r) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAsub : A ⊆ Icc 0 1)
    (hBsub : B ⊆ Ioi 0) :
    (∫ x in A, ∫ S in B, strengthWeight b r S * frequencyKernel S x) =
      ∫ S in B, strengthWeight b r S * kernelIntegral A S := by
  have hi := kernel_joint_integrable hb hr hA hB hAsub hBsub
  rw [← integral_integral_swap hi]
  simp only [kernelIntegral, integral_const_mul]

private theorem kernelIntegral_le_one {A : Set ℝ} (hA : MeasurableSet A)
    (hAsub : A ⊆ Icc (0 : ℝ) 1) {S : ℝ} (hS : 0 < S) :
    kernelIntegral A S ≤ 1 := by
  let instFinite : IsFiniteMeasure (volume.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hAsub).trans_lt measure_Icc_lt_top⟩
  unfold kernelIntegral
  calc
    _ ≤ ∫ x in A, (1 : ℝ) := by
      apply setIntegral_mono_on ((continuous_frequencyKernel S).integrableOn_Icc.mono_set hAsub)
        (integrable_const _) hA
      exact fun x hx => frequencyKernel_le_one hS (hAsub hx).1
    _ ≤ 1 := by
      have h := measure_mono (μ := volume) hAsub
      rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at h
      simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top h

private theorem integrableOn_weighted_kernel {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    {A B : Set ℝ} (hA : MeasurableSet A) (hAsub : A ⊆ Icc 0 1)
    (hB : MeasurableSet B) (hBsub : B ⊆ Ioi 0) :
    IntegrableOn (fun S => strengthWeight b r S * kernelIntegral A S) B := by
  apply ((integrableOn_strengthWeight hb hr).mono_set hBsub).mono'
  · have hm : Measurable (kernelIntegral A) := by
      exact (measurable_frequencyKernel.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict A)).measurable
    have hW : Measurable (strengthWeight b r) := by
      unfold strengthWeight
      fun_prop
    exact (hW.mul hm).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hB] with S hS
    have hp := strengthWeight_pos b r (hBsub hS)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp.le
      (kernelIntegral_nonneg hA hAsub (hBsub hS)))]
    simpa using mul_le_mul_of_nonneg_left (kernelIntegral_le_one hA hAsub (hBsub hS)) hp.le

private theorem integral_pos_of_pos_on {A : Set ℝ} {f : ℝ → ℝ} (hi : IntegrableOn f A)
    (hA : MeasurableSet A) (hne : volume A ≠ 0) (hp : ∀ x ∈ A, 0 < f x) :
    0 < ∫ x in A, f x := by
  have hn : 0 ≤ᵐ[volume.restrict A] f :=
    (ae_restrict_mem hA).mono fun x hx => (hp x hx).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn hi).2
  rw [inter_eq_right.mpr (show A ⊆ Function.support f from fun x hx => (hp x hx).ne')]
  exact pos_iff_ne_zero.mpr hne

private theorem weighted_mass_pos {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    0 < ∫ S in Ioi 0, strengthWeight b r S * kernelIntegral (Ioo 0 1) S := by
  let f := fun S => strengthWeight b r S * kernelIntegral (Ioo 0 1) S
  have hI := integrableOn_weighted_kernel hb hr measurableSet_Ioo Ioo_subset_Icc_self
    (B := Ioi 0) measurableSet_Ioi Subset.rfl
  have hpos : ∀ S ∈ Ioi (0 : ℝ), 0 < f S := by
    intro S hS
    change 0 < strengthWeight b r S * (∫ x in Ioo (0 : ℝ) 1, frequencyKernel S x)
    rw [integral_frequencyKernel hS]
    have hS' : 0 < S := hS
    exact mul_pos (strengthWeight_pos b r hS)
      ((by positivity : 0 < 1 / (S + 2)).trans_le (inv_add_le_kernelMass hS'))
  have hne : (volume : Measure ℝ) (Ioi 0) ≠ 0 := by simp
  exact integral_pos_of_pos_on hI measurableSet_Ioi hne hpos

private theorem gamma_share_eq {β m τ : ℝ} (hβ : 0 < β) (hm : 0 < m) (hτ : 0 ≤ τ)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    varianceShare (selectionGamma β m) τ A B =
      (∫ S in B ∩ Ioi 0, strengthWeight (β + 2 * τ) (β / m) S *
        kernelIntegral (A ∩ Ioo 0 1) S) /
      (∫ S in Ioi 0, strengthWeight (β + 2 * τ) (β / m) S * kernelIntegral (Ioo 0 1) S) := by
  let C := 4 * (Real.rpow (β / m) β / Real.Gamma β)
  have hC : 0 < C := mul_pos (by norm_num)
    (div_pos (Real.rpow_pos_of_pos (div_pos hβ hm) _) (Real.Gamma_pos_of_pos hβ))
  have hfun (x S : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (hS : 0 < S) :
      selectionGamma β m S * varianceWeight τ S x =
        C * (strengthWeight (β + 2 * τ) (β / m) S * frequencyKernel S x) := by
    rw [varianceWeight_eq hS hx, selectionGamma, gammaPDFReal, ite_eq_left hS.le, strengthWeight]
    have hp : S ^ (β + 2 * τ - 1) = (S ^ (β - 1)) * (S ^ (2 * τ)) := by
      rw [show β + 2 * τ - 1 = (β - 1) + 2 * τ by ring, Real.rpow_add hS]
    rw [hp]
    dsimp [C]
    change (β / m) ^ β / Real.Gamma β * S ^ (β - 1) * Real.exp (-(β / m * S)) *
      (4 * S ^ (2 * τ) * frequencyKernel S x) =
      4 * ((β / m) ^ β / Real.Gamma β) *
        (S ^ (β - 1) * S ^ (2 * τ) * Real.exp (-(β / m * S)) * frequencyKernel S x)
    ring
  have hconv (D E : Set ℝ) (hD : MeasurableSet D) (hE : MeasurableSet E)
      (hDsub : D ⊆ Ioo 0 1) (hEsub : E ⊆ Ioi 0) :
      (∫ x in D, ∫ S in E, selectionGamma β m S * varianceWeight τ S x) =
        C * ∫ S in E, strengthWeight (β + 2 * τ) (β / m) S * kernelIntegral D S := by
    rw [← kernel_fubini (by linarith) (div_pos hβ hm) hD hE
      (hDsub.trans Ioo_subset_Icc_self) hEsub, ← integral_const_mul]
    apply setIntegral_congr_fun hD
    intro x hx
    dsimp only
    rw [← integral_const_mul]
    exact setIntegral_congr_fun hE fun S hS => hfun x S (hDsub hx) (hEsub hS)
  unfold varianceShare baseTotal baseSpectrum
  rw [hconv _ _ (hA.inter measurableSet_Ioo) (hB.inter measurableSet_Ioi)
      inter_subset_right inter_subset_right,
    hconv _ _ measurableSet_Ioo measurableSet_Ioi Subset.rfl Subset.rfl,
    mul_div_mul_left _ _ hC.ne']

private theorem kernelIntegral_le_exp {a S : ℝ} (hS : 0 < S) {A : Set ℝ}
    (hA : MeasurableSet A) (hAsub : A ⊆ Icc a 1) (ha : 0 ≤ a) :
    kernelIntegral A S ≤ Real.exp (-(a * S)) := by
  have hsub : A ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨ha.trans (hAsub hx).1, (hAsub hx).2⟩
  let instFinite : IsFiniteMeasure (volume.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hsub).trans_lt measure_Icc_lt_top⟩
  unfold kernelIntegral
  calc
    _ ≤ ∫ x in A, Real.exp (-(a * S)) := by
      apply setIntegral_mono_on ((continuous_frequencyKernel S).integrableOn_Icc.mono_set hsub)
        (integrable_const _) hA
      intro x hx
      refine (frequencyKernel_le_exp hS (hsub hx).1).trans (Real.exp_le_exp.mpr ?_)
      nlinarith [mul_le_mul_of_nonneg_left (hAsub hx).1 hS.le]
    _ ≤ _ := by
      have h := measure_mono (μ := volume) hsub
      rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at h
      simpa [Measure.real] using mul_le_mul_of_nonneg_right
        (ENNReal.toReal_mono ENNReal.one_ne_top h) (Real.exp_pos _).le

private theorem gamma_strong_rare {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ M > 0, ∀ m ≥ M,
      varianceShare (selectionGamma (1 / 5) m) 1 (Ioo 0 a) (Ioi 1) > 1 / 2 ∧
      varianceShare (selectionGamma (1 / 5) m) 1 (Ici a) univ < 1 / 2 := by
  let b : ℝ := 1 / 5 + 2 * 1
  let high := Ici a ∩ Ioo (0 : ℝ) 1
  let low := Ioo 0 a ∩ Ioo (0 : ℝ) 1
  let C := ∫ S in Ioi 0, strengthWeight b a S
  have hC : 0 ≤ C := setIntegral_nonneg measurableSet_Ioi fun S hS =>
    (strengthWeight_pos b a hS).le
  let M := 1 + 15 * (C + 1)
  have hM : 1 < M := by dsimp [M]; linarith
  refine ⟨M, by linarith, fun m hm => ?_⟩
  have hm' : 0 < m := by linarith
  let r := (1 / 5 : ℝ) / m
  have hr : 0 < r := div_pos (by norm_num) hm'
  have hb : 0 < b := by norm_num [b]
  have hhigh : MeasurableSet high := measurableSet_Ici.inter measurableSet_Ioo
  have hlow : MeasurableSet low := measurableSet_Ioo.inter measurableSet_Ioo
  have hD : MeasurableSet (Ioo (0 : ℝ) 1) := measurableSet_Ioo
  have hhighD : high ⊆ Icc 0 1 := inter_subset_right.trans Ioo_subset_Icc_self
  have hlowD : low ⊆ Icc 0 1 := inter_subset_right.trans Ioo_subset_Icc_self
  have hsub : high ⊆ Icc a 1 := fun x hx => ⟨hx.1, hx.2.2.le⟩
  let total := ∫ S in Ioi 0, strengthWeight b r S * kernelIntegral (Ioo 0 1) S
  let common := ∫ S in Ioi 0, strengthWeight b r S * kernelIntegral high S
  let weak := ∫ S in Ioc 0 1, strengthWeight b r S * kernelIntegral low S
  let rare := ∫ S in Ioi 1, strengthWeight b r S * kernelIntegral low S
  have htotPos : 0 < total := weighted_mass_pos hb hr
  have hi (A B : Set ℝ) (hA : MeasurableSet A) (hAsub : A ⊆ Icc 0 1)
      (hB : MeasurableSet B) (hBsub : B ⊆ Ioi 0) :=
    integrableOn_weighted_kernel hb hr hA hAsub hB hBsub
  have hp (A : Set ℝ) (hA : MeasurableSet A) (hAsub : A ⊆ Icc 0 1) {S : ℝ}
      (hS : 0 < S) : 0 ≤ strengthWeight b r S * kernelIntegral A S :=
    mul_nonneg (strengthWeight_pos b r hS).le (kernelIntegral_nonneg hA hAsub hS)
  have hc : common ≤ C := by
    apply setIntegral_mono_on (hi _ _ hhigh hhighD measurableSet_Ioi Subset.rfl)
      (integrableOn_strengthWeight hb ha.1) measurableSet_Ioi
    intro S hS
    have hE : Real.exp (-(r * S)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hr hS])
    have hP := Real.rpow_nonneg hS.le (b - 1)
    have hW : strengthWeight b r S ≤ S ^ (b - 1) := by
      simpa [strengthWeight] using mul_le_mul_of_nonneg_left hE hP
    exact mul_le_mul hW (kernelIntegral_le_exp hS hhigh hsub ha.1.le)
      (kernelIntegral_nonneg hhigh hhighD hS) hP
  have hw : weak ≤ 1 := by
    calc
      weak ≤ ∫ S in Ioc (0 : ℝ) 1, (1 : ℝ) := by
        apply setIntegral_mono_on
          (hi _ _ hlow hlowD measurableSet_Ioc fun _ h => h.1)
          (integrableOn_const (measure_Ioc_lt_top.ne)) measurableSet_Ioc
        intro S hS
        have hW : strengthWeight b r S ≤ 1 := by
          exact (mul_le_of_le_one_left (Real.exp_pos _).le
            (Real.rpow_le_one hS.1.le hS.2 (by norm_num [b]))).trans
              (Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hr hS.1]))
        exact (mul_le_of_le_one_left (kernelIntegral_nonneg hlow hlowD hS.1) hW).trans
          (kernelIntegral_le_one hlow hlowD hS.1)
      _ = 1 := by simp
  have hlarge : 4 * (C + 1) ≤ total := by
    calc
      4 * (C + 1) = ∫ S in Ioc (1 : ℝ) M, (4 / 15 : ℝ) := by
        rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hM.le),
          smul_eq_mul]
        dsimp [M]
        ring
      _ ≤ ∫ S in Ioc (1 : ℝ) M, strengthWeight b r S * kernelIntegral (Ioo 0 1) S := by
        have hB : Ioc (1 : ℝ) M ⊆ Ioi (0 : ℝ) := fun _ hx =>
          zero_lt_one.trans hx.1
        apply setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
          (hi _ _ hD Ioo_subset_Icc_self measurableSet_Ioc hB) measurableSet_Ioc
        intro S hS
        have hS0 : 0 < S := hB hS
        have hms : S ≤ m := hS.2.trans hm
        have hexp : 4 / 5 ≤ Real.exp (-(r * S)) := by
          have hmul := mul_le_mul_of_nonneg_left hms hr.le
          have heq : r * m = 1 / 5 := by dsimp [r]; field_simp
          rw [heq] at hmul
          linarith [Real.add_one_le_exp (-(r * S))]
        have hrpow : S ≤ S ^ (b - 1) := by
          have h := Real.rpow_le_rpow_of_exponent_le hS.1.le
            (show (1 : ℝ) ≤ b - 1 by norm_num [b])
          simpa using h
        have hW : (4 / 5) * S ≤ strengthWeight b r S := by
          unfold strengthWeight
          simpa [mul_comm S] using mul_le_mul hrpow hexp (by norm_num) (le_trans hS0.le hrpow)
        change _ ≤ strengthWeight b r S * (∫ x in Ioo (0 : ℝ) 1, frequencyKernel S x)
        rw [integral_frequencyKernel hS0]
        have hK := inv_add_le_kernelMass hS0
        have hK0 : 0 ≤ kernelMass S := (by positivity : 0 ≤ 1 / (S + 2)).trans hK
        calc
          _ ≤ ((4 / 5) * S) * (1 / (S + 2)) := by
            rw [mul_one_div, le_div_iff₀ (by positivity)]
            linarith [hS.1]
          _ ≤ _ := mul_le_mul hW hK (by positivity) (strengthWeight_pos b r hS0).le
      _ ≤ total := by
        apply setIntegral_mono_set (hi _ _ hD Ioo_subset_Icc_self measurableSet_Ioi Subset.rfl)
        · exact (ae_restrict_mem measurableSet_Ioi).mono fun S hS =>
            hp _ hD Ioo_subset_Icc_self hS
        · exact Filter.Eventually.of_forall fun S (hS : S ∈ Ioc 1 M) =>
            (show 0 < S from zero_lt_one.trans hS.1)
  have hFpart (S : ℝ) (hS : 0 < S) :
      kernelIntegral (Ioo 0 1) S = kernelIntegral low S + kernelIntegral high S := by
    have hu : low ∪ high = Ioo 0 1 := by
      ext x
      simp only [low, high, mem_union, mem_inter_iff, mem_Ioo, mem_Ici]
      constructor
      · rintro (h | h) <;> exact h.2
      · intro hx
        rcases lt_or_ge x a with h | h
        · exact Or.inl ⟨⟨hx.1, h⟩, hx⟩
        · exact Or.inr ⟨h, hx⟩
    have hd : Disjoint (low : Set ℝ) high := Set.disjoint_left.mpr fun x hx hy =>
      (not_lt_of_ge hy.1) hx.1.2
    have hI : IntegrableOn (frequencyKernel S) (Ioo 0 1) :=
      (continuous_frequencyKernel S).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    unfold kernelIntegral
    rw [← hu, setIntegral_union hd hhigh]
    · exact hI.mono_set inter_subset_right
    · exact hI.mono_set inter_subset_right
  have hpart : total = weak + rare + common := by
    unfold total
    calc
      _ = ∫ S in Ioi 0, (strengthWeight b r S * kernelIntegral low S +
          strengthWeight b r S * kernelIntegral high S) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro S hS
        dsimp only
        rw [hFpart S hS, mul_add]
      _ = _ := by
        rw [integral_add (hi _ _ hlow hlowD measurableSet_Ioi Subset.rfl)
          (hi _ _ hhigh hhighD measurableSet_Ioi Subset.rfl)]
        unfold common weak rare
        rw [← setIntegral_union (Ioc_disjoint_Ioi_same (b := (1 : ℝ))) measurableSet_Ioi
          (hi _ _ hlow hlowD measurableSet_Ioc fun _ h => h.1)
          (hi _ _ hlow hlowD measurableSet_Ioi fun _ h => zero_lt_one.trans h)]
        rw [Ioc_union_Ioi_eq_Ioi (by norm_num)]
  rw [gamma_share_eq (by norm_num) hm' zero_le_one measurableSet_Ioo measurableSet_Ioi,
    gamma_share_eq (by norm_num) hm' zero_le_one measurableSet_Ici MeasurableSet.univ,
    univ_inter, inter_eq_left.mpr (Ioi_subset_Ioi (by norm_num))]
  change 1 / 2 < rare / total ∧ common / total < 1 / 2
  rw [lt_div_iff₀ htotPos, div_lt_iff₀ htotPos]
  constructor <;> linarith

private theorem integral_cross_le {L R : Set ℝ} {f g : ℝ → ℝ}
    (hL : MeasurableSet L) (hR : MeasurableSet R)
    (hfL : IntegrableOn f L) (hfR : IntegrableOn f R)
    (hgL : IntegrableOn g L) (hgR : IntegrableOn g R)
    (hcross : ∀ x ∈ L, ∀ y ∈ R, f y * g x ≤ g y * f x) :
    (∫ y in R, f y) * (∫ x in L, g x) ≤ (∫ y in R, g y) * (∫ x in L, f x) := by
  rw [← integral_mul_const, ← integral_mul_const]
  apply setIntegral_mono_on (hfR.mul_const _) (hgR.mul_const _) hR
  intro y hy
  change f y * (∫ x in L, g x) ≤ g y * (∫ x in L, f x)
  rw [← integral_const_mul, ← integral_const_mul]
  exact setIntegral_mono_on (hgL.const_mul _) (hfL.const_mul _) hL fun x hx => hcross x hx y hy

private theorem tail_cross_le {l a u : ℝ} (hla : l ≤ a) (hau : a ≤ u)
    {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioc l u)) (hg : IntegrableOn g (Ioc l u))
    (hcross : ∀ x ∈ Ioc l a, ∀ y ∈ Ioc a u, f y * g x ≤ g y * f x) :
    (∫ y in Ioc a u, f y) * (∫ x in Ioc l u, g x) ≤
      (∫ y in Ioc a u, g y) * (∫ x in Ioc l u, f x) := by
  have hfL := hf.mono_set (Ioc_subset_Ioc_right hau)
  have hgL := hg.mono_set (Ioc_subset_Ioc_right hau)
  have hfR := hf.mono_set (Ioc_subset_Ioc_left hla)
  have hgR := hg.mono_set (Ioc_subset_Ioc_left hla)
  have h := integral_cross_le measurableSet_Ioc measurableSet_Ioc hfL hfR hgL hgR hcross
  have hsum (F : ℝ → ℝ) (hFL : IntegrableOn F (Ioc l a))
      (hFR : IntegrableOn F (Ioc a u)) :
      (∫ x in Ioc l u, F x) = (∫ x in Ioc l a, F x) + ∫ x in Ioc a u, F x := by
    rw [← Ioc_union_Ioc_eq_Ioc hla hau,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hFL hFR]
  rw [hsum g hgL hgR, hsum f hfL hfR]
  linarith [h]

private theorem frequencyKernel_eq_integral {S x : ℝ} (hS : 0 < S) (hx : x ≤ 1) :
    frequencyKernel S x = (S / (1 - Real.exp (-S))) * ∫ u in Ioc x 1, Real.exp (-S * u) := by
  have hP : (∫ u in x..1, Real.exp (-S * u)) =
      Real.exp (-S * 1) / (-S) - Real.exp (-S * x) / (-S) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => Real.exp (-S * u) / (-S))
    · intro u _
      convert (hasDerivAt_exp_mul (-S) u).div_const (-S) using 1
      field_simp
    · exact (by fun_prop : Continuous (fun u : ℝ => Real.exp (-S * u))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_of_le hx, hP, mul_one, frequencyKernel]
  have he := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hS))).ne'
  field_simp [hS.ne', he]
  ring

private theorem frequencyKernel_cross {s t x y : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hxy : x ≤ y) (hy : y ≤ 1) :
    frequencyKernel t y * frequencyKernel s x ≤ frequencyKernel s y * frequencyKernel t x := by
  let f := fun u : ℝ => Real.exp (-t * u)
  let g := fun u : ℝ => Real.exp (-s * u)
  have hf : IntegrableOn f (Ioc x 1) :=
    (by fun_prop : Continuous f).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hg : IntegrableOn g (Ioc x 1) :=
    (by fun_prop : Continuous g).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h := tail_cross_le hxy hy hf hg fun a ha b hb => by
    dsimp [f, g]
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr (ha.2.trans hb.1.le))]
  have ht := hs.trans_le hst
  have hC (z : ℝ) (hz : 0 < z) : 0 < z / (1 - Real.exp (-z)) :=
    div_pos hz (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz)))
  rw [frequencyKernel_eq_integral ht hy, frequencyKernel_eq_integral hs (hxy.trans hy),
    frequencyKernel_eq_integral hs hy, frequencyKernel_eq_integral ht (hxy.trans hy)]
  convert mul_le_mul_of_nonneg_right h (mul_nonneg (hC t ht).le (hC s hs).le) using 1 <;> ring

private theorem kernelIntegral_cross {s t a : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    kernelIntegral (Ioo a 1) t * kernelIntegral (Ioo 0 1) s ≤
      kernelIntegral (Ioo a 1) s * kernelIntegral (Ioo 0 1) t := by
  have hi (S : ℝ) : IntegrableOn (frequencyKernel S) (Ioc 0 1) :=
    (continuous_frequencyKernel S).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  unfold kernelIntegral
  simp only [← integral_Ioc_eq_integral_Ioo]
  exact tail_cross_le ha.1.le ha.2.le (hi t) (hi s) fun _ hx _ hy =>
    frequencyKernel_cross hs hst (hx.2.trans hy.1.le) hy.2

private theorem gamma_nearly_neutral {a m : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hm : 30 ≤ m) :
    varianceShare (selectionGamma (1 / 5) m) 0 (Ioi a) (Iic 1) >
      varianceShare (selectionGamma (1 / 5) m) 0 (Ioi a) univ / 2 := by
  let b : ℝ := 1 / 5
  let r := b / m
  let T := Ioo a 1
  let D := Ioo (0 : ℝ) 1
  let L := Ioc (0 : ℝ) 1
  let R := Ioi (1 : ℝ)
  let f := fun S => strengthWeight b r S * kernelIntegral T S
  let g := fun S => strengthWeight b r S * kernelIntegral D S
  have hm' : 0 < m := by linarith
  have hb : 0 < b := by norm_num [b]
  have hr := div_pos hb hm'
  have hRsub : R ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have hLsub : L ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have hTsub : T ⊆ Icc 0 1 := fun x hx => ⟨(ha.1.trans hx.1).le, hx.2.le⟩
  have hDsub : D ⊆ Icc 0 1 := Ioo_subset_Icc_self
  have hI (A B : Set ℝ) (haM : MeasurableSet A) (haS : A ⊆ Icc 0 1)
      (hbM : MeasurableSet B) (hbS : B ⊆ Ioi 0) :=
    integrableOn_weighted_kernel hb hr haM haS hbM hbS
  have hfL : IntegrableOn f L := hI _ _ measurableSet_Ioo hTsub measurableSet_Ioc hLsub
  have hfR : IntegrableOn f R := hI _ _ measurableSet_Ioo hTsub measurableSet_Ioi hRsub
  have hgL : IntegrableOn g L := hI _ _ measurableSet_Ioo hDsub measurableSet_Ioc hLsub
  have hgR : IntegrableOn g R := hI _ _ measurableSet_Ioo hDsub measurableSet_Ioi hRsub
  have hcross := integral_cross_le measurableSet_Ioc measurableSet_Ioi hfL hfR hgL hgR
    fun s hs t ht => by
      have h := kernelIntegral_cross hs.1 (hs.2.trans ht.le) ha
      have hW := mul_nonneg (strengthWeight_pos b r (hRsub ht)).le
        (strengthWeight_pos b r hs.1).le
      convert mul_le_mul_of_nonneg_right h hW using 1 <;> dsimp [f, g, T, D] <;> ring
  have hlow : 3 / 2 ≤ ∫ S in L, g S := by
    have hi : IntervalIntegrable (fun S : ℝ => S ^ (b - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num [b])
    have hval : (∫ S in L, (3 / 10 : ℝ) * S ^ (b - 1)) = 3 / 2 := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le (a := (0 : ℝ)) zero_le_one,
        integral_rpow (Or.inl (by norm_num [b]))]
      norm_num [b, Real.zero_rpow (by norm_num : (1 / 5 : ℝ) ≠ 0)]
    rw [← hval]
    apply setIntegral_mono_on ((hi.1).const_mul _) hgL measurableSet_Ioc
    intro S hS
    have hS0 : 0 < S := hS.1
    have hE : 9 / 10 ≤ Real.exp (-(r * S)) := by
      have hS1 : S ≤ 1 := hS.2
      have hrbound : r ≤ 1 / 150 := (div_le_iff₀ hm').2 (by dsimp [b]; linarith)
      have hmul := mul_le_mul hrbound hS1 hS0.le (by norm_num : (0 : ℝ) ≤ 1 / 150)
      linarith [Real.add_one_le_exp (-(r * S))]
    have hK : 1 / 3 ≤ kernelMass S := by
      refine (one_div_le_one_div_of_le (by positivity) ?_).trans (inv_add_le_kernelMass hS0)
      linarith [hS.2]
    change _ ≤ strengthWeight b r S * (∫ x in D, frequencyKernel S x)
    rw [show D = Ioo 0 1 from rfl, integral_frequencyKernel hS0, strengthWeight, mul_assoc]
    rw [mul_comm (3 / 10 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hS0.le _)
    exact (by norm_num : (3 / 10 : ℝ) = 9 / 10 * (1 / 3)).le.trans
      (mul_le_mul hE hK (by norm_num) (Real.exp_pos _).le)
  have hhigh : (∫ S in R, g S) ≤ 5 / 4 := by
    have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-9 / 5 : ℝ) < -1) one_pos
    have hval : (∫ S in R, S ^ (-9 / 5 : ℝ)) = 5 / 4 := by
      unfold R
      rw [integral_Ioi_rpow_of_lt (by norm_num) one_pos, Real.one_rpow]
      norm_num
    rw [← hval]
    apply setIntegral_mono_on hgR hi measurableSet_Ioi
    intro S hS
    have hS0 : 0 < S := hRsub hS
    have hE : Real.exp (-(r * S)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hr hS0])
    have hK0 : 0 ≤ kernelMass S :=
      (by positivity : 0 ≤ 1 / (S + 2)).trans (inv_add_le_kernelMass hS0)
    change strengthWeight b r S * (∫ x in D, frequencyKernel S x) ≤ _
    rw [show D = Ioo 0 1 from rfl, integral_frequencyKernel hS0, strengthWeight, mul_assoc]
    calc
      _ ≤ S ^ (b - 1) * (1 * (1 / S)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hE (kernelMass_le_inv hS0) hK0 zero_le_one) (Real.rpow_nonneg hS0.le _)
      _ = _ := by
        rw [one_mul, one_div, ← Real.rpow_neg_one, ← Real.rpow_add hS0]
        congr 1
        norm_num [b]
  have hpos : 0 < ∫ S in L, f S := by
    refine integral_pos_of_pos_on hfL measurableSet_Ioc (by simp [L]) fun S hS => ?_
    have hi : IntegrableOn (frequencyKernel S) T :=
      (continuous_frequencyKernel S).integrableOn_Icc.mono_set hTsub
    have hne : (volume : Measure ℝ) T ≠ 0 := by
      simp [T, ha.2]
    exact mul_pos (strengthWeight_pos b r hS.1)
      (integral_pos_of_pos_on hi measurableSet_Ioo hne fun x hx =>
        frequencyKernel_pos hS.1 hx.2)
  have hlt : (∫ S in R, f S) < ∫ S in L, f S := by
    have hgpos : 0 < ∫ S in L, g S := by linarith
    by_contra! h
    have h₁ := mul_le_mul_of_nonneg_right h hgpos.le
    have h₂ := mul_lt_mul_of_pos_left
      (show (∫ S in R, g S) < ∫ S in L, g S by linarith) hpos
    nlinarith only [h₁, h₂, hcross]
  have hsum : (∫ S in Ioi 0, f S) = (∫ S in L, f S) + ∫ S in R, f S := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hfL hfR
  have hA : Ioi a ∩ Ioo (0 : ℝ) 1 = T :=
    Set.ext fun x => ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, ha.1.trans hx.1, hx.2⟩⟩
  have hB : Iic (1 : ℝ) ∩ Ioi 0 = L := Set.ext fun _ => and_comm
  rw [gamma_share_eq (by norm_num) hm' (τ := 0) le_rfl measurableSet_Ioi measurableSet_Iic,
    gamma_share_eq (by norm_num) hm' (τ := 0) le_rfl measurableSet_Ioi MeasurableSet.univ]
  simp only [hA, hB, univ_inter, mul_zero, add_zero]
  change (∫ S in L, f S) / (∫ S in Ioi 0, g S) >
    (∫ S in Ioi 0, f S) / (∫ S in Ioi 0, g S) / 2
  have htotal : 0 < ∫ S in Ioi 0, g S := weighted_mass_pos hb hr
  have hnum : (∫ S in Ioi 0, f S) / 2 < ∫ S in L, f S := by
    rw [hsum]
    linarith
  calc
    ((∫ S in Ioi 0, f S) / (∫ S in Ioi 0, g S)) / 2 =
        ((∫ S in Ioi 0, f S) / 2) / (∫ S in Ioi 0, g S) := by ring
    _ < _ := (div_lt_div_iff_of_pos_right htotal).2 hnum

private theorem sinh_cube_ge {t : ℝ} (ht : 0 < t) :
    t ^ 3 * Real.cosh t ≤ Real.sinh t ^ 3 := by
  let U := fun x : ℝ => x * Real.cosh x - Real.sinh x
  have hUder (x : ℝ) : HasDerivAt U (x * Real.sinh x) x := by
    convert ((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub
      (Real.hasDerivAt_sinh x) using 1
    simp
  have hUmono : MonotoneOn U (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (by unfold U; fun_prop) (fun x _ => (hUder x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hUder x).deriv]
    have hx0 : 0 ≤ x := interior_subset hx
    exact mul_nonneg hx0 (Real.sinh_nonneg_iff.mpr hx0)
  have hU (x : ℝ) (hx : 0 ≤ x) : 0 ≤ U x := by
    simpa [U] using hUmono (by simp : (0 : ℝ) ∈ Ici 0) hx hx
  let P := fun x : ℝ => x * (3 + 2 * Real.sinh x ^ 2) - 3 * Real.sinh x * Real.cosh x
  have hPder (x : ℝ) : HasDerivAt P (4 * Real.sinh x * U x) x := by
    have h := ((hasDerivAt_id' x).mul
        (((Real.hasDerivAt_sinh x).pow 2).const_mul 2 |>.const_add 3)).sub
      (((Real.hasDerivAt_sinh x).const_mul 3).mul (Real.hasDerivAt_cosh x))
    convert h using 1
    dsimp [U]
    linear_combination 3 * Real.cosh_sq_sub_sinh_sq x
  have hPmono : MonotoneOn P (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (by unfold P; fun_prop) (fun x _ => (hPder x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hPder x).deriv]
    have hx0 : 0 ≤ x := interior_subset hx
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr hx0)) (hU x hx0)
  have hP (x : ℝ) (hx : 0 ≤ x) : 0 ≤ P x := by
    simpa [P] using hPmono (by simp : (0 : ℝ) ∈ Ici 0) hx hx
  let V := fun x : ℝ => (Real.sinh x / x) ^ 3 / Real.cosh x
  have hVder (x : ℝ) (hx : 0 < x) :
      HasDerivAt V (Real.sinh x ^ 2 * P x / (x ^ 4 * Real.cosh x ^ 2)) x := by
    have hc := (Real.cosh_pos x).ne'
    have h := ((((Real.hasDerivAt_sinh x).div (hasDerivAt_id' x) hx.ne').pow 3).div
      (Real.hasDerivAt_cosh x) hc)
    convert h using 1
    dsimp [P]
    field_simp [hx.ne', hc]
    linear_combination -3 * x * Real.cosh_sq_sub_sinh_sq x
  have hVmono : MonotoneOn V (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · intro x hx
      exact (hVder x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hVder x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 < x := interior_subset hx
      rw [(hVder x hx0).deriv]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (hP x hx0.le)) (by positivity)
  have hlim : Tendsto V (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hs : Tendsto (fun x : ℝ => Real.sinh x / x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa [div_eq_inv_mul] using (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
    simpa [V, Pi.div_def] using (hs.pow 3).div (Real.continuous_cosh.continuousWithinAt)
      (Real.cosh_pos 0).ne'
  have hVt : 1 ≤ V t := by
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)]
      with x hx hxt
    exact hVmono hx ht hxt.le
  dsimp [V] at hVt
  have h := (le_div_iff₀ (Real.cosh_pos t)).mp hVt
  rw [one_mul, div_pow] at h
  nlinarith [(le_div_iff₀ (pow_pos ht 3)).mp h]

private theorem kernelMass_convex : ConvexOn ℝ (Ioi 0) kernelMass := by
  let k := fun s : ℝ => 1 / s - 1 / (Real.exp s - 1)
  let k₁ := fun s : ℝ => -1 / s ^ 2 + Real.exp s / (Real.exp s - 1) ^ 2
  let k₂ := fun s : ℝ => 2 / s ^ 3 - Real.exp s * (Real.exp s + 1) / (Real.exp s - 1) ^ 3
  have he (s : ℝ) (hs : 0 < s) : 0 < Real.exp s - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)
  have hd₁ (s : ℝ) (hs : 0 < s) : HasDerivAt k (k₁ s) s := by
    have h := ((hasDerivAt_const s (1 : ℝ)).div (hasDerivAt_id' s) hs.ne').sub
      ((hasDerivAt_const s (1 : ℝ)).div ((Real.hasDerivAt_exp s).sub_const 1) (he s hs).ne')
    convert h using 1
    dsimp [k₁]
    ring
  have hd₂ (s : ℝ) (hs : 0 < s) : HasDerivAt k₁ (k₂ s) s := by
    have h := ((hasDerivAt_const s (-1 : ℝ)).div ((hasDerivAt_id' s).pow 2)
        (pow_ne_zero _ hs.ne')).add
      ((Real.hasDerivAt_exp s).div (((Real.hasDerivAt_exp s).sub_const 1).pow 2)
        (pow_ne_zero _ (he s hs).ne'))
    convert h using 1
    dsimp [k₂]
    field_simp [hs.ne', (he s hs).ne']
    ring
  have hk₀ (s : ℝ) (hs : 0 < s) : 0 ≤ k₂ s := by
    let t := s / 2
    have ht : 0 < t := by positivity
    have h := sinh_cube_ge ht
    have hE : Real.exp s = Real.exp t ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp [t]
      ring
    rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg] at h
    have hep := Real.exp_pos t
    have hsub : s ^ 3 * (Real.exp s * (Real.exp s + 1)) ≤ 2 * (Real.exp s - 1) ^ 3 := by
      rw [hE]
      have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ 16 * Real.exp t ^ 3 by positivity)
      dsimp [t] at hh ⊢
      field_simp [hep.ne'] at hh
      convert hh using 1
      ring
    dsimp [k₂]
    apply sub_nonneg.mpr
    exact (div_le_div_iff₀ (pow_pos (he s hs) _) (pow_pos hs _)).2 (by nlinarith only [hsub])
  have hkc : ConvexOn ℝ (Ioi 0) k := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := k₁) (f'' := k₂)
      (convex_Ioi _) ?_ ?_ ?_ ?_
    · intro s hs
      exact (hd₁ s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hd₁ s (interior_subset hs)).hasDerivWithinAt
    · exact fun s hs => (hd₂ s (interior_subset hs)).hasDerivWithinAt
    · exact fun s hs => hk₀ s (interior_subset hs)
  exact hkc.congr fun s hs => (kernelMass_eq hs).symm

private noncomputable def secantLine (f : ℝ → ℝ) (l r : ℝ) (x : ℝ) : ℝ :=
  f l + (x - l) * ((f r - f l) / (r - l))

private theorem convex_secantLine {f : ℝ → ℝ} {l r : ℝ} (hf : ConvexOn ℝ (Ioi 0) f)
    (hl : 0 < l) (hlr : l < r) {x : ℝ} (hx : 0 < x) :
    ((l ≤ x ∧ x ≤ r) → f x ≤ secantLine f l r x) ∧
      ((x ≤ l ∨ r ≤ x) → secantLine f l r x ≤ f x) := by
  have hrl : 0 < r - l := sub_pos.mpr hlr
  have hr := hl.trans hlr
  have he : r ≠ l := hlr.ne'
  constructor
  · rintro ⟨hlx, hxr⟩
    rcases eq_or_lt_of_le hlx with rfl | hlx
    · simp [secantLine]
    rcases eq_or_lt_of_le hxr with rfl | hxr
    · simp [secantLine, mul_div_cancel₀ _ (sub_ne_zero.mpr he)]
    have h := hf.secant_mono_aux1 hl hr hlx hxr
    unfold secantLine
    have h' : f x - f l ≤ ((x - l) * (f r - f l)) / (r - l) := by
      apply (le_div_iff₀ hrl).2
      linarith only [h]
    rw [mul_div_assoc] at h'
    linarith only [h']
  · rintro (hxl | hrx)
    · rcases eq_or_lt_of_le hxl with rfl | hxl
      · simp [secantLine]
      have h := hf.slope_mono_adjacent hx hr hxl hlr
      have h' := (div_le_iff₀ (sub_pos.mpr hxl)).mp h
      dsimp [secantLine]
      linarith only [h']
    · rcases eq_or_lt_of_le hrx with rfl | hrx
      · simp [secantLine, mul_div_cancel₀ _ (sub_ne_zero.mpr he)]
      have h := hf.slope_mono_adjacent hl hx hlr hrx
      have h' := (le_div_iff₀ (sub_pos.mpr hrx)).mp h
      have hrw : secantLine f l r r = f r := by
        simp [secantLine, mul_div_cancel₀ _ (sub_ne_zero.mpr he)]
      calc
        secantLine f l r x = secantLine f l r r + (x - r) * ((f r - f l) / (r - l)) := by
          unfold secantLine
          ring
        _ ≤ f x := by rw [hrw]; linarith only [h']

private theorem gamma_sign_interval {b₁ b₂ m c₁ c₂ : ℝ}
    (hshape : b₁ < b₂) (hm : 0 < m) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    let h := fun s => c₂ * strengthWeight b₂ (b₂ / m) s - c₁ * strengthWeight b₁ (b₁ / m) s
    (∀ s > 0, h s ≤ 0) ∨ ∃ l r : ℝ, 0 < l ∧ l < r ∧
      ∀ s > 0, ((l ≤ s ∧ s ≤ r) → 0 ≤ h s) ∧ ((s ≤ l ∨ r ≤ s) → h s ≤ 0) := by
  dsimp only
  let h := fun s => c₂ * strengthWeight b₂ (b₂ / m) s - c₁ * strengthWeight b₁ (b₁ / m) s
  let F := fun s => Real.log s - s / m
  let d := (Real.log c₁ - Real.log c₂) / (b₂ - b₁)
  have hd := sub_pos.mpr hshape
  have hlog (s : ℝ) (hs : 0 < s) :
      Real.log (c₂ * strengthWeight b₂ (b₂ / m) s) -
        Real.log (c₁ * strengthWeight b₁ (b₁ / m) s) = (b₂ - b₁) * (F s - d) := by
    have hw (b c : ℝ) (hc : 0 < c) :
        Real.log (c * strengthWeight b (b / m) s) =
          Real.log c + ((b - 1) * Real.log s - (b / m) * s) := by
      rw [Real.log_mul hc.ne' (strengthWeight_pos _ _ hs).ne', strengthWeight,
        Real.log_mul (Real.rpow_pos_of_pos hs _).ne' (Real.exp_pos _).ne',
        Real.log_rpow hs, Real.log_exp]
      ring
    rw [hw _ _ hc₂, hw _ _ hc₁]
    dsimp [F, d]
    field_simp [hm.ne', hd.ne']
    ring
  have hsign (s : ℝ) (hs : 0 < s) :
      (0 ≤ h s ↔ d ≤ F s) ∧ (h s ≤ 0 ↔ F s ≤ d) := by
    have hp₁ := mul_pos hc₁ (strengthWeight_pos b₁ (b₁ / m) hs)
    have hp₂ := mul_pos hc₂ (strengthWeight_pos b₂ (b₂ / m) hs)
    dsimp [h]
    rw [sub_nonneg, sub_nonpos, ← Real.log_le_log_iff hp₁ hp₂, ← Real.log_le_log_iff hp₂ hp₁]
    rw [← sub_nonneg (b := Real.log (c₁ * strengthWeight b₁ (b₁ / m) s)),
      ← sub_nonpos (b := Real.log (c₁ * strengthWeight b₁ (b₁ / m) s)), hlog s hs]
    exact ⟨by rw [mul_nonneg_iff_of_pos_left hd, sub_nonneg],
      by rw [← neg_nonneg, ← mul_neg, mul_nonneg_iff_of_pos_left hd, neg_nonneg, sub_nonpos]⟩
  by_cases hn : ∀ s > 0, h s ≤ 0
  · exact Or.inl hn
  right
  push Not at hn
  obtain ⟨s, hs, hpos⟩ := hn
  have hds : d < F s := lt_of_not_ge fun hle => hpos.not_ge ((hsign s hs).2.mpr hle)
  let u := min (s / 2) (Real.exp (d - 1))
  have hu : 0 < u := lt_min (by positivity) (Real.exp_pos _)
  have hus : u < s := (min_le_left _ _).trans_lt (by linarith)
  have hFu : F u < d := by
    have hh := Real.log_le_log hu (min_le_right (s / 2) (Real.exp (d - 1)))
    rw [Real.log_exp] at hh
    dsimp [F]
    linarith [div_pos hu hm]
  let v := max (s + 1) (2 * m * (|Real.log (2 * m) - d| + 1))
  have hsv : s < v := (by linarith : s < s + 1).trans_le (le_max_left _ _)
  have hv := hs.trans hsv
  have hFv : F v < d := by
    have hdiv : 0 < v / (2 * m) := by positivity
    have h := Real.log_le_sub_one_of_pos hdiv
    rw [Real.log_div hv.ne' (by positivity)] at h
    have hh := le_max_right (s + 1) (2 * m * (|Real.log (2 * m) - d| + 1))
    have hvbound : |Real.log (2 * m) - d| + 1 ≤ v / (2 * m) := by
      rw [le_div_iff₀ (by positivity)]
      change _ ≤ max _ _
      linarith only [hh]
    have hE : v / m = 2 * (v / (2 * m)) := by ring
    dsimp [F]
    linarith [le_abs_self (Real.log (2 * m) - d)]
  have hFc : ContinuousOn F (Ioi 0) := by
    intro x hx
    exact ((Real.continuousAt_log hx.ne').sub (continuousAt_id.div_const m)).continuousWithinAt
  obtain ⟨l, hl, hFl⟩ := intermediate_value_Icc hus.le
    (hFc.mono (fun _ hx => hu.trans_le hx.1)) ⟨hFu.le, hds.le⟩
  obtain ⟨r, hr, hFr⟩ := intermediate_value_Icc' hsv.le
    (hFc.mono (fun _ hx => hs.trans_le hx.1)) ⟨hFv.le, hds.le⟩
  have hl0 := hu.trans_le hl.1
  have hls : l < s := lt_of_le_of_ne hl.2 (by intro he; rw [he] at hFl; linarith)
  have hsr : s < r := lt_of_le_of_ne hr.1 (by intro he; rw [← he] at hFr; linarith)
  have hlr := hls.trans hsr
  have hFconv : ConvexOn ℝ (Ioi 0) (fun x => -F x) := by
    apply convexOn_of_slope_mono_adjacent (convex_Ioi _)
    intro x y z hx hz hxy hyz
    have hh := strictConcaveOn_log_Ioi.concaveOn.slope_anti_adjacent hx hz hxy hyz
    dsimp [F]
    have he (a b : ℝ) (hab : a < b) :
        (-(Real.log b - b / m) - -(Real.log a - a / m)) / (b - a) =
          -(Real.log b - Real.log a) / (b - a) + 1 / m := by
      field_simp [hm.ne', (sub_pos.mpr hab).ne']
      ring
    rw [he x y hxy, he y z hyz, neg_div, neg_div]
    linarith
  refine ⟨l, r, hl0, hlr, fun x hx => ?_⟩
  have h := convex_secantLine hFconv hl0 hlr hx
  have hh : secantLine (fun x => -F x) l r x = -d := by simp [secantLine, hFl, hFr]
  rw [hh] at h
  exact ⟨fun hx' => (hsign x hx).1.mpr (by linarith [h.1 hx']),
    fun hx' => (hsign x hx).2.mpr (by linarith [h.2 hx'])⟩

private noncomputable def strengthNormalizer (b m : ℝ) : ℝ :=
  1 / (∫ S in Ioi 0, strengthWeight b (b / m) S)

private noncomputable def strengthDensity (b m S : ℝ) : ℝ :=
  strengthNormalizer b m * strengthWeight b (b / m) S

private theorem strengthNormalizer_pos {b m : ℝ} (hb : 0 < b) (hm : 0 < m) :
    0 < strengthNormalizer b m := by
  unfold strengthNormalizer strengthWeight
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hb (div_pos hb hm)]
  have := Real.Gamma_pos_of_pos hb
  positivity

private theorem density_integrable {b m : ℝ} (hb : 0 < b) (hm : 0 < m) :
    IntegrableOn (strengthDensity b m) (Ioi 0) :=
  (integrableOn_strengthWeight hb (div_pos hb hm)).const_mul _

private theorem strengthWeight_mul_strength {b m S : ℝ} (hS : 0 < S) :
    strengthWeight (b + 1) (b / m) S = S * strengthWeight b (b / m) S := by
  have hp : S ^ b = S * S ^ (b - 1) := by
    conv_lhs => rw [show b = 1 + (b - 1) by ring]
    rw [Real.rpow_add hS, Real.rpow_one]
  rw [strengthWeight, strengthWeight, add_sub_cancel_right, hp]
  ring

private theorem density_integrable_mul_id {b m : ℝ} (hb : 0 < b) (hm : 0 < m) :
    IntegrableOn (fun S => S * strengthDensity b m S) (Ioi 0) := by
  apply IntegrableOn.congr_fun
    ((integrableOn_strengthWeight (show 0 < b + 1 by positivity)
      (div_pos hb hm)).const_mul (strengthNormalizer b m))
  · intro S hS
    dsimp [strengthDensity]
    rw [strengthWeight_mul_strength hS]
    ring
  · exact measurableSet_Ioi

private theorem density_mass {b m : ℝ} (hb : 0 < b) (hm : 0 < m) :
    (∫ S in Ioi 0, strengthDensity b m S) = 1 := by
  have hp := strengthNormalizer_pos hb hm
  unfold strengthDensity strengthNormalizer at *
  rw [integral_const_mul, one_div_mul_cancel]
  exact (one_div_pos.mp hp).ne'

private theorem density_mean {b m : ℝ} (hb : 0 < b) (hm : 0 < m) :
    (∫ S in Ioi 0, S * strengthDensity b m S) = m := by
  let r := b / m
  have hr := div_pos hb hm
  have hf : (∫ S in Ioi 0, S * strengthDensity b m S) =
      strengthNormalizer b m * ∫ S in Ioi 0, strengthWeight (b + 1) r S := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro S hS
    dsimp [strengthDensity]
    change S * (strengthNormalizer b m * strengthWeight b (b / m) S) =
      strengthNormalizer b m * strengthWeight (b + 1) (b / m) S
    rw [strengthWeight_mul_strength hS]
    ring
  rw [hf]
  unfold strengthNormalizer strengthWeight
  change (1 / (∫ S in Ioi 0, S ^ (b - 1) * Real.exp (-(r * S)))) *
    (∫ S in Ioi 0, S ^ (b + 1 - 1) * Real.exp (-(r * S))) = m
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hb hr,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (show 0 < b + 1 by positivity) hr,
    Real.Gamma_add_one hb.ne']
  rw [Real.rpow_add (by positivity : 0 < 1 / r), Real.rpow_one]
  field_simp [show (1 / r) ^ b ≠ 0 by positivity, (Real.Gamma_pos_of_pos hb).ne', hr.ne']
  dsimp [r]
  field_simp

private noncomputable def densityKernelMass (b m : ℝ) : ℝ :=
  ∫ S in Ioi 0, strengthDensity b m S * kernelIntegral (Ioo 0 1) S

private theorem densityKernelMass_pos {b m : ℝ} (hb : 0 < b) (hm : 0 < m) :
    0 < densityKernelMass b m := by
  unfold densityKernelMass
  simp only [strengthDensity, mul_assoc, integral_const_mul]
  exact mul_pos (strengthNormalizer_pos hb hm) (weighted_mass_pos hb (div_pos hb hm))

private theorem densityKernelMass_antitone {b₁ b₂ m : ℝ} (hb₁ : 0 < b₁)
    (hb : b₁ < b₂) (hm : 0 < m) :
    densityKernelMass b₂ m ≤ densityKernelMass b₁ m := by
  have hb₂ := hb₁.trans hb
  let p₁ := strengthDensity b₁ m
  let p₂ := strengthDensity b₂ m
  let h := fun S => p₂ S - p₁ S
  have hi₁ := density_integrable hb₁ hm
  have hi₂ := density_integrable hb₂ hm
  have hik (b : ℝ) (hb : 0 < b) :
      IntegrableOn (fun S => strengthDensity b m S * kernelMass S) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((integrableOn_weighted_kernel hb (div_pos hb hm)
      measurableSet_Ioo Ioo_subset_Icc_self measurableSet_Ioi Subset.rfl).const_mul
        (strengthNormalizer b m)) ?_ measurableSet_Ioi
    intro S hS
    dsimp only
    rw [show kernelIntegral (Ioo 0 1) S = kernelMass S from integral_frequencyKernel hS]
    unfold strengthDensity
    ring
  have hI : IntegrableOn (fun S => h S * kernelMass S) (Ioi 0) := by
    convert (hik b₂ hb₂).sub (hik b₁ hb₁) using 1
    funext S
    dsimp [h, p₂, p₁]
    ring
  suffices hle : (∫ S in Ioi 0, h S * kernelMass S) ≤ 0 by
    have hEq (b : ℝ) : densityKernelMass b m = ∫ S in Ioi 0, strengthDensity b m S *
        kernelMass S := by
      unfold densityKernelMass
      apply setIntegral_congr_fun measurableSet_Ioi
      intro S hS
      exact congrArg (strengthDensity b m S * ·) (integral_frequencyKernel hS)
    simp_rw [h, sub_mul] at hle
    rw [integral_sub (hik b₂ hb₂) (hik b₁ hb₁), ← hEq, ← hEq] at hle
    exact sub_nonpos.mp hle
  rcases gamma_sign_interval hb hm (strengthNormalizer_pos hb₁ hm)
      (strengthNormalizer_pos hb₂ hm) with hn | ⟨l, r, hl, hlr, hs⟩
  · apply setIntegral_nonpos measurableSet_Ioi
    intro S hS
    have hS' : 0 < S := hS
    exact mul_nonpos_of_nonpos_of_nonneg (hn S hS)
      ((by positivity : 0 ≤ 1 / (S + 2)).trans (inv_add_le_kernelMass hS))
  let L := secantLine kernelMass l r
  let d := (kernelMass r - kernelMass l) / (r - l)
  have hlin (S : ℝ) :
      h S * L S = (kernelMass l - l * d) * h S + d * (S * h S) := by
    dsimp [L, d, secantLine]
    ring
  have hiH : IntegrableOn h (Ioi 0) := hi₂.sub hi₁
  have hiS : IntegrableOn (fun S => S * h S) (Ioi 0) := by
    simpa only [h, p₁, p₂, mul_sub, Pi.sub_def] using
      (density_integrable_mul_id hb₂ hm).sub (density_integrable_mul_id hb₁ hm)
  have hiL : IntegrableOn (fun S => h S * L S) (Ioi 0) := by
    simp_rw [hlin]
    exact (hiH.const_mul _).add (hiS.const_mul _)
  have hH : (∫ S in Ioi 0, h S) = 0 := by
    rw [show h = fun S => p₂ S - p₁ S from rfl, integral_sub hi₂ hi₁,
      density_mass hb₂ hm, density_mass hb₁ hm, sub_self]
  have hS : (∫ S in Ioi 0, S * h S) = 0 := by
    simp_rw [h, mul_sub]
    rw [integral_sub (density_integrable_mul_id hb₂ hm) (density_integrable_mul_id hb₁ hm),
      density_mean hb₂ hm, density_mean hb₁ hm, sub_self]
  have hzero : (∫ S in Ioi 0, h S * L S) = 0 := by
    simp_rw [hlin]
    rw [integral_add (hiH.const_mul _) (hiS.const_mul _), integral_const_mul, integral_const_mul,
      hH, hS]
    ring
  refine (setIntegral_mono_on hI hiL measurableSet_Ioi ?_).trans_eq hzero
  intro S hSpos
  have hsec := convex_secantLine kernelMass_convex hl hlr hSpos
  rcases le_or_gt l S with hls | hsl
  · rcases le_or_gt S r with hsr | hrs
    · exact mul_le_mul_of_nonneg_left (hsec.1 ⟨hls, hsr⟩) ((hs S hSpos).1 ⟨hls, hsr⟩)
    · exact mul_le_mul_of_nonpos_left (hsec.2 (Or.inr hrs.le))
        ((hs S hSpos).2 (Or.inr hrs.le))
  · exact mul_le_mul_of_nonpos_left (hsec.2 (Or.inl hsl.le))
      ((hs S hSpos).2 (Or.inl hsl.le))

private noncomputable def laplace (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ S in Ioi 0, W S * Real.exp (-S * x)

private theorem laplace_integrable {W : ℝ → ℝ} (hi : IntegrableOn W (Ioi 0))
    {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun S => W S * Real.exp (-S * x)) (Ioi 0) := by
  apply Integrable.mono hi (hi.aestronglyMeasurable.mul (by fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with S hS
  change ‖W S * Real.exp (-S * x)‖ ≤ ‖W S‖
  rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (show 0 < S from hS).le) hx))

private theorem laplace_nonneg_between {W : ℝ → ℝ} (hi : IntegrableOn W (Ioi 0))
    {l r x y z : ℝ} (hlr : l < r)
    (hs : ∀ S > 0, ((l ≤ S ∧ S ≤ r) → 0 ≤ W S) ∧ ((S ≤ l ∨ r ≤ S) → W S ≤ 0))
    (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z)
    (hX : 0 ≤ laplace W x) (hZ : 0 ≤ laplace W z) :
    0 ≤ laplace W y := by
  let E := fun S => Real.exp (-(z - x) * S)
  let p := (y - x) / (z - x)
  have hzx : 0 < z - x := sub_pos.mpr (hxy.trans hyz)
  have hp : 0 < p := div_pos (sub_pos.mpr hxy) hzx
  have hp' : p < 1 := (div_lt_one hzx).2 (by linarith)
  have hE : StrictAnti E := by
    intro S T hST
    apply Real.exp_lt_exp.mpr
    nlinarith [mul_pos hzx (sub_pos.mpr hST)]
  have hle := hE hlr
  let f := fun u => Real.rpow u p
  let B := (f (E l) - f (E r)) / (E l - E r)
  let A := f (E r) - E r * B
  have hB : 0 ≤ B := by
    apply div_nonneg _ (sub_pos.mpr hle).le
    exact sub_nonneg.mpr (Real.rpow_le_rpow (Real.exp_pos _).le hle.le hp.le)
  have hA : 0 ≤ A := by
    have h₁ := Real.rpow_le_rpow_of_nonpos (Real.exp_pos (-(z - x) * r)) hle.le
      (show p - 1 ≤ 0 by linarith)
    have heq (u : ℝ) (hu : 0 < u) : u ^ (p - 1) = u ^ p / u := by
      rw [Real.rpow_sub hu, Real.rpow_one]
    rw [heq _ (Real.exp_pos _), heq _ (Real.exp_pos _)] at h₁
    have h₂ := (div_le_div_iff₀ (Real.exp_pos (-(z - x) * l))
      (Real.exp_pos (-(z - x) * r))).mp h₁
    dsimp [A]
    apply sub_nonneg.mpr
    rw [show E r * B = (E r * (f (E l) - f (E r))) / (E l - E r) by
      simp only [B, mul_div_assoc]]
    apply (div_le_iff₀ (sub_pos.mpr hle)).2
    change f (E l) * E r ≤ f (E r) * E l at h₂
    linarith only [h₂]
  have hconv : ConvexOn ℝ (Ioi 0) (fun u => -f u) :=
    ((Real.strictConcaveOn_rpow hp hp').concaveOn.neg).subset Ioi_subset_Ici_self (convex_Ioi _)
  have hsec (u : ℝ) :
      secantLine (fun u => -f u) (E r) (E l) u = -(A + B * u) := by
    unfold secantLine
    dsimp [A, B]
    rw [show -f (E l) - -f (E r) = -(f (E l) - f (E r)) by ring, neg_div]
    ring
  have hpow (S : ℝ) : f (E S) = Real.exp (-(y - x) * S) := by
    dsimp [f, E, p]
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    field_simp [hzx.ne']
  have hcomb (S : ℝ) : Real.exp (-S * y) =
      Real.exp (-S * x) * f (E S) := by
    rw [hpow, ← Real.exp_add]
    congr 1
    ring
  have hcomb' (S : ℝ) : Real.exp (-S * z) =
      Real.exp (-S * x) * E S := by
    unfold E
    rw [← Real.exp_add]
    congr 1
    ring
  have hpoint (S : ℝ) (hS : 0 < S) :
      (A * (W S * Real.exp (-S * x)) + B * (W S * Real.exp (-S * z))) ≤
        W S * Real.exp (-S * y) := by
    rw [hcomb, hcomb']
    have h := convex_secantLine hconv (Real.exp_pos _) hle (Real.exp_pos (-(z - x) * S))
    rw [hsec] at h
    have hmul : W S * (A + B * E S) ≤ W S * f (E S) := by
      rcases le_or_gt l S with hls | hsl
      · rcases le_or_gt S r with hsr | hrs
        · have he := h.1 ⟨hE.antitone hsr, hE.antitone hls⟩
          exact mul_le_mul_of_nonneg_left (by linarith) ((hs S hS).1 ⟨hls, hsr⟩)
        · have he := h.2 (Or.inl (hE hrs).le)
          exact mul_le_mul_of_nonpos_left (by linarith) ((hs S hS).2 (Or.inr hrs.le))
      · have he := h.2 (Or.inr (hE hsl).le)
        exact mul_le_mul_of_nonpos_left (by linarith) ((hs S hS).2 (Or.inl hsl.le))
    convert mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-S * x)).le using 1 <;> ring
  have hxI := laplace_integrable hi hx
  have hyI := laplace_integrable hi (hx.trans hxy.le)
  have hzI := laplace_integrable hi (hx.trans (hxy.trans hyz).le)
  have h := setIntegral_mono_on ((hxI.const_mul A).add (hzI.const_mul B)) hyI
    measurableSet_Ioi hpoint
  simp only [Pi.add_apply] at h
  rw [integral_add (hxI.const_mul A) (hzI.const_mul B), integral_const_mul, integral_const_mul] at h
  exact (add_nonneg (mul_nonneg hA hX) (mul_nonneg hB hZ)).trans h

private theorem laplace_fubini {W : ℝ → ℝ} (hw : Measurable W) (hi : IntegrableOn W (Ioi 0))
    {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (laplace W) (Ioc x 1) ∧
      (∫ u in Ioc x 1, laplace W u) =
        ∫ S in Ioi 0, W S * ∫ u in Ioc x 1, Real.exp (-S * u) := by
  let instFinite : IsFiniteMeasure (volume.restrict (Ioc x 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hnorm := hi.abs.mul_prod
    (integrable_const (μ := volume.restrict (Ioc x 1)) (1 : ℝ))
  have hF : Integrable (fun q : ℝ × ℝ => W q.1 * Real.exp (-q.1 * q.2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc x 1))) := by
    apply hnorm.mono' (by fun_prop)
    rw [Measure.ae_prod_iff_ae_ae (by apply measurableSet_le <;> fun_prop)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with S hS
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [norm_mul, Real.norm_eq_abs (W S), Real.norm_eq_abs (Real.exp _),
      abs_of_pos (Real.exp_pos _), mul_one]
    have hS' : 0 < S := hS
    have hu' : 0 ≤ u := hx.trans hu.1.le
    exact mul_le_of_le_one_right (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hS'.le) hu'))
  refine ⟨hF.integral_prod_right, ?_⟩
  unfold laplace
  rw [← integral_integral_swap hF]
  simp only [integral_const_mul]

private theorem tail_integral_nonpos {H D : ℝ → ℝ} {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hH : IntegrableOn H (Ioc 0 1)) (hD : IntegrableOn D (Ioc 0 1))
    (hformula : ∀ x ∈ Icc (0 : ℝ) 1, D x = ∫ u in Ioc x 1, H u)
    (hzero : 0 ≤ D 0) (hmass : (∫ x in Ioc 0 1, D x) = 0)
    (hinterval : ∀ x y z, 0 ≤ x → x < y → y < z → z ≤ 1 → 0 < H x → 0 < H z → 0 ≤ H y) :
    (∫ x in Ioc a 1, D x) ≤ 0 := by
  have hsplit {f : ℝ → ℝ} {l m r : ℝ} (hl : l ≤ m) (hr : m ≤ r)
      (hi : IntegrableOn f (Ioc l r)) :
      (∫ x in Ioc l r, f x) = (∫ x in Ioc l m, f x) + ∫ x in Ioc m r, f x := by
    rw [← Ioc_union_Ioc_eq_Ioc hl hr,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hi.mono_set (Ioc_subset_Ioc_right hr)) (hi.mono_set (Ioc_subset_Ioc_left hl))]
  have hpos {f : ℝ → ℝ} {l r : ℝ} (h : 0 < ∫ x in Ioc l r, f x) :
      ∃ x ∈ Ioc l r, 0 < f x := by
    by_contra! hn
    exact h.not_ge (setIntegral_nonpos measurableSet_Ioc hn)
  have hneg {f : ℝ → ℝ} {l r : ℝ} (h : (∫ x in Ioc l r, f x) < 0) :
      ∃ x ∈ Ioc l r, f x < 0 := by
    by_contra! hn
    exact h.not_ge (setIntegral_nonneg measurableSet_Ioc hn)
  by_contra! ht
  have hhead : (∫ x in Ioc 0 a, D x) < 0 := by
    rw [hsplit ha.1.le ha.2.le hD] at hmass
    linarith
  obtain ⟨u, hu, huD⟩ := hneg hhead
  obtain ⟨v, hv, hvD⟩ := hpos ht
  have huv := hu.2.trans_lt hv.1
  have hDu := hformula u ⟨hu.1.le, hu.2.trans ha.2.le⟩
  have hDv := hformula v ⟨(ha.1.trans hv.1).le, hv.2⟩
  rw [hformula 0 ⟨le_rfl, zero_le_one⟩, hsplit hu.1.le (hu.2.trans ha.2.le) hH] at hzero
  have hDu' := hDu
  rw [hsplit huv.le hv.2 (hH.mono_set (Ioc_subset_Ioc_left hu.1.le))] at hDu'
  obtain ⟨x, hx, hxH⟩ := hpos (show 0 < ∫ t in Ioc 0 u, H t by linarith)
  obtain ⟨y, hy, hyH⟩ := hneg (show (∫ t in Ioc u v, H t) < 0 by linarith)
  obtain ⟨z, hz, hzH⟩ := hpos (show 0 < ∫ t in Ioc v 1, H t by linarith)
  exact hyH.not_ge (hinterval x y z hx.1.le (hx.2.trans_lt hy.1)
    (hy.2.trans_lt hz.1) hz.2 hxH hzH)

private noncomputable def densityProfile (b m x : ℝ) : ℝ :=
  (∫ S in Ioi 0, strengthDensity b m S * frequencyKernel S x) / densityKernelMass b m

private theorem densityProfile_eq {b m : ℝ} (x : ℝ) :
    densityProfile b m x = (strengthNormalizer b m / densityKernelMass b m) *
      ∫ S in Ioi 0, strengthWeight b (b / m) S * frequencyKernel S x := by
  simp only [densityProfile, strengthDensity, mul_assoc, integral_const_mul]
  ring

private theorem densityProfile_integrable {b m : ℝ} (hb : 0 < b) (hm : 0 < m) :
    IntegrableOn (densityProfile b m) (Ioc 0 1) := by
  rw [show densityProfile b m = _ from funext (densityProfile_eq (b := b) (m := m))]
  exact (kernel_joint_integrable hb (div_pos hb hm) measurableSet_Ioc measurableSet_Ioi
    Ioc_subset_Icc_self Subset.rfl).integral_prod_right.const_mul _

private theorem integral_densityProfile {b m : ℝ} (hb : 0 < b) (hm : 0 < m) {A : Set ℝ}
    (hA : MeasurableSet A) (hAsub : A ⊆ Icc 0 1) :
    (∫ x in A, densityProfile b m x) =
      (∫ S in Ioi 0, strengthWeight b (b / m) S * kernelIntegral A S) /
        (∫ S in Ioi 0, strengthWeight b (b / m) S * kernelIntegral (Ioo 0 1) S) := by
  simp_rw [densityProfile_eq]
  rw [integral_const_mul,
    kernel_fubini hb (div_pos hb hm) hA measurableSet_Ioi hAsub Subset.rfl]
  have hc := (strengthNormalizer_pos hb hm).ne'
  have hk := (weighted_mass_pos hb (div_pos hb hm)).ne'
  unfold densityKernelMass
  simp only [strengthDensity, mul_assoc, integral_const_mul]
  field_simp [hc, hk]

private theorem densityProfile_mass {b m : ℝ} (hb : 0 < b) (hm : 0 < m) :
    (∫ x in Ioc 0 1, densityProfile b m x) = 1 := by
  rw [integral_Ioc_eq_integral_Ioo, integral_densityProfile hb hm measurableSet_Ioo
    Ioo_subset_Icc_self, div_self (weighted_mass_pos hb (div_pos hb hm)).ne']

private theorem densityProfile_zero {b m : ℝ} (hb : 0 < b) (hm : 0 < m) :
    densityProfile b m 0 = 1 / densityKernelMass b m := by
  unfold densityProfile
  congr 1
  rw [← density_mass hb hm]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro S hS
  have hz : frequencyKernel S 0 = 1 := by
    have hn := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hS))).ne'
    simp [frequencyKernel, hn]
  simp [hz]

private theorem gamma_share_eq_profile {b m a : ℝ} (hb : 0 < b) (hm : 0 < m)
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    varianceShare (selectionGamma b m) 0 (Ioi a) univ =
      ∫ x in Ioc a 1, densityProfile b m x := by
  have hA : Ioi a ∩ Ioo (0 : ℝ) 1 = Ioo a 1 :=
    Set.ext fun x => ⟨fun hx => ⟨hx.1, hx.2.2⟩,
      fun hx => ⟨hx.1, ha.1.trans hx.1, hx.2⟩⟩
  have hsub : Ioo a 1 ⊆ Icc 0 1 := fun x hx => ⟨(ha.1.trans hx.1).le, hx.2.le⟩
  rw [gamma_share_eq hb hm (τ := 0) le_rfl measurableSet_Ioi MeasurableSet.univ,
    hA, univ_inter, mul_zero, add_zero, integral_Ioc_eq_integral_Ioo,
    integral_densityProfile hb hm measurableSet_Ioo hsub]

private theorem kernelRate_le {S : ℝ} (hS : 0 < S) : S / (1 - Real.exp (-S)) ≤ 1 + S := by
  have he := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hS))
  have hb : (1 + S) * Real.exp (-S) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos S)]
    simpa only [add_comm] using Real.add_one_le_exp S
  exact (div_le_iff₀ he).2 (by linarith [hb])

private theorem gamma_shape_antitone {a m : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) :
    AntitoneOn (fun b => varianceShare (selectionGamma b m) 0 (Ioi a) univ)
      (Ici (1 / 5)) := by
  intro b₁ hb₁ b₂ hb₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  have hb₁' : 0 < b₁ := lt_of_lt_of_le (by norm_num) hb₁
  have hb₂' : 0 < b₂ := lt_of_lt_of_le (by norm_num) hb₂
  let M₁ := densityKernelMass b₁ m
  let M₂ := densityKernelMass b₂ m
  have hM₁ : 0 < M₁ := densityKernelMass_pos hb₁' hm
  have hM₂ : 0 < M₂ := densityKernelMass_pos hb₂' hm
  let D := fun x => densityProfile b₂ m x - densityProfile b₁ m x
  let w := fun S => strengthDensity b₂ m S / M₂ - strengthDensity b₁ m S / M₁
  let W := fun S => w S * (S / (1 - Real.exp (-S)))
  have hw : IntegrableOn w (Ioi 0) :=
    ((density_integrable hb₂' hm).div_const _).sub ((density_integrable hb₁' hm).div_const _)
  have hSw : IntegrableOn (fun S => S * w S) (Ioi 0) := by
    simpa only [IntegrableOn, w, mul_sub, mul_div_assoc, Pi.sub_def] using
      ((density_integrable_mul_id hb₂' hm).div_const M₂).sub
        ((density_integrable_mul_id hb₁' hm).div_const M₁)
  have hmeas : Measurable W := by
    unfold W w strengthDensity strengthWeight
    fun_prop
  have hWI : IntegrableOn W (Ioi 0) := by
    apply (hw.abs.add hSw.abs).mono' hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with S hS
    have he := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hS))
    have hp := div_pos hS he
    have hS' : 0 < S := hS
    change |w S * (S / (1 - Real.exp (-S)))| ≤ |w S| + |S * w S|
    rw [abs_mul, abs_of_pos hp, abs_mul, abs_of_pos hS']
    linarith [mul_le_mul_of_nonneg_left (kernelRate_le hS) (abs_nonneg (w S))]
  have hD0 : 0 ≤ D 0 := by
    dsimp [D]
    rw [densityProfile_zero hb₂' hm, densityProfile_zero hb₁' hm]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hM₂
      (densityKernelMass_antitone hb₁' hlt hm))
  have hD₂ := densityProfile_integrable hb₂' hm
  have hD₁ := densityProfile_integrable hb₁' hm
  have hDiet : IntegrableOn D (Ioc 0 1) := hD₂.sub hD₁
  have hDO : (∫ x in Ioc 0 1, D x) = 0 := by
    rw [show D = fun x => densityProfile b₂ m x - densityProfile b₁ m x from rfl,
      integral_sub hD₂ hD₁, densityProfile_mass hb₂' hm, densityProfile_mass hb₁' hm, sub_self]
  have hform (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : D x = ∫ u in Ioc x 1, laplace W u := by
    have hi (b : ℝ) (hb : 0 < b) :
        IntegrableOn (fun S => strengthDensity b m S * frequencyKernel S x) (Ioi 0) := by
      apply Integrable.mono (density_integrable hb hm)
      · have hk : Measurable (fun S : ℝ => frequencyKernel S x) :=
          measurable_frequencyKernel.comp (measurable_id.prodMk measurable_const)
        exact (density_integrable hb hm).aestronglyMeasurable.mul hk.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with S hS
        rw [norm_mul, Real.norm_eq_abs (frequencyKernel _ _),
          abs_of_nonneg (frequencyKernel_nonneg hS hx.2)]
        exact mul_le_of_le_one_right (norm_nonneg _) (frequencyKernel_le_one hS hx.1)
    rw [(laplace_fubini hmeas hWI hx.1).2]
    simp only [D, densityProfile, ← integral_div]
    rw [← integral_sub ((hi b₂ hb₂').div_const _) ((hi b₁ hb₁').div_const _)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro S hS
    dsimp [W, w]
    rw [frequencyKernel_eq_integral hS hx.2]
    ring
  have hinterval : ∀ x y z, 0 ≤ x → x < y → y < z → z ≤ 1 →
      0 < laplace W x → 0 < laplace W z → 0 ≤ laplace W y := by
    have cpos (b : ℝ) (hb : 0 < b) :
        0 < strengthNormalizer b m / densityKernelMass b m :=
      div_pos (strengthNormalizer_pos hb hm) (densityKernelMass_pos hb hm)
    let h := fun S =>
      strengthNormalizer b₂ m / M₂ * strengthWeight b₂ (b₂ / m) S -
      strengthNormalizer b₁ m / M₁ * strengthWeight b₁ (b₁ / m) S
    have heq (S : ℝ) : w S = h S := by
      dsimp [w, h, strengthDensity]
      ring
    rcases gamma_sign_interval hlt hm (cpos b₁ hb₁') (cpos b₂ hb₂') with hn |
      ⟨l, r, hl, hlr, hs⟩
    · intro x y z hx _ _ _ hxpos _
      have hno : laplace W x ≤ 0 := by
        apply setIntegral_nonpos measurableSet_Ioi
        intro S hS
        have hp : 0 ≤ S / (1 - Real.exp (-S)) :=
          (div_pos hS (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hS)))).le
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by rw [heq]; exact hn S hS) hp) (Real.exp_pos _).le
      exact (hxpos.not_ge hno).elim
    · intro x y z hx hxy hyz _ hxpos hzpos
      apply laplace_nonneg_between hWI hlr _ hx hxy hyz hxpos.le hzpos.le
      intro S hS
      have hp : 0 ≤ S / (1 - Real.exp (-S)) :=
        (div_pos hS (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hS)))).le
      simp only [W, heq]
      exact ⟨fun hB => mul_nonneg ((hs S hS).1 hB) hp,
        fun hB => mul_nonpos_of_nonpos_of_nonneg ((hs S hS).2 hB) hp⟩
  have h := tail_integral_nonpos ha (laplace_fubini hmeas hWI (x := 0) le_rfl).1
    hDiet hform hD0 hDO hinterval
  change varianceShare (selectionGamma b₂ m) 0 (Ioi a) univ ≤
    varianceShare (selectionGamma b₁ m) 0 (Ioi a) univ
  rw [gamma_share_eq_profile hb₂' hm ha, gamma_share_eq_profile hb₁' hm ha]
  simp only [D] at h
  rw [integral_sub (hD₂.mono_set (Ioc_subset_Ioc_left ha.1.le))
    (hD₁.mono_set (Ioc_subset_Ioc_left ha.1.le))] at h
  exact sub_nonpos.mp h

set_option linter.unusedVariables false in
/-- **Shares of trait variance under the pleiotropic scaling model.** The pleiotropic scaling
model of Eyre-Walker, *PNAS* 107 (2010), 1752–1756,
https://doi.org/10.1073/pnas.0906182107, Model equations 1, 3, 6 and 7, Results and Discussion.

For $0 < N_e$, $0 < c$, $0 \le \tau$, $0 \le \sigma$, and a measurable $g$, nonnegative on
$(0, \infty)$ with $\int_{(0, \infty)} g = 1$, such that
$g(S)\, \mathrm{varianceWeight}(\tau, S, x)$ is integrable in $S > 0$ for each $x \in (0, 1)$ and
jointly on $(0, \infty) \times (0, 1)$, and with $0 < \mathrm{baseTotal}(g, \tau)$, the following
hold. For $S > 0$ and $n = 0, 1, 2$ the genotype fitnesses are $1 - n S / (4 N_e)$. For $S > 0$ and
both values of the flag $\mathit{fitness}$, $\mathrm{effectSecondMoment}(\mathit{fitness}, \tau,
\sigma, S) = (1 + \sigma^2) S^{2\tau}$. For $S \ge 0$ and $0 < x < 1$,
$\mathrm{selectionGreen}(-S/2, p, x) / p$ tends to $\mathrm{mutationSojourn}(S, x)$ as $p \to 0^+$,
and $\mathrm{mutationSojourn}(S, x)$ equals $2 (e^{-Sx} - e^{-S}) / ((1 - e^{-S}) x (1 - x))$ for
$S > 0$ and $2 / x$ for $S = 0$. Also, for both values of $\mathit{fitness}$ and $0 < x < 1$,
$\mathrm{traitSpectrum}(g, c, \tau, \sigma, x, \mathit{fitness}) = c (1 + \sigma^2)\,
\mathrm{baseSpectrum}(g, \tau, x)$, and $\mathrm{traitTotal}(g, c, \tau, \sigma, \mathit{fitness}) =
c (1 + \sigma^2)\, \mathrm{baseTotal}(g, \tau)$. So $\mathrm{normalizedSpectrum}(g, c, \tau, \sigma,
x, \mathit{fitness}) = \mathrm{baseSpectrum}(g, \tau, x) / \mathrm{baseTotal}(g, \tau)$ for
$0 < x < 1$ does not depend on $\sigma$, and for $\tau = 1$ it equals the fitness case with
$\tau = 1$, $\sigma = 0$.

A stationary diploid Wright–Fisher population has semidominant deleterious alleles with fitnesses
$1$, $1 - s$, $1 - 2s$ and additive trait effects $0$, $z$, $2z$, where $S = 4 N_e s$, and
$z = \delta S^{\tau} (1 + \varepsilon)$ with a random sign $\delta$, an exponent $\tau$ and Gaussian
noise $\varepsilon$. The trait is not itself selected. The product noise law gives independent
Gaussian noise and an independent fair sign (fixed positive sign for the fitness comparison). The
conditional moment is specified at each positive strength by integrating this law. The entrance
normalization of the existing diffusion Green function specifies mutation input. This is an analytic
diffusion/balance statement, without constructing a stochastic population.

The density and integrability assumptions ensure finite variance; positive noise-free total
variance makes normalization meaningful. They do not assume the claimed moment or spectrum.
At $\tau = 0$ the full effect law is independent of strength. For $\tau = 0$ and Gamma shape $0.20$
with means $30$ and $3000$, at every frequency cutoff $a \in (0, 1)$, nearly-neutral strengths
$S \le 1$ supply more than half the variance above $a$. For $\tau = 0$, each such cutoff and each of
these means, the high-frequency share is antitone in shape on the explicit interval
$[0.20, \infty)$. These Gamma refinements make precise the neutral/nearly-neutral interpretation and
the shape comparison accompanying the source's Figure 3.

For $\tau = 1$ in the Gamma family with shape $0.20$, for every cutoff $a \in (0, 1)$ there is a
positive large-mean threshold $M$, allowed to depend on $a$, such that all $m \ge M$ put more than
half the total variance at frequencies $(0, a)$ and strengths $S > 1$. The variance share at common
frequencies $[a, 1)$ is less than half. Thus the rare-frequency concentration holds for arbitrarily
small positive cutoffs. Strong selection means $S > 1$, the scaled drift/selection boundary, and
'most' means strictly more than half. -/
public theorem pleiotropicScaling
    (Nₑ c τ σ : ℝ) (g : ℝ → ℝ)
    (hN : 0 < Nₑ) (hc : 0 < c) (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (hg : Measurable g) (hgNonneg : ∀ S ∈ Ioi (0 : ℝ), 0 ≤ g S)
    (hgMass : ∫ S in Ioi (0 : ℝ), g S = 1)
    (hgIntegrable : IntegrableOn g (Ioi 0))
    (hSlices : ∀ x ∈ Ioo (0 : ℝ) 1,
      IntegrableOn (fun S => g S * varianceWeight τ S x) (Ioi 0))
    (hJoint : Integrable (fun q : ℝ × ℝ => g q.1 * varianceWeight τ q.1 q.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 1))))
    (hTotal : 0 < baseTotal g τ) :
    (∀ S > 0, ∀ n : Fin 3,
      genotypeFitness Nₑ S n = 1 - (n.val : ℝ) * (S / (4 * Nₑ))) ∧
    (∀ S > 0, ∀ fitness : Bool,
      effectSecondMoment fitness τ σ S = (1 + σ ^ 2) * Real.rpow S (2 * τ)) ∧
    (∀ S ≥ 0, ∀ x ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun p =>
        MathlibExt.Biology.PopulationGenetics.Diffusion.selectionGreen (-S / 2) p x / p)
        (𝓝[>] (0 : ℝ)) (𝓝 (mutationSojourn S x))) ∧
    (∀ S > 0, ∀ x ∈ Ioo (0 : ℝ) 1,
      mutationSojourn S x =
        2 * (Real.exp (-S * x) - Real.exp (-S)) /
          ((1 - Real.exp (-S)) * x * (1 - x))) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, mutationSojourn 0 x = 2 / x) ∧
    (∀ fitness : Bool, ∀ x ∈ Ioo (0 : ℝ) 1,
      traitSpectrum g c τ σ x fitness = c * (1 + σ ^ 2) * baseSpectrum g τ x) ∧
    (∀ fitness : Bool,
      traitTotal g c τ σ fitness = c * (1 + σ ^ 2) * baseTotal g τ) ∧
    (∀ fitness : Bool, ∀ x ∈ Ioo (0 : ℝ) 1,
      normalizedSpectrum g c τ σ x fitness = baseSpectrum g τ x / baseTotal g τ) ∧
    (τ = 1 → ∀ x ∈ Ioo (0 : ℝ) 1,
      normalizedSpectrum g c τ σ x false = normalizedSpectrum g c 1 0 x true) ∧
    (∀ S > 0, ∀ fitness : Bool,
      Measure.map (fun w : ℝ × ℝ => traitEffect 0 S w.1 w.2) (effectNoise fitness σ) =
        Measure.map (fun w : ℝ × ℝ => w.1 * (1 + w.2)) (effectNoise fitness σ)) ∧
    (∀ fitness : Bool,
      IndepFun (fun w : ℝ × (ℝ × ℝ) => w.1)
        (fun w : ℝ × (ℝ × ℝ) => traitEffect 0 w.1 w.2.1 w.2.2)
        (modelLaw g fitness σ)) ∧
    (∀ a ∈ Ioo (0 : ℝ) 1, ∀ m : ℝ, m = 3000 ∨ m = 30 →
      varianceShare (selectionGamma (1 / 5) m) 0 (Ioi a) (Iic 1) >
        varianceShare (selectionGamma (1 / 5) m) 0 (Ioi a) univ / 2 ∧
      AntitoneOn (fun β => varianceShare (selectionGamma β m) 0 (Ioi a) univ)
        (Ici (1 / 5))) ∧
    (∀ a ∈ Ioo (0 : ℝ) 1, ∃ M > 0, ∀ m ≥ M,
      varianceShare (selectionGamma (1 / 5) m) 1 (Ioo 0 a) (Ioi 1) > 1 / 2 ∧
      varianceShare (selectionGamma (1 / 5) m) 1 (Ici a) univ < 1 / 2)
    := by
  refine ⟨fun S _ n => rfl, fun S hS fitness => moment_eq fitness τ σ S hS, ?_,
    fun _ hS _ hx => sojourn_pos_strength hS hx, fun _ hx => sojourn_neutral hx,
    fun fitness x _ => traitSpectrum_eq g c τ σ x fitness,
    traitTotal_eq g c τ σ,
    fun fitness x _ => normalizedSpectrum_eq g c τ σ x fitness hc, ?_, ?_,
    fun fitness => zero_effect_independent g fitness σ hg hgNonneg hgMass hgIntegrable,
    ?_, fun _ ha => gamma_strong_rare ha⟩
  · intro S _ x hx
    rw [sojourn_eq hx]
    exact sojourn_limit S hx
  · intro hτ₁ x _
    rw [normalizedSpectrum_eq g c τ σ x false hc,
      normalizedSpectrum_eq g c 1 0 x true hc, hτ₁]
  · intro S _ fitness
    simp only [zero_effect]
  · intro a ha m hm
    have hm' : 30 ≤ m := by rcases hm with rfl | rfl <;> norm_num
    exact ⟨gamma_nearly_neutral ha hm', gamma_shape_antitone ha (by linarith)⟩

end WantedExt.Biology.PleiotropicScalingWanted
