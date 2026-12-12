/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Copula.Archimedean
public import MathlibExt.Probability.Copula.Basic
public import MathlibExt.Probability.Statistics.Survival.PetersonBounds
public import Mathlib.Probability.Kernel.Disintegration.CondCDF
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import MathlibExt.Probability.CdfContinuityPoints
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Observed-data density under copula-dependent censoring

A survival time `T` and a censoring time `C` with joint law `μ` on `ℝ × ℝ` are observed through
`Y = min(T, C)` and `Δ = 1{T ≤ C}`, whose joint law is `jointCensoredObsLaw μ`. When the margins
of `μ` have densities `f_T` and `f_C`, the copula `𝒞` of `μ` (Sklar's theorem,
`exists_unique_isCopula_measureReal_Iic_prod`) describes the dependence between `T` and `C`. If
moreover `μ` has a joint density and `𝒞` has continuous first partial derivatives
`h_{C|T}(v | u) = ∂𝒞/∂u (u, v)` and `h_{T|C}(u | v) = ∂𝒞/∂v (u, v)` on `(0, 1)²`, then the two
sub-distributions `B ↦ P(Y ∈ B, Δ = δ)` have the densities
`f_{Y,Δ}(y, 1) = {1 - h_{C|T}(F_C(y) | F_T(y))} f_T(y)` and
`f_{Y,Δ}(y, 0) = {1 - h_{T|C}(F_T(y) | F_C(y))} f_C(y)`, where `F_T` and `F_C` are the marginal
distribution functions.

## Main results

* `copula_dependent_censoring_observed_density`: for a probability measure `μ` on `ℝ × ℝ` whose
  margins have measurable densities `f_T, f_C ≥ 0`: Sklar's theorem for `μ`; the law of `(U, U)`
  for `U` uniform on `[0, 1]`, whose margins have densities but whose ties have probability one
  and whose copula `min(u, v)` is not differentiable on the diagonal; under a joint density and a
  copula with continuous first partial derivatives on `(0, 1)²`, `P(T = C) = 0`, the conditional
  distribution function `condCDF μ t c = h_{C|T}(F_C(c) | F_T(t))` for `μ.fst`-almost every `t`,
  `F_Y(y) = F_T(y) + F_C(y) - 𝒞(F_T(y), F_C(y))` and the two densities above; the partial
  derivatives of `archimedeanCopula ψ` on the region `ψ(u) + ψ(v) < ψ(0)` of `(0, 1]²`, where the
  derivatives involved exist; and the classical densities `f_T(y) {1 - F_C(y)}` and
  `f_C(y) {1 - F_T(y)}` under independence.

## Implementation notes

The density of `P(Y ∈ ·, Δ = 1)` at `y` is `∫_{[y, ∞)} f(y, c) dc` by Fubini's theorem. For each
`c`, the Lebesgue differentiation theorem (`LocallyIntegrable.ae_hasDerivAt_integral`) and the
chain rule applied to `P(T ≤ t, C ≤ c) = 𝒞(F_T(t), F_C(c))` give
`∫_{(-∞, c]} f(t, c') dc' = h_{C|T}(F_C(c) | F_T(t)) f_T(t)` for almost every `t`. Continuity of
`h_{C|T}` and of both sides in `c` upgrades this to all `c` at once off one null set of `t`, which
is what the diagonal `c = t` needs. The case `Δ = 0` follows by exchanging `T` and `C`.

## References

* C. Czado and I. Van Keilegom, *Dependent censoring based on parametric copulas*, Biometrika 110
  (2023), 721–738, <https://doi.org/10.1093/biomet/asac067>, Sections 2 and 3 and the Appendix;
  checked against the open-access preprint arXiv:2104.06872.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.CountingProcess.ContinuousTime

open MeasureTheory ProbabilityTheory Set Filter Topology MathlibExt.Probability
open scoped ENNReal

/-! ### Lebesgue differentiation and continuity of `x ↦ ∫_{(-∞, x]} g` -/

-- For an integrable `g`, `x ↦ ∫_{(-∞, x]} g` has derivative `g x` at almost every `x`.
private theorem ae_hasDerivAt_integral_Iic {g : ℝ → ℝ} (hg : Integrable g) :
    ∀ᵐ x, HasDerivAt (fun x => ∫ t in Iic x, g t) (g x) x := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg.locallyIntegrable] with x hx
  have h : (fun x => ∫ t in Iic x, g t) =
      fun x => (∫ t in Iic (0 : ℝ), g t) + ∫ t in (0 : ℝ)..x, g t := by
    funext y
    rw [← intervalIntegral.integral_Iic_sub_Iic hg.integrableOn hg.integrableOn]
    ring
  rw [h]
  exact (hx 0).const_add _

-- For an integrable `g`, `x ↦ ∫_{(-∞, x]} g` is continuous.
private theorem continuous_integral_Iic {g : ℝ → ℝ} (hg : Integrable g) :
    Continuous fun x => ∫ t in Iic x, g t := by
  have h : (fun x => ∫ t in Iic x, g t) =
      fun x => (∫ t in Iic (0 : ℝ), g t) + ∫ t in (0 : ℝ)..x, g t := by
    funext y
    rw [← intervalIntegral.integral_Iic_sub_Iic hg.integrableOn hg.integrableOn]
    ring
  rw [h]
  exact continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable) 0)

-- Two functions continuous at `c` that agree at every rational agree at `c`.
private theorem eq_of_continuousAt_of_forall_rat {φ₁ φ₂ : ℝ → ℝ} {c : ℝ} (h₁ : ContinuousAt φ₁ c)
    (h₂ : ContinuousAt φ₂ c) (h : ∀ q : ℚ, φ₁ q = φ₂ q) : φ₁ c = φ₂ c := by
  set s := range ((↑) : ℚ → ℝ)
  have : (𝓝[s] c).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (Rat.denseRange_cast c)
  have t1 : Tendsto φ₁ (𝓝[s] c) (𝓝 (φ₁ c)) := h₁.tendsto.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto φ₁ (𝓝[s] c) (𝓝 (φ₂ c)) := by
    refine (h₂.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨q, rfl⟩ := hx
    exact (h q).symm
  exact tendsto_nhds_unique t1 t2

/-! ### The joint density -/

-- The real version of the joint density `dμ / d(Lebesgue)` of a measure on `ℝ × ℝ`.
private noncomputable def dens (μ : Measure (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  (μ.rnDeriv volume p).toReal

private theorem dens_nonneg (μ : Measure (ℝ × ℝ)) (p : ℝ × ℝ) : 0 ≤ dens μ p :=
  ENNReal.toReal_nonneg

private theorem measurable_dens (μ : Measure (ℝ × ℝ)) : Measurable (dens μ) :=
  (Measure.measurable_rnDeriv μ volume).ennreal_toReal

private theorem integrable_dens (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    Integrable (dens μ) ((volume : Measure ℝ).prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact Measure.integrable_toReal_rnDeriv

private theorem measureReal_eq_setIntegral_dens {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) (S : Set (ℝ × ℝ)) : μ.real S = ∫ p in S, dens μ p := by
  rw [Measure.volume_eq_prod] at hμ ⊢
  rw [← Measure.setIntegral_toReal_rnDeriv hμ S]
  rfl

private theorem measureReal_prod_eq_integral_dens {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) (A B : Set ℝ) :
    μ.real (A ×ˢ B) = ∫ t in A, ∫ c in B, dens μ (t, c) := by
  rw [measureReal_eq_setIntegral_dens hμ, Measure.volume_eq_prod]
  exact setIntegral_prod _ (integrable_dens μ).integrableOn

-- For almost every `t`, the section `c ↦ dens μ (t, c)` is integrable.
private theorem ae_integrable_dens_section (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    ∀ᵐ t, Integrable fun c => dens μ (t, c) :=
  (integrable_dens μ).prod_right_ae

-- The section integrals `t ↦ ∫_B dens μ (t, c) dc` are integrable.
private theorem integrable_integral_dens (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (B : Set ℝ) :
    Integrable fun t => ∫ c in B, dens μ (t, c) := by
  have h : Integrable (dens μ) ((volume : Measure ℝ).prod (volume.restrict B)) :=
    (integrable_dens μ).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  exact h.integral_prod_left

-- A real marginal density, as an integrable function whose set integrals are the masses.
private theorem integrable_of_withDensity {m : Measure ℝ} [IsFiniteMeasure m] {g : ℝ → ℝ}
    (hg0 : ∀ t, 0 ≤ g t) (hgm : Measurable g)
    (hm : m = volume.withDensity fun t => ENNReal.ofReal (g t)) : Integrable g := by
  refine ⟨hgm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg0), ← setLIntegral_univ,
    ← withDensity_apply _ MeasurableSet.univ, ← hm]
  exact measure_lt_top m univ

private theorem measureReal_eq_setIntegral_of_withDensity {m : Measure ℝ} [IsFiniteMeasure m]
    {g : ℝ → ℝ} (hg0 : ∀ t, 0 ≤ g t) (hgm : Measurable g)
    (hm : m = volume.withDensity fun t => ENNReal.ofReal (g t)) {A : Set ℝ} (hA : MeasurableSet A) :
    m.real A = ∫ t in A, g t := by
  rw [measureReal_def, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg0)
    hgm.aestronglyMeasurable, hm, withDensity_apply _ hA]

-- The section integral of the joint density is the marginal density, almost everywhere.
private theorem ae_integral_dens_eq {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] (hμ : μ ≪ volume)
    {fT : ℝ → ℝ} (hfT0 : ∀ t, 0 ≤ fT t) (hfTm : Measurable fT)
    (hfT : μ.fst = volume.withDensity fun t => ENNReal.ofReal (fT t)) :
    ∀ᵐ t, ∫ c, dens μ (t, c) = fT t := by
  have hint : Integrable fT := integrable_of_withDensity hfT0 hfTm hfT
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := volume) (fun s _ _ => ?_)
    (fun s _ _ => ?_) (fun s hs _ => ?_)
  · have h := integrable_integral_dens μ univ
    simp only [Measure.restrict_univ] at h
    exact h.integrableOn
  · exact hint.integrableOn
  · rw [← measureReal_eq_setIntegral_of_withDensity hfT0 hfTm hfT hs, measureReal_def,
      Measure.fst_apply hs, ← prod_univ, ← measureReal_def, measureReal_prod_eq_integral_dens hμ]
    simp

/-! ### Null sets from the probability integral transform -/

-- A probability measure with a density has a continuous distribution function.
private theorem continuous_cdf_of_withDensity {m : Measure ℝ} [IsProbabilityMeasure m] {g : ℝ → ℝ}
    (hm : m = volume.withDensity fun t => ENNReal.ofReal (g t)) : Continuous (cdf m) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine (CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero m x).2 ?_
  rw [hm]
  exact withDensity_absolutelyContinuous _ _ Real.volume_singleton

-- A continuous distribution function lies in `(0, 1)` almost surely.
private theorem measure_cdf_notMem_Ioo {m : Measure ℝ} [IsProbabilityMeasure m]
    (hm : Continuous (cdf m)) : m {x | cdf m x ∉ Ioo (0 : ℝ) 1} = 0 := by
  have h := congrArg (fun ν : Measure ℝ => ν (Ioo (0 : ℝ) 1)ᶜ) (map_cdf_eq_uniform m hm)
  simp only [Measure.map_apply (monotone_cdf m).measurable measurableSet_Ioo.compl,
    Measure.restrict_apply measurableSet_Ioo.compl] at h
  change m ((fun x => cdf m x) ⁻¹' (Ioo (0 : ℝ) 1)ᶜ) = 0
  rw [h]
  refine measure_mono_null (t := {0, 1}) ?_ ((Set.toFinite _).measure_zero _)
  rintro x ⟨hx, hx'⟩
  simp only [mem_compl_iff, mem_Ioo, not_and, not_lt] at hx
  simp only [mem_Icc] at hx'
  rcases eq_or_lt_of_le hx'.1 with h0 | h0
  · exact Or.inl h0.symm
  · exact Or.inr (le_antisymm hx'.2 (hx h0))

-- A density vanishes almost everywhere where the distribution function is `0` or `1`.
private theorem ae_eq_zero_of_cdf_notMem_Ioo {m : Measure ℝ} [IsProbabilityMeasure m] {g : ℝ → ℝ}
    (hg0 : ∀ t, 0 ≤ g t) (hgm : Measurable g)
    (hm : m = volume.withDensity fun t => ENNReal.ofReal (g t)) :
    ∀ᵐ t, cdf m t ∉ Ioo (0 : ℝ) 1 → g t = 0 := by
  have hE : MeasurableSet {x | cdf m x ∉ Ioo (0 : ℝ) 1} :=
    (monotone_cdf m).measurable measurableSet_Ioo.compl
  have h2 : ∫⁻ t in {x | cdf m x ∉ Ioo (0 : ℝ) 1}, ENNReal.ofReal (g t) = 0 := by
    rw [← withDensity_apply _ hE, ← hm]
    exact measure_cdf_notMem_Ioo (continuous_cdf_of_withDensity hm)
  filter_upwards [(setLIntegral_eq_zero_iff hE hgm.ennreal_ofReal).1 h2] with t ht ht'
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 (ht ht')) (hg0 t)

-- For almost every `t`, the section of the joint density carries no mass where the second
-- distribution function is `0` or `1`.
private theorem ae_setIntegral_dens_cdf_snd_notMem {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume) (hC : Continuous (cdf μ.snd)) :
    ∀ᵐ t, ∫ c in {c | cdf μ.snd c ∉ Ioo (0 : ℝ) 1}, dens μ (t, c) = 0 := by
  set E := {c | cdf μ.snd c ∉ Ioo (0 : ℝ) 1}
  have hE : MeasurableSet E := (monotone_cdf _).measurable measurableSet_Ioo.compl
  have h0 : ∫ t, ∫ c in E, dens μ (t, c) = 0 := by
    have h := measureReal_prod_eq_integral_dens hμ univ E
    rw [setIntegral_univ] at h
    rw [← h, measureReal_def, univ_prod, ← Measure.snd_apply hE, measure_cdf_notMem_Ioo hC,
      ENNReal.toReal_zero]
  have hnn : 0 ≤ fun t => ∫ c in E, dens μ (t, c) := fun t =>
    setIntegral_nonneg hE fun c _ => dens_nonneg μ _
  exact (integral_eq_zero_iff_of_nonneg hnn (integrable_integral_dens μ E)).1 h0

/-! ### Sections of a copula -/

-- The sections `u ↦ 𝒞 u v` are differentiable inside `(0, 1)`, at the boundary heights `v = 0`
-- and `v = 1` too, where they are `0` and the identity.
private theorem differentiableAt_copula_section {𝒞 : ℝ → ℝ → ℝ} (h𝒞 : IsCopula 𝒞)
    (hd : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun u' => 𝒞 u' v) u)
    {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun u' => 𝒞 u' v) u := by
  rcases eq_or_lt_of_le hv.1 with rfl | hv0
  · have h : (fun u' => 𝒞 u' 0) =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with u' hu' using
        h𝒞.zero_right u' ⟨hu'.1.le, hu'.2.le⟩
    exact (differentiableAt_const 0).congr_of_eventuallyEq h
  rcases eq_or_lt_of_le hv.2 with rfl | hv1
  · have h : (fun u' => 𝒞 u' 1) =ᶠ[𝓝 u] fun u' => u' := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with u' hu' using
        h𝒞.one_right u' ⟨hu'.1.le, hu'.2.le⟩
    exact differentiableAt_id.congr_of_eventuallyEq h
  exact hd u hu v ⟨hv0, hv1⟩

-- `h(0 | u) = 0` inside the square.
private theorem deriv_copula_zero {𝒞 : ℝ → ℝ → ℝ} (h𝒞 : IsCopula 𝒞) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : deriv (fun u' => 𝒞 u' 0) u = 0 := by
  have h : (fun u' => 𝒞 u' 0) =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with u' hu' using h𝒞.zero_right u' ⟨hu'.1.le, hu'.2.le⟩
  rw [h.deriv_eq, deriv_const]

-- `h(1 | u) = 1` inside the square.
private theorem deriv_copula_one {𝒞 : ℝ → ℝ → ℝ} (h𝒞 : IsCopula 𝒞) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : deriv (fun u' => 𝒞 u' 1) u = 1 := by
  have h : (fun u' => 𝒞 u' 1) =ᶠ[𝓝 u] fun u' => u' := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with u' hu' using h𝒞.one_right u' ⟨hu'.1.le, hu'.2.le⟩
  rw [h.deriv_eq, deriv_id'']

/-! ### The section integrals of the joint density -/

section Sections

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) {fT : ℝ → ℝ}
  (hfT0 : ∀ t, 0 ≤ fT t) (hfTm : Measurable fT)
  (hfT : μ.fst = volume.withDensity fun t => ENNReal.ofReal (fT t)) {𝒞 : ℝ → ℝ → ℝ}
  (h𝒞 : IsCopula 𝒞) (hμ𝒞 : ∀ t c, μ.real (Iic t ×ˢ Iic c) = 𝒞 (cdf μ.fst t) (cdf μ.snd c))
  (hd : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun u' => 𝒞 u' v) u)
include hμ hfT0 hfTm hfT h𝒞 hμ𝒞 hd

-- For each `c`, for almost every `t`:
-- `∫_{(-∞, c]} f(t, c') dc' = ∂_u 𝒞(F_T(t), F_C(c)) f_T(t)`.
private theorem ae_integral_dens_Iic_eq (c : ℝ) :
    ∀ᵐ t, ∫ c' in Iic c, dens μ (t, c') =
      deriv (fun u => 𝒞 u (cdf μ.snd c)) (cdf μ.fst t) * fT t := by
  have hintT : Integrable fT := integrable_of_withDensity hfT0 hfTm hfT
  have hcdfT : (fun x => cdf μ.fst x) = fun x => ∫ t in Iic x, fT t := by
    funext x
    rw [cdf_eq_real, measureReal_eq_setIntegral_of_withDensity hfT0 hfTm hfT measurableSet_Iic]
  have hK : (fun x => ∫ t in Iic x, ∫ c' in Iic c, dens μ (t, c')) =
      (fun u => 𝒞 u (cdf μ.snd c)) ∘ fun x => cdf μ.fst x := by
    funext x
    rw [← measureReal_prod_eq_integral_dens hμ, hμ𝒞]
    rfl
  filter_upwards [ae_hasDerivAt_integral_Iic hintT,
    ae_hasDerivAt_integral_Iic (integrable_integral_dens μ (Iic c)),
    ae_eq_zero_of_cdf_notMem_Ioo hfT0 hfTm hfT, ae_integral_dens_eq hμ hfT0 hfTm hfT,
    ae_integrable_dens_section μ] with t hFT hK' hzero htot hsec
  by_cases ht : cdf μ.fst t ∈ Ioo (0 : ℝ) 1
  · have hv : cdf μ.snd c ∈ Icc (0 : ℝ) 1 := ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
    have hdiff := differentiableAt_copula_section h𝒞 hd ht hv
    rw [← hcdfT] at hFT
    rw [hK] at hK'
    exact hK'.unique (hdiff.hasDerivAt.comp t hFT)
  · have h0 := hzero ht
    rw [h0, mul_zero]
    refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Iic fun _ _ => dens_nonneg μ _)
    calc ∫ c' in Iic c, dens μ (t, c') ≤ ∫ c', dens μ (t, c') :=
          setIntegral_le_integral hsec (Eventually.of_forall fun _ => dens_nonneg μ _)
      _ = 0 := by rw [htot, h0]

-- With continuous first partial derivatives inside the square, the identity of
-- `ae_integral_dens_Iic_eq` holds for almost every `t` simultaneously for all `c`.
private theorem ae_forall_integral_dens_Iic_eq (hC : Continuous (cdf μ.snd))
    (hcont : ContinuousOn (fun p : ℝ × ℝ => deriv (fun u => 𝒞 u p.2) p.1)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :
    ∀ᵐ t, ∀ c, ∫ c' in Iic c, dens μ (t, c') =
      deriv (fun u => 𝒞 u (cdf μ.snd c)) (cdf μ.fst t) * fT t := by
  filter_upwards [ae_all_iff.2 fun q : ℚ =>
      ae_integral_dens_Iic_eq hμ hfT0 hfTm hfT h𝒞 hμ𝒞 hd (q : ℝ),
    ae_eq_zero_of_cdf_notMem_Ioo hfT0 hfTm hfT, ae_integral_dens_eq hμ hfT0 hfTm hfT,
    ae_integrable_dens_section μ, ae_setIntegral_dens_cdf_snd_notMem hμ hC]
    with t hq hzero htot hsec hE c
  set E := {c | cdf μ.snd c ∉ Ioo (0 : ℝ) 1}
  by_cases ht : cdf μ.fst t ∈ Ioo (0 : ℝ) 1
  swap
  · have h0 := hzero ht
    rw [h0, mul_zero]
    refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Iic fun _ _ => dens_nonneg μ _)
    calc ∫ c' in Iic c, dens μ (t, c') ≤ ∫ c', dens μ (t, c') :=
          setIntegral_le_integral hsec (Eventually.of_forall fun _ => dens_nonneg μ _)
      _ = 0 := by rw [htot, h0]
  have hEle : ∀ S ⊆ E, MeasurableSet S → ∫ c' in S, dens μ (t, c') = 0 := by
    intro S hS hSm
    refine le_antisymm ?_ (setIntegral_nonneg hSm fun _ _ => dens_nonneg μ _)
    calc ∫ c' in S, dens μ (t, c') ≤ ∫ c' in E, dens μ (t, c') :=
          setIntegral_mono_set hsec.integrableOn
            (Eventually.of_forall fun _ => dens_nonneg μ _) (Eventually.of_forall hS)
      _ = 0 := hE
  rcases eq_or_lt_of_le (cdf_nonneg μ.snd c) with hc0 | hc0
  · rw [← hc0, deriv_copula_zero h𝒞 ht, zero_mul]
    refine hEle (Iic c) (fun x hx => ?_) measurableSet_Iic
    have h1 : cdf μ.snd x ≤ 0 := hc0 ▸ monotone_cdf _ hx
    exact fun hx' => absurd hx'.1 (not_lt.2 h1)
  rcases eq_or_lt_of_le (cdf_le_one μ.snd c) with hc1 | hc1
  · rw [hc1, deriv_copula_one h𝒞 ht, one_mul, ← htot]
    have hIoi := hEle (Ioi c) (fun x hx => ?_) measurableSet_Ioi
    · rw [← integral_add_compl measurableSet_Iic hsec, compl_Iic, hIoi, add_zero]
    · have h1 : 1 ≤ cdf μ.snd x := hc1 ▸ monotone_cdf _ (le_of_lt hx)
      exact fun hx' => absurd hx'.2 (not_lt.2 h1)
  have hv : cdf μ.snd c ∈ Ioo (0 : ℝ) 1 := ⟨hc0, hc1⟩
  refine eq_of_continuousAt_of_forall_rat (φ₁ := fun c => ∫ c' in Iic c, dens μ (t, c'))
    (φ₂ := fun c => deriv (fun u => 𝒞 u (cdf μ.snd c)) (cdf μ.fst t) * fT t)
    (continuous_integral_Iic hsec).continuousAt ?_ hq
  have hca : ContinuousAt (fun p : ℝ × ℝ => deriv (fun u => 𝒞 u p.2) p.1)
      (cdf μ.fst t, cdf μ.snd c) :=
    hcont.continuousAt (prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) (Ioo_mem_nhds hv.1 hv.2))
  have hpair : ContinuousAt (fun c => (cdf μ.fst t, cdf μ.snd c)) c :=
    continuousAt_const.prodMk hC.continuousAt
  exact (ContinuousAt.comp_of_eq hca hpair rfl).mul continuousAt_const

end Sections

/-! ### The observed data -/

-- The diagonal of `ℝ × ℝ` is Lebesgue-null.
private theorem volume_diagonal : (volume : Measure (ℝ × ℝ)) {p | p.1 = p.2} = 0 := by
  rw [Measure.volume_eq_prod,
    Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have h : ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := fun x => by
    ext y
    simp [eq_comm]
  simp only [h, Real.volume_singleton, lintegral_zero]

-- A measure with a joint density gives the diagonal mass `0`.
private theorem measure_diagonal_eq_zero {μ : Measure (ℝ × ℝ)} (hμ : μ ≪ volume) :
    μ {p | p.1 = p.2} = 0 :=
  hμ volume_diagonal

-- The observed-failure event `{Y ∈ B, Δ = 1}` is `{T ∈ B, T ≤ C}`.
private theorem censoredObsMap_preimage_true (B : Set ℝ) :
    censoredObsMap ⁻¹' (B ×ˢ {true}) = {p : ℝ × ℝ | p.1 ∈ B ∧ p.1 ≤ p.2} := by
  ext ⟨t, c⟩
  simp only [censoredObsMap, obsTime, mem_preimage, mem_prod, mem_singleton_iff,
    decide_eq_true_eq, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rwa [min_eq_left h2] at h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rwa [min_eq_left h2], h2⟩

-- The observed-censoring event `{Y ∈ B, Δ = 0}` is `{C ∈ B, C < T}`.
private theorem censoredObsMap_preimage_false (B : Set ℝ) :
    censoredObsMap ⁻¹' (B ×ˢ {false}) = {p : ℝ × ℝ | p.2 ∈ B ∧ p.2 < p.1} := by
  ext ⟨t, c⟩
  simp only [censoredObsMap, obsTime, mem_preimage, mem_prod, mem_singleton_iff,
    decide_eq_false_iff_not, not_le, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rwa [min_eq_right h2.le] at h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rwa [min_eq_right h2.le], h2⟩

-- `F_Y(y) = F_T(y) + F_C(y) - 𝒞(F_T(y), F_C(y))` for any joint law and any copula of it.
private theorem cdf_map_min {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {𝒞 : ℝ → ℝ → ℝ}
    (hμ𝒞 : ∀ t c, μ.real (Iic t ×ˢ Iic c) = 𝒞 (cdf μ.fst t) (cdf μ.snd c)) (y : ℝ) :
    cdf (μ.map fun p => min p.1 p.2) y =
      cdf μ.fst y + cdf μ.snd y - 𝒞 (cdf μ.fst y) (cdf μ.snd y) := by
  have hm : Measurable fun p : ℝ × ℝ => min p.1 p.2 := measurable_fst.min measurable_snd
  have : IsProbabilityMeasure (μ.map fun p : ℝ × ℝ => min p.1 p.2) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hset : (fun p : ℝ × ℝ => min p.1 p.2) ⁻¹' Iic y = (Iic y ×ˢ univ) ∪ (univ ×ˢ Iic y) := by
    ext ⟨t, c⟩
    simp [min_le_iff]
  have hinter : (Iic y ×ˢ univ) ∩ (univ ×ˢ Iic y) = Iic y ×ˢ Iic y := by
    ext ⟨t, c⟩
    simp
  have hU := measureReal_union_add_inter (μ := μ) (s := Iic y ×ˢ univ)
    (MeasurableSet.univ.prod measurableSet_Iic)
  rw [hinter, hμ𝒞] at hU
  have hT : cdf μ.fst y = μ.real (Iic y ×ˢ univ) := by
    rw [cdf_eq_real, measureReal_def, measureReal_def, Measure.fst_apply measurableSet_Iic,
      prod_univ]
  have hC : cdf μ.snd y = μ.real (univ ×ˢ Iic y) := by
    rw [cdf_eq_real, measureReal_def, measureReal_def, Measure.snd_apply measurableSet_Iic,
      univ_prod]
  rw [cdf_eq_real, measureReal_def, Measure.map_apply hm measurableSet_Iic, ← measureReal_def, hset]
  linarith

section Observed

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) {fT : ℝ → ℝ}
  (hfT0 : ∀ t, 0 ≤ fT t) (hfTm : Measurable fT)
  (hfT : μ.fst = volume.withDensity fun t => ENNReal.ofReal (fT t)) {𝒞 : ℝ → ℝ → ℝ}
  (h𝒞 : IsCopula 𝒞) (hμ𝒞 : ∀ t c, μ.real (Iic t ×ˢ Iic c) = 𝒞 (cdf μ.fst t) (cdf μ.snd c))
  (hd : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun u' => 𝒞 u' v) u)
include hμ hfT0 hfTm hfT h𝒞 hμ𝒞 hd

-- The observed-failure sub-distribution has density `(1 - h_{C|T}(F_C(y) | F_T(y))) f_T(y)`, a
-- nonnegative function almost everywhere.
private theorem jointCensoredObsLaw_prod_true_aux (hC : Continuous (cdf μ.snd))
    (hcont : ContinuousOn (fun p : ℝ × ℝ => deriv (fun u => 𝒞 u p.2) p.1)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :
    (∀ᵐ y, 0 ≤ (1 - deriv (fun u => 𝒞 u (cdf μ.snd y)) (cdf μ.fst y)) * fT y) ∧
      ∀ B, MeasurableSet B → jointCensoredObsLaw μ (B ×ˢ {true}) =
        ∫⁻ y in B,
          ENNReal.ofReal ((1 - deriv (fun u => 𝒞 u (cdf μ.snd y)) (cdf μ.fst y)) * fT y) := by
  set D := {p : ℝ × ℝ | p.1 ≤ p.2}
  have hD : MeasurableSet D := measurableSet_le measurable_fst measurable_snd
  -- `J t = ∫_{[t, ∞)} f(t, c) dc`, an integrable function of `t`.
  set J : ℝ → ℝ := fun t => ∫ c, D.indicator (dens μ) (t, c)
  have hJi : Integrable J := by
    have := ((integrable_dens μ).indicator hD).integral_prod_left
    exact this
  have hJ : ∀ t, J t = ∫ c in Ici t, dens μ (t, c) := fun t => by
    rw [← integral_indicator measurableSet_Ici]
    rfl
  -- `J = (1 - h) f_T` almost everywhere.
  have hJeq : ∀ᵐ t, J t = (1 - deriv (fun u => 𝒞 u (cdf μ.snd t)) (cdf μ.fst t)) * fT t := by
    filter_upwards [ae_forall_integral_dens_Iic_eq hμ hfT0 hfTm hfT h𝒞 hμ𝒞 hd hC hcont,
      ae_integral_dens_eq hμ hfT0 hfTm hfT, ae_integrable_dens_section μ] with t ht htot hsec
    rw [hJ, integral_Ici_eq_integral_Ioi, ← compl_Iic, setIntegral_compl measurableSet_Iic hsec,
      htot, ht t]
    ring
  have hJ0 : ∀ t, 0 ≤ J t := fun t =>
    integral_nonneg fun c => indicator_nonneg (fun p _ => dens_nonneg μ p) _
  refine ⟨?_, fun B hB => ?_⟩
  · filter_upwards [hJeq] with t ht
    rw [← ht]
    exact hJ0 t
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 ∈ B ∧ p.1 ≤ p.2} :=
    (measurable_fst hB).inter hD
  have hμS : μ.real {p : ℝ × ℝ | p.1 ∈ B ∧ p.1 ≤ p.2} = ∫ t in B, J t := by
    rw [measureReal_eq_setIntegral_dens hμ, Measure.volume_eq_prod, ← integral_indicator hS,
      integral_prod _ ((integrable_dens μ).indicator hS), ← integral_indicator hB]
    congr 1
    funext t
    by_cases ht : t ∈ B
    · rw [indicator_of_mem ht]
      simp only [J]
      congr 1
      funext c
      by_cases h : t ≤ c
      · rw [indicator_of_mem (show (t, c) ∈ {p : ℝ × ℝ | p.1 ∈ B ∧ p.1 ≤ p.2} from ⟨ht, h⟩),
          indicator_of_mem (show (t, c) ∈ D from h)]
      · rw [indicator_of_notMem (show (t, c) ∉ {p : ℝ × ℝ | p.1 ∈ B ∧ p.1 ≤ p.2} from
          fun (h' : t ∈ B ∧ t ≤ c) => h h'.2), indicator_of_notMem (show (t, c) ∉ D from h)]
    · rw [indicator_of_notMem ht]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun c => ?_)
      exact indicator_of_notMem (fun (h' : t ∈ B ∧ t ≤ c) => ht h'.1) _
  rw [jointCensoredObsLaw, Measure.map_apply measurable_censoredObsMap
    (hB.prod (measurableSet_singleton true)), censoredObsMap_preimage_true,
    ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def, hμS,
    integral_congr_ae (ae_restrict_of_ae hJeq),
    ofReal_integral_eq_lintegral_ofReal ((hJi.congr hJeq).integrableOn)]
  filter_upwards [ae_restrict_of_ae hJeq] with t ht
  rw [← ht]
  exact hJ0 t

-- The conditional distribution function of `C` given `T = t` is `h_{C|T}(F_C(c) | F_T(t))`.
private theorem ae_condCDF_eq (c : ℝ) :
    ∀ᵐ t ∂μ.fst, condCDF μ t c = deriv (fun u => 𝒞 u (cdf μ.snd c)) (cdf μ.fst t) := by
  set H : ℝ → ℝ := fun t => deriv (fun u => 𝒞 u (cdf μ.snd c)) (cdf μ.fst t)
  have hHm : Measurable H := (measurable_deriv _).comp (monotone_cdf _).measurable
  have hac : μ.fst ≪ volume := hfT ▸ withDensity_absolutelyContinuous _ _
  have hG := ae_integral_dens_Iic_eq hμ hfT0 hfTm hfT h𝒞 hμ𝒞 hd c
  -- `f_T > 0` almost surely.
  have hpos : ∀ᵐ t ∂μ.fst, 0 < fT t := by
    have hZ : MeasurableSet {t | fT t = 0} := hfTm (measurableSet_singleton 0)
    have h0 : μ.fst {t | fT t = 0} = 0 := by
      rw [hfT, withDensity_apply _ hZ]
      refine setLIntegral_eq_zero_iff hZ hfTm.ennreal_ofReal |>.2 ?_
      exact Eventually.of_forall fun t ht => by simp [show fT t = 0 from ht]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with t ht
    exact lt_of_le_of_ne (hfT0 t) (Ne.symm ht)
  -- `H ≥ 0` almost surely.
  have hH0 : ∀ᵐ t ∂μ.fst, 0 ≤ H t := by
    filter_upwards [hac.ae_le hG, hpos] with t ht htpos
    have h1 : 0 ≤ H t * fT t := ht ▸ setIntegral_nonneg measurableSet_Iic fun _ _ => dens_nonneg μ _
    exact nonneg_of_mul_nonneg_left h1 htpos
  have hint : ∀ s, MeasurableSet s → ∫⁻ t in s, ENNReal.ofReal (H t) ∂μ.fst = μ (s ×ˢ Iic c) := by
    intro s hs
    rw [hfT, setLIntegral_withDensity_eq_setLIntegral_mul _ hfTm.ennreal_ofReal
      hHm.ennreal_ofReal hs]
    have hGi : Integrable fun t => ∫ c' in Iic c, dens μ (t, c') := integrable_integral_dens μ _
    calc ∫⁻ t in s, ((fun t => ENNReal.ofReal (fT t)) * fun t => ENNReal.ofReal (H t)) t
        = ∫⁻ t in s, ENNReal.ofReal (∫ c' in Iic c, dens μ (t, c')) := by
          refine setLIntegral_congr_fun_ae hs ?_
          filter_upwards [hG] with t ht _
          simp only [Pi.mul_apply]
          rw [← ENNReal.ofReal_mul (hfT0 t), ht, mul_comm]
      _ = ENNReal.ofReal (∫ t in s, ∫ c' in Iic c, dens μ (t, c')) :=
          (ofReal_integral_eq_lintegral_ofReal hGi.integrableOn
            (Eventually.of_forall fun t =>
              setIntegral_nonneg measurableSet_Iic fun _ _ => dens_nonneg μ _)).symm
      _ = μ (s ×ˢ Iic c) := by
          rw [← measureReal_prod_eq_integral_dens hμ, measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hae : (fun t => ENNReal.ofReal (condCDF μ t c)) =ᵐ[μ.fst] fun t => ENNReal.ofReal (H t) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (measurable_condCDF μ c).ennreal_ofReal hHm.ennreal_ofReal fun s hs _ => ?_
    rw [setLIntegral_condCDF μ c hs, hint s hs]
  filter_upwards [hae, hH0] with t ht hHt
  exact (ENNReal.ofReal_eq_ofReal_iff (condCDF_nonneg μ t c) hHt).1 ht

end Observed

/-! ### Exchanging the survival and censoring times -/

-- `P(Y ∈ B, Δ = 0)` is the observed-failure mass of the exchanged pair `(C, T)`, ties being null.
private theorem jointCensoredObsLaw_prod_false_eq_swap {μ : Measure (ℝ × ℝ)} (hμ : μ ≪ volume)
    {B : Set ℝ} (hB : MeasurableSet B) :
    jointCensoredObsLaw μ (B ×ˢ {false}) = jointCensoredObsLaw (μ.map Prod.swap) (B ×ˢ {true}) := by
  have hS : MeasurableSet {q : ℝ × ℝ | q.1 ∈ B ∧ q.1 ≤ q.2} :=
    (measurable_fst hB).inter (measurableSet_le measurable_fst measurable_snd)
  rw [jointCensoredObsLaw, jointCensoredObsLaw,
    Measure.map_apply measurable_censoredObsMap (hB.prod (measurableSet_singleton _)),
    Measure.map_apply measurable_censoredObsMap (hB.prod (measurableSet_singleton _)),
    censoredObsMap_preimage_false, censoredObsMap_preimage_true,
    Measure.map_apply measurable_swap hS]
  have hpre : Prod.swap ⁻¹' {q : ℝ × ℝ | q.1 ∈ B ∧ q.1 ≤ q.2} =
      {p : ℝ × ℝ | p.2 ∈ B ∧ p.2 ≤ p.1} := rfl
  rw [hpre]
  refine le_antisymm (measure_mono fun p hp => ⟨hp.1, hp.2.le⟩) ?_
  calc μ {p : ℝ × ℝ | p.2 ∈ B ∧ p.2 ≤ p.1}
      ≤ μ ({p : ℝ × ℝ | p.2 ∈ B ∧ p.2 < p.1} ∪ {p | p.1 = p.2}) :=
        measure_mono fun p hp => (lt_or_eq_of_le hp.2).imp (fun h => ⟨hp.1, h⟩) fun h => h.symm
    _ ≤ μ {p : ℝ × ℝ | p.2 ∈ B ∧ p.2 < p.1} + μ {p | p.1 = p.2} := measure_union_le _ _
    _ = μ {p : ℝ × ℝ | p.2 ∈ B ∧ p.2 < p.1} := by rw [measure_diagonal_eq_zero hμ, add_zero]

/-! ### The whole observed-data law -/

-- The conclusions of the page under a joint density and a copula with continuous first partial
-- derivatives inside the unit square.
private theorem observed_law {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    {fT fC : ℝ → ℝ} (hfT0 : ∀ t, 0 ≤ fT t) (hfC0 : ∀ c, 0 ≤ fC c) (hfTm : Measurable fT)
    (hfCm : Measurable fC) (hfT : μ.fst = volume.withDensity fun t => ENNReal.ofReal (fT t))
    (hfC : μ.snd = volume.withDensity fun c => ENNReal.ofReal (fC c)) {𝒞 : ℝ → ℝ → ℝ}
    (h𝒞 : IsCopula 𝒞) (hμ𝒞 : ∀ t c, μ.real (Iic t ×ˢ Iic c) = 𝒞 (cdf μ.fst t) (cdf μ.snd c))
    (hd₁ : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun u' => 𝒞 u' v) u)
    (hd₂ : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun v' => 𝒞 u v') v)
    (hc₁ : ContinuousOn (fun p : ℝ × ℝ => deriv (fun u => 𝒞 u p.2) p.1)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hc₂ : ContinuousOn (fun p : ℝ × ℝ => deriv (fun v => 𝒞 p.1 v) p.2)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :
    μ {p | p.1 = p.2} = 0 ∧
      (∀ c, ∀ᵐ t ∂μ.fst, condCDF μ t c = deriv (fun u => 𝒞 u (cdf μ.snd c)) (cdf μ.fst t)) ∧
      (∀ y, cdf (μ.map fun p => min p.1 p.2) y =
        cdf μ.fst y + cdf μ.snd y - 𝒞 (cdf μ.fst y) (cdf μ.snd y)) ∧
      (∀ᵐ y, 0 ≤ (1 - deriv (fun u => 𝒞 u (cdf μ.snd y)) (cdf μ.fst y)) * fT y) ∧
      (∀ B, MeasurableSet B → jointCensoredObsLaw μ (B ×ˢ {true}) =
        ∫⁻ y in B, ENNReal.ofReal ((1 - deriv (fun u => 𝒞 u (cdf μ.snd y)) (cdf μ.fst y)) * fT y)) ∧
      (∀ᵐ y, 0 ≤ (1 - deriv (fun v => 𝒞 (cdf μ.fst y) v) (cdf μ.snd y)) * fC y) ∧
      (∀ B, MeasurableSet B → jointCensoredObsLaw μ (B ×ˢ {false}) =
        ∫⁻ y in B,
          ENNReal.ofReal ((1 - deriv (fun v => 𝒞 (cdf μ.fst y) v) (cdf μ.snd y)) * fC y)) := by
  have hCcont : Continuous (cdf μ.snd) := continuous_cdf_of_withDensity hfC
  have hTcont : Continuous (cdf μ.fst) := continuous_cdf_of_withDensity hfT
  have h1 := jointCensoredObsLaw_prod_true_aux hμ hfT0 hfTm hfT h𝒞 hμ𝒞 hd₁ hCcont hc₁
  -- The exchanged pair `(C, T)`, with the exchanged copula.
  set μ' := μ.map Prod.swap
  have : IsProbabilityMeasure μ' := (Measure.isProbabilityMeasure_map_iff
    measurable_swap.aemeasurable).2 inferInstance
  have hμ' : μ' ≪ volume := by
    have h := hμ.map measurable_swap
    rwa [Measure.volume_eq_prod, Measure.prod_swap, ← Measure.volume_eq_prod] at h
  have hfst : μ'.fst = μ.snd := Measure.fst_map_swap
  have hsnd : μ'.snd = μ.fst := Measure.snd_map_swap
  have hμ𝒞' : ∀ t c,
      μ'.real (Iic t ×ˢ Iic c) = (fun u v => 𝒞 v u) (cdf μ'.fst t) (cdf μ'.snd c) := by
    intro t c
    rw [hfst, hsnd, measureReal_def, Measure.map_apply measurable_swap
      (measurableSet_Iic.prod measurableSet_Iic), preimage_swap_prod, ← measureReal_def, hμ𝒞]
  have hd' : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun u' => (fun u v => 𝒞 v u) u' v) u := fun u hu v hv => hd₂ v hv u hu
  have hc' : ContinuousOn (fun p : ℝ × ℝ => deriv (fun u => (fun u v => 𝒞 v u) u p.2) p.1)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    hc₂.comp continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1⟩
  have h0 := jointCensoredObsLaw_prod_true_aux hμ' hfC0 hfCm (hfst ▸ hfC) h𝒞.swap hμ𝒞' hd'
    (hsnd ▸ hTcont) hc'
  rw [hfst, hsnd] at h0
  refine ⟨measure_diagonal_eq_zero hμ, ae_condCDF_eq hμ hfT0 hfTm hfT h𝒞 hμ𝒞 hd₁, cdf_map_min hμ𝒞,
    h1.1, h1.2, h0.1, fun B hB => ?_⟩
  rw [jointCensoredObsLaw_prod_false_eq_swap hμ hB, h0.2 B hB]

/-! ### Ties under continuous margins -/

-- The law of `(U, U)` for `U` uniform on `[0, 1]`: its margins are uniform.
private theorem tie_margins :
    ((volume.restrict (Icc (0 : ℝ) 1)).map fun x => (x, x)).fst = volume.restrict (Icc (0 : ℝ) 1) ∧
      ((volume.restrict (Icc (0 : ℝ) 1)).map fun x => (x, x)).snd =
        volume.restrict (Icc (0 : ℝ) 1) := by
  constructor
  · rw [Measure.fst_map_prodMk (X := fun x : ℝ => x) (Y := fun x : ℝ => x) measurable_id'
      measurable_id', Measure.map_id']
  · rw [Measure.snd_map_prodMk (X := fun x : ℝ => x) (Y := fun x : ℝ => x) measurable_id'
      measurable_id', Measure.map_id']

-- The uniform law on `[0, 1]` has the density `1_{[0, 1]}`.
private theorem uniform_eq_withDensity :
    volume.restrict (Icc (0 : ℝ) 1) =
      volume.withDensity fun t => ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator 1 t) := by
  have h : (fun t => ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator 1 t)) =
      (Icc (0 : ℝ) 1).indicator 1 := by
    funext t
    by_cases ht : t ∈ Icc (0 : ℝ) 1 <;> simp [ht]
  rw [h, withDensity_indicator_one measurableSet_Icc]

-- Not differentiable on the diagonal: the first partial derivative of `min` does not exist there.
private theorem not_differentiableAt_min_left (u : ℝ) :
    ¬ DifferentiableAt ℝ (fun u' : ℝ => min u' u) u := by
  intro h
  have hd := hasDerivAt_iff_tendsto_slope.1 h.hasDerivAt
  have hr : Tendsto (slope (fun u' : ℝ => min u' u) u) (𝓝[>] u) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : u < x)
    rw [slope_def_field, min_eq_right hx.le, min_self, sub_self, zero_div]
  have hl : Tendsto (slope (fun u' : ℝ => min u' u) u) (𝓝[<] u) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < u)
    rw [slope_def_field, min_eq_left hx.le, min_self, div_self (sub_ne_zero.2 hx.ne)]
  have h0 := tendsto_nhds_unique (hd.mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx)) hr
  have h1 := tendsto_nhds_unique (hd.mono_left (nhdsWithin_mono _ fun x hx => ne_of_lt hx)) hl
  exact zero_ne_one (h0.symm.trans h1)

-- The tie example: margins with densities, `Δ = 1` almost surely, ties of probability one, the
-- copula `min`, which is not differentiable on the diagonal.
private theorem tie_example (μ₀ : Measure (ℝ × ℝ))
    (hμ₀ : μ₀ = (volume.restrict (Icc (0 : ℝ) 1)).map fun x => (x, x)) :
    μ₀.fst = volume.withDensity (fun t => ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator 1 t)) ∧
      μ₀.snd = volume.withDensity (fun t => ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator 1 t)) ∧
      μ₀ {p | p.1 = p.2} = 1 ∧ jointCensoredObsLaw μ₀ (univ ×ˢ {false}) = 0 ∧
      (∀ t c, μ₀.real (Iic t ×ˢ Iic c) = min (cdf μ₀.fst t) (cdf μ₀.snd c)) ∧
      IsCopula (fun u v : ℝ => min u v) ∧
      ∀ u : ℝ, ¬ DifferentiableAt ℝ (fun u' : ℝ => min u' u) u ∧
        ¬ DifferentiableAt ℝ (fun p : ℝ × ℝ => min p.1 p.2) (u, u) := by
  have hm : Measurable fun x : ℝ => (x, x) := measurable_id.prodMk measurable_id
  set U := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure U := ⟨by simp [U]⟩
  obtain ⟨hfst, hsnd⟩ := tie_margins
  rw [← hμ₀] at hfst hsnd
  refine ⟨hfst.trans uniform_eq_withDensity, hsnd.trans uniform_eq_withDensity, ?_, ?_, ?_,
    isCopula_min, fun u => ⟨not_differentiableAt_min_left u, fun h => ?_⟩⟩
  · rw [hμ₀, Measure.map_apply hm (measurableSet_eq_fun measurable_fst measurable_snd)]
    have : (fun x : ℝ => (x, x)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = univ := by
      ext x
      simp
    rw [this, measure_univ]
  · rw [hμ₀, jointCensoredObsLaw, Measure.map_apply measurable_censoredObsMap
      (MeasurableSet.univ.prod (measurableSet_singleton _)), censoredObsMap_preimage_false,
      Measure.map_apply hm (show MeasurableSet {p : ℝ × ℝ | p.2 ∈ univ ∧ p.2 < p.1} from
        (measurable_snd MeasurableSet.univ).inter (measurableSet_lt measurable_snd measurable_fst))]
    have : (fun x : ℝ => (x, x)) ⁻¹' {p : ℝ × ℝ | p.2 ∈ univ ∧ p.2 < p.1} = ∅ := by
      ext x
      simp
    rw [this, measure_empty]
  · intro t c
    rw [hfst, hsnd, hμ₀, measureReal_def, Measure.map_apply hm
      (measurableSet_Iic.prod measurableSet_Iic)]
    have : (fun x : ℝ => (x, x)) ⁻¹' (Iic t ×ˢ Iic c) = Iic (min t c) := by
      ext x
      simp
    rw [this, ← measureReal_def, ← cdf_eq_real, (monotone_cdf U).map_min]
  · have h' := h.comp (f := fun u' : ℝ => (u', u)) u
      (differentiableAt_id.prodMk (differentiableAt_const u))
    exact not_differentiableAt_min_left u h'

/-! ### Independence -/

-- Under independence the copula is `u v` and the formulas reduce to the classical ones.
private theorem independence_reduction {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {fT fC : ℝ → ℝ} (hfT0 : ∀ t, 0 ≤ fT t) (hfC0 : ∀ c, 0 ≤ fC c) (hfTm : Measurable fT)
    (hfCm : Measurable fC) (hfT : μ.fst = volume.withDensity fun t => ENNReal.ofReal (fT t))
    (hfC : μ.snd = volume.withDensity fun c => ENNReal.ofReal (fC c))
    (hind : μ = μ.fst.prod μ.snd) :
    (∀ t c, μ.real (Iic t ×ˢ Iic c) = cdf μ.fst t * cdf μ.snd c) ∧
      (∀ B, MeasurableSet B → jointCensoredObsLaw μ (B ×ˢ {true}) =
        ∫⁻ y in B, ENNReal.ofReal (fT y * (1 - cdf μ.snd y))) ∧
      (∀ B, MeasurableSet B → jointCensoredObsLaw μ (B ×ˢ {false}) =
        ∫⁻ y in B, ENNReal.ofReal (fC y * (1 - cdf μ.fst y))) := by
  have hμ𝒞 : ∀ t c,
      μ.real (Iic t ×ˢ Iic c) = (fun u v : ℝ => u * v) (cdf μ.fst t) (cdf μ.snd c) := by
    intro t c
    have h : μ.real (Iic t ×ˢ Iic c) = (μ.fst.prod μ.snd).real (Iic t ×ˢ Iic c) := by
      conv_lhs => rw [hind]
    rw [h, measureReal_prod_prod, cdf_eq_real, cdf_eq_real]
  have hμ : μ ≪ volume := by
    rw [hind, Measure.volume_eq_prod]
    exact (hfT ▸ withDensity_absolutelyContinuous _ _).prod
      (hfC ▸ withDensity_absolutelyContinuous _ _)
  have hder₁ : ∀ u v : ℝ, deriv (fun u' => u' * v) u = v := fun u v =>
    (hasDerivAt_mul_const v).deriv
  have hder₂ : ∀ u v : ℝ, deriv (fun v' => u * v') v = u := fun u v =>
    (hasDerivAt_const_mul u).deriv
  have h := observed_law hμ hfT0 hfC0 hfTm hfCm hfT hfC isCopula_mul hμ𝒞
    (fun u _ v _ => (hasDerivAt_mul_const v).differentiableAt)
    (fun u _ v _ => (hasDerivAt_const_mul u).differentiableAt)
    (by simp only [hder₁]; exact continuous_snd.continuousOn)
    (by simp only [hder₂]; exact continuous_fst.continuousOn)
  refine ⟨hμ𝒞, fun B hB => ?_, fun B hB => ?_⟩
  · rw [h.2.2.2.2.1 B hB]
    refine lintegral_congr fun y => ?_
    rw [hder₁, mul_comm]
  · rw [h.2.2.2.2.2.2 B hB]
    refine lintegral_congr fun y => ?_
    rw [hder₂, mul_comm]

/-! ### The observed-data density under copula-dependent censoring -/

/-- **Observed-data density under copula-dependent censoring.** Let `μ` be a probability measure
on `ℝ × ℝ`, the joint law of a survival time `T` and a censoring time `C`, whose margins have
measurable densities `f_T, f_C ≥ 0`: `μ.fst` and `μ.snd` are Lebesgue measure with densities `f_T`
and `f_C`. Write `F_T = cdf μ.fst` and `F_C = cdf μ.snd` for the marginal distribution functions,
and observe `Y = min(T, C)` and `Δ = 1{T ≤ C}`, whose joint law is `jointCensoredObsLaw μ`. Then:

1. *Sklar.* `F_T` and `F_C` are continuous, and there is a copula `𝒞` (`IsCopula`) with
   `P(T ≤ t, C ≤ c) = 𝒞(F_T(t), F_C(c))` for all real `t, c`; every copula with this property
   agrees with `𝒞` on `[0, 1]²`.
2. *Ties.* Let `μ₀` be the law of `(U, U)` for `U` uniform on `[0, 1]`. Both margins of `μ₀` have
   the density `1_{[0, 1]}`, yet `μ₀(T = C) = 1` and `P(Δ = 0) = 0` under `μ₀`; the copula of `μ₀`
   is `min(u, v)`, a copula, and for every real `u` neither `u' ↦ min(u', u)` is differentiable at
   `u` nor `(u', v') ↦ min(u', v')` at `(u, u)`.
3. *Joint density.* Suppose that `μ` is absolutely continuous with respect to Lebesgue measure on
   `ℝ²`, and let `𝒞` be a copula of `μ` as in 1 whose sections `u ↦ 𝒞(u, v)` and `v ↦ 𝒞(u, v)` are
   differentiable at every point of `(0, 1)²`, with partial derivatives
   `h_{C|T}(v | u) = ∂𝒞/∂u (u, v)` and `h_{T|C}(u | v) = ∂𝒞/∂v (u, v)` (Mathlib's `deriv`, which is
   `0` where no derivative exists) continuous on `(0, 1)²`. Then `P(T = C) = 0`; for every `c`,
   the conditional distribution function `condCDF μ t c` of `C` given `T = t` equals
   `h_{C|T}(F_C(c) | F_T(t))` for `μ.fst`-almost every `t`;
   `F_Y(y) = F_T(y) + F_C(y) - 𝒞(F_T(y), F_C(y))` for every `y`, where `F_Y` is the distribution
   function of `Y`; and for every Borel set `B`,
   `P(Y ∈ B, Δ = 1) = ∫_B {1 - h_{C|T}(F_C(y) | F_T(y))} f_T(y) dy` and
   `P(Y ∈ B, Δ = 0) = ∫_B {1 - h_{T|C}(F_T(y) | F_C(y))} f_C(y) dy` (integrals of `ofReal` of the
   integrands), with both integrands nonnegative almost everywhere: these are the densities
   `f_{Y,Δ}(y, 1)` and `f_{Y,Δ}(y, 0)` of the two sub-distributions of `Y`.
4. *The Archimedean construction.* Let `ψ : ℝ → ℝ` be continuous and strictly decreasing on
   `(0, 1]` with `ψ(1) = 0`, let `ψ(0) = lim_{t → 0⁺} ψ(t)`, finite or `+∞`, and let
   `𝒞_ψ(u, v) = ψ^{[-1]}(ψ(u) + ψ(v))` (`archimedeanCopula`; no convexity of `ψ` is assumed). At
   `u, v ∈ (0, 1]` with `ψ(u) + ψ(v) < ψ(0)`, that is `ψ(u) + ψ(v) < ψ(w)` for some `w ∈ (0, 1]`,
   one has `𝒞_ψ(u, v) ∈ (0, 1]` and `ψ(𝒞_ψ(u, v)) = ψ(u) + ψ(v)`, so
   `𝒞_ψ(u, v) = ψ^{-1}(ψ(u) + ψ(v))` for the inverse of `ψ` on `(0, 1]`. Take derivatives within
   `[0, 1]`, one-sided at the point `1` and ordinary at points of `(0, 1)`. If `ψ` is
   differentiable at `u` and at `𝒞_ψ(u, v)` with `ψ'(𝒞_ψ(u, v)) ≠ 0`, then `u' ↦ 𝒞_ψ(u', v)` has
   derivative `ψ'(u) / ψ'(𝒞_ψ(u, v))` at `u`; symmetrically, if `ψ` is differentiable at `v` and at
   `𝒞_ψ(u, v)` with `ψ'(𝒞_ψ(u, v)) ≠ 0`, then `v' ↦ 𝒞_ψ(u, v')` has derivative
   `ψ'(v) / ψ'(𝒞_ψ(u, v))` at `v`. These are the partial derivatives the page writes
   `h_{C|T}(v | u)` and `h_{T|C}(u | v)`; under these hypotheses `𝒞_ψ` need not be a copula.
5. *Independence.* If `μ = μ.fst ⊗ μ.snd`, then `P(T ≤ t, C ≤ c) = F_T(t) F_C(c)`, the copula
   `u v`, and for every Borel set `B`, `P(Y ∈ B, Δ = 1) = ∫_B f_T(y) {1 - F_C(y)} dy` and
   `P(Y ∈ B, Δ = 0) = ∫_B f_C(y) {1 - F_T(y)} dy`.

Nonnegativity of `T` and `C` plays no role and is not assumed.

Source: C. Czado and I. Van Keilegom, *Dependent censoring based on parametric copulas*,
Biometrika 110 (2023), 721–738, <https://doi.org/10.1093/biomet/asac067>, checked against the
open-access preprint arXiv:2104.06872: Section 2 (the existence and uniqueness of the copula
for continuous margins, (2.2), the definitions of `h_{C|T}` and `h_{T|C}`, and (2.4) for
`F_{C|T}`, `F_Y`, `f_{Y,Δ}(·, 1)` and `f_{Y,Δ}(·, 0)`), its Appendix (the derivation of (2.4)),
and Section 3 (equation (3.1) and the formulas for `h_{T|C}` and `h_{C|T}` after it, for a
generator `ψ` and `0 < u, v < 1`). The tie example of item 2, `P(T = C) = 0` under a joint density
and the independence reduction of item 5, which the page calls classical, are standard and not
stated in the source; the exact hypotheses of items 3 and 4 and the edges `u = 1` and `v = 1` of
item 4 are original to this formalization. -/
theorem copula_dependent_censoring_observed_density (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    {fT fC : ℝ → ℝ} (hfT0 : ∀ t, 0 ≤ fT t) (hfC0 : ∀ c, 0 ≤ fC c) (hfTm : Measurable fT)
    (hfCm : Measurable fC) (hfT : μ.fst = volume.withDensity fun t => ENNReal.ofReal (fT t))
    (hfC : μ.snd = volume.withDensity fun c => ENNReal.ofReal (fC c)) :
    (Continuous (cdf μ.fst) ∧ Continuous (cdf μ.snd) ∧
      ∃ 𝒞 : ℝ → ℝ → ℝ, IsCopula 𝒞 ∧
        (∀ t c, μ.real (Iic t ×ˢ Iic c) = 𝒞 (cdf μ.fst t) (cdf μ.snd c)) ∧
        ∀ 𝒞' : ℝ → ℝ → ℝ, IsCopula 𝒞' →
          (∀ t c, μ.real (Iic t ×ˢ Iic c) = 𝒞' (cdf μ.fst t) (cdf μ.snd c)) →
          ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, 𝒞' u v = 𝒞 u v) ∧
    (∀ μ₀ : Measure (ℝ × ℝ), μ₀ = (volume.restrict (Icc (0 : ℝ) 1)).map (fun x => (x, x)) →
      μ₀.fst = volume.withDensity (fun t => ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator 1 t)) ∧
      μ₀.snd = volume.withDensity (fun t => ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator 1 t)) ∧
      μ₀ {p | p.1 = p.2} = 1 ∧ jointCensoredObsLaw μ₀ (univ ×ˢ {false}) = 0 ∧
      (∀ t c, μ₀.real (Iic t ×ˢ Iic c) = min (cdf μ₀.fst t) (cdf μ₀.snd c)) ∧
      IsCopula (fun u v : ℝ => min u v) ∧
      ∀ u : ℝ, ¬ DifferentiableAt ℝ (fun u' : ℝ => min u' u) u ∧
        ¬ DifferentiableAt ℝ (fun p : ℝ × ℝ => min p.1 p.2) (u, u)) ∧
    (μ ≪ volume → ∀ 𝒞 : ℝ → ℝ → ℝ, IsCopula 𝒞 →
      (∀ t c, μ.real (Iic t ×ˢ Iic c) = 𝒞 (cdf μ.fst t) (cdf μ.snd c)) →
      (∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun u' => 𝒞 u' v) u) →
      (∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun v' => 𝒞 u v') v) →
      ContinuousOn (fun p : ℝ × ℝ => deriv (fun u => 𝒞 u p.2) p.1)
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) →
      ContinuousOn (fun p : ℝ × ℝ => deriv (fun v => 𝒞 p.1 v) p.2)
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) →
      μ {p | p.1 = p.2} = 0 ∧
      (∀ c, ∀ᵐ t ∂μ.fst, condCDF μ t c = deriv (fun u => 𝒞 u (cdf μ.snd c)) (cdf μ.fst t)) ∧
      (∀ y, cdf (μ.map fun p => min p.1 p.2) y =
        cdf μ.fst y + cdf μ.snd y - 𝒞 (cdf μ.fst y) (cdf μ.snd y)) ∧
      (∀ᵐ y, 0 ≤ (1 - deriv (fun u => 𝒞 u (cdf μ.snd y)) (cdf μ.fst y)) * fT y) ∧
      (∀ B, MeasurableSet B → jointCensoredObsLaw μ (B ×ˢ {true}) =
        ∫⁻ y in B, ENNReal.ofReal ((1 - deriv (fun u => 𝒞 u (cdf μ.snd y)) (cdf μ.fst y)) * fT y)) ∧
      (∀ᵐ y, 0 ≤ (1 - deriv (fun v => 𝒞 (cdf μ.fst y) v) (cdf μ.snd y)) * fC y) ∧
      (∀ B, MeasurableSet B → jointCensoredObsLaw μ (B ×ˢ {false}) =
        ∫⁻ y in B,
          ENNReal.ofReal ((1 - deriv (fun v => 𝒞 (cdf μ.fst y) v) (cdf μ.snd y)) * fC y))) ∧
    (∀ ψ : ℝ → ℝ, ContinuousOn ψ (Ioc 0 1) → StrictAntiOn ψ (Ioc 0 1) → ψ 1 = 0 →
      ∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1, (∃ w ∈ Ioc (0 : ℝ) 1, ψ u + ψ v < ψ w) →
      archimedeanCopula ψ u v ∈ Ioc (0 : ℝ) 1 ∧ ψ (archimedeanCopula ψ u v) = ψ u + ψ v ∧
      (DifferentiableWithinAt ℝ ψ (Icc 0 1) u →
        DifferentiableWithinAt ℝ ψ (Icc 0 1) (archimedeanCopula ψ u v) →
        derivWithin ψ (Icc 0 1) (archimedeanCopula ψ u v) ≠ 0 →
        HasDerivWithinAt (fun u' => archimedeanCopula ψ u' v)
          (derivWithin ψ (Icc 0 1) u / derivWithin ψ (Icc 0 1) (archimedeanCopula ψ u v))
          (Icc 0 1) u) ∧
      (DifferentiableWithinAt ℝ ψ (Icc 0 1) v →
        DifferentiableWithinAt ℝ ψ (Icc 0 1) (archimedeanCopula ψ u v) →
        derivWithin ψ (Icc 0 1) (archimedeanCopula ψ u v) ≠ 0 →
        HasDerivWithinAt (fun v' => archimedeanCopula ψ u v')
          (derivWithin ψ (Icc 0 1) v / derivWithin ψ (Icc 0 1) (archimedeanCopula ψ u v))
          (Icc 0 1) v)) ∧
    (μ = μ.fst.prod μ.snd →
      (∀ t c, μ.real (Iic t ×ˢ Iic c) = cdf μ.fst t * cdf μ.snd c) ∧
      (∀ B, MeasurableSet B → jointCensoredObsLaw μ (B ×ˢ {true}) =
        ∫⁻ y in B, ENNReal.ofReal (fT y * (1 - cdf μ.snd y))) ∧
      (∀ B, MeasurableSet B → jointCensoredObsLaw μ (B ×ˢ {false}) =
        ∫⁻ y in B, ENNReal.ofReal (fC y * (1 - cdf μ.fst y)))) := by
  have hT := continuous_cdf_of_withDensity hfT
  have hC := continuous_cdf_of_withDensity hfC
  refine ⟨⟨hT, hC, exists_unique_isCopula_measureReal_Iic_prod μ hT hC⟩, tie_example,
    fun hμ 𝒞 h𝒞 hμ𝒞 hd₁ hd₂ hc₁ hc₂ =>
      observed_law hμ hfT0 hfC0 hfTm hfCm hfT hfC h𝒞 hμ𝒞 hd₁ hd₂ hc₁ hc₂,
    fun ψ hcont hanti h1 u hu v hv hlt => ⟨(generator_archimedeanCopula hcont hanti h1 hu hv hlt).1,
      (generator_archimedeanCopula hcont hanti h1 hu hv hlt).2,
      hasDerivWithinAt_archimedeanCopula hcont hanti h1 hu hv hlt⟩,
    independence_reduction hfT0 hfC0 hfTm hfCm hfT hfC⟩

end MathlibExt.Probability.Statistics.CountingProcess.ContinuousTime
