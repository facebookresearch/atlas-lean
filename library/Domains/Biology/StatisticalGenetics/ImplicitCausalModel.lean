/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import MathlibExt.Analysis.Approximation.UniversalApproximation
public import MathlibExt.Analysis.HausdorffMoments
import Mathlib.Topology.Algebra.Order.Polynomial

/-!
# Implicit causal models with a global confounder

An *implicit causal model* writes every mechanism of a causal graph as a function of its parents
and an independent noise variable. For the model of a genome-wide association study with a
confounder `β` shared by all individuals (population structure), the genotype and trait of an
individual are

`x = f_x(ε_x, β | φ)`, `y = f_y(ε_y, x, β | θ)`,

with independent noise variables `ε_x` and `ε_y`. Writing `ϑ = (β, φ, θ)` for all the parameters,
the law of one individual `(x, y)` given `ϑ` is `individualLaw`; the individuals are i.i.d. given
`ϑ`.

## Main definitions

* `mechanism_approximation`: a bounded, nonconstant, continuous activation is not a polynomial, so
  by the universal approximation theorem every mechanism that is continuous on the unit cube is
  approximated uniformly by a one-hidden-layer network (the last paragraph of the page).
* `individualLaw`, `doLaw`, `marginalX`: the law of `(x, y)` given `ϑ`, the law of `y` after the
  intervention `do(x)`, and the law of `x`. For fixed `ϑ`, assume the genotype map is measurable,
  the trait map is jointly measurable in its noise and the genotype, and the trait noise
  measure is s-finite. On every measurable event `individualLaw_apply` factorises the joint law
  into the law of `x` followed by `doLaw`. For probability noises this says that `doLaw` is a
  version of the conditional law of `y` given `x`:
  `p(y | do(x), ϑ) = p(y | x, ϑ)`, which holds because the noise of `y` is independent of `x`
  given `ϑ`, the back-door criterion with the empty adjustment set.
* `DensityModel`: a parametric family `ϑ ↦ P_ϑ` on `ℝᵏ` with densities, the posterior
  `DensityModel.postMass` of a prior `π` after `N` observations, and the posterior predictive law
  `postPredDo` of the trait under `do(x)`.
* `BvMConditions`: the hypotheses of the Bernstein–von Mises theorem for a smooth parametric model
  at the true parameter `ϑ₀` (van der Vaart, *Asymptotic Statistics*, Theorem 10.1):
  differentiability in quadratic mean with a nonsingular Fisher information, uniformly consistent
  tests, and a prior with a continuous positive density at `ϑ₀`. The source invokes the theorem
  without stating these hypotheses; the
  statement of `posterior_concentration` and `posterior_predictive_do_converges` (in `WantedExt`)
  uses them.

## References

* D. Tran and D. M. Blei, *Implicit causal models for genome-wide association studies*,
  International Conference on Learning Representations (ICLR) 2018,
  <https://openreview.net/forum?id=SyELrEeAb>; read as the preprint arXiv:1710.10742 (v1, 2017):
  the sections on implicit causal models and on the confounded GWAS model, and Appendix A (the
  consistency argument, for a global confounder of finite dimension). The published ICLR text was
  not checked.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press (1998), Theorem 10.1
  (the Bernstein–von Mises theorem), for the hypotheses of `BvMConditions`.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.ImplicitCausalModel

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open MathlibExt.Analysis.HausdorffMomentsWanted.Analysis (cube isCompact_cube)

/-! ### Universal approximation of the mechanisms -/

/-- A bounded nonconstant activation is not a polynomial: a nonconstant polynomial is unbounded. -/
theorem not_polynomial_of_bounded_of_nonconstant {σ : ℝ → ℝ} (hb : ∃ C : ℝ, ∀ x, |σ x| ≤ C)
    (hnc : ∃ a b : ℝ, σ a ≠ σ b) : ¬ ∃ p : Polynomial ℝ, ∀ x, σ x = p.eval x := by
  rintro ⟨p, hp⟩
  obtain ⟨C, hC⟩ := hb
  obtain ⟨a, b, hab⟩ := hnc
  by_cases hdeg : 0 < p.degree
  · have h := Polynomial.abs_tendsto_atTop hdeg
    obtain ⟨x, hx⟩ := (h.eventually_gt_atTop C).exists
    have := hC x
    rw [hp x] at this
    linarith
  · have h0 : p.degree ≤ 0 := not_lt.mp hdeg
    have hconst : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_degree_le_zero h0
    apply hab
    rw [hp a, hp b]
    conv_lhs => rw [hconst]
    conv_rhs => rw [hconst]
    simp

/-- **Universal approximation of the mechanisms of an implicit causal model.** For a bounded,
nonconstant, continuous activation `σ` (it is not a polynomial), every mechanism `f` that is
continuous on the unit cube is approximated within any `δ > 0`, uniformly on the cube, by a
one-hidden-layer network `∑ᵢ vᵢ σ(⟨wᵢ, x⟩ + bᵢ)`. The monotonicity of `σ` in the source is not
needed. Since the network takes the same inputs, including the noise, as the mechanism, the
output of an implicit causal model with such a network mechanism is within `δ` of the output of
the original mechanism for every value of the noise and of the parents in the cube.

Source: Tran and Blei (2018), the section on implicit causal models; the approximation theorem is
`MetaMathlibExt.universal_approximation`. -/
theorem mechanism_approximation {σ : ℝ → ℝ} (hσ : Continuous σ) (hb : ∃ C : ℝ, ∀ x, |σ x| ≤ C)
    (hnc : ∃ a b : ℝ, σ a ≠ σ b) {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (cube n)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (v : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n)) (c : Fin m → ℝ),
      ∀ x ∈ cube n, |f x - ∑ i, v i * σ (inner ℝ (w i) x + c i)| < δ :=
  MetaMathlibExt.universal_approximation isCompact_cube hσ
    (not_polynomial_of_bounded_of_nonconstant hb hnc) hf hδ


/-! ### The structural model and the back-door identity -/

section Structural

variable {Ex Ey X Y Θ : Type*} [MeasurableSpace Ex] [MeasurableSpace Ey] [MeasurableSpace X]
  [MeasurableSpace Y]

/-- The law of the genotype `x = f_x(ε_x, ϑ)` and trait `y = f_y(ε_y, x, ϑ)` of one individual
given the parameters `ϑ`, for independent noise variables `ε_x ∼ sx` and `ε_y ∼ sy`: the pushforward
of `sx.prod sy`, for measurable mechanisms. If the map is not measurable, `Measure.map` can take its
default value `0`; the same holds for `marginalX` and `doLaw`. -/
noncomputable def individualLaw (sx : Measure Ex) (sy : Measure Ey) (fx : Ex → Θ → X)
    (fy : Ey → X → Θ → Y) (ϑ : Θ) : Measure (X × Y) :=
  (sx.prod sy).map fun e => (fx e.1 ϑ, fy e.2 (fx e.1 ϑ) ϑ)

/-- The law of the genotype `x = f_x(ε_x, ϑ)`, the pushforward of `sx` when the genotype map is
measurable. -/
noncomputable def marginalX (sx : Measure Ex) (fx : Ex → Θ → X) (ϑ : Θ) : Measure X :=
  sx.map fun e => fx e ϑ

/-- The law `p(y | do(x), ϑ)` of the trait after the intervention `do(x)`: the mechanism
`y = f_y(ε_y, x, ϑ)` evaluated at the fixed value `x` of its parent, as the pushforward of `sy` when
this map is measurable. -/
noncomputable def doLaw (sy : Measure Ey) (fy : Ey → X → Θ → Y) (ϑ : Θ) (x : X) : Measure Y :=
  sy.map fun e => fy e x ϑ

/-- For fixed `ϑ`, assume the genotype map is measurable and the trait map is jointly
measurable in its noise and the genotype. Let the trait noise measure be s-finite and `A`
a measurable event in the product space.

**For probability noises, the interventional law is a version of the conditional law of the
trait given the genotype** (`p(y | do(x), ϑ) = p(y | x, ϑ)`, the back-door criterion with the empty
adjustment set). The general result is a factorisation of measures: the law of `(x, y)` is the law
of `x` followed by the interventional law of `y` given `x`, by integration against the product
measure `sx.prod sy`.

Source: Tran and Blei (2018), Appendix A (the equality `p*(y | do(X = x), β*) = p*(y | x, β*)`). -/
theorem individualLaw_apply {sx : Measure Ex} {sy : Measure Ey} [SFinite sy]
    {fx : Ex → Θ → X} {fy : Ey → X → Θ → Y} {ϑ : Θ} (hfx : Measurable fun e => fx e ϑ)
    (hfy : Measurable fun q : Ey × X => fy q.1 q.2 ϑ) {A : Set (X × Y)} (hA : MeasurableSet A) :
    individualLaw sx sy fx fy ϑ A =
      ∫⁻ x, doLaw sy fy ϑ x {y | (x, y) ∈ A} ∂(marginalX sx fx ϑ) := by
  have hg : Measurable fun e : Ex × Ey => (fx e.1 ϑ, fy e.2 (fx e.1 ϑ) ϑ) :=
    (hfx.comp measurable_fst).prodMk
      (hfy.comp (measurable_snd.prodMk (hfx.comp measurable_fst)))
  have hS : MeasurableSet {q : X × Ey | (q.1, fy q.2 q.1 ϑ) ∈ A} :=
    (measurable_fst.prodMk (hfy.comp (measurable_snd.prodMk measurable_fst))) hA
  have hm : Measurable fun x : X => sy {e | (x, fy e x ϑ) ∈ A} :=
    measurable_measure_prodMk_left hS
  have hdo : ∀ x : X, doLaw sy fy ϑ x {y | (x, y) ∈ A} = sy {e | (x, fy e x ϑ) ∈ A} := by
    intro x
    have hfyx : Measurable fun e => fy e x ϑ := hfy.comp (measurable_id.prodMk measurable_const)
    have hB : MeasurableSet (Prod.mk x ⁻¹' A) := measurable_prodMk_left hA
    rw [doLaw]
    exact Measure.map_apply hfyx hB
  have hm' : Measurable fun x : X => doLaw sy fy ϑ x {y | (x, y) ∈ A} := by
    simpa only [hdo] using hm
  rw [individualLaw, Measure.map_apply hg hA, Measure.prod_apply (hg hA), marginalX,
    lintegral_map hm' hfx]
  exact lintegral_congr fun ex => (hdo (fx ex ϑ)).symm

end Structural

/-! ### Posterior of a smooth parametric model and the Bernstein–von Mises conditions -/

section Bayes

/-- The parameter space `ℝᵏ`, with the Euclidean norm. -/
abbrev Param (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- A **parametric model** with parameter in `ℝᵏ`: laws `P_ϑ` on `𝒵` given by densities
`p ϑ` with respect to a σ-finite measure `μ`. -/
structure DensityModel (k : ℕ) (𝒵 : Type*) [MeasurableSpace 𝒵] where
  /-- The dominating measure. -/
  μ : Measure 𝒵
  /-- The dominating measure is σ-finite. -/
  sigmaFinite : SigmaFinite μ
  /-- The density of the law `P_ϑ` at the observation `z`. -/
  p : Param k → 𝒵 → ℝ
  /-- The density is jointly measurable in the parameter and the observation. -/
  measurable : Measurable fun q : Param k × 𝒵 => p q.1 q.2
  /-- The densities are nonnegative. -/
  nonneg : ∀ ϑ z, 0 ≤ p ϑ z
  /-- Each density integrates to one. -/
  lintegral_eq_one : ∀ ϑ, ∫⁻ z, ENNReal.ofReal (p ϑ z) ∂μ = 1

namespace DensityModel

variable {k : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵] (M : DensityModel k 𝒵)

/-- The law `P_ϑ` of one observation. -/
noncomputable def law (ϑ : Param k) : Measure 𝒵 :=
  M.μ.withDensity fun z => ENNReal.ofReal (M.p ϑ z)

instance (ϑ : Param k) : IsProbabilityMeasure (M.law ϑ) :=
  ⟨by rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    M.lintegral_eq_one]⟩

/-- The law of `N` i.i.d. observations from `P_ϑ`. -/
noncomputable def sampleLaw (ϑ : Param k) (N : ℕ) : Measure (Fin N → 𝒵) :=
  Measure.pi fun _ => M.law ϑ

/-- The likelihood `∏ᵢ p ϑ (zᵢ)` of `N` observations. -/
noncomputable def likelihood {N : ℕ} (z : Fin N → 𝒵) (ϑ : Param k) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (M.p ϑ (z i))

/-- The marginal likelihood `∫ ∏ᵢ p ϑ (zᵢ) dπ(ϑ)` of `N` observations under the prior `π`. -/
noncomputable def marginalLikelihood (π : Measure (Param k)) {N : ℕ} (z : Fin N → 𝒵) : ℝ≥0∞ :=
  ∫⁻ ϑ, M.likelihood z ϑ ∂π

/-- The **posterior mass** of a set `B` of parameters after `N` observations `z`, for the prior
`π`: `∫_B ∏ᵢ p ϑ (zᵢ) dπ(ϑ) / ∫ ∏ᵢ p ϑ (zᵢ) dπ(ϑ)` (a junk value when the marginal likelihood is
`0` or `∞`). -/
noncomputable def postMass (π : Measure (Param k)) {N : ℕ} (z : Fin N → 𝒵)
    (B : Set (Param k)) : ℝ≥0∞ :=
  (∫⁻ ϑ in B, M.likelihood z ϑ ∂π) / M.marginalLikelihood π z

/-- **Differentiability in quadratic mean** at `ϑ₀` with score `ℓ`:
`‖h‖⁻² ∫ (√p_{ϑ₀+h} - √p_{ϑ₀} - ½ ⟨h, ℓ⟩ √p_{ϑ₀})² dμ → 0` as `h → 0` (an infinite integral
counts as not small). -/
def IsDQM (ϑ₀ : Param k) (ℓ : 𝒵 → Param k) : Prop :=
  Tendsto (fun h : Param k => (ENNReal.ofReal (‖h‖ ^ 2))⁻¹ *
    ∫⁻ z, ENNReal.ofReal ((Real.sqrt (M.p (ϑ₀ + h) z) - Real.sqrt (M.p ϑ₀ z) -
      (1 / 2 : ℝ) * inner ℝ h (ℓ z) * Real.sqrt (M.p ϑ₀ z)) ^ 2) ∂M.μ) (𝓝[≠] 0) (𝓝 0)

/-- The **Fisher information matrix** `∫ ℓ ℓᵀ dP_{ϑ₀}` of the score `ℓ`. -/
noncomputable def fisherMatrix (ϑ₀ : Param k) (ℓ : 𝒵 → Param k) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => ∫ z, ℓ z i * ℓ z j ∂(M.law ϑ₀)

/-- **Uniformly consistent tests** of `ϑ₀` against the complement of every ball around `ϑ₀`: for
every `ε > 0` there are tests `φ_N` of `N` observations whose expectation under `ϑ₀` and whose
expected complement `1 - φ_N` under every `ϑ` with `‖ϑ - ϑ₀‖ ≥ ε` tend to `0` (the supremum over
`ϑ` too); in particular `ϑ₀` is identifiable. -/
def HasUniformlyConsistentTests (ϑ₀ : Param k) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ φ : (N : ℕ) → (Fin N → 𝒵) → ℝ, (∀ N, Measurable (φ N)) ∧
    (∀ N z, 0 ≤ φ N z ∧ φ N z ≤ 1) ∧
    Tendsto (fun N : ℕ => ∫⁻ z, ENNReal.ofReal (φ N z) ∂(M.sampleLaw ϑ₀ N)) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => ⨆ ϑ ∈ {ϑ : Param k | ε ≤ ‖ϑ - ϑ₀‖},
      ∫⁻ z, ENNReal.ofReal (1 - φ N z) ∂(M.sampleLaw ϑ N)) atTop (𝓝 0)

end DensityModel

/-- The **posterior predictive law of the trait under `do(x)`** after `N` observations `z` of
`(x, y)`: the mass of `A` under the interventional law `doLaw sy fy ϑ x`, averaged over the
posterior of `ϑ` (`∫ doLaw ϑ x A · ∏ᵢ p ϑ (zᵢ) dπ(ϑ) / ∫ ∏ᵢ p ϑ (zᵢ) dπ(ϑ)`). This is a predictive
probability when the mechanisms and `A` are measurable, the noise and the prior are probability
measures, and the marginal likelihood is positive and finite. -/
noncomputable def postPredDo {k : ℕ} {Ey X Y : Type*} [MeasurableSpace Ey] [MeasurableSpace X]
    [MeasurableSpace Y] (M : DensityModel k (X × Y)) (π : Measure (Param k)) (sy : Measure Ey)
    (fy : Ey → X → Param k → Y) {N : ℕ} (z : Fin N → X × Y) (x : X) (A : Set Y) : ℝ≥0∞ :=
  (∫⁻ ϑ, M.likelihood z ϑ * doLaw sy fy ϑ x A ∂π) / M.marginalLikelihood π z

/-- A **prior with a continuous positive density at `ϑ₀`**: a probability measure with a
Lebesgue density that is continuous and positive at `ϑ₀`. -/
structure IsRegularPrior {k : ℕ} (π : Measure (Param k)) (ϑ₀ : Param k) : Prop where
  /-- The prior is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure π
  /-- The prior has a density continuous and positive at `ϑ₀`. -/
  density : ∃ ρ : Param k → ℝ, Measurable ρ ∧ (∀ ϑ, 0 ≤ ρ ϑ) ∧
    π = volume.withDensity (fun ϑ => ENNReal.ofReal (ρ ϑ)) ∧ ContinuousAt ρ ϑ₀ ∧ 0 < ρ ϑ₀

/-- The hypotheses of the **Bernstein–von Mises theorem** for the model `M` at the true parameter
`ϑ₀` with the prior `π`: differentiability in quadratic mean at `ϑ₀` with a square integrable
score and a nonsingular Fisher information (which gives the local asymptotic normality), uniformly
consistent tests of `ϑ₀` against the complement of every ball (which gives the identifiability of
`ϑ₀`), and a prior with a continuous positive density at `ϑ₀`. The prior here has a Lebesgue
density on the whole parameter space, which is stronger than the local condition of the theorem.

Source: van der Vaart, *Asymptotic Statistics* (1998), Theorem 10.1. -/
structure BvMConditions {k : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵] (M : DensityModel k 𝒵)
    (π : Measure (Param k)) (ϑ₀ : Param k) : Prop where
  /-- Differentiability in quadratic mean with a nonsingular Fisher information. -/
  dqm : ∃ ℓ : 𝒵 → Param k, Measurable ℓ ∧
    ∫⁻ z, ENNReal.ofReal (‖ℓ z‖ ^ 2) ∂(M.law ϑ₀) < ∞ ∧ M.IsDQM ϑ₀ ℓ ∧
      (M.fisherMatrix ϑ₀ ℓ).det ≠ 0
  /-- Uniformly consistent tests. -/
  tests : M.HasUniformlyConsistentTests ϑ₀
  /-- A prior with a continuous positive density at the truth. -/
  prior : IsRegularPrior π ϑ₀

end Bayes

end Domains.Biology.StatisticalGenetics.ImplicitCausalModel
