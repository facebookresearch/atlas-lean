/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.LDScore
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Kernel.WithDensity
import MathlibExt.Probability.Distributions.GaussianDensity

/-!
# PRS-CSx coupled shrinkage

For standardized genotypes and phenotypes, empirical LD gives the individual likelihood and
reference LD contributes a quadratic correction. With positive shrinkage parameters, positive
semidefinite reference LD, and finite nonzero posterior mass, the model has Gibbs block laws;
integrable effects and nonconstant validation scores allow tuning over a finite nonempty set.

## References

* [Y. Ruan et al., *Improving polygenic prediction in ancestrally diverse populations*
  (Methods, PRS-CSx)][ruan2022prscsx]
* [T. Ge et al., *Polygenic prediction via Bayesian regression and continuous shrinkage priors*
  (Methods, PRS-CS and PRS-CS-auto, Eqs. 5–11)][ge2019prscs]
-/

@[expose] public section

namespace WantedExt.Biology.PRSCSxWanted

open MeasureTheory ProbabilityTheory Matrix Filter WithLp
open MathlibExt.Biology.StatisticalGenetics.LDScore
open scoped ENNReal NNReal

/-- Coordinates for residual variances, shared local scales, auxiliary rates, and
population-specific effects. Global SNP identities lie in `Fin M`; `m k` counts those
observed in population `k`. -/
abbrev Coordinates (K M : ℕ) (m : Fin K → ℕ) :=
  Fin K ⊕ (Fin M ⊕ (Fin M ⊕ ((k : Fin K) × Fin (m k))))

/-- The parameter space: real-valued functions on `Coordinates K M m`, one real number for each
residual variance, shared local scale, auxiliary rate and population-specific effect, with the
product Borel structure and volume. -/
abbrev State (K M : ℕ) (m : Fin K → ℕ) := Coordinates K M m → ℝ

/-- Population residual variance `σ_k²`. -/
def residualVariance {K M : ℕ} {m : Fin K → ℕ} (z : State K M m) (k : Fin K) : ℝ :=
  z (.inl k)

/-- The single local scale attached to global SNP `j`. -/
def localScale {K M : ℕ} {m : Fin K → ℕ} (z : State K M m) (j : Fin M) : ℝ :=
  z (.inr (.inl j))

/-- The auxiliary gamma rate attached to global SNP `j`. -/
def auxiliaryRate {K M : ℕ} {m : Fin K → ℕ} (z : State K M m) (j : Fin M) : ℝ :=
  z (.inr (.inr (.inl j)))

/-- The effect of a locally indexed SNP in a discovery population. -/
def effect {K M : ℕ} {m : Fin K → ℕ} (z : State K M m) (k : Fin K)
    (j : Fin (m k)) : ℝ := z (.inr (.inr (.inr ⟨k, j⟩)))

/-- The support of the hierarchy: every residual variance, shared local scale and auxiliary rate is
positive, that is `σ_k² > 0` for each population `k` and `ψ_j > 0`, `δ_j > 0` for each global SNP
`j`. -/
def PositiveParameters {K M : ℕ} {m : Fin K → ℕ} (z : State K M m) : Prop :=
  (∀ k, 0 < residualVariance z k) ∧
  (∀ j, 0 < localScale z j) ∧ (∀ j, 0 < auxiliaryRate z j)

/-- The improper residual-variance prior has density `1/s` on positive variance values.
It is a measure, rather than a probability distribution. -/
noncomputable def variancePrior : Measure ℝ :=
  volume.withDensity (fun s => if 0 < s then ENNReal.ofReal (1 / s) else 0)

/-- Independent Gaussian residuals, with covariance `σ_k² I`, in population `k`. -/
noncomputable def residualLaw (n : ℕ) (s : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (s • (1 : Matrix (Fin n) (Fin n) ℝ))

-- Preserve the line containing the prior formula from the public definition.
set_option linter.style.longLine false in
/-- Joint prior density relative to parameter volume: `0` unless every `σ_k²`, `ψ_j` and `δ_j` is
positive, and otherwise
`∏_k σ_k⁻² · ∏_j Gamma(ψ_j; a, δ_j) Gamma(δ_j; b, φ) · ∏_k ∏_j N(β_kj; 0, σ_k² ψ_{marker k j} / N_k)`.
Gamma arguments are shape and rate. Given the shared scales and residual variances, all effect
coordinates are independent; the gamma pairs are independent across global SNPs. `marker` aligns
each population's SNPs to global identities, so every occurrence uses the same `ψ_j`; `φ` is
global. -/
noncomputable def priorDensity {K M : ℕ} {m : Fin K → ℕ} (N : Fin K → ℕ)
    (marker : (k : Fin K) → Fin (m k) → Fin M) (a b φ : ℝ)
    (z : State K M m) : ℝ := by
  classical
  exact if PositiveParameters z then
    (∏ k, 1 / residualVariance z k) *
    (∏ j, gammaPDFReal a (auxiliaryRate z j) (localScale z j) *
      gammaPDFReal b φ (auxiliaryRate z j)) *
    (∏ k, ∏ j, gaussianPDFReal 0
      (Real.toNNReal (residualVariance z k / N k * localScale z (marker k j)))
      (effect z k j)) else 0

/-- Marginal summary statistics `Xᵀ y / N`, conditional on the observed design. -/
noncomputable def marginalSummary (n r : ℕ) (X : Matrix (Fin n) (Fin r) ℝ)
    (y : Fin n → ℝ) (j : Fin r) : ℝ := (∑ i, X i j * y i) / n

/-- Gaussian individual-level likelihood for `y = Xβ + ε`, for positive variances. -/
noncomputable def individualLikelihood {K M : ℕ} {m : Fin K → ℕ} (N : Fin K → ℕ)
    (X : (k : Fin K) → Matrix (Fin (N k)) (Fin (m k)) ℝ)
    (y : (k : Fin K) → Fin (N k) → ℝ) (z : State K M m) : ℝ :=
  ∏ k, ∏ i, gaussianPDFReal 0 (Real.toNNReal (residualVariance z k))
    (y k i - ∑ j, X k i j * effect z k j)

/-- Summary likelihood
`∏_k (2π σ_k²)^(−N_k/2) exp(−(N_k / (2σ_k²)) (1 − 2 β_kᵀ β̂_k + β_kᵀ D_k β_k))` of summary
statistics `β̂_k` and LD matrices `D_k`, for phenotypes normalized by `∑ y_i² = N_k`. With the
empirical LD it equals the individual likelihood (stated in `prsCSx_specification`); substituting
ancestry-matched reference LD gives the reference-LD likelihood used for inference. -/
noncomputable def summaryLikelihood {K M : ℕ} {m : Fin K → ℕ} (N : Fin K → ℕ)
    (hat : (k : Fin K) → Fin (m k) → ℝ)
    (D : (k : Fin K) → Matrix (Fin (m k)) (Fin (m k)) ℝ) (z : State K M m) : ℝ :=
  ∏ k, (Real.sqrt (2 * Real.pi * residualVariance z k))⁻¹ ^ N k *
    Real.exp (-((N k : ℝ) / (2 * residualVariance z k)) *
      (1 - 2 * ∑ j, effect z k j * hat k j +
        ∑ j, ∑ l, effect z k j * D k j l * effect z k l))

/-- Unnormalized posterior density, including the improper variance prior. -/
noncomputable def jointDensity {K M : ℕ} {m : Fin K → ℕ} (N : Fin K → ℕ)
    (marker : (k : Fin K) → Fin (m k) → Fin M) (a b φ : ℝ)
    (hat : (k : Fin K) → Fin (m k) → ℝ)
    (D : (k : Fin K) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (z : State K M m) : ℝ≥0∞ :=
  ENNReal.ofReal (priorDensity N marker a b φ z * summaryLikelihood N hat D z)

/-- Normalize a finite posterior weight using Mathlib's finite-measure normalization.
A zero weight has the library's Dirac fallback; the wanted statement excludes it. -/
noncomputable def posterior {K M : ℕ} {m : Fin K → ℕ}
    (q : State K M m → ℝ≥0∞) (hq : (volume.withDensity q) Set.univ < ⊤) :
    ProbabilityMeasure (State K M m) :=
  FiniteMeasure.normalize (⟨volume.withDensity q, ⟨hq⟩⟩ : FiniteMeasure (State K M m))

/-- Effect coordinates updated jointly in population `k`. -/
def effectBlock (K M : ℕ) (m : Fin K → ℕ) (k : Fin K) : Finset (Coordinates K M m) :=
  Finset.univ.map ⟨fun j => .inr (.inr (.inr ⟨k, j⟩)), by
    intro i j h
    simpa using h⟩

/-- Scalar updates for variances, local scales, and auxiliary rates, and one effect-vector
block for each discovery population. -/
def blocks (K M : ℕ) (m : Fin K → ℕ) : Finset (Finset (Coordinates K M m)) := by
  classical
  exact (Finset.univ.image fun k => {Sum.inl k}) ∪
    (Finset.univ.image fun j => {Sum.inr (Sum.inl j)}) ∪
    (Finset.univ.image fun j => {Sum.inr (Sum.inr (Sum.inl j))}) ∪
    (Finset.univ.image (effectBlock K M m))

/-- The coordinates held fixed during a block update. -/
def outside {K M : ℕ} {m : Fin K → ℕ} (B : Finset (Coordinates K M m))
    (z : State K M m) : {i : Coordinates K M m // i ∉ B} → ℝ := fun i => z i

/-- A Gibbs update draws the full state conditionally on its coordinates outside `B`.
The conditional-distribution API fixes versions on null conditioning events. -/
noncomputable def gibbsUpdate {K M : ℕ} {m : Fin K → ℕ}
    (μ : ProbabilityMeasure (State K M m)) (B : Finset (Coordinates K M m))
    (z : State K M m) : Measure (State K M m) :=
  condDistrib id (outside B) (μ : Measure (State K M m)) (outside B z)

/-- The matrix `D_k + diag(1 / ψ_{marker k j})`; multiplied by `N_k / σ_k²` it is the conditional
precision of `β_k` (stated in `prsCSx_specification`). -/
noncomputable def effectPrecision {K M : ℕ} {m : Fin K → ℕ}
    (marker : (k : Fin K) → Fin (m k) → Fin M)
    (D : (k : Fin K) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (z : State K M m) (k : Fin K) : Matrix (Fin (m k)) (Fin (m k)) ℝ :=
  D k + Matrix.diagonal (fun j => (localScale z (marker k j))⁻¹)

/-- The unnormalized weight `x ↦ x^(a − 1 − c_j/2) exp(−δ_j x − s_j / (2x))` for `x > 0` (and `0`
otherwise), where `c_j` counts the population SNPs mapped to global SNP `j` (the populations
containing `j` when the maps are injective) and `s_j` sums `N_k β_kl² / σ_k²` over them: a
generalized inverse Gaussian kernel. `prsCSx_specification` states that it is the full conditional
of the shared `ψ_j`. -/
noncomputable def sharedScaleWeight {K M : ℕ} {m : Fin K → ℕ} (N : Fin K → ℕ)
    (marker : (k : Fin K) → Fin (m k) → Fin M) (a : ℝ) (z : State K M m)
    (j : Fin M) (x : ℝ) : ℝ≥0∞ := by
  classical
  let count : ℕ := ∑ k, (Finset.univ.filter (fun l => marker k l = j)).card
  let signal := ∑ k, ∑ l, if marker k l = j then
    (N k : ℝ) * effect z k l ^ 2 / residualVariance z k else 0
  exact if 0 < x then ENNReal.ofReal (x ^ (a - 1 - (count : ℝ) / 2) *
    Real.exp (-auxiliaryRate z j * x - signal / (2 * x))) else 0

/-- The marginal density of an effect under `β | ψ ~ N(0, t ψ)`, `ψ | δ ~ Gamma(a, δ)`,
`δ ~ Gamma(b, φ)` (shape and rate):
`x ↦ ∫_0^∞ N(x; 0, t ψ) ∫_0^∞ Gamma(ψ; a, δ) Gamma(δ; b, φ) dδ dψ`, for `t = σ_k² / N_k > 0`. -/
noncomputable def marginalDensity (a b t φ x : ℝ) : ℝ :=
  ∫ ψ in Set.Ioi (0 : ℝ), gaussianPDFReal 0 (Real.toNNReal (t * ψ)) x *
    (∫ δ in Set.Ioi (0 : ℝ), gammaPDFReal a δ ψ * gammaPDFReal b φ δ)

/-- One discovery-population score, using the posterior mean of each effect coordinate. -/
noncomputable def populationScore {K M : ℕ} {m : Fin K → ℕ}
    (marker : (k : Fin K) → Fin (m k) → Fin M)
    (μ : ProbabilityMeasure (State K M m)) (x : Fin M → ℝ) (k : Fin K) : ℝ :=
  ∑ j, x (marker k j) * ∫ z, effect z k j ∂(μ : Measure (State K M m))

/-- Mean of a discovery-population score in the supplied validation sample. -/
noncomputable def scoreCenter {K M V : ℕ} {m : Fin K → ℕ}
    (marker : (k : Fin K) → Fin (m k) → Fin M)
    (μ : ProbabilityMeasure (State K M m)) (v : Matrix (Fin V) (Fin M) ℝ)
    (k : Fin K) : ℝ := (∑ i, populationScore marker μ (v i) k) / V

/-- Validation-sample standard deviation, with divisor `V`. -/
noncomputable def scoreScale {K M V : ℕ} {m : Fin K → ℕ}
    (marker : (k : Fin K) → Fin (m k) → Fin M)
    (μ : ProbabilityMeasure (State K M m)) (v : Matrix (Fin V) (Fin M) ℝ)
    (k : Fin K) : ℝ :=
  Real.sqrt ((∑ i, (populationScore marker μ (v i) k - scoreCenter marker μ v k) ^ 2) / V)

/-- Linear combination of scores standardized using the supplied validation sample. -/
noncomputable def predictor {K M V : ℕ} {m : Fin K → ℕ}
    (marker : (k : Fin K) → Fin (m k) → Fin M)
    (μ : ProbabilityMeasure (State K M m)) (v : Matrix (Fin V) (Fin M) ℝ)
    (w : Fin K → ℝ) (x : Fin M → ℝ) : ℝ :=
  ∑ k, w k * ((populationScore marker μ x k - scoreCenter marker μ v k) /
    scoreScale marker μ v k)

end WantedExt.Biology.PRSCSxWanted

end

namespace WantedExt.Biology.PRSCSxWanted

open MeasureTheory ProbabilityTheory Matrix Filter WithLp Set Real
open MathlibExt.Biology.StatisticalGenetics.LDScore
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

private theorem residual_sum_squares {n r : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin r) ℝ) (y : Fin n → ℝ) (v : Fin r → ℝ)
    (hy : ∑ i, y i ^ 2 = n) :
    (∑ i, (y i - ∑ j, X i j * v j) ^ 2) =
      n * (1 - 2 * ∑ j, v j * marginalSummary n r X y j +
        ∑ j, ∑ l, v j * ldCorr X j l * v l) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hxy : (∑ i, y i * ∑ j, X i j * v j) = n * ∑ j, v j * marginalSummary n r X y j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    unfold marginalSummary
    rw [← mul_assoc, mul_comm (n : ℝ), mul_assoc, mul_div_cancel₀ _ hn', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hxx : (∑ i, (∑ j, X i j * v j) ^ 2) =
      n * ∑ j, ∑ l, v j * ldCorr X j l * v l := by
    simp_rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    unfold ldCorr
    field_simp
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hcross : (∑ i, 2 * y i * ∑ j, X i j * v j) =
      2 * (n * ∑ j, v j * marginalSummary n r X y j) := by
    rw [← hxy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hy, hcross, hxx]
  ring

private theorem empirical_likelihood {K M : ℕ} {m : Fin K → ℕ} (N : Fin K → ℕ)
    (hN : ∀ k, 0 < N k) (X : (k : Fin K) → Matrix (Fin (N k)) (Fin (m k)) ℝ)
    (y : (k : Fin K) → Fin (N k) → ℝ)
    (hy : ∀ k, IsStandardized (fun i (_ : Fin 1) => y k i))
    (z : State K M m) (hz : PositiveParameters z) :
    individualLikelihood N X y z = summaryLikelihood N
      (fun k => marginalSummary (N k) (m k) (X k) (y k)) (fun k => ldCorr (X k)) z := by
  apply Finset.prod_congr rfl
  intro k _
  simp only [gaussianPDFReal, sub_zero, Real.coe_toNNReal _ (hz.1 k).le,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, Finset.sum_neg_distrib,
    residual_sum_squares (hN k) (X k) (y k) (effect z k) ((hy k 0).2)]
  ring

private theorem reference_likelihood {K M : ℕ} {m : Fin K → ℕ} (N : Fin K → ℕ)
    (hat : (k : Fin K) → Fin (m k) → ℝ)
    (D E : (k : Fin K) → Matrix (Fin (m k)) (Fin (m k)) ℝ) (z : State K M m) :
    summaryLikelihood N hat D z = summaryLikelihood N hat E z *
        Real.exp (-∑ k, (N k : ℝ) / (2 * residualVariance z k) *
          ∑ j, ∑ l, effect z k j * (D k j l - E k j l) * effect z k l) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum, summaryLikelihood, summaryLikelihood,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  conv_rhs => rw [mul_assoc, ← Real.exp_add]
  congr 2
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  ring

private theorem standardize_scores {V : ℕ} (hV : 0 < V) (s : Fin V → ℝ) :
    let center := (∑ i, s i) / V
    let scale := Real.sqrt ((∑ i, (s i - center) ^ 2) / V)
    0 < scale → IsStandardized (fun i (_ : Fin 1) => (s i - center) / scale) := by
  intro center scale hs _
  have hn : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV.ne'
  constructor
  · rw [← Finset.sum_div, Finset.sum_sub_distrib]
    simp [center, mul_div_cancel₀ _ hn]
  · simp_rw [div_pow, ← Finset.sum_div]
    apply (div_eq_iff (pow_ne_zero 2 hs.ne')).mpr
    dsimp only [scale]
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hn]

private theorem bind_gibbsUpdate_eq {K M : ℕ} {m : Fin K → ℕ}
    (μ : ProbabilityMeasure (State K M m)) (B : Finset (Coordinates K M m)) :
    (μ : Measure _).bind (gibbsUpdate μ B) = μ := by
  have hB : Measurable (outside B) := measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
  have h := condDistrib_comp_map (Y := id) (μ := (μ : Measure _))
    hB.aemeasurable aemeasurable_id
  change ((μ : Measure _).map (outside B)).bind
    (condDistrib id (outside B) (μ : Measure _)) = _ at h
  rwa [Measure.bind_map hB.aemeasurable (Kernel.measurable _).aemeasurable, Measure.map_id] at h

private theorem validation_choice {K M V : ℕ} {m : Fin K → ℕ}
    {C : Type} [Finite C] [Nonempty C]
    (μ : C → ProbabilityMeasure (State K M m)) (weights : C → Fin K → ℝ)
    (marker : (k : Fin K) → Fin (m k) → Fin M) (validation : Matrix (Fin V) (Fin M) ℝ)
    (validationY : Fin V → ℝ) (loss : (Fin V → ℝ) → (Fin V → ℝ) → ℝ) :
    ∃ best : C, (∀ c, loss validationY
        (fun i => predictor marker (μ best) validation (weights best) (validation i)) ≤
        loss validationY (fun i => predictor marker (μ c) validation (weights c) (validation i))) ∧
        ∀ x, predictor marker (μ best) validation (weights best) x =
          ∑ k, weights best k *
            ((∑ j, x (marker k j) * ∫ z, effect z k j ∂(μ best : Measure (State K M m)) -
              scoreCenter marker (μ best) validation k) / scoreScale marker (μ best) validation k)
    := by
  classical
  let instFintypeCandidate : Fintype C := Fintype.ofFinite C
  let cost c := loss validationY
    (fun i => predictor marker (μ c) validation (weights c) (validation i))
  obtain ⟨c, _, h⟩ := Finset.exists_min_image Finset.univ cost Finset.univ_nonempty
  exact ⟨c, fun c' => h c' (Finset.mem_univ _), fun _ => rfl⟩

-- Integrating out the auxiliary gamma rate gives the marginal mixing density of the scale.
private theorem gamma_mixing {ψ φ : ℝ} (hψ : 0 < ψ) (hφ : 0 < φ) :
    (∫ δ in Ioi (0 : ℝ), gammaPDFReal 1 δ ψ * gammaPDFReal (1 / 2) φ δ) =
      φ ^ (1 / 2 : ℝ) / 2 * (ψ + φ) ^ (-(3 / 2) : ℝ) := by
  let c := φ ^ (1 / 2 : ℝ) / Gamma (1 / 2)
  have e (δ : ℝ) (hδ : 0 < δ) : gammaPDFReal 1 δ ψ * gammaPDFReal (1 / 2) φ δ =
      c * (δ ^ ((3 / 2 : ℝ) - 1) * exp (-((ψ + φ) * δ))) := by
    simp only [gammaPDFReal, ite_eq_left hψ.le, ite_eq_left hδ.le, Gamma_one, rpow_one, div_one,
      sub_self, rpow_zero, mul_one, c]
    rw [show (3 / 2 : ℝ) - 1 = 1 + (1 / 2 - 1) by ring, rpow_add hδ, rpow_one,
      show -((ψ + φ) * δ) = -(δ * ψ) + -(φ * δ) by ring, exp_add]
    ring
  trans ∫ δ in Ioi (0 : ℝ), c * (δ ^ ((3 / 2 : ℝ) - 1) * exp (-((ψ + φ) * δ)))
  · exact setIntegral_congr_fun measurableSet_Ioi fun δ hδ => e δ hδ
  rw [integral_const_mul,
    integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (add_pos hψ hφ)]
  rw [one_div, inv_rpow (add_nonneg hψ.le hφ.le), rpow_neg (add_nonneg hψ.le hφ.le),
    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num)]
  dsimp [c]
  field_simp [ne_of_gt (Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num))]

private noncomputable def mixingWeight (u : ℝ) : ℝ := (u + 1) ^ (-(3 / 2) : ℝ) / 2

private theorem marginal_scale {φ : ℝ} (hφ : 0 < φ) (t x : ℝ) :
    marginalDensity 1 (1 / 2) t φ x = ∫ u in Ioi (0 : ℝ),
      gaussianPDFReal 0 (Real.toNNReal (t * φ * u)) x * mixingWeight u := by
  unfold marginalDensity
  let g (ψ : ℝ) := gaussianPDFReal 0 (Real.toNNReal (t * ψ)) x *
    (∫ δ in Ioi (0 : ℝ), gammaPDFReal 1 δ ψ * gammaPDFReal (1 / 2) φ δ)
  change (∫ ψ in Ioi (0 : ℝ), g ψ) = _
  rw [← show φ • (∫ u in Ioi (0 : ℝ), g (φ * u)) = ∫ ψ in Ioi (0 : ℝ), g ψ by
    simpa only [mul_zero] using integral_comp_mul_left_Ioi' g 0 hφ,
    smul_eq_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change 0 < u at hu
  simp only [g, gamma_mixing (mul_pos hφ hu) hφ, mixingWeight, mul_assoc t φ u]
  rw [show φ * u + φ = φ * (u + 1) by ring, mul_rpow hφ.le (by linarith)]
  have h : φ * φ ^ (1 / 2 : ℝ) * φ ^ (-(3 / 2) : ℝ) = 1 := by
    calc
      _ = φ ^ (1 : ℝ) * φ ^ (1 / 2 : ℝ) * φ ^ (-(3 / 2) : ℝ) := by rw [rpow_one]
      _ = 1 := by rw [← rpow_add hφ, ← rpow_add hφ]; norm_num
  linear_combination gaussianPDFReal 0 (Real.toNNReal (t * (φ * u))) x *
    (u + 1) ^ (-(3 / 2) : ℝ) / 2 * h

-- Inverting the rescaled variance expresses the marginal as a Laplace transform.
private noncomputable def laplaceShape (s : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), (u + 1) ^ (-(3 / 2) : ℝ) * exp (-s * u)

private theorem marginal_laplace {φ t : ℝ} (hφ : 0 < φ) (ht : 0 < t) (x : ℝ) :
    marginalDensity 1 (1 / 2) t φ x = (2 * √(2 * π * (t * φ)))⁻¹ *
      laplaceShape (x ^ 2 / (2 * (t * φ))) := by
  let v := t * φ
  have hv : 0 < v := mul_pos ht hφ
  rw [marginal_scale hφ]
  change (∫ u in Ioi (0 : ℝ), gaussianPDFReal 0 (Real.toNNReal (v * u)) x * mixingWeight u) = _
  rw [← integral_comp_rpow_Ioi _ (show (-1 : ℝ) ≠ 0 by norm_num), laplaceShape,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change 0 < u at hu
  change _ = (2 * √(2 * π * v))⁻¹ * ((u + 1) ^ (-(3 / 2) : ℝ) * exp (-(x ^ 2 / (2 * v)) * u))
  simp only [abs_neg, abs_one, one_mul, Real.rpow_neg_one, smul_eq_mul, gaussianPDFReal,
    Real.coe_toNNReal _ (mul_pos hv (inv_pos.mpr hu)).le, sub_zero, mixingWeight]
  rw [show 2 * π * (v * u⁻¹) = (2 * π * v) / u by ring,
    Real.sqrt_div (by positivity), show u⁻¹ + 1 = (u + 1) / u by field_simp; ring,
    Real.div_rpow (by linarith) hu.le,
    show -(x ^ 2) / (2 * (v * u⁻¹)) = -(x ^ 2 / (2 * v)) * u by field_simp]
  have h : u ^ ((-1 : ℝ) - 1) * √u = u ^ (-(3 / 2) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hu]; norm_num
  have hpow : 0 < u ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos hu _
  field_simp
  exact h

private theorem laplaceShape_le_zero_value {s : ℝ} (hs : 0 ≤ s) :
    laplaceShape s ≤ laplaceShape 0 := by
  have hi := integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1)
    (by norm_num : -(1 : ℝ) < 0)
  have hle (u : ℝ) (hu : 0 < u) : (u + 1) ^ (-(3 / 2) : ℝ) * exp (-s * u) ≤
      (u + 1) ^ (-(3 / 2) : ℝ) := by
    apply mul_le_of_le_one_right (Real.rpow_nonneg (by linarith) _)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hu.le)
  simp only [laplaceShape, neg_zero, zero_mul, exp_zero, mul_one]
  refine integral_mono_ae ?_ hi ?_
  · apply hi.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hb : 0 ≤ (u + 1) ^ (-(3 / 2) : ℝ) := rpow_nonneg (by linarith [mem_Ioi.mp hu]) _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb (exp_pos _).le)]
    exact hle u hu
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hle u hu

private theorem laplaceShape_tail : Tendsto (fun s : ℝ => s * laplaceShape s) atTop (𝓝 1) := by
  let F (s u : ℝ) := (s⁻¹ * u + 1) ^ (-(3 / 2) : ℝ) * exp (-u)
  have hF : ∀ᶠ s : ℝ in atTop, s * laplaceShape s = ∫ u in Ioi (0 : ℝ), F s u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have h := integral_comp_mul_left_Ioi
      (fun u : ℝ => (u + 1) ^ (-(3 / 2) : ℝ) * exp (-s * u)) 0 (inv_pos.mpr hs)
    simpa only [mul_zero, inv_inv, smul_eq_mul, ← mul_assoc, neg_mul,
      mul_inv_cancel₀ hs.ne', one_mul, laplaceShape, F] using h.symm
  refine Tendsto.congr' (f₁ := fun s => ∫ u in Ioi (0 : ℝ), F s u) (hF.mono fun _ => Eq.symm) ?_
  have hone : (∫ u in Ioi (0 : ℝ), exp (-u)) = 1 := by
    simpa using integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  rw [← hone]
  apply tendsto_integral_filter_of_dominated_convergence (fun u : ℝ => exp (-u))
  · exact Eventually.of_forall fun s => by dsimp [F]; fun_prop
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h : 1 ≤ s⁻¹ * u + 1 := by linarith [mul_nonneg (inv_pos.mpr hs).le (mem_Ioi.mp hu).le]
    have hle := rpow_le_one_of_one_le_of_nonpos h (by norm_num : (-(3 / 2) : ℝ) ≤ 0)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (rpow_nonneg (zero_le_one.trans h) (-(3 / 2) : ℝ)) (exp_pos (-u)).le)]
    exact mul_le_of_le_one_left (exp_pos _).le hle
  · simpa [IntegrableOn] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  · apply ae_of_all
    intro u
    have h : Tendsto (fun s : ℝ => s⁻¹ * u + 1) atTop (𝓝 (0 * u + 1)) :=
      (tendsto_inv_atTop_zero.mul_const u).add_const 1
    simp only [zero_mul, zero_add] at h
    simpa [F] using ((Real.continuousAt_rpow_const (x := 1) (q := -(3 / 2 : ℝ))
      (Or.inl one_ne_zero)).tendsto.comp h).mul_const (exp (-u))

private theorem mixingWeight_integral : ∫ u in Ioi (0 : ℝ), mixingWeight u = 1 := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) 1).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding
    (fun u : ℝ => u ^ (-(3 / 2) : ℝ)) (Ioi 1)
  have hp : (fun u : ℝ => u + 1) ⁻¹' Ioi 1 = Ioi 0 := by ext u; simp
  rw [hp, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one] at h
  simp only [mixingWeight, integral_div]
  rw [h]
  norm_num

private theorem base_marginal {t : ℝ} (ht : 0 < t) :
    Integrable (marginalDensity 1 (1 / 2) t 1) ∧ (∫ x, marginalDensity 1 (1 / 2) t 1 x) = 1 := by
  let F (u x : ℝ) := gaussianPDFReal 0 (Real.toNNReal (t * u)) x * mixingWeight u
  have hi (u : ℝ) : Integrable (F u) := (integrable_gaussianPDFReal _ _).mul_const _
  have hm (u : ℝ) (hu : 0 < u) : (∫ x, F u x) = mixingWeight u := by
    simp only [F, integral_mul_const, integral_gaussianPDFReal_eq_one _
      (Real.toNNReal_pos.mpr (mul_pos ht hu)).ne', one_mul]
  have hw := (integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1)
    (by norm_num : -(1 : ℝ) < 0)).div_const 2
  have h : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    apply (integrable_prod_iff (by
      dsimp [F, mixingWeight, Function.uncurry, gaussianPDFReal]; fun_prop)).mpr
    refine ⟨ae_of_all _ hi, hw.congr ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change mixingWeight u = ∫ x, ‖F u x‖
    rw [← hm u hu]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    exact (Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
      (div_nonneg (rpow_nonneg (by linarith [mem_Ioi.mp hu]) _) (by norm_num)))).symm
  have hbase : marginalDensity 1 (1 / 2) t 1 = fun x => ∫ u in Ioi (0 : ℝ), F u x := by
    funext x
    simpa only [one_mul, mul_one, F] using marginal_scale zero_lt_one t x
  rw [hbase]
  refine ⟨h.integral_prod_right, ?_⟩
  rw [← integral_integral_swap h, ← mixingWeight_integral]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu => hm u hu

private theorem marginal_rescale {t φ : ℝ} (ht : 0 < t) (hφ : 0 < φ) (x : ℝ) :
    √φ * marginalDensity 1 (1 / 2) t φ (√φ * x) = marginalDensity 1 (1 / 2) t 1 x := by
  rw [marginal_laplace hφ ht, marginal_laplace zero_lt_one ht, mul_one,
    show 2 * π * (t * φ) = (2 * π * t) * φ by ring, sqrt_mul (by positivity),
    mul_pow, sq_sqrt hφ.le, show φ * x ^ 2 / (2 * (t * φ)) = x ^ 2 / (2 * t) by field_simp]
  field_simp

private theorem marginal_concentration {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    Tendsto (fun φ => ∫ x in Icc (-r) r, marginalDensity 1 (1 / 2) t φ x)
      (𝓝[>] 0) (𝓝 1) := by
  classical
  let g := marginalDensity 1 (1 / 2) t 1
  let S φ := (fun x : ℝ => √φ * x) ⁻¹' Icc (-r) r
  have hS (φ : ℝ) : MeasurableSet (S φ) := measurableSet_Icc.preimage (by fun_prop)
  have eqn (φ : ℝ) (hφ : 0 < φ) : (∫ x in Icc (-r) r, marginalDensity 1 (1 / 2) t φ x) =
      ∫ x, (S φ).indicator g x := by
    rw [← integral_indicator measurableSet_Icc]
    let f := (Icc (-r) r).indicator (marginalDensity 1 (1 / 2) t φ)
    change (∫ x, f x) = _
    have h := Measure.integral_comp_mul_left f (√φ)
    rw [abs_of_pos (inv_pos.mpr (sqrt_pos.mpr hφ)), smul_eq_mul] at h
    rw [show (∫ x, f x) = √φ * ∫ x, f (√φ * x) by rw [h, ← mul_assoc, mul_inv_cancel₀
      (sqrt_pos.mpr hφ).ne', one_mul], ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : √φ * x ∈ Icc (-r) r
    · simpa only [f, g, indicator_of_mem hx, indicator_of_mem (show x ∈ S φ from hx)] using
        marginal_rescale ht hφ x
    · simp [f, S, hx]
  have he : (fun φ => ∫ x, (S φ).indicator g x) =ᶠ[𝓝[>] 0]
      (fun φ => ∫ x in Icc (-r) r, marginalDensity 1 (1 / 2) t φ x) := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with φ hφ using (eqn φ hφ).symm
  apply Tendsto.congr' he
  obtain ⟨hg, hmass⟩ := base_marginal ht
  rw [← hmass]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
  · exact Eventually.of_forall fun φ => hg.aestronglyMeasurable.indicator (hS φ)
  · exact Eventually.of_forall fun φ => ae_of_all _ fun x => norm_indicator_le_norm_self _ _
  · exact hg.norm
  · apply ae_of_all
    intro x
    have hh : Tendsto (fun φ : ℝ => √φ * x) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))).mul_const x
    have hev : ∀ᶠ φ : ℝ in 𝓝[>] 0, √φ * x ∈ Icc (-r) r :=
      hh (Icc_mem_nhds (neg_lt_zero.mpr hr) hr)
    apply tendsto_const_nhds.congr'
    exact hev.mono fun φ hφ => (indicator_of_mem (show x ∈ S φ from hφ) g).symm

private theorem marginal_properties {φ t : ℝ} (hφ : 0 < φ) (ht : 0 < t) :
    (∀ x, marginalDensity 1 (1 / 2) t φ (-x) = marginalDensity 1 (1 / 2) t φ x ∧
      marginalDensity 1 (1 / 2) t φ x ≤ marginalDensity 1 (1 / 2) t φ 0) ∧
    (volume.withDensity (fun x => ENNReal.ofReal (marginalDensity 1 (1 / 2) t φ x))) {0} = 0 ∧
    (∃ L : ℝ, 0 < L ∧ Tendsto (fun x => x ^ 2 * marginalDensity 1 (1 / 2) t φ x)
      atTop (𝓝 L)) ∧
    (∀ r : ℝ, 0 < r → Tendsto
      (fun f => ∫ x in Icc (-r) r, marginalDensity 1 (1 / 2) t f x) (𝓝[>] 0) (𝓝 1)) := by
  let v := 2 * (t * φ)
  let c := (2 * √(2 * π * (t * φ)))⁻¹
  have hv : 0 < v := by dsimp [v]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨?_, ?_, ⟨c * v, mul_pos hc hv, ?_⟩, fun _ hr => marginal_concentration ht hr⟩
  · intro x
    simp only [marginal_laplace hφ ht, neg_sq, zero_pow (by decide : 2 ≠ 0), zero_div,
      true_and]
    exact mul_le_mul_of_nonneg_left (laplaceShape_le_zero_value (by positivity)) hc.le
  · exact withDensity_absolutelyContinuous _ _ (measure_singleton (0 : ℝ))
  · have hs : Tendsto (fun x : ℝ => x ^ 2 / v) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const hv
    have h := (laplaceShape_tail.comp hs).const_mul (c * v)
    rw [mul_one] at h
    refine h.congr (fun x => ?_)
    rw [marginal_laplace hφ ht]
    change c * v * (x ^ 2 / v * laplaceShape (x ^ 2 / v)) = x ^ 2 * (c * laplaceShape (x ^ 2 / v))
    field_simp

-- A normalized density slice disintegrates the joint law: check it on measurable rectangles.
private theorem conditional_slice {Ω A B : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    {X : Ω → A} {Y : Ω → B} (hX : Measurable X) (hY : Measurable Y)
    {f : A × B → ℝ≥0∞} (hf : Measurable f)
    (hj : P.map (fun z => (X z, Y z)) = (μ.prod ν).withDensity f) :
    ∀ᵐ z ∂P, (condDistrib id X P (X z)).map Y =
      let ρ := ν.withDensity fun y => f (X z, y)
      (ρ univ)⁻¹ • ρ := by
  let m (x : A) := ∫⁻ y, f (x, y) ∂ν
  have hm : Measurable m := hf.lintegral_prod_right'
  have hmarg : P.map X = μ.withDensity m := by
    rw [← Measure.fst_map_prodMk hX hY, hj]
    ext s hs
    rw [Measure.fst_apply hs, withDensity_apply _ (measurable_fst hs), withDensity_apply _ hs,
      show Prod.fst ⁻¹' s = s ×ˢ (univ : Set B) from prod_univ.symm,
      setLIntegral_prod f hf.aemeasurable, Measure.restrict_univ]
  have hfin : ∀ᵐ x ∂μ, m x ≠ ⊤ := by
    simp_rw [← lt_top_iff_ne_top]
    apply ae_lt_top hm
    have h := measure_lt_top (P.map X) univ
    rwa [hmarg, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lt_top_iff_ne_top] at h
  let p (x : A) (y : B) := (m x)⁻¹ * f (x, y)
  have hp : Measurable (Function.uncurry p) := (hm.comp measurable_fst).inv.mul hf
  let κ := (Kernel.const A ν).withDensity p
  have hk (x : A) : κ x = (m x)⁻¹ • ν.withDensity (fun y => f (x, y)) := by
    rw [show κ x = ν.withDensity (p x) by rw [Kernel.withDensity_apply _ hp]; rfl]
    exact withDensity_smul (m x)⁻¹ (hf.comp (measurable_prodMk_left (x := x)))
  have hk' (x : A) : (ν.withDensity fun y => f (x, y)) univ = m x := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hκ : IsFiniteKernel κ := by
    refine ⟨1, ENNReal.one_lt_top, fun x => ?_⟩
    rw [hk, smul_apply, smul_eq_mul, hk']
    by_cases h0 : m x = 0
    · simp [h0]
    by_cases ht : m x = ⊤
    · simp [ht]
    exact (ENNReal.inv_mul_cancel h0 ht).le
  have hdis : condDistrib Y X P =ᵐ[P.map X] κ := by
    apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hX hY
    rw [hj, hmarg]
    have hfinite : IsFiniteMeasure ((μ.prod ν).withDensity f) := hj ▸ inferInstance
    refine Measure.ext_prod fun {s t} hs ht => ?_
    rw [Measure.compProd_apply_prod hs ht, withDensity_apply _ (hs.prod ht),
      setLIntegral_prod f hf.aemeasurable, setLIntegral_withDensity_eq_setLIntegral_mul _ hm
        (κ.measurable_coe ht) hs]
    apply setLIntegral_congr_fun_ae hs
    filter_upwards [hfin] with x hxt _
    simp only [Pi.mul_apply, hk, smul_apply, smul_eq_mul, withDensity_apply _ ht]
    by_cases h0 : m x = 0
    · rw [h0, zero_mul]
      exact le_antisymm ((setLIntegral_le_lintegral _ _).trans h0.le) bot_le
    · rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hxt, one_mul]
  have hmap := condDistrib_comp (Y := id) (μ := P) hX.aemeasurable aemeasurable_id hY
  filter_upwards [ae_of_ae_map hX.aemeasurable hdis, ae_of_ae_map hX.aemeasurable hmap]
    with z hd he
  dsimp only
  rw [← Kernel.map_apply _ hY, ← he, Function.comp_id, hd, hk, hk']

private theorem posterior_density {K M : ℕ} {m : Fin K → ℕ} (q : State K M m → ℝ≥0∞)
    (hq : (volume.withDensity q) univ < ⊤) (h : 0 < (volume.withDensity q) univ) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      (posterior q hq : Measure _) = c • volume.withDensity q := by
  let ν : FiniteMeasure (State K M m) := ⟨volume.withDensity q, ⟨hq⟩⟩
  have hν : ν ≠ 0 := by
    intro hz
    have he : (ν : Measure (State K M m)) = 0 := by simpa using congrArg FiniteMeasure.toMeasure hz
    change 0 < (ν : Measure (State K M m)) univ at h
    simp [he] at h
  refine ⟨(↑ν.mass⁻¹ : ℝ≥0∞), ?_, ENNReal.coe_ne_top, ?_⟩
  · simpa using ν.mass_ne_zero_iff.mpr hν
  · exact ν.toMeasure_normalize_eq_of_ne_zero hν

private theorem normalize_smul {T : Type*} [MeasurableSpace T] (ν : Measure T) {c : ℝ≥0∞}
    (hc : c ≠ 0) (hct : c ≠ ⊤) : ((c • ν) univ)⁻¹ • c • ν = (ν univ)⁻¹ • ν := by
  rw [smul_apply, smul_eq_mul, ENNReal.mul_inv (Or.inl hc) (Or.inl hct), smul_smul,
    mul_right_comm, ENNReal.inv_mul_cancel hc hct, one_mul]

private theorem split_law {K M : ℕ} {m : Fin K → ℕ} {B : Finset (Coordinates K M m)}
    {T : Type*} [MeasureSpace T] [StandardBorelSpace T] [Nonempty T] [SFinite (volume : Measure T)]
    (e : State K M m ≃ᵐ ({i : Coordinates K M m // i ∉ B} → ℝ) × T)
    (he : MeasurePreserving e volume (volume.prod volume))
    (hf : ∀ z, (e z).1 = outside B z)
    {q : State K M m → ℝ≥0∞} (hq : Measurable q) (hfin : (volume.withDensity q) univ < ⊤)
    (h0 : 0 < (volume.withDensity q) univ) :
    ∀ᵐ z ∂(posterior q hfin : Measure _), (gibbsUpdate (posterior q hfin) B z).map
      (fun u => (e u).2) = let ρ := volume.withDensity fun b => q (e.symm (outside B z, b))
      (ρ univ)⁻¹ • ρ := by
  obtain ⟨c, hc, hct, heq⟩ := posterior_density q hfin h0
  let f (w : ({i : Coordinates K M m // i ∉ B} → ℝ) × T) := c * q (e.symm w)
  have hX : Measurable (outside B) := measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
  have hj : (posterior q hfin : Measure _).map (fun z => (outside B z, (e z).2)) =
      (volume.prod volume).withDensity f := by
    rw [show (fun z => (outside B z, (e z).2)) = e by funext z; rw [← hf, Prod.mk.eta],
      heq, Measure.map_smul, MetaMathlibExt.map_withDensity_measurableEquiv, he.map_eq]
    · exact (withDensity_smul c (hq.comp e.symm.measurable)).symm
    · exact e.measurable.aemeasurable
  have hs := conditional_slice hX (measurable_snd.comp e.measurable) (f := f)
    (measurable_const.mul (hq.comp e.symm.measurable)) hj
  filter_upwards [hs] with z hz
  dsimp only at hz ⊢
  refine hz.trans ?_
  have hm : Measurable (fun b => q (e.symm (outside B z, b))) :=
    hq.comp (e.symm.measurable.comp measurable_prodMk_left)
  have hr : volume.withDensity (fun y => f (outside B z, y)) =
      c • volume.withDensity (fun y => q (e.symm (outside B z, y))) := withDensity_smul c hm
  rw [hr, normalize_smul _ hc hct]

private noncomputable def blockChart {K M : ℕ} {m : Fin K → ℕ} (B : Finset (Coordinates K M m))
    {T : Type*} [MeasurableSpace T] (e : (B → ℝ) ≃ᵐ T) :
    State K M m ≃ᵐ ({i : Coordinates K M m // i ∉ B} → ℝ) × T :=
  ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (· ∈ B)).trans
    (MeasurableEquiv.prodComm)).trans ((MeasurableEquiv.refl _).prodCongr e)

private theorem splitVolume {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    [ip : Fintype {i // p i}] [inot : Fintype {i // ¬ p i}] :
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) p)
      volume (volume.prod volume) := by
  cases Subsingleton.elim (Subtype.fintype p) ip
  cases Subsingleton.elim (Subtype.fintype (fun i => ¬ p i)) inot
  exact volume_preserving_piEquivPiSubtypeProd (fun _ => ℝ) p

private theorem blockChart_preserving {K M : ℕ} {m : Fin K → ℕ} (B : Finset (Coordinates K M m))
    {T : Type*} [MeasureSpace T] (e : (B → ℝ) ≃ᵐ T) (he : MeasurePreserving e) :
    MeasurePreserving (blockChart B e) volume (volume.prod volume) := by
  let U := {i : Coordinates K M m // i ∈ B} → ℝ
  let V := {i : Coordinates K M m // i ∉ B} → ℝ
  let s := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Coordinates K M m => ℝ) (· ∈ B)
  have hs : MeasurePreserving s volume ((volume : Measure U).prod (volume : Measure V)) :=
    splitVolume (fun i : Coordinates K M m => i ∈ B)
  have hswap : MeasurePreserving (@Prod.swap U V) (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have hh : MeasurePreserving (Prod.map (@id V) e) (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure V)).prod he
  exact hh.comp (hswap.comp hs)

private theorem blockChart_outside {K M : ℕ} {m : Fin K → ℕ} (B : Finset (Coordinates K M m))
    {T : Type*} [MeasurableSpace T] (e : (B → ℝ) ≃ᵐ T) (z : State K M m) :
    (blockChart B e z).1 = outside B z := rfl

private abbrev scaleCoord {K M : ℕ} {m : Fin K → ℕ} (j : Fin M) : Coordinates K M m :=
  Sum.inr (Sum.inl j)

private noncomputable def scaleChart {K M : ℕ} {m : Fin K → ℕ} (j : Fin M) :=
  let B : Finset (Coordinates K M m) := {scaleCoord j}
  blockChart B (MeasurableEquiv.funUnique B ℝ)

private theorem scaleChart_snd {K M : ℕ} {m : Fin K → ℕ} (j : Fin M) (z : State K M m) :
    (scaleChart j z).2 = localScale z j := rfl

private theorem scaleChart_update {K M : ℕ} {m : Fin K → ℕ} (j : Fin M) (z : State K M m) (x : ℝ) :
    (scaleChart j).symm (outside {scaleCoord j} z, x) = Function.update z (scaleCoord j) x := by
  apply (scaleChart j).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    change z i.val = Function.update z (scaleCoord j) x i.val
    exact (Function.update_of_ne (by simpa using i.property) ..).symm
  · simp [scaleChart_snd, localScale, scaleCoord]

private theorem measurable_joint {K M : ℕ} {m : Fin K → ℕ} (N : Fin K → ℕ)
    (marker : (k : Fin K) → Fin (m k) → Fin M) (a b φ : ℝ)
    (hat : (k : Fin K) → Fin (m k) → ℝ) (D : (k : Fin K) → Matrix (Fin (m k)) (Fin (m k)) ℝ) :
    Measurable (jointDensity N marker a b φ hat D) := by
  have hg (s : ℝ) {v x : State K M m → ℝ} (hv : Measurable v)
      (hx : Measurable x) : Measurable (fun u => gammaPDFReal s (v u) (x u)) := by
    unfold gammaPDFReal
    apply Measurable.ite (measurableSet_le measurable_const hx) _ measurable_const
    fun_prop
  have hs : MeasurableSet {z : State K M m | PositiveParameters z} := by
    simp only [PositiveParameters, ofPred_and, ofPred_forall]
    have meas (i : Coordinates K M m) : MeasurableSet {z : State K M m | 0 < z i} :=
      measurableSet_lt measurable_const (measurable_pi_apply i)
    exact (MeasurableSet.iInter fun _ => meas _).inter
      ((MeasurableSet.iInter fun _ => meas _).inter (MeasurableSet.iInter fun _ => meas _))
  unfold jointDensity
  refine Measurable.ennreal_ofReal (Measurable.mul ?_ ?_)
  · unfold priorDensity
    apply Measurable.ite hs _ measurable_const
    refine (Measurable.mul ?_ ?_).mul ?_
    · change Measurable fun z : State K M m => ∏ k, 1 / residualVariance z k
      simp only [residualVariance]; fun_prop
    · change Measurable fun z : State K M m => ∏ j, gammaPDFReal a (auxiliaryRate z j)
        (localScale z j) * gammaPDFReal b φ (auxiliaryRate z j)
      apply Finset.measurable_fun_prod
      intro j _
      exact (hg a (measurable_pi_apply _) (measurable_pi_apply _)).mul
        (hg b measurable_const (measurable_pi_apply _))
    · change Measurable fun z : State K M m => ∏ k, ∏ j, gaussianPDFReal 0
        (Real.toNNReal (residualVariance z k / N k * localScale z (marker k j))) (effect z k j)
      simp only [gaussianPDFReal, residualVariance, localScale, effect]; fun_prop
  · unfold summaryLikelihood
    simp only [residualVariance, effect]; fun_prop

-- Relative to unit scale, gamma and Gaussian factors contribute additive exponents.
private noncomputable def ratio (x p d s : ℝ) :=
  x ^ p * exp (-d * (x - 1) - s / 2 * (x⁻¹ - 1))

private theorem ratio_zero (x : ℝ) : ratio x 0 0 0 = 1 := by simp [ratio]

private theorem ratio_mul {x : ℝ} (hx : 0 < x) (p q d e s t : ℝ) :
    ratio x p d s * ratio x q e t = ratio x (p + q) (d + e) (s + t) := by
  unfold ratio
  rw [rpow_add hx, mul_mul_mul_comm, ← exp_add]
  congr 2
  ring

private theorem prod_ratio {ι : Type*} (I : Finset ι) {x : ℝ} (hx : 0 < x)
    (p d s : ι → ℝ) : (∏ i ∈ I, ratio x (p i) (d i) (s i)) =
      ratio x (∑ i ∈ I, p i) (∑ i ∈ I, d i) (∑ i ∈ I, s i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [ratio_zero]
  | insert i I hi ih => simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih, ratio_mul hx]

private theorem gamma_ratio {x : ℝ} (hx : 0 < x) (a d : ℝ) :
    gammaPDFReal a d x = gammaPDFReal a d 1 * ratio x (a - 1) d 0 := by
  simp only [gammaPDFReal, ratio, ite_eq_left hx.le, ite_eq_left zero_le_one,
    one_rpow, mul_one, zero_div, zero_mul, sub_zero]
  rw [show -(d * x) = -d + -d * (x - 1) by ring, exp_add]
  ring

private theorem gaussian_ratio {x n v : ℝ} (hx : 0 < x) (hn : 0 < n) (hv : 0 < v) (β : ℝ) :
    gaussianPDFReal 0 (Real.toNNReal (v / n * x)) β = gaussianPDFReal 0 (Real.toNNReal (v / n)) β *
      ratio x (-(1 / 2)) 0 (n * β ^ 2 / v) := by
  simp only [gaussianPDFReal, ratio, coe_toNNReal _ (mul_pos (div_pos hv hn) hx).le,
    coe_toNNReal _ (div_pos hv hn).le, sub_zero, neg_zero, zero_mul, zero_sub]
  rw [show 2 * π * (v / n * x) = (2 * π * (v / n)) * x by ring, sqrt_mul (by positivity),
    rpow_neg hx.le, ← sqrt_eq_rpow, _root_.mul_inv_rev,
    show -(β ^ 2) / (2 * (v / n * x)) = -(β ^ 2) / (2 * (v / n)) +
      -(n * β ^ 2 / v / 2 * (x⁻¹ - 1)) by field_simp; ring, exp_add]
  ring

private abbrev sc {K M : ℕ} {m : Fin K → ℕ} (j : Fin M) : Coordinates K M m := .inr (.inl j)
private def upd {K M : ℕ} {m : Fin K → ℕ} (z : State K M m) (j : Fin M) (x : ℝ) : State K M m :=
  Function.update z (sc j) x

private theorem upd_pos {K M : ℕ} {m : Fin K → ℕ} {z : State K M m}
    (hz : PositiveParameters z) (j : Fin M) (x : ℝ) : PositiveParameters (upd z j x) ↔ 0 < x := by
  constructor
  · exact fun h => by simpa [localScale, upd, sc] using h.2.1 j
  · intro hx
    refine ⟨fun k => ?_, fun l => ?_, fun l => ?_⟩
    · simpa [residualVariance, upd, sc] using hz.1 k
    · by_cases h : l = j
      · simpa [localScale, upd, sc, h] using hx
      · simpa [localScale, upd, sc, h] using hz.2.1 l
    · simpa [auxiliaryRate, upd, sc] using hz.2.2 l

private theorem upd_lik {K M : ℕ} {m : Fin K → ℕ} (N : Fin K → ℕ)
    (hat : (k : Fin K) → Fin (m k) → ℝ) (D : (k : Fin K) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (z : State K M m) (j : Fin M) (x : ℝ) :
    summaryLikelihood N hat D (upd z j x) = summaryLikelihood N hat D z := by
  simp [summaryLikelihood, upd, sc, residualVariance, effect]

private theorem scale_factor {K M : ℕ} {m : Fin K → ℕ} (N : Fin K → ℕ) (hN : ∀ k, 0 < N k)
    (marker : (k : Fin K) → Fin (m k) → Fin M) (a b φ : ℝ)
    (hat : (k : Fin K) → Fin (m k) → ℝ) (D : (k : Fin K) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (z : State K M m) (hz : PositiveParameters z) (j : Fin M) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ x, jointDensity N marker a b φ hat D (upd z j x) =
      c * sharedScaleWeight N marker a z j x := by
  classical
  let d := auxiliaryRate z j
  let cnt k := (Finset.univ.filter (fun l => marker k l = j)).card
  let p (k : Fin K) (l : Fin (m k)) : ℝ := if marker k l = j then -(1 / 2) else 0
  let s (k : Fin K) (l : Fin (m k)) : ℝ := if marker k l = j then
    (N k : ℝ) * effect z k l ^ 2 / residualVariance z k else 0
  let S := ∑ k, ∑ l, s k l
  let P := a - 1 - (↑(∑ k, cnt k) : ℝ) / 2
  let G (x : ℝ) (l : Fin M) := gammaPDFReal a (auxiliaryRate z l) (localScale (upd z j x) l) *
    gammaPDFReal b φ (auxiliaryRate z l)
  let H (x : ℝ) (k : Fin K) (l : Fin (m k)) := gaussianPDFReal 0
    (Real.toNNReal (residualVariance z k / N k * localScale (upd z j x) (marker k l)))
    (effect z k l)
  let C := (∏ k, 1 / residualVariance z k) * (∏ l, G 1 l) * (∏ k, ∏ l, H 1 k l) *
    summaryLikelihood N hat D z * exp (d + S / 2)
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun x => ?_⟩
  by_cases hx : 0 < x
  · have hg (l : Fin M) : G x l = G 1 l * ratio x (if l = j then a - 1 else 0)
        (if l = j then d else 0) 0 := by
      by_cases hl : l = j
      · subst l
        simp only [G, d, localScale, upd, sc, Function.update_self, ↓reduceIte]
        rw [gamma_ratio hx a (auxiliaryRate z j)]
        ring
      · simp [G, localScale, upd, sc, hl, ratio_zero]
    have hh (k : Fin K) (l : Fin (m k)) : H x k l = H 1 k l * ratio x (p k l) 0 (s k l) := by
      by_cases hl : marker k l = j
      · simpa [H, p, s, hl, localScale, upd, sc] using
          gaussian_ratio hx (Nat.cast_pos.mpr (hN k)) (hz.1 k) (effect z k l)
      · simp [H, p, s, localScale, upd, sc, hl, ratio_zero]
    have hp (k : Fin K) : (∑ l, p k l) = -(cnt k : ℝ) / 2 := by
      simp only [p, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, cnt]; ring
    have hgs : (∏ l, G x l) = (∏ l, G 1 l) * ratio x (a - 1) d 0 := by
      simp_rw [hg, Finset.prod_mul_distrib, prod_ratio _ hx]; simp
    have hhs : (∏ k, ∏ l, H x k l) = (∏ k, ∏ l, H 1 k l) *
        ratio x (-(↑(∑ k, cnt k) : ℝ) / 2) 0 S := by
      simp_rw [hh, Finset.prod_mul_distrib, prod_ratio _ hx]
      simp only [hp, Finset.sum_const_zero, ← Finset.sum_div, Finset.sum_neg_distrib,
        Nat.cast_sum, S]
    have hprior : priorDensity N marker a b φ (upd z j x) =
        (∏ k, 1 / residualVariance z k) * (∏ l, G x l) * (∏ k, ∏ l, H x k l) := by
      simp only [priorDensity, ite_eq_left ((upd_pos hz j x).mpr hx), G, H]
      simp [residualVariance, auxiliaryRate, effect, upd, sc, Function.update_of_ne]
    have hr : ratio x (a - 1) d 0 * ratio x (-(↑(∑ k, cnt k) : ℝ) / 2) 0 S =
        exp (d + S / 2) * (x ^ P * exp (-d * x - S / (2 * x))) := by
      rw [ratio_mul hx, ratio, add_zero, zero_add, mul_left_comm, ← exp_add]
      congr 2 <;> (try dsimp only [P]) <;> ring
    have hr' : priorDensity N marker a b φ (upd z j x) * summaryLikelihood N hat D (upd z j x) =
        C * (x ^ P * exp (-d * x - S / (2 * x))) := by
      rw [hprior, upd_lik, hgs, hhs]; dsimp only [C]
      linear_combination (∏ k, 1 / residualVariance z k) * (∏ l, G 1 l) *
        (∏ k, ∏ l, H 1 k l) * summaryLikelihood N hat D z * hr
    rw [jointDensity, hr', ENNReal.ofReal_mul' (by positivity), sharedScaleWeight, ite_eq_left hx]
  · have hn : ¬ PositiveParameters (upd z j x) := (upd_pos hz j x).not.mpr hx
    simp [jointDensity, priorDensity, hn, sharedScaleWeight, hx]

private theorem posterior_support {K M : ℕ} {m : Fin K → ℕ} {q : State K M m → ℝ≥0∞}
    (hq : Measurable q) (hfin : (volume.withDensity q) univ < ⊤)
    (h0 : 0 < (volume.withDensity q) univ) :
    ∀ᵐ z ∂(posterior q hfin : Measure _), q z ≠ 0 := by
  obtain ⟨c, _, _, heq⟩ := posterior_density q hfin h0
  rw [heq]
  apply Measure.ae_smul_measure
  rw [ae_withDensity_iff hq]
  exact ae_of_all _ fun _ => id

private theorem shared_conditional {K M : ℕ} {m : Fin K → ℕ} (N : Fin K → ℕ) (hN : ∀ k, 0 < N k)
    (marker : (k : Fin K) → Fin (m k) → Fin M) (a b φ : ℝ)
    (hat : (k : Fin K) → Fin (m k) → ℝ) (D : (k : Fin K) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (hfin : (volume.withDensity (jointDensity N marker a b φ hat D)) univ < ⊤)
    (h0 : 0 < (volume.withDensity (jointDensity N marker a b φ hat D)) univ) (j : Fin M) :
    let μ := posterior (jointDensity N marker a b φ hat D) hfin
    ∀ᵐ z ∂(μ : Measure _), let ρ := volume.withDensity (sharedScaleWeight N marker a z j)
      (gibbsUpdate μ {scaleCoord j} z).map (fun u => localScale u j) = (ρ univ)⁻¹ • ρ := by
  let q := jointDensity N marker a b φ hat D
  have hq := measurable_joint N marker a b φ hat D
  let B : Finset (Coordinates K M m) := {scaleCoord j}
  have he := blockChart_preserving B _ (volume_preserving_funUnique B ℝ)
  have hs := split_law (scaleChart j) he (fun _ => rfl) hq hfin h0
  filter_upwards [hs, posterior_support hq hfin h0] with z hslice hz
  have hp : PositiveParameters z := by
    by_contra hn
    exact hz (by simp [jointDensity, priorDensity, hn])
  obtain ⟨c, hct, h⟩ := scale_factor N hN marker a b φ hat D z hp j
  have hc : c ≠ 0 := by
    intro hc
    specialize h (localScale z j)
    have hu : upd z j (localScale z j) = z := Function.update_eq_self ..
    exact hz (by simpa only [hu, hc, zero_mul] using h)
  refine hslice.trans ?_
  dsimp only
  have hr : volume.withDensity (fun y => q ((scaleChart j).symm (outside B z, y))) =
      c • volume.withDensity (sharedScaleWeight N marker a z j) := by
    rw [← withDensity_smul' c _ hct]
    apply withDensity_congr_ae
    apply ae_of_all
    intro x
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [scaleChart_update]
    exact h x
  rw [hr, normalize_smul _ hc hct]

private def effectCoord {K M : ℕ} {m : Fin K → ℕ} (k : Fin K) (j : Fin (m k)) :
    Coordinates K M m := .inr (.inr (.inr ⟨k, j⟩))

private noncomputable def effectIndex {K M : ℕ} {m : Fin K → ℕ} (k : Fin K) :
    Fin (m k) ≃ ↥(effectBlock K M m k) :=
  Equiv.ofBijective (fun j => ⟨effectCoord k j, Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩) (by
    constructor
    · intro i j h
      simpa [effectCoord] using congrArg Subtype.val h
    · rintro ⟨i, hi⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hi
      exact ⟨j, Subtype.ext hj⟩)

private noncomputable def effectRead {K M : ℕ} {m : Fin K → ℕ} (k : Fin K) :
    (↥(effectBlock K M m k) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m k)) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (effectIndex k).symm).trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m k) => ℝ)).symm.toHomeomorph.toMeasurableEquiv

private theorem effectRead_preserving {K M : ℕ} {m : Fin K → ℕ} (k : Fin K) :
    MeasurePreserving (effectRead (M := M) (m := m) k) :=
  (PiLp.volume_preserving_toLp _).comp
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (effectIndex k).symm)

private theorem effectRead_proj {K M : ℕ} {m : Fin K → ℕ} (k : Fin K) (z : State K M m) :
    effectRead k (fun i => z i.val) = toLp 2 (effect z k) := by
  ext j
  change ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (effectIndex k).symm)
    (fun i => z i.val)) j = effect z k j
  trans z ((effectIndex (M := M) k j).val)
  · simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ)
      (effectIndex (M := M) k).symm (fun i => z i.val) (effectIndex k j)
  · rfl

private theorem completed_square {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef)
    (b x : Fin r → ℝ) :
    let m := A⁻¹ *ᵥ b
    (x - m) ⬝ᵥ A *ᵥ (x - m) = x ⬝ᵥ A *ᵥ x - 2 * (x ⬝ᵥ b) + m ⬝ᵥ b := by
  intro m
  have hm : A *ᵥ m = b := by
    dsimp only [m]; rw [mulVec_mulVec, mul_nonsing_inv _ hA.det_pos.ne'.isUnit, one_mulVec]
  have hcross : m ⬝ᵥ A *ᵥ x = x ⬝ᵥ b := by
    simpa [hm] using hA.isHermitian.star_dotProduct_mulVec_comm m x
  rw [mulVec_sub, hm, dotProduct_sub, sub_dotProduct, sub_dotProduct, hcross]
  ring

private theorem quadratic_sum {r : ℕ} (D : Matrix (Fin r) (Fin r) ℝ) (x : Fin r → ℝ) :
    (∑ j, ∑ l, x j * D j l * x l) = x ⬝ᵥ D *ᵥ x := by
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

private theorem scaled_precision_inv {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef)
    {v : ℝ} (hv : 0 < v) : (v • A⁻¹)⁻¹ = v⁻¹ • A := by
  have h := Matrix.inv_smul' A⁻¹ (Units.mk0 v hv.ne') hA.inv.det_pos.ne'.isUnit
  simpa [Units.smul_def, nonsing_inv_nonsing_inv _ hA.det_pos.ne'.isUnit] using h

-- Complete the square using the LD matrix plus the diagonal prior precision.
private theorem gaussian_form {r : ℕ} (D : Matrix (Fin r) (Fin r) ℝ) (hD : D.PosSemidef)
    (b ψ : Fin r → ℝ) (hψ : ∀ i, 0 < ψ i) {v : ℝ} (hv : 0 < v) :
    let A := D + diagonal (fun i => (ψ i)⁻¹)
    ∃ c : ℝ, ∀ x : Fin r → ℝ,
      (∏ i, gaussianPDFReal 0 (Real.toNNReal (v * ψ i)) (x i)) *
        exp (-(1 / (2 * v)) * (1 - 2 * ∑ i, x i * b i + ∑ i, ∑ j, x i * D i j * x j)) =
        c * MetaMathlibExt.multivariateGaussianPDFReal (toLp 2 (A⁻¹ *ᵥ b))
          (v • A⁻¹) (toLp 2 x) := by
  intro A
  have hA : A.PosDef := Matrix.PosDef.posSemidef_add hD (.diagonal fun i => inv_pos.mpr (hψ i))
  let m := A⁻¹ *ᵥ b
  let R := ((√(2 * π)) ^ r)⁻¹ * (√(v • A⁻¹).det)⁻¹
  have hR : 0 < R := by
    have hd := (hA.inv.smul hv).det_pos
    dsimp [R]; positivity
  let C := ∏ i, (√(2 * π * (v * ψ i)))⁻¹
  refine ⟨C * exp (-(1 - m ⬝ᵥ b) / (2 * v)) / R, fun x => ?_⟩
  let J := ∑ i, x i ^ 2 / ψ i
  have hJ : x ⬝ᵥ A *ᵥ x = x ⬝ᵥ D *ᵥ x + J := by
    dsimp only [A]
    rw [add_mulVec, dotProduct_add]
    congr 1
    simp only [J, dotProduct, mulVec_diagonal, div_eq_mul_inv, pow_two]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsq := completed_square hA b x
  change (x - m) ⬝ᵥ A *ᵥ (x - m) = _ at hsq
  rw [hJ] at hsq
  let Q := x ⬝ᵥ D *ᵥ x + J - 2 * (x ⬝ᵥ b) + m ⬝ᵥ b
  have hpdf : MetaMathlibExt.multivariateGaussianPDFReal (toLp 2 m) (v • A⁻¹) (toLp 2 x) =
      R * exp (-Q / (2 * v)) := by
    unfold MetaMathlibExt.multivariateGaussianPDFReal
    change _ * exp (-((x - m) ⬝ᵥ (v • A⁻¹)⁻¹ *ᵥ (x - m)) / 2) = _
    rw [scaled_precision_inv hA hv, smul_mulVec, dotProduct_smul, smul_eq_mul, hsq]
    simp only [Q, R, m, Fintype.card_fin]
    congr 2
    ring
  have hg : (∏ i, gaussianPDFReal 0 (Real.toNNReal (v * ψ i)) (x i)) =
      C * exp (-J / (2 * v)) := by
    simp only [gaussianPDFReal, coe_toNNReal _ (mul_pos hv (hψ _)).le, sub_zero,
      Finset.prod_mul_distrib, ← exp_sum]
    congr 2
    dsimp only [J]
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  change _ = _ * MetaMathlibExt.multivariateGaussianPDFReal (toLp 2 m) (v • A⁻¹) (toLp 2 x)
  have cancel (a d : ℝ) : a / R * (R * d) = a * d := by field_simp
  rw [hpdf, hg, quadratic_sum, cancel]
  simp only [mul_assoc, ← exp_add]
  congr 2
  dsimp only [Q, dotProduct]
  ring

private theorem effect_factor {K M : ℕ} {m : Fin K → ℕ} (N : Fin K → ℕ) (hN : ∀ k, 0 < N k)
    (marker : (k : Fin K) → Fin (m k) → Fin M) (a b φ : ℝ)
    (hat : (k : Fin K) → Fin (m k) → ℝ) (D : (k : Fin K) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (hD : ∀ k, (D k).PosSemidef) (z : State K M m) (hz : PositiveParameters z) (k : Fin K) :
    let A := effectPrecision marker D z k
    let f := MetaMathlibExt.multivariateGaussianPDFReal (toLp 2 (A⁻¹ *ᵥ hat k))
      ((residualVariance z k / N k) • A⁻¹)
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ u, outside (effectBlock K M m k) u = outside (effectBlock K M m k) z →
      jointDensity N marker a b φ hat D u = c * ENNReal.ofReal (f (toLp 2 (effect u k))) := by
  classical
  intro A f
  let v := residualVariance z k / N k
  let g (i : Fin (m k)) := localScale z (marker k i)
  have hv : 0 < v := div_pos (hz.1 k) (Nat.cast_pos.mpr (hN k))
  obtain ⟨c, hc⟩ := gaussian_form (D k) (hD k) (hat k) g (fun i => hz.2.1 _) hv
  let J (u : State K M m) := (∏ i, 1 / residualVariance u i) *
    ∏ j, gammaPDFReal a (auxiliaryRate u j) (localScale u j) * gammaPDFReal b φ (auxiliaryRate u j)
  let F (u : State K M m) (i : Fin K) :=
    (∏ j, gaussianPDFReal 0 (Real.toNNReal (residualVariance u i / N i * localScale u (marker i j)))
      (effect u i j)) * ((√(2 * π * residualVariance u i))⁻¹ ^ N i *
      exp (-((N i : ℝ) / (2 * residualVariance u i)) *
        (1 - 2 * ∑ j, effect u i j * hat i j + ∑ j, ∑ l, effect u i j * D i j l * effect u i l)))
  let R := (√(2 * π * residualVariance z k))⁻¹ ^ N k
  let C := J z * (∏ i ∈ {k}ᶜ, F z i) * R * c
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun u hu => ?_⟩
  have agree (i : Coordinates K M m) (hi : i ∉ effectBlock K M m k) : u i = z i :=
    congrFun hu ⟨i, hi⟩
  have hrv (i) : residualVariance u i = residualVariance z i := agree _ (by simp [effectBlock])
  have hsc (i) : localScale u i = localScale z i := agree _ (by simp [effectBlock])
  have haux (i) : auxiliaryRate u i = auxiliaryRate z i := agree _ (by simp [effectBlock])
  have heff (i) (hi : i ≠ k) (j) : effect u i j = effect z i j := by
    apply agree
    intro h
    obtain ⟨l, _, hl⟩ := Finset.mem_map.mp h
    have he : (⟨k, l⟩ : Sigma (fun k => Fin (m k))) = ⟨i, j⟩ := by simpa using hl
    exact hi (congrArg Sigma.fst he).symm
  have hpos : PositiveParameters u := by simpa only [PositiveParameters, hrv, hsc, haux] using hz
  have hJ : J u = J z := by simp only [J, hrv, hsc, haux]
  have hother : (∏ i ∈ {k}ᶜ, F u i) = ∏ i ∈ {k}ᶜ, F z i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hik : i ≠ k := by simpa using hi
    simp only [F, hrv, hsc, heff i hik]
  have hfk : F u k = R * (c * f (toLp 2 (effect u k))) := by
    simp only [F, hrv, hsc]
    have he : (N k : ℝ) / (2 * residualVariance z k) = 1 / (2 * v) := by
      dsimp only [v]; field_simp
    rw [he, mul_left_comm]
    exact congrArg (R * ·) (hc (effect u k))
  have hq : jointDensity N marker a b φ hat D u = ENNReal.ofReal (J u * ∏ i, F u i) := by
    simp only [jointDensity, priorDensity, ite_eq_left hpos, summaryLikelihood, J, F,
      Finset.prod_mul_distrib]
    congr 1; ring
  have hf (y) : 0 ≤ f y := by
    dsimp only [f, MetaMathlibExt.multivariateGaussianPDFReal]; positivity
  rw [hq, Fintype.prod_eq_mul_prod_compl k (F u), hJ, hother, hfk, ← ENNReal.ofReal_mul' (hf _)]
  congr 1; dsimp only [C]; ring

private theorem effect_conditional {K M : ℕ} {m : Fin K → ℕ} (N : Fin K → ℕ) (hN : ∀ k, 0 < N k)
    (marker : (k : Fin K) → Fin (m k) → Fin M) (a b φ : ℝ)
    (hat : (k : Fin K) → Fin (m k) → ℝ) (D : (k : Fin K) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (hD : ∀ k, (D k).PosSemidef)
    (hfin : (volume.withDensity (jointDensity N marker a b φ hat D)) univ < ⊤)
    (h0 : 0 < (volume.withDensity (jointDensity N marker a b φ hat D)) univ) (k : Fin K) :
    let μ := posterior (jointDensity N marker a b φ hat D) hfin
    ∀ᵐ z ∂(μ : Measure _), (gibbsUpdate μ (effectBlock K M m k) z).map
      (fun u => toLp 2 (fun j => effect u k j)) =
      multivariateGaussian (toLp 2 ((effectPrecision marker D z k)⁻¹ *ᵥ hat k))
        ((residualVariance z k / N k) • (effectPrecision marker D z k)⁻¹) := by
  let q := jointDensity N marker a b φ hat D
  have hq := measurable_joint N marker a b φ hat D
  let B := effectBlock K M m k
  let e := blockChart B (effectRead k)
  have he := blockChart_preserving B _ (effectRead_preserving k)
  have hs := split_law e he (fun _ => rfl) hq hfin h0
  have es (u : State K M m) : (e u).2 = toLp 2 (effect u k) := effectRead_proj k u
  filter_upwards [hs, posterior_support hq hfin h0] with z hslice hz
  have hp : PositiveParameters z := by
    by_contra hn
    exact hz (by simp [jointDensity, priorDensity, hn])
  obtain ⟨c, hct, hfac⟩ := effect_factor N hN marker a b φ hat D hD z hp k
  let A := effectPrecision marker D z k
  let V := (residualVariance z k / N k) • A⁻¹
  let mean := toLp 2 (A⁻¹ *ᵥ hat k)
  let G := multivariateGaussian mean V
  have hA : A.PosDef := Matrix.PosDef.posSemidef_add (hD k)
    (.diagonal fun i => inv_pos.mpr (hp.2.1 (marker k i)))
  have hV : V.PosDef := hA.inv.smul (div_pos (hp.1 k) (Nat.cast_pos.mpr (hN k)))
  have hc : c ≠ 0 := by
    intro hc
    exact hz (by simpa [hc] using hfac z rfl)
  dsimp only at hslice ⊢
  simp_rw [es] at hslice
  refine hslice.trans ?_
  have hr : volume.withDensity (fun y => q (e.symm (outside B z, y))) = c • G := by
    rw [show G = _ from MetaMathlibExt.multivariateGaussian_eq_withDensity mean hV,
      ← withDensity_smul' c _ hct]
    apply withDensity_congr_ae
    apply ae_of_all
    intro y
    let u := e.symm (outside B z, y)
    have eu : e u = (outside B z, y) := e.apply_symm_apply _
    have hy : toLp 2 (effect u k) = y := (es u).symm.trans (congrArg Prod.snd eu)
    exact (hfac u (congrArg Prod.fst eu)).trans (by rw [hy]; rfl)
  change ((volume.withDensity (fun y => q (e.symm (outside B z, y)))) univ)⁻¹ • _ = G
  rw [hr, normalize_smul _ hc hct, measure_univ, inv_one, one_smul]

-- The frozen hypotheses hK, hM, hm, hmarker, hX, hτ, and hLD are not needed for the identities.
-- [Fintype C] supplies a validation minimizer but does not occur in the conclusion.
set_option linter.unusedVariables false in
set_option linter.unusedFintypeInType false in
/-- **PRS-CSx: coupled continuous shrinkage and summary-statistic inference.**
The hierarchy is `priorDensity`, including the measure `variancePrior`; residuals have
law `residualLaw`. Population SNP lists inject into a common SNP index. Gamma distributions
use shape and rate; effects remain population specific while local scales and `φ` are shared.

For standardized data, the individual likelihood equals the empirical-LD summary likelihood.
Reference LD is positive semidefinite and has an explicit entrywise error bound `τ`; its
likelihood differs by the displayed quadratic exponential factor, rather than being asserted
equal to the individual likelihood. Normalizable, nonzero posterior weights have Gibbs block
updates, with the stated Gaussian effect-block full conditional and generalized inverse
Gaussian shared-scale conditional. For `a = 1`, `b = 1/2`, the
marginal density is symmetric, maximized at zero, concentrates in every neighborhood of zero
as `φ` decreases to zero, and has positive finite `x⁻²` tail asymptotics. There is no atom at zero.

Integrable posterior effects give scores. Validation scores must be nonconstant to standardize
them. Tuning minimizes any supplied validation criterion over a supplied finite nonempty set
of shrinkage/weight candidates; no particular loss or globally optimal continuous tuning is
asserted. Sample standardization uses divisor `N` (and `V` for validation scores). Posterior
propriety, effect integrability, and score nondegeneracy are explicit analytic side conditions.

Source: Y. Ruan, K. Lin and Y.-C. A. Feng, "Improving polygenic prediction in ancestrally diverse
populations", Nature Genetics (2022), Methods, "PRS-CSx",
https://doi.org/10.1038/s41588-022-01054-7; T. Ge et al., Nature Communications (2019), PRS-CS. -/
@[nolint unusedArguments]
public theorem prsCSx_specification (K M V : ℕ) (m N : Fin K → ℕ)
    (hK : 0 < K) (hM : 0 < M) (hV : 0 < V) (hN : ∀ k, 0 < N k)
    (hm : ∀ k, 0 < m k) (marker : (k : Fin K) → Fin (m k) → Fin M)
    (hmarker : ∀ k, Function.Injective (marker k))
    (X : (k : Fin K) → Matrix (Fin (N k)) (Fin (m k)) ℝ)
    (y : (k : Fin K) → Fin (N k) → ℝ) (hX : ∀ k, IsStandardized (X k))
    (hy : ∀ k, IsStandardized (fun i (_ : Fin 1) => y k i))
    (D : (k : Fin K) → Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (hD : ∀ k, (D k).PosSemidef) (τ : Fin K → ℝ) (hτ : ∀ k, 0 ≤ τ k)
    (hLD : ∀ k j l, |D k j l - ldCorr (X k) j l| ≤ τ k)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (C : Type) [Fintype C] [Nonempty C] (φ : C → ℝ) (hφ : ∀ c, 0 < φ c)
    (weights : C → Fin K → ℝ) (validation : Matrix (Fin V) (Fin M) ℝ)
    (validationY : Fin V → ℝ) (loss : (Fin V → ℝ) → (Fin V → ℝ) → ℝ)
    (hfinite : ∀ c, (volume.withDensity
      (jointDensity N marker a b (φ c) (fun k => marginalSummary (N k) (m k) (X k) (y k)) D))
      Set.univ < ⊤)
    (hpositive : ∀ c, 0 < (volume.withDensity
      (jointDensity N marker a b (φ c) (fun k => marginalSummary (N k) (m k) (X k) (y k)) D))
      Set.univ) :
    let hat := fun k => marginalSummary (N k) (m k) (X k) (y k)
    let q := fun c => jointDensity N marker a b (φ c) hat D
    let μ := fun c => posterior (q c) (hfinite c)
    (∀ z : State K M m, PositiveParameters z →
      individualLikelihood N X y z =
        summaryLikelihood N hat (fun k => ldCorr (X k)) z ∧
      summaryLikelihood N hat D z = individualLikelihood N X y z *
        Real.exp (-∑ k, (N k : ℝ) / (2 * residualVariance z k) *
          ∑ j, ∑ l, effect z k j * (D k j l - ldCorr (X k) j l) * effect z k l)) ∧
    (∀ c B, B ∈ blocks K M m →
      (μ c : Measure (State K M m)).bind (gibbsUpdate (μ c) B) = μ c) ∧
    (∀ c k, ∀ᵐ z ∂(μ c : Measure (State K M m)),
      (gibbsUpdate (μ c) (effectBlock K M m k) z).map
        (fun u => toLp 2 (fun j => effect u k j)) =
      multivariateGaussian (toLp 2 ((effectPrecision marker D z k)⁻¹ *ᵥ hat k))
        ((residualVariance z k / N k) • (effectPrecision marker D z k)⁻¹)) ∧
    (∀ c j, ∀ᵐ z ∂(μ c : Measure (State K M m)),
      let ρ : Measure ℝ := volume.withDensity (sharedScaleWeight N marker a z j)
      (gibbsUpdate (μ c) {Sum.inr (Sum.inl j)} z).map (fun u => localScale u j) =
        (ρ Set.univ)⁻¹ • ρ) ∧
    (a = 1 → b = 1 / 2 → ∀ c t, 0 < t →
      (∀ x, marginalDensity a b t (φ c) (-x) = marginalDensity a b t (φ c) x ∧
        marginalDensity a b t (φ c) x ≤ marginalDensity a b t (φ c) 0) ∧
      (volume.withDensity (fun x => ENNReal.ofReal (marginalDensity a b t (φ c) x))) {0} = 0 ∧
      (∃ L : ℝ, 0 < L ∧ Tendsto (fun x => x ^ 2 * marginalDensity a b t (φ c) x)
        atTop (nhds L)) ∧
      (∀ r : ℝ, 0 < r → Tendsto
        (fun f => ∫ x in Set.Icc (-r) r, marginalDensity a b t f x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))) ∧
    ((∀ c k j, Integrable (fun z => effect z k j) (μ c : Measure (State K M m))) →
      (∀ c k, 0 < scoreScale marker (μ c) validation k) →
      (∀ c k, IsStandardized (fun i (_ : Fin 1) =>
        (populationScore marker (μ c) (validation i) k - scoreCenter marker (μ c) validation k) /
          scoreScale marker (μ c) validation k)) ∧
      ∃ best : C, (∀ c, loss validationY
        (fun i => predictor marker (μ best) validation (weights best) (validation i)) ≤
        loss validationY (fun i => predictor marker (μ c) validation (weights c) (validation i))) ∧
        ∀ x, predictor marker (μ best) validation (weights best) x =
          ∑ k, weights best k *
            ((∑ j, x (marker k j) * ∫ z, effect z k j ∂(μ best : Measure (State K M m)) -
              scoreCenter marker (μ best) validation k) / scoreScale marker (μ best) validation k))
    := by
  intro hat q μ
  refine ⟨?_, fun c B _ => bind_gibbsUpdate_eq (μ c) B, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have he := empirical_likelihood N hN X y hy z hz
    refine ⟨he, ?_⟩
    rw [he]
    exact reference_likelihood N hat D (fun k => ldCorr (X k)) z
  · exact fun c k => effect_conditional N hN marker a b (φ c) hat D hD (hfinite c) (hpositive c) k
  · exact fun c j => shared_conditional N hN marker a b (φ c) hat D (hfinite c) (hpositive c) j
  · rintro rfl rfl c t ht
    exact marginal_properties (hφ c) ht
  · intro _ hs
    exact ⟨fun c k => standardize_scores hV (fun i => populationScore marker (μ c) (validation i) k)
      (hs c k), validation_choice μ weights marker validation validationY loss⟩

end WantedExt.Biology.PRSCSxWanted
