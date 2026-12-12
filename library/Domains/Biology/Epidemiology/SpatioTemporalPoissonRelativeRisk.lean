/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import MathlibExt.Probability.Distributions.PoissonKernel

/-!
# Spatio-temporal Poisson relative-risk model

Areas `i` have populations `P i j` in age groups `j`, and `f j` is the national incidence in age
group `j`. The expected count of area `i` by indirect standardization is `E_i = ∑_j f_j P_{ij}`
(`expectedCount`, Eq. (1) of the source). The observed counts `O_{it}` (area `i`, day `t`; in the
source cumulative counts) follow `O_{it} ~ Poisson (E_i μ_{it})` with

`log μ_{it} = α + ∑_k β_k X_{ik} + p (X_{i,t-ℓ}) + s_i + u_i + δ_t + ε_t`

(`logRelativeRisk`, Eq. (2)), where `X_{ik}` are area-level covariates, `p` is a cubic polynomial
without intercept in a covariate lagged by `ℓ` days (the source fits one such covariate at a time),
`s_i` is a spatially structured effect with the Besag intrinsic conditional autoregressive prior on
the contiguity graph (for positive variance and an area with at least one neighbour, given the
others, `s_i` is normal with mean the average of `s` over the `n_i` neighbours of `i` and variance
`σ_s² / n_i`: `icarConditionalLaw`; for isolates the point mass at `0` there is a separate
convention), `u_i` and `ε_t` are independent
Gaussian effects (`gaussianEffectsLaw`), and `δ_t` is a second-order random walk
(`δ_{t+2} - 2 δ_{t+1} + δ_t` independent normal with mean zero and common variance:
`secondDifference`).

The intrinsic autoregressive and random-walk priors are improper: their log densities
`icarLogDensity` and `rw2LogDensity` (up to an additive constant) are invariant under adding a
constant to all `s_i` and a constant or a linear trend in `t` to `δ_t`, so an identifying constraint
such as sum-to-zero is needed to separate them from `α` (for the intrinsic prior, one constraint per
connected component of the graph). `icarLogDensity_update_sub` and
`icarLogDensity_update_sub_eq_log_gaussianPDF` show that, for positive variance and positive degree,
`icarLogDensity` has the stated conditional laws; an isolate contributes no edge, so there the
density is flat. The theorems of this file are derived here from the definitions; the source does
not prove them.

Source: Á. Briz-Redón and Á. Serrano-Aroca, "A spatio-temporal analysis for exploring the effect of
temperature on COVID-19 early evolution in Spain", Science of the Total Environment 728 (2020),
138811, Data (Eq. 1), Methodology, "Statistical modelling approach", Eq. (2), and Results,
<https://doi.org/10.1016/j.scitotenv.2020.138811>; the Besag intrinsic autoregressive prior is
that of J. Besag, J. York and A. Mollié, "Bayesian image restoration, with two applications in
spatial statistics", Annals of the Institute of Statistical Mathematics 43 (1991), 1–20, Section 4
(equations (4.2)–(4.3)).
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.SpatioTemporalPoissonRelativeRisk

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Area Age : Type*} [Fintype Area] [Fintype Age]

/-- The expected count `E_i = ∑_j f_j P_{ij}` of area `i` by indirect standardization: the
national incidence `f j` in each age group `j` applied to the area's population `P i j` (Eq. (1) of
Briz-Redón and Serrano-Aroca). -/
def expectedCount (f : Age → ℝ) (P : Area → Age → ℝ) (i : Area) : ℝ := ∑ j, f j * P i j

/-- A cubic polynomial `x ↦ c₁ x + c₂ x² + c₃ x³` without intercept (the source's polynomial has
first, second and third degree terms; a constant term would duplicate the intercept `α`; Eq. (2) of
Briz-Redón and Serrano-Aroca). -/
structure CubicPolynomial where
  /-- The coefficient of `x`. -/
  c₁ : ℝ
  /-- The coefficient of `x²`. -/
  c₂ : ℝ
  /-- The coefficient of `x³`. -/
  c₃ : ℝ

/-- The value of a cubic polynomial at `x`. -/
def CubicPolynomial.eval (p : CubicPolynomial) (x : ℝ) : ℝ :=
  p.c₁ * x + p.c₂ * x ^ 2 + p.c₃ * x ^ 3

/-- The log relative risk `log μ_{it} = α + ∑_k β_k X_{ik} + p (Z_{i,t-ℓ}) + s_i + u_i + δ_t +
ε_t` of area `i` on day `t` (Eq. (2) of Briz-Redón and Serrano-Aroca), for the intercept `α`,
covariate coefficients `β`, area-level covariates `X`, the cubic polynomial `p` of one covariate
series `Z` lagged by `ℓ` days, the spatially structured effects `s`, the unstructured area effects
`u`, the temporal trend `δ` and the unstructured day effects `ε`. -/
def logRelativeRisk {K : ℕ} (α : ℝ) (β : Fin K → ℝ) (X : Area → Fin K → ℝ) (p : CubicPolynomial)
    (ℓ : ℤ) (Z : Area → ℤ → ℝ) (s u : Area → ℝ) (δ ε : ℕ → ℝ) (i : Area) (t : ℕ) : ℝ :=
  α + ∑ k, β k * X i k + p.eval (Z i ((t : ℤ) - ℓ)) + s i + u i + δ t + ε t

/-- The relative risk `μ_{it} = exp (log μ_{it})` of area `i` on day `t` (Eq. (2) of Briz-Redón and
Serrano-Aroca). -/
noncomputable def relativeRisk {K : ℕ} (α : ℝ) (β : Fin K → ℝ) (X : Area → Fin K → ℝ)
    (p : CubicPolynomial) (ℓ : ℤ) (Z : Area → ℤ → ℝ) (s u : Area → ℝ) (δ ε : ℕ → ℝ) (i : Area)
    (t : ℕ) : ℝ :=
  Real.exp (logRelativeRisk α β X p ℓ Z s u δ ε i t)

/-- The law of the observed counts `O_{it}` for `T` days, given the expected counts `E ≥ 0` and the
relative risks `μ ≥ 0`: independent Poisson variables with means `E_i μ_{it}`
(`log E_i` is the offset when `E_i > 0`; Eq. (2) of Briz-Redón and Serrano-Aroca). A negative mean,
which does not occur for `E, μ ≥ 0`, is read as `0`. -/
noncomputable def countLaw (T : ℕ) (E : Area → ℝ) (μ : Area → ℕ → ℝ) :
    Measure (Area × Fin T → ℕ) :=
  Measure.pi fun x => poissonMeasure (E x.1 * μ x.1 x.2).toNNReal

/-- The conditional mean of the Besag intrinsic autoregressive effect `s i` given the others: the
average of `s` over the neighbours of `i` in the contiguity graph `G` (with no neighbour it is `0`
by convention; Besag, York and Mollié (1991), (4.2)–(4.3)). -/
noncomputable def icarConditionalMean {Area : Type*} [Fintype Area] (G : SimpleGraph Area)
    [DecidableRel G.Adj] (s : Area → ℝ) (i : Area) : ℝ :=
  (∑ j ∈ G.neighborFinset i, s j) / G.degree i

/-- The conditional law of the Besag intrinsic autoregressive effect `s i` given the others on the
contiguity graph `G`: normal with mean the average of `s` over the `n_i` neighbours of `i`
(`icarConditionalMean`) and variance `σ_s² / n_i` (`varS` is `σ_s²`; Besag, York and Mollié (1991),
(4.2)–(4.3)). For positive variance and positive degree the kernel `icarLogDensity` yields this
conditional Gaussian. For an area with no neighbour the law here is the point mass at `0`, a
separate convention, since the kernel is flat there. -/
noncomputable def icarConditionalLaw {Area : Type*} [Fintype Area] (G : SimpleGraph Area)
    [DecidableRel G.Adj] (varS : ℝ≥0) (s : Area → ℝ) (i : Area) : Measure ℝ :=
  gaussianReal (icarConditionalMean G s i) (varS / G.degree i)

/-- The log density, up to an additive constant, of the improper Besag intrinsic autoregressive
prior of positive variance on the contiguity graph `G`: `-(1 / (2 σ_s²)) ∑_{i ~ j} (s_i - s_j)²`
over the unordered pairs of neighbours, that is, `-(1 / (2 σ_s²)) sᵀ L s` for the Laplacian `L` of
`G` (`varS` is `σ_s²`; Besag, York and Mollié (1991), (4.2)–(4.3)). -/
noncomputable def icarLogDensity {Area : Type*} [Fintype Area] [DecidableEq Area]
    (G : SimpleGraph Area) [DecidableRel G.Adj] (varS : ℝ) (s : Area → ℝ) : ℝ :=
  -(1 / (2 * varS)) * Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) s s

/-- The second difference `δ_{t+2} - 2 δ_{t+1} + δ_t` of the temporal effect, which the
second-order random walk takes independent normal with mean zero and common variance (Eq. (2) of
Briz-Redón and Serrano-Aroca). -/
def secondDifference (δ : ℕ → ℝ) (t : ℕ) : ℝ := δ (t + 2) - 2 * δ (t + 1) + δ t

/-- The log density, up to an additive constant, of the improper second-order random-walk prior on
the effects `δ_0, …, δ_{T-1}`: the second differences are independent normal with mean zero and
common positive variance `varδ` (Eq. (2) of Briz-Redón and Serrano-Aroca). -/
noncomputable def rw2LogDensity (T : ℕ) (varδ : ℝ) (δ : ℕ → ℝ) : ℝ :=
  -(1 / (2 * varδ)) * ∑ t ∈ Finset.range (T - 2), (secondDifference δ t) ^ 2

/-- The law of independent Gaussian effects with mean zero and common variance `v`, such as the
unstructured area effects `u_i` and day effects `ε_t` (Eq. (2) of Briz-Redón and
Serrano-Aroca). -/
noncomputable def gaussianEffectsLaw (ι : Type*) [Fintype ι] (v : ℝ≥0) : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 v

/-- The identity `∑_i E_i = ∑_j f_j ∑_i P_{ij}` (derived here, not a statement of the source):
summing the expected counts over the areas applies each national incidence to the total population
of the age group. It is not by itself a calibration to a national total; see
`sum_expectedCount_eq_nationalCases`. -/
theorem sum_expectedCount (f : Age → ℝ) (P : Area → Age → ℝ) :
    ∑ i, expectedCount f P i = ∑ j, f j * ∑ i, P i j := by
  simp only [expectedCount, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Calibration of the expected counts** (derived here; the page's property). When the areas are
all the areas of the nation and `f_j` is the observed national incidence `C_j / ∑_i P_{ij}` of age
group `j`, with national cases `C_j` and nonzero national population, the expected counts add up
to the national total of cases. -/
theorem sum_expectedCount_eq_nationalCases (f : Age → ℝ) (P : Area → Age → ℝ) (C : Age → ℝ)
    (hP : ∀ j, ∑ i, P i j ≠ 0) (hf : ∀ j, f j = C j / ∑ i, P i j) :
    ∑ i, expectedCount f P i = ∑ j, C j := by
  rw [sum_expectedCount]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hf j]
  field_simp [hP j]

omit [Fintype Area] [Fintype Age] in
/-- With every effect zero and `α = 0` the relative risk is `1` (derived here), so that for
nonnegative expected counts the mean count of area `i` is `E_i` (see `integral_countLaw`). -/
theorem relativeRisk_eq_one {K : ℕ} (β : Fin K → ℝ) (X : Area → Fin K → ℝ) (ℓ : ℤ)
    (Z : Area → ℤ → ℝ) (hβ : β = 0) (i : Area) (t : ℕ) :
    relativeRisk 0 β X ⟨0, 0, 0⟩ ℓ Z (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) i t
      = 1 := by
  simp [relativeRisk, logRelativeRisk, CubicPolynomial.eval, hβ]

/-- **Mean of the counts** (derived here). With nonnegative expected counts `E` and relative risks
`μ`, each count `O_{it}` has mean `E_i μ_{it}`; with `μ_{it} = 1` (all effects and `α` zero,
`relativeRisk_eq_one`) the mean is `E_i`. -/
theorem integral_countLaw (T : ℕ) (E : Area → ℝ) (μ : Area → ℕ → ℝ) (hE : ∀ i, 0 ≤ E i)
    (hμ : ∀ i t, 0 ≤ μ i t) (i : Area) (t : Fin T) :
    ∫ x, (x (i, t) : ℝ) ∂countLaw T E μ = E i * μ i t := by
  have hmp := measurePreserving_eval (fun x : Area × Fin T =>
    poissonMeasure (E x.1 * μ x.1 x.2).toNNReal) (i, t)
  have h : ∫ x, (x (i, t) : ℝ) ∂countLaw T E μ =
      ∫ n, (n : ℝ) ∂(poissonMeasure (E i * μ i t).toNNReal) := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply _).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
    rfl
  rw [h, integral_natCast_poissonMeasure]
  simp [Real.coe_toNNReal _ (mul_nonneg (hE i) (hμ i t))]

/-- The intrinsic autoregressive prior is invariant under adding a constant to all `s_i`
(derived here). -/
theorem icarLogDensity_add_const {Area : Type*} [Fintype Area] [DecidableEq Area]
    (G : SimpleGraph Area) [DecidableRel G.Adj] (varS : ℝ) (s : Area → ℝ) (c : ℝ) :
    icarLogDensity G varS (fun i => s i + c) = icarLogDensity G varS s := by
  simp [icarLogDensity, SimpleGraph.lapMatrix_toLinearMap₂']

/-- **The density matches the conditional laws, at the level of quadratic forms** (derived here).
For a contiguity graph `G` and `σ_s² > 0`, the log density `icarLogDensity` changes with `s i` as
`-(n_i / (2 σ_s²)) (s i - m)²`, where `m` is the average of `s` over the `n_i > 0` neighbours of
`i`: for all `x, y`, the difference of the log densities at `s i = x` and `s i = y` is
`-(n_i / (2 σ_s²)) ((x - m)² - (y - m)²)`. -/
theorem icarLogDensity_update_sub {Area : Type*} [Fintype Area] [DecidableEq Area]
    (G : SimpleGraph Area) [DecidableRel G.Adj] {varS : ℝ} (hv : 0 < varS) (s : Area → ℝ)
    (i : Area) (hn : 0 < G.degree i) (x y : ℝ) :
    icarLogDensity G varS (Function.update s i x) -
        icarLogDensity G varS (Function.update s i y) =
      -(G.degree i / (2 * varS)) *
        ((x - icarConditionalMean G s i) ^ 2 - (y - icarConditionalMean G s i) ^ 2) := by
  have hv0 : varS ≠ 0 := hv.ne'
  set N := G.neighborFinset i with hN
  have hNf : N = Finset.univ.filter (G.Adj i) := G.neighborFinset_eq_filter
  have hcard : (N.card : ℝ) = G.degree i := by
    rw [hN, SimpleGraph.card_neighborFinset_eq_degree]
  have hcard' : (0 : ℝ) < N.card := by rw [hcard]; exact_mod_cast hn
  have key : ∀ a, (∑ b, if G.Adj a b then (Function.update s i x a - Function.update s i x b) ^ 2
        else 0) - (∑ b, if G.Adj a b then (Function.update s i y a - Function.update s i y b) ^ 2
        else 0) =
      if a = i then ∑ b ∈ N, ((x - s b) ^ 2 - (y - s b) ^ 2)
      else if G.Adj a i then (s a - x) ^ 2 - (s a - y) ^ 2 else 0 := by
    intro a
    rw [← Finset.sum_sub_distrib]
    by_cases ha : a = i
    · subst ha
      simp only [ite_true, Function.update_self]
      rw [hNf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : G.Adj a b
      · have : b ≠ a := fun h => G.loopless.irrefl a (h ▸ hb)
        simp [hb, Function.update_of_ne this]
      · simp [hb]
    · simp only [ha, ite_false]
      rw [Finset.sum_eq_single i]
      · by_cases hai : G.Adj a i
        · simp [hai, Function.update_of_ne ha]
        · simp [hai]
      · intro b _ hb
        by_cases hab : G.Adj a b
        · simp [hab, Function.update_of_ne ha, Function.update_of_ne hb]
        · simp [hab]
      · simp
  have hsum : ∑ a, ((∑ b, if G.Adj a b then
        (Function.update s i x a - Function.update s i x b) ^ 2 else 0) -
        (∑ b, if G.Adj a b then (Function.update s i y a - Function.update s i y b) ^ 2
          else 0)) = 2 * ∑ b ∈ N, ((x - s b) ^ 2 - (y - s b) ^ 2) := by
    simp_rw [key]
    have h1 : ∀ a, (if a = i then ∑ b ∈ N, ((x - s b) ^ 2 - (y - s b) ^ 2)
        else if G.Adj a i then (s a - x) ^ 2 - (s a - y) ^ 2 else 0) =
        (if a = i then ∑ b ∈ N, ((x - s b) ^ 2 - (y - s b) ^ 2) else 0) +
          (if a ∈ N then (x - s a) ^ 2 - (y - s a) ^ 2 else 0) := by
      intro a
      by_cases ha : a = i
      · subst ha
        have : a ∉ N := by simp [hN]
        simp [this]
      · have hmem : a ∈ N ↔ G.Adj a i := by
          simp only [hN, SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => h.symm, fun h => h.symm⟩
        by_cases hai : G.Adj a i
        · simp [ha, hai, hmem.2 hai, sub_sq]
          ring
        · simp [ha, hai, mt hmem.1 hai]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, ← Finset.sum_filter]
    simp only [Finset.mem_univ, ite_true]
    have : Finset.univ.filter (· ∈ N) = N := by ext; simp
    rw [this]
    ring
  have hA : ∑ b ∈ N, ((x - s b) ^ 2 - (y - s b) ^ 2) =
      N.card * (x ^ 2 - y ^ 2) - 2 * (x - y) * ∑ b ∈ N, s b := by
    have : ∀ b ∈ N, (x - s b) ^ 2 - (y - s b) ^ 2 = (x ^ 2 - y ^ 2) - 2 * (x - y) * s b := by
      intro b _; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum]
    simp
  unfold icarLogDensity
  simp only [SimpleGraph.lapMatrix_toLinearMap₂']
  rw [show ∀ u w : ℝ, -(1 / (2 * varS)) * (u / 2) - -(1 / (2 * varS)) * (w / 2) =
      -(1 / (4 * varS)) * (u - w) from fun u w => by ring]
  rw [← Finset.sum_sub_distrib, hsum, hA]
  unfold icarConditionalMean
  rw [← hN, ← hcard]
  field_simp
  ring

/-- **The density matches the conditional normal laws** (derived here). For `σ_s² > 0` and an area
`i` with neighbours in the contiguity graph `G`, the difference of the log densities of
`icarLogDensity` at `s i = x` and `s i = y` is the difference of the log densities of the normal
law `icarConditionalLaw` of `s i` given the others, with mean the neighbour average and variance
`σ_s² / n_i`. -/
theorem icarLogDensity_update_sub_eq_log_gaussianPDF {Area : Type*} [Fintype Area]
    [DecidableEq Area] (G : SimpleGraph Area) [DecidableRel G.Adj] {varS : ℝ≥0}
    (hv : 0 < varS) (s : Area → ℝ) (i : Area) (hn : 0 < G.degree i) (x y : ℝ) :
    icarLogDensity G varS (Function.update s i x) -
        icarLogDensity G varS (Function.update s i y) =
      Real.log (gaussianPDFReal (icarConditionalMean G s i) (varS / G.degree i) x) -
        Real.log (gaussianPDFReal (icarConditionalMean G s i) (varS / G.degree i) y) := by
  have hv' : (0 : ℝ) < varS := by exact_mod_cast hv
  have hd : (0 : ℝ) < G.degree i := by exact_mod_cast hn
  rw [icarLogDensity_update_sub G hv' s i hn x y]
  have hpos : (0 : ℝ) < (varS / G.degree i : ℝ≥0) := by
    rw [NNReal.coe_div]; positivity
  have hc : (0 : ℝ) < (Real.sqrt (2 * Real.pi * ((varS / G.degree i : ℝ≥0) : ℝ)))⁻¹ := by
    positivity
  simp only [gaussianPDFReal]
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_mul hc.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, NNReal.coe_div]
  simp only [NNReal.coe_natCast]
  field_simp
  ring

/-- The second-order random-walk prior is invariant under adding a constant and a linear trend
to the effects `δ_t` (derived here). -/
theorem rw2LogDensity_add_affine (T : ℕ) (varδ : ℝ) (δ : ℕ → ℝ) (a b : ℝ) :
    rw2LogDensity T varδ (fun t => δ t + a + b * t) = rw2LogDensity T varδ δ := by
  unfold rw2LogDensity secondDifference
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  push_cast
  ring_nf

end Domains.Biology.Epidemiology.SpatioTemporalPoissonRelativeRisk
