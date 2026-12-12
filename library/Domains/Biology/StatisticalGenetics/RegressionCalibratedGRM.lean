/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Regression-calibrated relationship matrix for imperfect LD with causal variants

The genetic relationship `A j k` estimated from genotyped SNPs is an imperfect proxy for the
relationship `G j k` at the unobserved causal variants: regressing `G` on `A` across pairs has a
slope `β = Cov(G, A) / Var(A)` below one, so a Haseman–Elston regression on `A` estimates
`β σ²_g` instead of `σ²_g`. Yang et al. (2010) therefore regress on the calibrated matrix

  `A* j k = β * A j k` for `j ≠ k`,  `A* j j = 1 + β * (A j j - 1)`,

for which the Haseman–Elston slope is again `-2 σ²_g`.

* `calibrationSlope`: the regression slope `β = Cov(G, A) / Var(A)` of the relationships at the
  causal variants on the estimated ones, across pairs.
* `calibratedGRM`: the matrix `A*`, with `calibratedGRM_apply_ne`, `calibratedGRM_apply_self`,
  `calibratedGRM_one` (`β = 1` leaves the matrix alone), `calibratedGRM_zero` (`β = 0` gives the
  identity matrix) and `calibratedGRM_isSymm`.
* `condExp_sqDiff_calibrated`: the pairwise squared difference of the trait has conditional
  expectation `2 σ²_P - 2 σ²_g A*` given the calibrated relationship, when it has conditional
  expectation `2 σ²_P - 2 σ²_g G` given the relationship at the causal variants and `A*` is the
  conditional expectation of `G` (the regression of `G` on `A` being linear). This is the tower
  property, and it is why the calibration removes the attenuation.
* `covariance_sqDiff_calibrated`, `haseman_elston_slope`: the covariance of that squared
  difference with `A*` is `-2 σ²_g Var(A*)`, so the Haseman–Elston slope, the regression slope of
  the squared difference on `A*`, is `-2 σ²_g` whenever `A*` has positive variance.

Yang et al. found empirically that `β = 1 - (c + 1/N) / Var(A j k)`, where `1/N` is the sampling
variance of `A j k` from `N` SNPs and `c ≥ 0` grows with how much rarer the causal variants are
than the SNPs, with `c = 0` when the two share a frequency spectrum. That fit is not formalized
here, and neither is the genetic model that produces `G` and `A`: this file takes the two
relationships, the trait's conditional moments and the calibration slope as given.

## References

* J. Yang, B. Benyamin, B. P. McEvoy et al., *Common SNPs explain a large proportion of the
  heritability for human height*, Nature Genetics 42 (2010), 565–569,
  <https://doi.org/10.1038/ng.608>; Online Methods, equations [3] and [7]–[9] and the regression
  of the pairwise squared difference on the calibrated relationship, with Fig. 1 for the
  empirical fit of `c`.
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.StatisticalGenetics.RegressionCalibratedGRM

open MeasureTheory ProbabilityTheory

/-- **The regression slope of the causal-variant relationships on the estimated ones**,
`β = Cov(G, A) / Var(A)` across pairs of individuals, with `Var(A) = 0` giving `β = 0` by the
convention that division by zero is `0`. -/
noncomputable def calibrationSlope (covGA varA : ℝ) : ℝ := covGA / varA

/-- **The regression-calibrated relationship matrix** `A*` of Yang et al. (2010): the estimated
relationship matrix `A` with its off-diagonal entries multiplied by the regression slope `β` and
its diagonal excesses over `1` multiplied by `β`,

  `A* j k = β * A j k` for `j ≠ k`,  `A* j j = 1 + β * (A j j - 1)`. -/
noncomputable def calibratedGRM {n : Type*} [DecidableEq n] (β : ℝ) (A : Matrix n n ℝ) :
    Matrix n n ℝ :=
  Matrix.of fun j k => if j = k then 1 + β * (A j j - 1) else β * A j k

variable {n : Type*} [DecidableEq n] (β : ℝ) (A : Matrix n n ℝ)

/-- Off the diagonal, the calibrated relationship is the estimated one scaled by `β`. -/
@[simp]
theorem calibratedGRM_apply_ne {j k : n} (h : j ≠ k) : calibratedGRM β A j k = β * A j k := by
  simp [calibratedGRM, h]

/-- On the diagonal, the calibrated relationship scales the excess over `1` by `β`. -/
@[simp]
theorem calibratedGRM_apply_self (j : n) : calibratedGRM β A j j = 1 + β * (A j j - 1) := by
  simp [calibratedGRM]

/-- A slope of `1`, the case of no attenuation, leaves the matrix as it is. -/
theorem calibratedGRM_one : calibratedGRM 1 A = A := by
  ext j k
  rcases eq_or_ne j k with rfl | hjk
  · simp [calibratedGRM]
  · simp [calibratedGRM, hjk]

/-- A slope of `0`, the case of an estimate carrying no information, gives the identity matrix. -/
theorem calibratedGRM_zero : calibratedGRM 0 A = (1 : Matrix n n ℝ) := by
  ext j k
  rcases eq_or_ne j k with rfl | hjk
  · simp [calibratedGRM]
  · simp [calibratedGRM, hjk, Matrix.one_apply_ne hjk]

/-- The calibration keeps a symmetric relationship matrix symmetric. -/
theorem calibratedGRM_isSymm (hA : A.IsSymm) : (calibratedGRM β A).IsSymm := by
  ext j k
  rcases eq_or_ne j k with rfl | h
  · simp [calibratedGRM]
  · have : A k j = A j k := congrFun (congrFun hA j) k
    simp [calibratedGRM, h, h.symm, Matrix.transpose_apply, this]

variable {Ω : Type*} {m 𝒢 m₀ : MeasurableSpace Ω} {μ : Measure Ω} {D G Astar : Ω → ℝ}
  {σg2 σP2 : ℝ}

/-- **The calibrated Haseman–Elston regression is unattenuated.** Let `D` be the squared
difference `(y j - y k) ^ 2` of the trait between two individuals, `G` their relationship at the
causal variants, and `Astar` their calibrated relationship. If the trait model gives
`μ[D | 𝒢] = 2 σ²_P - 2 σ²_g G` for a σ-algebra `𝒢` that the σ-algebra `m` of the calibrated
relationship refines into, and the regression of `G` on the calibrated relationship is linear, in
the sense that `μ[G | m] = Astar`, then

  `μ[D | m] = fun ω => 2 σ²_P - 2 σ²_g * Astar ω`,

so the regression of the squared difference on the calibrated relationship has the intercept
`2 σ²_P` and the slope `-2 σ²_g`, with no attenuation by the imperfect linkage disequilibrium
between the SNPs and the causal variants. -/
theorem condExp_sqDiff_calibrated [IsFiniteMeasure μ] (hm : m ≤ 𝒢) (h𝒢 : 𝒢 ≤ m₀)
    (hG_int : Integrable G μ)
    (hD : μ[D | 𝒢] =ᵐ[μ] fun ω => 2 * σP2 - 2 * σg2 * G ω)
    (hG : μ[G | m] =ᵐ[μ] Astar) :
    μ[D | m] =ᵐ[μ] fun ω => 2 * σP2 - 2 * σg2 * Astar ω := by
  have hm₀ : m ≤ m₀ := hm.trans h𝒢
  have htower : μ[D | m] =ᵐ[μ] μ[μ[D | 𝒢] | m] := (condExp_condExp_of_le hm h𝒢).symm
  have hsplit : (fun ω => 2 * σP2 - 2 * σg2 * G ω)
      = (fun _ : Ω => 2 * σP2) - (2 * σg2) • G := by
    funext ω; simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hconst : Integrable (fun _ : Ω => 2 * σP2) μ := integrable_const _
  have hsmul : Integrable ((2 * σg2) • G) μ := hG_int.smul (2 * σg2)
  calc μ[D | m] =ᵐ[μ] μ[μ[D | 𝒢] | m] := htower
    _ =ᵐ[μ] μ[fun ω => 2 * σP2 - 2 * σg2 * G ω | m] := condExp_congr_ae hD
    _ =ᵐ[μ] μ[(fun _ : Ω => 2 * σP2) - (2 * σg2) • G | m] := by rw [hsplit]
    _ =ᵐ[μ] μ[fun _ : Ω => 2 * σP2 | m] - μ[(2 * σg2) • G | m] := condExp_sub hconst hsmul m
    _ =ᵐ[μ] fun ω => 2 * σP2 - 2 * σg2 * Astar ω := by
        have hc : μ[fun _ : Ω => 2 * σP2 | m] = fun _ => 2 * σP2 := condExp_const hm₀ _
        have hs : μ[(2 * σg2) • G | m] =ᵐ[μ] fun ω => 2 * σg2 * Astar ω := by
          have := condExp_smul (𝕜 := ℝ) (μ := μ) (m₀ := m₀) (2 * σg2) G m
          filter_upwards [this, hG] with ω h1 h2
          simp only [Pi.smul_apply, smul_eq_mul] at h1
          rw [h1, h2]
        filter_upwards [hs] with ω hω
        simp only [Pi.sub_apply, hc, hω]

/-- **The covariance of the squared difference with the calibrated relationship.** Under the
conditional-expectation identity of `condExp_sqDiff_calibrated`, the covariance of the pairwise
squared difference `D` with the calibrated relationship `Astar` is `-2 σ²_g` times the variance
of `Astar`. -/
theorem covariance_sqDiff_calibrated [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    (hAstar : StronglyMeasurable[m] Astar) (hD : MemLp D 2 μ) (hA : MemLp Astar 2 μ)
    (hcond : μ[D | m] =ᵐ[μ] fun ω => 2 * σP2 - 2 * σg2 * Astar ω) :
    cov[D, Astar; μ] = -(2 * σg2) * Var[Astar; μ] := by
  have hD_int : Integrable D μ := hD.integrable one_le_two
  have hA_int : Integrable Astar μ := hA.integrable one_le_two
  have hA_sq : Integrable (fun ω => Astar ω ^ 2) μ := hA.integrable_sq
  have hDA_int : Integrable (fun ω => Astar ω * D ω) μ := hA.integrable_mul hD
  have hpull : μ[fun ω => Astar ω * D ω | m] =ᵐ[μ] fun ω => Astar ω * (μ[D | m]) ω :=
    condExp_mul_of_stronglyMeasurable_left hAstar hDA_int hD_int
  have hAD : ∫ ω, Astar ω * D ω ∂μ
      = 2 * σP2 * (∫ ω, Astar ω ∂μ) - 2 * σg2 * ∫ ω, Astar ω ^ 2 ∂μ := by
    rw [← integral_condExp hm (f := fun ω => Astar ω * D ω)]
    have hcongr : μ[fun ω => Astar ω * D ω | m]
        =ᵐ[μ] fun ω => 2 * σP2 * Astar ω - 2 * σg2 * Astar ω ^ 2 := by
      filter_upwards [hpull, hcond] with ω h1 h2
      rw [h1, h2]; ring
    rw [integral_congr_ae hcongr,
      integral_sub (hA_int.const_mul _) (hA_sq.const_mul _), integral_const_mul,
      integral_const_mul]
  have hED : ∫ ω, D ω ∂μ = 2 * σP2 - 2 * σg2 * ∫ ω, Astar ω ∂μ := by
    rw [← integral_condExp hm (f := D), integral_congr_ae hcond,
      integral_sub (integrable_const _) (hA_int.const_mul _), integral_const, integral_const_mul]
    simp
  have hcov : cov[D, Astar; μ] = ∫ ω, D ω * Astar ω ∂μ -
      (∫ ω, D ω ∂μ) * ∫ ω, Astar ω ∂μ := covariance_eq_sub hD hA
  have hvar : Var[Astar; μ] = (∫ ω, Astar ω ^ 2 ∂μ) - (∫ ω, Astar ω ∂μ) ^ 2 :=
    variance_eq_sub hA
  have hmulcomm : ∫ ω, D ω * Astar ω ∂μ = ∫ ω, Astar ω * D ω ∂μ := by
    simp_rw [mul_comm]
  rw [hcov, hmulcomm, hAD, hED, hvar]
  ring

/-- **The Haseman–Elston slope after calibration is `-2 σ²_g`.** Under the
conditional-expectation identity of `condExp_sqDiff_calibrated`, the regression slope of the
pairwise squared difference on the calibrated relationship, `Cov(D, Astar) / Var(Astar)`, is
`-2 σ²_g` whenever the calibrated relationship varies, so the genetic variance is estimated
without the attenuation that imperfect linkage disequilibrium causes. -/
theorem haseman_elston_slope [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    (hAstar : StronglyMeasurable[m] Astar) (hD : MemLp D 2 μ) (hA : MemLp Astar 2 μ)
    (hvar : Var[Astar; μ] ≠ 0)
    (hcond : μ[D | m] =ᵐ[μ] fun ω => 2 * σP2 - 2 * σg2 * Astar ω) :
    cov[D, Astar; μ] / Var[Astar; μ] = -(2 * σg2) := by
  rw [covariance_sqDiff_calibrated hm hAstar hD hA hcond, mul_div_assoc, div_self hvar, mul_one]

end Domains.Biology.StatisticalGenetics.RegressionCalibratedGRM
