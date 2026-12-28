/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.MoranEffect
public import Domains.Biology.StatisticalGenetics.LiabilityThresholdScore
public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# The MR Steiger test of causal direction

Let `g` be a SNP and `x, y` two quantitative traits that are causally related in one direction:
`x → y` through the linear model `y = α + β x + e` (the library's `LinearMomentModel`, with the
instrument `g`, the exposure `x`, the outcome `y` and the residual `e`), where `g` affects `y`
only through `x` and `e` is independent of `g` and of `x` (no horizontal pleiotropy and no
unmeasured `x`–`y` confounding). The page's proposition is the product identity
`ρ_gy = ρ_gx ρ_xy`, hence `|ρ_gy| ≤ |ρ_gx|`, strictly when `ρ_gx ≠ 0` and `|ρ_xy| < 1`.

The MR Steiger method tests `H₀ : |ρ_gx| = |ρ_gy|` on oriented traits: `x` is replaced by `s_x x`
and `y` by `s_y y`, with `s = -1` if the instrument correlation of the trait is negative and `1`
otherwise, so that both instrument correlations are nonnegative; the correlation of the oriented
traits is `ρ̃_xy = s_x s_y ρ_xy`. With Fisher's transformation `Z = artanh` of the (now
nonnegative) instrument correlations, the one-sample statistic (sample size `N`) is
`Z = (Z_gx - Z_gy) √(N - 3) / √(2 (1 - ρ̃_xy) h)` with `h = (1 - f r_m²) / (1 - r_m²)`,
`f = (1 - ρ̃_xy) / (2 (1 - r_m²))` and `r_m² = (ρ_gx² + ρ_gy²) / 2` (`oneSampleZ`), and the
two-sample statistic (sizes `N₁, N₂`) is `Z = (Z_gx - Z_gy) / √(1 / (N₁ - 3) + 1 / (N₂ - 3))`
(`twoSampleZ`). `Z > 0` supports `x → y` and `Z < 0` supports `y → x`, with `p_Steiger` from the
normal reference (read here as the two-sided p-value `pSteiger`).

The null laws are stated for the statistics themselves, evaluated at the empirical (signed) sample
correlations of independent identically distributed Gaussian samples: for one sample of size `N`
of the three traits (`g`, `x`, `y`) with `ρ_gx = ρ_gy = ρ`, and for two independent samples of
sizes `N₁, N₂` (both tending to infinity) of the pairs `(g, x)` and `(g, y)` with common
correlation `ρ`, the statistic converges in distribution to `N(0, 1)`, and the two-sided p-value
`pSteiger` of it is asymptotically uniform. The common null correlation is required to be positive
(the sign is the known population orientation): when it is zero the oriented statistics have a
different, non-normal limit. The effect of horizontal pleiotropy, unmeasured confounding and
measurement error, the combination with an MR test and the use of several instruments are not
stated.

Source: G. Hemani, K. Tilling and G. Davey Smith, "Orienting the causal relationship between
imprecisely measured traits using GWAS summary data", PLoS Genetics 13 (2017), e1007081, Results
("Using MR Steiger to infer the direction of causality"), Methods ("MR causal test") and S2 Text,
<https://doi.org/10.1371/journal.pgen.1007081>. The source gives the statistics with signed
correlations throughout and never orients the traits; the oriented, absolute-value forms are the
page's correction of the source's formulas. The source applies Steiger's test but does not state
or prove the precise conditions of the limit laws below, which are introduced here.
-/

@[expose] public section

namespace WantedExt.Biology.MRSteigerDirectionWanted

open Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization
open WantedExt.Biology.Ecology.MoranEffectWanted (correlation)
open WantedExt.Biology.LiabilityThresholdScoreWanted (sampleCorrelation)

/-- The orientation sign `s = -1` if the instrument correlation `ρ` of a trait is negative and `1`
otherwise.

Source: the page's orientation of the traits; the source (Hemani, Tilling and Davey Smith (2017),
Methods ("MR causal test"), <https://doi.org/10.1371/journal.pgen.1007081>) does not orient the
traits. -/
noncomputable def orientationSign (ρ : ℝ) : ℝ := if ρ < 0 then -1 else 1

/-- The one-sample MR Steiger statistic of oriented traits, from the signed correlations `ρ_gx`,
`ρ_gy`, `ρ_xy` and the sample size `N`:
`Z = (Z_gx - Z_gy) √(N - 3) / √(2 (1 - ρ̃_xy) h)` with `ρ̃_xy = s_x s_y ρ_xy`,
`Z_g· = artanh |ρ_g·|`, `r_m² = (ρ_gx² + ρ_gy²) / 2`, `f = (1 - ρ̃_xy) / (2 (1 - r_m²))` and
`h = (1 - f r_m²) / (1 - r_m²)`.

Source: the page's corrected one-sample statistic (absolute-value instrument correlations and
oriented traits); the source (Hemani, Tilling and Davey Smith (2017), Methods ("MR causal test"),
<https://doi.org/10.1371/journal.pgen.1007081>) prints it with signed correlations. -/
noncomputable def oneSampleZ (N : ℕ) (ρgx ρgy ρxy : ℝ) : ℝ :=
  let ρ' := orientationSign ρgx * orientationSign ρgy * ρxy
  let rm2 := (ρgx ^ 2 + ρgy ^ 2) / 2
  let f := (1 - ρ') / (2 * (1 - rm2))
  let h := (1 - f * rm2) / (1 - rm2)
  (Real.artanh |ρgx| - Real.artanh |ρgy|) * Real.sqrt ((N : ℝ) - 3) /
    Real.sqrt (2 * (1 - ρ') * h)

/-- The two-sample MR Steiger statistic (independent correlations, e.g. GWAS summary data) with
sample sizes `N₁`, `N₂`:
`Z = (Z_gx - Z_gy) / √(1 / (N₁ - 3) + 1 / (N₂ - 3))`, `Z_g· = artanh |ρ_g·|`.

Source: the page's corrected two-sample statistic (absolute-value instrument correlations); the
source (Hemani, Tilling and Davey Smith (2017), Methods ("MR causal test"),
<https://doi.org/10.1371/journal.pgen.1007081>) prints it with signed correlations. -/
noncomputable def twoSampleZ (N₁ N₂ : ℕ) (ρgx ρgy : ℝ) : ℝ :=
  (Real.artanh |ρgx| - Real.artanh |ρgy|) / Real.sqrt (1 / ((N₁ : ℝ) - 3) + 1 / ((N₂ : ℝ) - 3))

/-- The two-sided p-value of the normal reference for a value `Z` of a Steiger statistic,
`p = 2 (1 - Φ (|Z|))`.

Source: introduced here as the reading of "`p_Steiger` from the normal reference" on the page; the
source (Hemani, Tilling and Davey Smith (2017), <https://doi.org/10.1371/journal.pgen.1007081>)
does not define it more precisely. -/
noncomputable def pSteiger (Z : ℝ) : ℝ := 2 * (1 - cdf (gaussianReal 0 1) |Z|)

/-- **Correlation ordering, the oriented Steiger statistics and their asymptotic null laws.**

Population part. Let `M` be a `LinearMomentModel` (instrument `g`, exposure `x`, outcome `y = α +
β x + u`, residual `u`), with `u` independent of `g` and of `x`. The library's `correlation` is `0`
when a variance vanishes, so items 1 and 2 hold trivially in that case.

1. `ρ_gy = ρ_gx ρ_xy`.
2. `|ρ_gy| ≤ |ρ_gx|`, strictly if `ρ_gx ≠ 0` and `|ρ_xy| < 1`.

Statistics. For sample sizes above `3`, correlations in `(-1, 1)` and a positive standard-error
denominator:

3. `oneSampleZ` and `twoSampleZ` are positive exactly when `|ρ_gx| > |ρ_gy|` and negative exactly
   when `|ρ_gx| < |ρ_gy|`.
4. When both estimated instrument correlations are nonnegative, `twoSampleZ` is the difference of
   the Fisher transforms divided by the standard error.
5. The one-sample statistic is unchanged by recoding `y` as `-y` when `ρ_gy ≠ 0`, and by recoding
   `x` as `-x` when `ρ_gx ≠ 0`. The source does not state or prove this.

Null laws of the statistics at the library's sample correlation (`sampleCorrelation`), for a
common null correlation `0 < ρ < 1` (the oriented estimates agree with the population orientation
with probability tending to one, and the estimated standard error converges):

6. (one sample) Let `T₀, T₁, …` be independent copies of `A z` with `z` a standard Gaussian vector
   in `ℝ³` and `A` invertible with `A Aᵀ` the correlation matrix of `(g, x, y)` with
   `ρ_gx = ρ_gy = ρ` and `ρ_xy` arbitrary. Then `oneSampleZ N r̂_gx r̂_gy r̂_xy`, at the empirical
   correlations of the first `N` samples, converges in distribution to `N(0, 1)`, and
   `P(pSteiger Z_N ≤ a) → a` for `a ∈ [0, 1]`.
7. (two samples) Let `(g_i, x_i)` and `(g'_j, y_j)` be independent samples of independent copies of
   `B z` with `z` standard Gaussian in `ℝ²` and `B Bᵀ = [[1, ρ], [ρ, 1]]`, of sizes `N₁(k), N₂(k)`
   both tending to infinity. Then `twoSampleZ N₁ N₂ r̂_gx r̂_gy` converges in distribution to
   `N(0, 1)`, and `P(pSteiger Z ≤ a) → a` for `a ∈ [0, 1]`.

Source: Hemani, Tilling and Davey Smith (2017), Results ("Using MR Steiger to infer the direction
of causality"), Methods ("MR causal test") and S2 Text (the product identity and the ordering),
<https://doi.org/10.1371/journal.pgen.1007081>. The source does not state or prove items 3–7. -/
theorem_wanted mr_steiger_correlation_ordering {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (M : LinearMomentModel μ)
    (hu_g : IndepFun M.residual M.instrument μ) (hu_x : IndepFun M.residual M.exposure μ) :
    correlation M.instrument M.outcome μ =
        correlation M.instrument M.exposure μ * correlation M.exposure M.outcome μ ∧
    |correlation M.instrument M.outcome μ| ≤ |correlation M.instrument M.exposure μ| ∧
    (correlation M.instrument M.exposure μ ≠ 0 → |correlation M.exposure M.outcome μ| < 1 →
      |correlation M.instrument M.outcome μ| < |correlation M.instrument M.exposure μ|) ∧
    (∀ (N₁ N₂ : ℕ) (ρgx ρgy : ℝ), 3 < N₁ → 3 < N₂ → ρgx ∈ Set.Ioo (-1 : ℝ) 1 →
      ρgy ∈ Set.Ioo (-1 : ℝ) 1 →
      (0 < twoSampleZ N₁ N₂ ρgx ρgy ↔ |ρgy| < |ρgx|) ∧
      (twoSampleZ N₁ N₂ ρgx ρgy < 0 ↔ |ρgx| < |ρgy|) ∧
      (0 ≤ ρgx → 0 ≤ ρgy → twoSampleZ N₁ N₂ ρgx ρgy =
        (Real.artanh ρgx - Real.artanh ρgy) /
          Real.sqrt (1 / ((N₁ : ℝ) - 3) + 1 / ((N₂ : ℝ) - 3)))) ∧
    (∀ (N : ℕ) (ρgx ρgy ρxy : ℝ), 3 < N → ρgx ∈ Set.Ioo (-1 : ℝ) 1 → ρgy ∈ Set.Ioo (-1 : ℝ) 1 →
      0 < 2 * (1 - orientationSign ρgx * orientationSign ρgy * ρxy) *
        ((1 - (1 - orientationSign ρgx * orientationSign ρgy * ρxy) /
              (2 * (1 - (ρgx ^ 2 + ρgy ^ 2) / 2)) * ((ρgx ^ 2 + ρgy ^ 2) / 2)) /
          (1 - (ρgx ^ 2 + ρgy ^ 2) / 2)) →
      (0 < oneSampleZ N ρgx ρgy ρxy ↔ |ρgy| < |ρgx|) ∧
      (oneSampleZ N ρgx ρgy ρxy < 0 ↔ |ρgx| < |ρgy|) ∧
      (ρgy ≠ 0 → oneSampleZ N ρgx (-ρgy) (-ρxy) = oneSampleZ N ρgx ρgy ρxy) ∧
      (ρgx ≠ 0 → oneSampleZ N (-ρgx) ρgy (-ρxy) = oneSampleZ N ρgx ρgy ρxy)) ∧
    (∀ (ρ ρxy : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (T Zs : ℕ → Ω → (Fin 3 → ℝ)),
      0 < ρ → ρ < 1 → IsUnit A → A * Aᵀ = !![1, ρ, ρ; ρ, 1, ρxy; ρ, ρxy, 1] →
      iIndepFun Zs μ → (∀ i, HasLaw (Zs i) (Measure.pi fun _ => gaussianReal 0 1) μ) →
      (∀ i ω, T i ω = A *ᵥ Zs i ω) →
      TendstoInDistribution (fun (N : ℕ) ω => oneSampleZ N
          (sampleCorrelation (fun i : Fin N => T i ω 0) (fun i : Fin N => T i ω 1))
          (sampleCorrelation (fun i : Fin N => T i ω 0) (fun i : Fin N => T i ω 2))
          (sampleCorrelation (fun i : Fin N => T i ω 1) (fun i : Fin N => T i ω 2)))
        Filter.atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1) ∧
      ∀ a ∈ Set.Icc (0 : ℝ) 1, Filter.Tendsto (fun N : ℕ => μ.real {ω | pSteiger (oneSampleZ N
          (sampleCorrelation (fun i : Fin N => T i ω 0) (fun i : Fin N => T i ω 1))
          (sampleCorrelation (fun i : Fin N => T i ω 0) (fun i : Fin N => T i ω 2))
          (sampleCorrelation (fun i : Fin N => T i ω 1) (fun i : Fin N => T i ω 2))) ≤ a})
        Filter.atTop (nhds a)) ∧
    (∀ (ρ : ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) (TA TB ZA ZB : ℕ → Ω → (Fin 2 → ℝ))
        (N₁ N₂ : ℕ → ℕ),
      0 < ρ → ρ < 1 → IsUnit B → B * Bᵀ = !![1, ρ; ρ, 1] →
      iIndepFun (fun i : ℕ ⊕ ℕ => Sum.elim ZA ZB i) μ →
      (∀ i, HasLaw (ZA i) (Measure.pi fun _ => gaussianReal 0 1) μ) →
      (∀ i, HasLaw (ZB i) (Measure.pi fun _ => gaussianReal 0 1) μ) →
      (∀ i ω, TA i ω = B *ᵥ ZA i ω) → (∀ i ω, TB i ω = B *ᵥ ZB i ω) →
      Filter.Tendsto N₁ Filter.atTop Filter.atTop → Filter.Tendsto N₂ Filter.atTop Filter.atTop →
      TendstoInDistribution (fun (k : ℕ) ω => twoSampleZ (N₁ k) (N₂ k)
          (sampleCorrelation (fun i : Fin (N₁ k) => TA i ω 0) (fun i : Fin (N₁ k) => TA i ω 1))
          (sampleCorrelation (fun i : Fin (N₂ k) => TB i ω 0) (fun i : Fin (N₂ k) => TB i ω 1)))
        Filter.atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1) ∧
      ∀ a ∈ Set.Icc (0 : ℝ) 1, Filter.Tendsto (fun k : ℕ => μ.real {ω | pSteiger (twoSampleZ
          (N₁ k) (N₂ k)
          (sampleCorrelation (fun i : Fin (N₁ k) => TA i ω 0) (fun i : Fin (N₁ k) => TA i ω 1))
          (sampleCorrelation (fun i : Fin (N₂ k) => TB i ω 0)
            (fun i : Fin (N₂ k) => TB i ω 1))) ≤ a})
        Filter.atTop (nhds a))

end WantedExt.Biology.MRSteigerDirectionWanted
