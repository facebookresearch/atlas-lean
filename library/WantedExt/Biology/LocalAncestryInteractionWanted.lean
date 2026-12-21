/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.ChiSquare
public import MathlibExt.Probability.Statistics.LinearModel.OLSConsistency
public import MathlibExt.Probability.Statistics.LinearModel.Inference
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace WantedExt.Biology.LocalAncestryInteractionWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open MathlibExt.Probability.Statistics.LinearModel (popGram tStatistic)

/-- **Null law of the local-ancestry interaction test.** In a two-way admixed population, two
unlinked loci carry causal variants $G_1, G_2$ (standardized genotypes) acting on a quantitative
trait with main effects and an interaction,
$Y = \beta_{G_1} G_1 + \beta_{G_2} G_2 + \beta_{\mathrm{int}G} G_1 G_2 + \varepsilon$.
Let $L_1, L_2 \in \{0,1,2\}$ be the local ancestries at the two segments. Both least-squares fits
include an intercept. Each Wald statistic is the squared least-squares estimate of the interaction
coefficient divided by its usual least-squares variance estimate. For $N$ independent copies with
independent loci, nondegenerate local ancestries, and independent mean-zero errors of finite
positive variance, as $N \to \infty$: if $\beta_{\mathrm{int}G} = 0$ then the genotype-interaction
Wald statistic converges in law to $\chi^2_1$; under no association
($\beta_{G_1} = \beta_{G_2} = \beta_{\mathrm{int}G} = 0$, so $Y = \varepsilon$) the
local-ancestry-interaction Wald statistic converges in law to $\chi^2_1$. Each test at level
$\alpha$ rejects above the upper $(1-\alpha)$-quantile of $\chi^2_1$, with rejection probability
tending to $\alpha$ under its null.

Measurability of the observables and nonsingular population Grams for the two four-column designs
are regularity supplied for the Lean statement. Standardized genotypes have mean zero and unit
variance.

Source: H. Aschard, A. Gusev, R. Brown and B. Pasaniuc, "Leveraging local ancestry to detect
gene-gene interactions in genome-wide data", BMC Genetics 16 (2015), 124, Methods, eqs. (1)–(8),
https://doi.org/10.1186/s12863-015-0283-z. -/
public theorem_wanted localAncestryInteraction_null
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G1 G2 L1 L2 U Y : ℕ → Ω → ℝ)
    (βG1 βG2 βintG : ℝ)
    (hG1m : ∀ i, Measurable (G1 i))
    (hG2m : ∀ i, Measurable (G2 i))
    (hL1m : ∀ i, Measurable (L1 i))
    (hL2m : ∀ i, Measurable (L2 i))
    (hUm : ∀ i, Measurable (U i))
    (hindep : iIndepFun (fun i ω => (G1 i ω, G2 i ω, L1 i ω, L2 i ω, U i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω => (G1 i ω, G2 i ω, L1 i ω, L2 i ω, U i ω))
      (fun ω => (G1 0 ω, G2 0 ω, L1 0 ω, L2 0 ω, U 0 ω)) μ μ)
    (hloci : IndepFun (fun ω => (G1 0 ω, L1 0 ω)) (fun ω => (G2 0 ω, L2 0 ω)) μ)
    (hL1mem : ∀ i ω, L1 i ω = 0 ∨ L1 i ω = 1 ∨ L1 i ω = 2)
    (hL2mem : ∀ i ω, L2 i ω = 0 ∨ L2 i ω = 1 ∨ L2 i ω = 2)
    (hL1nc : ¬ ∃ c : ℝ, L1 0 =ᵐ[μ] fun _ => c)
    (hL2nc : ¬ ∃ c : ℝ, L2 0 =ᵐ[μ] fun _ => c)
    (hUindep : IndepFun (U 0) (fun ω => (G1 0 ω, G2 0 ω, L1 0 ω, L2 0 ω)) μ)
    (hUmean : ∫ ω, U 0 ω ∂μ = 0)
    (hUmem2 : MemLp (U 0) 2 μ)
    (hUvar : 0 < variance (U 0) μ)
    (hG1mean : ∫ ω, G1 0 ω ∂μ = 0)
    (hG2mean : ∫ ω, G2 0 ω ∂μ = 0)
    (hG1mem2 : MemLp (G1 0) 2 μ)
    (hG2mem2 : MemLp (G2 0) 2 μ)
    (hG1var : variance (G1 0) μ = 1)
    (hG2var : variance (G2 0) μ = 1)
    (hModel : ∀ i ω, Y i ω = βG1 * G1 i ω + βG2 * G2 i ω +
      βintG * (G1 i ω * G2 i ω) + U i ω)
    (hQG : IsUnit (popGram (fun ω => ![1, G1 0 ω, G2 0 ω, G1 0 ω * G2 0 ω]) μ))
    (hQL : IsUnit (popGram (fun ω => ![1, L1 0 ω, L2 0 ω, L1 0 ω * L2 0 ω]) μ)) :
    (βintG = 0 →
      let WG : ℕ → Ω → ℝ := fun n ω =>
        let D : Matrix (Fin n) (Fin 4) ℝ :=
          Matrix.of fun (i : Fin n) (a : Fin 4) =>
            ![1, G1 i.val ω, G2 i.val ω, G1 i.val ω * G2 i.val ω] a;
        let y : Fin n → ℝ := fun i => Y i.val ω;
        (tStatistic D (Pi.single 3 1) (0 : Fin 4 → ℝ) y) ^ 2;
      (∃ _hprob : IsProbabilityMeasure (chiSquareMeasure 1),
        letI := _hprob;
        TendstoInDistribution WG atTop (id : ℝ → ℝ) (fun _ => μ)
          (chiSquareMeasure 1)) ∧
      (∀ α : ℝ, 0 < α → α < 1 →
        let c : ℝ := sInf {x : ℝ | 1 - α ≤ cdf (chiSquareMeasure 1) x};
        Tendsto (fun n : ℕ => μ.real {ω | c < WG n ω}) atTop (𝓝 α))) ∧
    ((βG1 = 0 ∧ βG2 = 0 ∧ βintG = 0) →
      let WL : ℕ → Ω → ℝ := fun n ω =>
        let D : Matrix (Fin n) (Fin 4) ℝ :=
          Matrix.of fun (i : Fin n) (a : Fin 4) =>
            ![1, L1 i.val ω, L2 i.val ω, L1 i.val ω * L2 i.val ω] a;
        let y : Fin n → ℝ := fun i => Y i.val ω;
        (tStatistic D (Pi.single 3 1) (0 : Fin 4 → ℝ) y) ^ 2;
      (∃ _hprob : IsProbabilityMeasure (chiSquareMeasure 1),
        letI := _hprob;
        TendstoInDistribution WL atTop (id : ℝ → ℝ) (fun _ => μ)
          (chiSquareMeasure 1)) ∧
      (∀ α : ℝ, 0 < α → α < 1 →
        let c : ℝ := sInf {x : ℝ | 1 - α ≤ cdf (chiSquareMeasure 1) x};
        Tendsto (fun n : ℕ => μ.real {ω | c < WL n ω}) atTop (𝓝 α)))

end WantedExt.Biology.LocalAncestryInteractionWanted
