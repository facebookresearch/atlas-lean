/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.SumHer
public import Domains.Biology.StatisticalGenetics.BOLTLMMVariational
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Heritability-model-informed effect-size priors for polygenic prediction

For standardized genotypes of `m` SNPs and an estimate `e j` of the expected heritability of
SNP `j` under a chosen heritability model — for instance `perSnpHeritability` of
`Domains.Biology.StatisticalGenetics.SumHer` — Q. Zhang, F. Privé, B. Vilhjálmsson and
D. Speed scale each prior family by `e j`. For the probability claims take `e ≥ 0` with
`∑ j, e j ≤ 1`, `λ > 0` and `e j > 0` for the lasso, `v ≥ 0` (`v = 1` for the ridge normalisation),
`0 < p < 1`, `0 ≤ f² ≤ 1`, and `π` nonnegative with sum one and `π₂/100 + π₃/10 + π₄ > 0`:

* lasso: `β j ~ DE(λ / √(e j))`;
* ridge: `β j ~ N(0, v · e j)`;
* Bolt: `β j ~ p N(0, ((1 − f²)/p) e j) + (1 − p) N(0, (f²/(1 − p)) e j)`;
* BayesR: `β j ~ π₁ δ₀ + π₂ N(0, s e j/100) + π₃ N(0, s e j/10) + π₄ N(0, s e j)` with
  `∑ πᵢ = 1` and `s = (π₂/100 + π₃/10 + π₄)⁻¹`.

The normalising constants are chosen so that `E[β j²] = e j` for the individual-level ridge,
Bolt and BayesR priors, which is what this module records: the prior variance of each effect
matches its expected heritability, the relative shrinkage of SNPs follows `e j`, and the
constant-`e` case (the GCTA Model) recovers the standard tools.

This module states the prior variances and their normalisation as algebra on the mixture
weights; it does not formalise the fitting procedures (coordinate descent with warm starts
for the individual-level lasso, variational Bayes for the others, over sliding genomic
windows with summary statistics), which are algorithmic and carry no mathematical statement
on the page.

## Main definitions

* `residualVariance`: `σ_e² = 1 − ∑ j, e j`.
* `lassoRate`: the double-exponential rate `λ / √(e j)`.
* `ridgeVariance`, `boltVariances`, `boltWeights`, `bayesRVariances`, `bayesRScale`: the
  per-family variances, the Bolt weights and the BayesR scale. The BayesR weights are `π` itself,
  and the second moment `∑ i, w i * v i` of a centred Gaussian mixture with weights `w` and
  component variances `v` is `w ⬝ᵥ v`.
* `bayesRPrior`: the four-component mixture as a measure; the Bolt prior is main's
  `mixturePrior`.

## Main results

* `ridge_secondMoment`: the individual-level ridge prior (`v = 1`) has `E[β j²] = e j`.
* `bolt_secondMoment`: the Bolt mixture has `E[β j²] = e j`.
* `bayesR_secondMoment`: the BayesR mixture has `E[β j²] = e j`.
* `bolt_half_eq_ridge`: the normalised ridge prior (`v = 1`) is the Bolt prior at `p = f² = 1/2`.
* `relativeShrinkage`: the ridge variances of two SNPs are proportional to their expected
  heritabilities, stated by cross multiplication, which also covers `v = 0`.
* `ridgeVariance_perSnpHeritability`: the page's `e j` instantiated with SumHer's
  annotation-based estimate.
* `ridgePrior_variance`, `boltPrior_variance`, `bayesRPrior_variance`: the three priors, as
  actual measures, have second moment `e j` under those normalisation conditions — the Gaussian
  second moment is its variance and the mixtures integrate componentwise.

The normalised ridge (`v = 1`), Bolt and BayesR priors are defined as measures with second moment
`e j`; the lasso prior is given by its rate only. There is no wanted statement. The page's fitting
procedures are algorithmic and carry no mathematical statement, as the note above records.

## References

* Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, "Improved genetic prediction of complex
  traits from individual-level data or summary statistics", *Nature Communications* 12
  (2021), 4192, Methods ("New prediction tools"; the prior families are given inline there, not in
  equations (1) and (4), which are the SumHer predictor and the Bolt variational update),
  <https://doi.org/10.1038/s41467-021-24485-y>.
-/

open Finset
open MathlibExt.Biology.StatisticalGenetics.BOLTLMMVariational
open scoped ENNReal NNReal

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.HeritabilityInformedPriors

/-- **The residual variance** `σ_e² = 1 − ∑ j, e j` of the phenotype model
`Y ~ N(Xβ, σ_e² I)` for standardized genotypes.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
noncomputable def residualVariance {m : ℕ} (e : Fin m → ℝ) : ℝ := 1 - ∑ j, e j

/-- **The lasso rate** `λ / √(e j)` of the double-exponential prior on SNP `j`, for
`e j > 0`; at `e j = 0` the expression is `λ / 0 = 0` in Lean and carries no meaning.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
noncomputable def lassoRate {m : ℕ} (lam : ℝ) (e : Fin m → ℝ) (j : Fin m) : ℝ :=
  lam / Real.sqrt (e j)

/-- **The ridge prior variance** `v · e j`.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
noncomputable def ridgeVariance {m : ℕ} (v : ℝ) (e : Fin m → ℝ) (j : Fin m) : ℝ := v * e j

/-- **The Bolt mixture weights** `(p, 1 − p)`.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
def boltWeights (p : ℝ) : Fin 2 → ℝ := ![p, 1 - p]

/-- **The Bolt component variances** `(((1 − f²)/p) e j, (f²/(1 − p)) e j)`.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
noncomputable def boltVariances {m : ℕ} (p f2 : ℝ) (e : Fin m → ℝ) (j : Fin m) : Fin 2 → ℝ :=
  ![(1 - f2) / p * e j, f2 / (1 - p) * e j]

/-- **The BayesR scale** `s = (π₂/100 + π₃/10 + π₄)⁻¹`.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
noncomputable def bayesRScale (π : Fin 4 → ℝ) : ℝ :=
  (π 1 / 100 + π 2 / 10 + π 3)⁻¹

/-- **The BayesR component variances** `(0, s e j/100, s e j/10, s e j)`. The first component, the
point mass at `0`, has variance `0`.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
noncomputable def bayesRVariances {m : ℕ} (π : Fin 4 → ℝ) (e : Fin m → ℝ) (j : Fin m) :
    Fin 4 → ℝ :=
  ![0, bayesRScale π * e j / 100, bayesRScale π * e j / 10, bayesRScale π * e j]

/-- **The ridge variance at `v = 1` is `e j`**, which is what makes the individual-level
ridge prior's second moment the expected heritability (`ridgePrior_variance`).

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
theorem ridge_secondMoment {m : ℕ} (e : Fin m → ℝ) (j : Fin m) :
    ridgeVariance 1 e j = e j := by
  rw [ridgeVariance, one_mul]

/-- **The Bolt weights and variances have mixture second moment `e j`** for `p ≠ 0` and `p ≠ 1`:
`p · ((1 − f²)/p) e j + (1 − p) · (f²/(1 − p)) e j = e j`. The corresponding statement about
the measure is `boltPrior_variance`.

The normalisation itself is derived here: the source gives the weights and variances, and the
identity `E[β_j²] = e_j` follows from them.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
theorem bolt_secondMoment {m : ℕ} {p f2 : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) (e : Fin m → ℝ)
    (j : Fin m) :
    dotProduct (boltWeights p) (boltVariances p f2 e j) = e j := by
  have hp1' : (1 : ℝ) - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  rw [dotProduct, boltWeights, boltVariances, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- **The BayesR weights and variances have mixture second moment `e j`** when the denominator
`π₂/100 + π₃/10 + π₄` is not zero: with
`s = (π₂/100 + π₃/10 + π₄)⁻¹` the sum `s(π₂/100 + π₃/10 + π₄) e j` is `e j`. The statement
about the measure is `bayesRPrior_variance`.

The normalisation is derived here, as for the Bolt prior.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
theorem bayesR_secondMoment {m : ℕ} {π : Fin 4 → ℝ}
    (hπ : π 1 / 100 + π 2 / 10 + π 3 ≠ 0) (e : Fin m → ℝ) (j : Fin m) :
    dotProduct π (bayesRVariances π e j) = e j := by
  rw [dotProduct, bayesRVariances, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  rw [bayesRScale]
  set S : ℝ := π 1 / 100 + π 2 / 10 + π 3 with hS
  have hmul : S⁻¹ * S = 1 := inv_mul_cancel₀ hπ
  have hgoal : π 0 * 0 + π 1 * (S⁻¹ * e j / 100) + π 2 * (S⁻¹ * e j / 10)
      + π 3 * (S⁻¹ * e j) = (S⁻¹ * S) * e j := by rw [hS]; ring
  rw [hgoal, hmul, one_mul]

/-- **The Bolt component variances at `p = f² = 1/2` are both the ridge variance `e j`**; the
measure-level consequence, that the mixture is then `N(0, e j)` itself, is
`mixturePrior_half_eq_gaussian`.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"), the remark that the ridge case is the Bolt prior at
`p = f² = 1/2`. -/
theorem bolt_half_eq_ridge {m : ℕ} (e : Fin m → ℝ) (j : Fin m) (i : Fin 2) :
    boltVariances (1 / 2) (1 / 2) e j i = ridgeVariance 1 e j := by
  fin_cases i <;> · rw [boltVariances, ridgeVariance]; norm_num

/-- **The ridge variances of two SNPs are in the ratio of their expected heritabilities**,
stated as the cross-multiplied identity `v e_j · e_l = v e_l · e_j`, which needs no
nonvanishing hypothesis. The Bolt and BayesR variances are fixed multiples of `e j` too, by
their definitions.

Derived here; the source states the prior families, not this consequence.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
theorem relativeShrinkage {m : ℕ} (v : ℝ) (e : Fin m → ℝ) (j l : Fin m) :
    ridgeVariance v e j * e l = ridgeVariance v e l * e j := by
  rw [ridgeVariance, ridgeVariance]; ring

/-- **The constant-heritability case recovers the unscaled tools.** When every SNP has the
same expected heritability `c` (the GCTA Model), the ridge prior variance is the constant
`v c`, independent of the SNP.

Derived here; the source states the prior families, not this consequence.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
theorem ridgeVariance_const {m : ℕ} (v c : ℝ) (j : Fin m) :
    ridgeVariance v (fun _ => c) j = v * c := rfl


/-- **The SumHer instantiation.** The page's `e_j` is the expected per-SNP heritability of a
heritability model; taking SumHer's annotation-based estimate
`perSnpHeritability a τ` for it, the ridge prior's variance at SNP `j` is
`v ∑ k, a j k * τ k`, and the normalisations above apply verbatim.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"), which takes `e_j` from a heritability model such as
SumHer. -/
theorem ridgeVariance_perSnpHeritability {m K : ℕ} (v : ℝ) (a : Fin m → Fin K → ℝ)
    (τ : Fin K → ℝ) (j : Fin m) :
    ridgeVariance v (WantedExt.Biology.SumHerWanted.perSnpHeritability a τ) j
      = v * ∑ k, a j k * τ k := by
  rw [ridgeVariance, WantedExt.Biology.SumHerWanted.perSnpHeritability]

/-! ### The priors as laws -/

/-- **The second moment of a centred Gaussian** is its variance. -/
theorem integral_sq_gaussianReal (v : NNReal) :
    ∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 v) = (v : ℝ) := by
  have hm : MeasureTheory.MemLp id 2 (ProbabilityTheory.gaussianReal 0 v) :=
    ProbabilityTheory.memLp_id_gaussianReal' 2 (by simp)
  have hvar := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := v)
  rw [ProbabilityTheory.variance_eq_sub hm] at hvar
  simp only [Pi.pow_apply, id_eq, ProbabilityTheory.integral_id_gaussianReal] at hvar
  simpa using hvar

/-- The square is integrable against a centred Gaussian. -/
private theorem integrable_sq_gaussianReal (v : NNReal) :
    MeasureTheory.Integrable (fun x : ℝ => x ^ 2)
      (ProbabilityTheory.gaussianReal 0 v) := by
  have hm : MeasureTheory.MemLp id 2 (ProbabilityTheory.gaussianReal 0 v) :=
    ProbabilityTheory.memLp_id_gaussianReal' 2 (by simp)
  simpa [← MeasureTheory.memLp_one_iff_integrable] using hm.integrable_sq

/-- **The ridge prior is the centred Gaussian of variance `v · e j`**, whose second moment is
`ridgeVariance v e j`; derived here, as the source states the family, not the second
moment.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
theorem ridgePrior_variance {m : ℕ} {v : ℝ} (e : Fin m → ℝ) (j : Fin m) (σ2 : NNReal)
    (hσ2 : (σ2 : ℝ) = ridgeVariance v e j) :
    ∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 σ2) = ridgeVariance v e j := by
  rw [integral_sq_gaussianReal, hσ2]

/-- **The Bolt prior** is main's `mixturePrior p σ₀ σ₁` — the two-Gaussian mixture
`p N(0, σ₀) + (1 − p) N(0, σ₁)`, where `σ₀` and `σ₁` are variances, of
`Domains.Biology.StatisticalGenetics.BOLTLMMVariational`, the module of the linked
mixture-prior page. Assume `0 < p < 1` and that both variances given by
`boltVariances p f2 e j` are nonnegative. With these variances, the mixture has **second
moment `e j`**.

The identity `E[β_j²] = e_j` is derived here; the source states the prior family.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
theorem boltPrior_variance {m : ℕ} {p f2 : ℝ} (hpne : p ≠ 0) (hp1ne : p ≠ 1)
    (e : Fin m → ℝ) (j : Fin m) (pn σ0 σ1 : NNReal) (hpn : (pn : ℝ) = p)
    (hσ0 : (σ0 : ℝ) = boltVariances p f2 e j 0)
    (hσ1 : (σ1 : ℝ) = boltVariances p f2 e j 1) (hple : pn ≤ 1) :
    ∫ x : ℝ, x ^ 2 ∂(mixturePrior pn σ0 σ1) = e j := by
  have h1p : ((1 - pn : NNReal) : ℝ) = 1 - p := by
    rw [NNReal.coe_sub hple, hpn]; simp
  have hs0 := (integrable_sq_gaussianReal σ0).smul_measure
    (show ((pn : ENNReal)) ≠ ⊤ by simp)
  have hs1 := (integrable_sq_gaussianReal σ1).smul_measure
    (show (((1 - pn : NNReal) : ENNReal)) ≠ ⊤ by simp)
  rw [mixturePrior, MeasureTheory.integral_add_measure hs0 hs1,
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    integral_sq_gaussianReal, integral_sq_gaussianReal, smul_eq_mul, smul_eq_mul,
    ENNReal.coe_toReal, ENNReal.coe_toReal, hpn, h1p, hσ0, hσ1]
  have hmix := bolt_secondMoment (p := p) (f2 := f2) hpne hp1ne e j
  rw [dotProduct, boltWeights, Fin.sum_univ_two] at hmix
  simpa using hmix

/-- **The normalised ridge prior (`v = 1`) is the Bolt prior at `p = f² = 1/2` as measures**: both
components of `mixturePrior` then have variance `e j`, so the mixture is `N(0, e j)` itself.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"), the remark that the ridge case is the Bolt prior at
`p = f² = 1/2`. -/
theorem mixturePrior_half_eq_gaussian (σ : NNReal) :
    mixturePrior (1 / 2) σ σ = ProbabilityTheory.gaussianReal 0 σ := by
  rw [mixturePrior]
  have h : ((1 : NNReal) - 1 / 2) = 1 / 2 := by
    have : ((1 : NNReal) - 1 / 2) + 1 / 2 = 1 / 2 + 1 / 2 := by
      rw [tsub_add_cancel_of_le (by norm_num : (1 / 2 : NNReal) ≤ 1)]
      norm_num
    exact add_right_cancel this
  rw [h, ← add_smul]
  have h2 : ((1 / 2 : NNReal) : ENNReal) + ((1 / 2 : NNReal) : ENNReal) = 1 := by
    rw [← ENNReal.coe_add]
    norm_num
  rw [h2, one_smul]

/-- **The BayesR prior**: the four-component mixture of a point mass at `0` and three centred
Gaussians, with weights `π`.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
noncomputable def bayesRPrior (π : Fin 4 → ℝ) (σ1 σ2 σ3 : NNReal) :
    MeasureTheory.Measure ℝ :=
  (ENNReal.ofReal (π 0)) • MeasureTheory.Measure.dirac 0 +
    ((ENNReal.ofReal (π 1)) • ProbabilityTheory.gaussianReal 0 σ1 +
      ((ENNReal.ofReal (π 2)) • ProbabilityTheory.gaussianReal 0 σ2 +
        (ENNReal.ofReal (π 3)) • ProbabilityTheory.gaussianReal 0 σ3))


/-- **The BayesR prior is a probability measure** when `∑ πᵢ = 1` and the weights are
nonnegative: its four components are probability measures (a point mass and three Gaussians)
and the weights sum to one.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
theorem isProbabilityMeasure_bayesRPrior {π : Fin 4 → ℝ} (hπ0 : ∀ i, 0 ≤ π i)
    (hπsum : ∑ i, π i = 1) (σ1 σ2 σ3 : NNReal) :
    MeasureTheory.IsProbabilityMeasure (bayesRPrior π σ1 σ2 σ3) := by
  constructor
  rw [bayesRPrior]
  simp only [add_apply, smul_apply, smul_eq_mul, MeasureTheory.measure_univ, mul_one]
  have h23 : (0:ℝ) ≤ π 2 + π 3 := add_nonneg (hπ0 2) (hπ0 3)
  have h123 : (0:ℝ) ≤ π 1 + (π 2 + π 3) := add_nonneg (hπ0 1) h23
  rw [← ENNReal.ofReal_add (hπ0 2) (hπ0 3), ← ENNReal.ofReal_add (hπ0 1) h23,
    ← ENNReal.ofReal_add (hπ0 0) h123]
  rw [show π 0 + (π 1 + (π 2 + π 3)) = ∑ i, π i by rw [Fin.sum_univ_four]; ring, hπsum,
    ENNReal.ofReal_one]

/-- **Second moment of the BayesR measure.** Assume all four weights are nonnegative,
`π 1 / 100 + π 2 / 10 + π 3 ≠ 0`, and the three Gaussian variances given by
`bayesRVariances π e j` are nonnegative. Then the integral of `x²` against the mixture is
`e j`. The point mass contributes zero and each Gaussian contributes its variance times
its weight, giving the sum in `bayesR_secondMoment`. This identity does not require the
weights to sum to one; that condition makes the measure a probability measure.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, *Nat. Commun.* 12 (2021), 4192,
Methods ("New prediction tools"). -/
theorem bayesRPrior_variance {m : ℕ} {π : Fin 4 → ℝ} (hπ0 : ∀ i, 0 ≤ π i)
    (hπ : π 1 / 100 + π 2 / 10 + π 3 ≠ 0) (e : Fin m → ℝ) (j : Fin m)
    (σ1 σ2 σ3 : NNReal)
    (hσ1 : (σ1 : ℝ) = bayesRVariances π e j 1)
    (hσ2 : (σ2 : ℝ) = bayesRVariances π e j 2)
    (hσ3 : (σ3 : ℝ) = bayesRVariances π e j 3) :
    ∫ x : ℝ, x ^ 2 ∂(bayesRPrior π σ1 σ2 σ3) = e j := by
  have hd : MeasureTheory.Integrable (fun x : ℝ => x ^ 2)
      ((ENNReal.ofReal (π 0)) • MeasureTheory.Measure.dirac (0 : ℝ)) :=
    (MeasureTheory.integrable_dirac (f := fun x : ℝ => x ^ 2) (a := (0:ℝ))
      (by simp)).smul_measure (by simp)
  have hs : ∀ (c : ℝ) (σ : NNReal), MeasureTheory.Integrable (fun x : ℝ => x ^ 2)
      ((ENNReal.ofReal c) • ProbabilityTheory.gaussianReal 0 σ) := fun c σ =>
    (integrable_sq_gaussianReal σ).smul_measure (by simp)
  rw [bayesRPrior, MeasureTheory.integral_add_measure hd
      (((hs (π 1) σ1).add_measure ((hs (π 2) σ2).add_measure (hs (π 3) σ3)))),
    MeasureTheory.integral_add_measure (hs (π 1) σ1)
      ((hs (π 2) σ2).add_measure (hs (π 3) σ3)),
    MeasureTheory.integral_add_measure (hs (π 2) σ2) (hs (π 3) σ3)]
  rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_dirac, integral_sq_gaussianReal, integral_sq_gaussianReal,
    integral_sq_gaussianReal]
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (hπ0 1), ENNReal.toReal_ofReal (hπ0 2),
    ENNReal.toReal_ofReal (hπ0 3), hσ1, hσ2, hσ3]
  have hmix := bayesR_secondMoment (π := π) hπ e j
  rw [dotProduct, Fin.sum_univ_four] at hmix
  simp only [bayesRVariances, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] at hmix ⊢
  linarith [hmix]

end Domains.Biology.StatisticalGenetics.HeritabilityInformedPriors
