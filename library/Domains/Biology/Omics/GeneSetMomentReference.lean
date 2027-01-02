/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GammaMomentMatching
public import MathlibExt.Probability.Statistics.PermutationMoments
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
import Domains.Biology.StatisticalGenetics.LDScoreVariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Moment-matched reference distributions for linear and quadratic gene-set statistics

Fix `n` subjects, a phenotype row `Y : Fin n → ℝ`, expression rows `X g : Fin n → ℝ` for the genes
`g : ι`, a finite gene set `G` and weights `w g`. The gene-level covariance statistic of gene `g`
under a permutation `π` of the subjects is `beta (X g) Y π = (1/n) ∑ᵢ X g i * Y (π i)` (from
`MathlibExt.Probability.Statistics.PermutationMoments`); at the identity permutation it is the
observed `β̂_g = (1/n) ∑ᵢ X g i * Y i`, and at a uniform random permutation it is `β̃_g`, the same
permutation being used for every gene.

This file defines the linear and quadratic gene-set statistics
`T̂_{G,w} = ∑_{g ∈ G} w_g β̂_g` and `Ĉ_{G,w} = ∑_{g ∈ G} w_g β̂_g²` (as functions of the
permutation), and the reference distributions fitted to their exact permutation moments:

* for the linear statistic, the Gaussian law `N(0, var T̃)` and the scaled beta law
  `A + (B - A) Beta(α, β)`, where `A` and `B` are the minimum and maximum of `T̃` over all
  permutations and `α, β` are given by explicit formulas in `A`, `B` and `var T̃`; the left
  p-value `P{Beta(α, β) ≤ (T̂ - A)/(B - A)}` and its shrunk form `ε + (1 - 2ε) p_L`, with
  `ε = ∏ₖ nₖ! / n!` when `Y` takes distinct values `nₖ` times each;
* for the quadratic statistic, the scaled chi-square law `σ² χ²_(ν)` with
  `ν = 2 (E C̃)² / var C̃` and `σ² = E C̃ / ν` (also `= var C̃ / (2 E C̃)`), and the right p-value
  `P{σ² χ²_(ν) ≥ Ĉ}`.

Permutation moments are taken under the uniform law on all `n!` permutations: means as finite
averages `𝔼 π`, variances and covariances under `uniformOn Set.univ` with the discrete σ-algebra,
as in `PermutationMoments`. The file also records the moment identities displayed with the
definitions: `E T̃ = 0` for a centered `Y`, `var T̃ = ∑_{g,h} w_g w_h cov(β̃_g, β̃_h)`,
`E C̃ = ∑_g w_g E β̃_g²` and `var C̃ = ∑_{g,h} w_g w_h cov(β̃_g², β̃_h²)`.

No claim is made here that the fitted laws reproduce the permutation moments or support, that the
beta parameters are positive, or that `ε` is the smallest attainable permutation p-value.

## Main definitions

* `linearStat`, `quadraticStat`: the statistics `T` and `C` at a permutation.
* `gaussianReference`: `N(0, var T̃)`.
* `linearStatMin`, `linearStatMax`, `betaShapeAlpha`, `betaShapeBeta`, `scaledBetaReference`,
  `betaLeftPValue`, `minPermPValue`, `shrunkLeftPValue`: the scaled beta reference.
* `chiSquareDegrees`, `chiSquareScale`, `scaledChiSquareReference`, `chiSquareRightPValue`: the
  scaled chi-square reference; `scaledChiSquareReference_eq_gammaMeasureOfMoments` identifies it
  with main's gamma moment fit `gammaMeasureOfMoments` when `E C̃ > 0` and `var C̃ > 0`.

## References

* J. L. Larson and A. B. Owen, *Moment based gene set tests*, BMC Bioinformatics 16:132 (2015),
  Equations 2-5 and the sections on moment based reference distributions.
  https://doi.org/10.1186/s12859-015-0571-7
-/

@[expose] public section

namespace Domains.Biology.Omics.GeneSetMomentReference

open Finset MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.PermutationMoments (beta expect_beta)
open scoped BigOperators

variable {n : ℕ} {ι : Type*}

/-- The permutation group of `Fin n` carries its discrete σ-algebra, as in `PermutationMoments`. -/
local instance instMeasurableSpacePermFin : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
/-- Under the discrete σ-algebra, every singleton set of permutations of `Fin n` is measurable. -/
local instance instMeasurableSingletonClassPermFin :
    MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

/-- **Linear gene-set statistic.** For a finite gene set `G`, weights `w g`, expression rows `X g`
and a phenotype row `Y` on `n` subjects, and a permutation `π` of the subjects,
`linearStat G w X Y π = ∑_{g ∈ G} w g * beta (X g) Y π`, where
`beta (X g) Y π = (1/n) ∑ᵢ X g i * Y (π i)`. At the identity permutation `π = 1` it is the
observed statistic `T̂_{G,w} = ∑_{g ∈ G} w_g β̂_g`; at a uniform random permutation it is the
permuted statistic `T̃`.

Source: J. L. Larson and A. B. Owen, *Moment based gene set tests*, BMC Bioinformatics 16:132
(2015), Equations 2-5 and the sections on moment based reference distributions. -/
noncomputable def linearStat (G : Finset ι) (w : ι → ℝ) (X : ι → Fin n → ℝ) (Y : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ g ∈ G, w g * beta (X g) Y π

/-- **Quadratic gene-set statistic.** With the data of `linearStat`,
`quadraticStat G w X Y π = ∑_{g ∈ G} w g * (beta (X g) Y π)²`. At `π = 1` it is the observed
statistic `Ĉ_{G,w} = ∑_{g ∈ G} w_g β̂_g²`; at a uniform random permutation it is `C̃`. The weights
of this statistic are meant to be nonnegative (`w_g ≥ 0`); the definition does not need it.

Source: J. L. Larson and A. B. Owen, *Moment based gene set tests*, BMC Bioinformatics 16:132
(2015), Equations 2-5 and the sections on moment based reference distributions. -/
noncomputable def quadraticStat (G : Finset ι) (w : ι → ℝ) (X : ι → Fin n → ℝ) (Y : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ g ∈ G, w g * beta (X g) Y π ^ 2

/-- The linear statistic at a permutation `π` is `(1/n) ∑ᵢ ∑_{g ∈ G} w g * X g i * Y (π i)`, the
expression whose minimum and maximum over `π` define the support of the scaled beta reference. -/
theorem linearStat_eq (G : Finset ι) (w : ι → ℝ) (X : ι → Fin n → ℝ) (Y : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) :
    linearStat G w X Y π = 1 / (n : ℝ) * ∑ i, ∑ g ∈ G, w g * X g i * Y (π i) := by
  simp only [linearStat, MathlibExt.Probability.Statistics.PermutationMoments.beta,
    Fintype.expect_eq_sum_div_card, Fintype.card_fin, Finset.mul_sum, Finset.sum_div]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => by ring

/-- For a centered phenotype row (`∑ᵢ Y i = 0`), the permuted linear statistic has mean zero over
all `n!` permutations: `E T̃ = 0`. -/
theorem expect_linearStat (G : Finset ι) (w : ι → ℝ) (X : ι → Fin n → ℝ) {Y : Fin n → ℝ}
    (hy : ∑ i, Y i = 0) : (𝔼 π, linearStat G w X Y π) = 0 := by
  simp only [linearStat, Finset.expect_sum_comm, ← Finset.mul_expect, expect_beta _ _ hy,
    mul_zero, Finset.sum_const_zero]

/-- The mean of the permuted quadratic statistic over all `n!` permutations is
`E C̃ = ∑_{g ∈ G} w_g E β̃_g²`. -/
theorem expect_quadraticStat (G : Finset ι) (w : ι → ℝ) (X : ι → Fin n → ℝ) (Y : Fin n → ℝ) :
    (𝔼 π, quadraticStat G w X Y π) = ∑ g ∈ G, w g * (𝔼 π, beta (X g) Y π ^ 2) := by
  simp only [quadraticStat, Finset.expect_sum_comm, ← Finset.mul_expect]

private theorem memLp_uniform (f : Equiv.Perm (Fin n) → ℝ) :
    MemLp f 2 (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))) :=
  eLpNorm_lt_top_of_finite .of_discrete

/-- Under the uniform law on permutations, the variance of the permuted linear statistic is
`var T̃ = ∑_{g, h ∈ G} w_g w_h cov(β̃_g, β̃_h)`. This is the variance of a weighted sum,
`MathlibExt.Biology.StatisticalGenetics.LDScoreVariance.variance_fun_sum_mul_eq`, applied to the
gene-level statistics `beta (X g) Y` indexed by the genes of `G`. -/
theorem variance_linearStat (G : Finset ι) (w : ι → ℝ) (X : ι → Fin n → ℝ) (Y : Fin n → ℝ) :
    Var[linearStat G w X Y; uniformOn Set.univ] =
      ∑ g ∈ G, ∑ h ∈ G, w g * w h * cov[beta (X g) Y, beta (X h) Y; uniformOn Set.univ] := by
  have e : linearStat G w X Y = fun π => ∑ g : G, w g * beta (X g) Y π :=
    funext fun π => (Finset.sum_coe_sort G fun g => w g * beta (X g) Y π).symm
  rw [e, MathlibExt.Biology.StatisticalGenetics.LDScoreVariance.variance_fun_sum_mul_eq
      (fun g : G => w g) (Y := fun g : G => beta (X g) Y) fun _ => memLp_uniform _,
    ← Finset.sum_coe_sort G fun g =>
      ∑ h ∈ G, w g * w h * cov[beta (X g) Y, beta (X h) Y; uniformOn Set.univ]]
  exact Finset.sum_congr rfl fun g _ =>
    Finset.sum_coe_sort G fun h => w g * w h * cov[beta (X g) Y, beta (X h) Y; uniformOn Set.univ]

/-- Under the uniform law on permutations, the variance of the permuted quadratic statistic is
`var C̃ = ∑_{g, h ∈ G} w_g w_h cov(β̃_g², β̃_h²)`. This is the variance of a weighted sum,
`MathlibExt.Biology.StatisticalGenetics.LDScoreVariance.variance_fun_sum_mul_eq`, applied to the
squared gene-level statistics `(beta (X g) Y)²` indexed by the genes of `G`. -/
theorem variance_quadraticStat (G : Finset ι) (w : ι → ℝ) (X : ι → Fin n → ℝ) (Y : Fin n → ℝ) :
    Var[quadraticStat G w X Y; uniformOn Set.univ] =
      ∑ g ∈ G, ∑ h ∈ G, w g * w h *
        cov[fun π => beta (X g) Y π ^ 2, fun π => beta (X h) Y π ^ 2; uniformOn Set.univ] := by
  have e : quadraticStat G w X Y = fun π => ∑ g : G, w g * beta (X g) Y π ^ 2 :=
    funext fun π => (Finset.sum_coe_sort G fun g => w g * beta (X g) Y π ^ 2).symm
  rw [e, MathlibExt.Biology.StatisticalGenetics.LDScoreVariance.variance_fun_sum_mul_eq
      (fun g : G => w g) (Y := fun g : G => fun π => beta (X g) Y π ^ 2)
      fun _ => memLp_uniform _,
    ← Finset.sum_coe_sort G fun g => ∑ h ∈ G, w g * w h *
      cov[fun π => beta (X g) Y π ^ 2, fun π => beta (X h) Y π ^ 2; uniformOn Set.univ]]
  exact Finset.sum_congr rfl fun g _ => Finset.sum_coe_sort G fun h => w g * w h *
    cov[fun π => beta (X g) Y π ^ 2, fun π => beta (X h) Y π ^ 2; uniformOn Set.univ]

/-- **Gaussian reference for the linear statistic.** The normal law `N(0, var T̃)` on `ℝ`, where
`var T̃` is the variance of `linearStat G w X Y` under the uniform law on permutations (a
variance, nonnegative by Mathlib's `variance_nonneg`, passed to `gaussianReal` through
`Real.toNNReal`).

Source: J. L. Larson and A. B. Owen, *Moment based gene set tests*, BMC Bioinformatics 16:132
(2015), Equations 2-5 and the sections on moment based reference distributions. -/
noncomputable def gaussianReference (G : Finset ι) (w : ι → ℝ) (X : ι → Fin n → ℝ)
    (Y : Fin n → ℝ) : Measure ℝ :=
  gaussianReal 0 (Var[linearStat G w X Y; uniformOn Set.univ]).toNNReal

/-- The permutation minimum `A = min_π T(π)` of the linear statistic, over all permutations of
the subjects (by `linearStat_eq`, `A = min_π (1/n) ∑ᵢ ∑_{g ∈ G} w_g X_{gi} Y_{π(i)}`). -/
noncomputable def linearStatMin (G : Finset ι) (w : ι → ℝ) (X : ι → Fin n → ℝ)
    (Y : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (linearStat G w X Y)

/-- The permutation maximum `B = max_π T(π)` of the linear statistic, over all permutations of
the subjects (by `linearStat_eq`, `B = max_π (1/n) ∑ᵢ ∑_{g ∈ G} w_g X_{gi} Y_{π(i)}`). -/
noncomputable def linearStatMax (G : Finset ι) (w : ι → ℝ) (X : ι → Fin n → ℝ)
    (Y : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (linearStat G w X Y)

/-- The first beta shape `α = A / (B - A) * (A B / var T̃ + 1)` of the scaled beta reference,
with `A = linearStatMin`, `B = linearStatMax` and `var T̃` the permutation variance of the linear
statistic. Real division by zero gives `0`; no positivity of `α` is asserted here. -/
noncomputable def betaShapeAlpha (G : Finset ι) (w : ι → ℝ) (X : ι → Fin n → ℝ)
    (Y : Fin n → ℝ) : ℝ :=
  linearStatMin G w X Y / (linearStatMax G w X Y - linearStatMin G w X Y) *
    (linearStatMin G w X Y * linearStatMax G w X Y / Var[linearStat G w X Y; uniformOn Set.univ] +
      1)

/-- The second beta shape `β = -B / (B - A) * (A B / var T̃ + 1)` of the scaled beta reference,
with `A = linearStatMin`, `B = linearStatMax` and `var T̃` the permutation variance of the linear
statistic. Real division by zero gives `0`; no positivity of `β` is asserted here. -/
noncomputable def betaShapeBeta (G : Finset ι) (w : ι → ℝ) (X : ι → Fin n → ℝ)
    (Y : Fin n → ℝ) : ℝ :=
  -linearStatMax G w X Y / (linearStatMax G w X Y - linearStatMin G w X Y) *
    (linearStatMin G w X Y * linearStatMax G w X Y / Var[linearStat G w X Y; uniformOn Set.univ] +
      1)

/-- **Scaled beta reference for the linear statistic.** The law of `A + (B - A) U` for `U` with
Mathlib's beta law `betaMeasure α β`, where `A = linearStatMin`, `B = linearStatMax`,
`α = betaShapeAlpha` and `β = betaShapeBeta`: the image of `betaMeasure α β` under
`t ↦ A + (B - A) t`. The formulas for `α, β` are meant to give this law the permutation minimum,
maximum, mean and variance of `T̃`; that matching, and the positivity of `α, β` (which makes
`betaMeasure α β` a probability law), are not proved here.

Source: J. L. Larson and A. B. Owen, *Moment based gene set tests*, BMC Bioinformatics 16:132
(2015), Equations 2-5 and the sections on moment based reference distributions. -/
noncomputable def scaledBetaReference (G : Finset ι) (w : ι → ℝ) (X : ι → Fin n → ℝ)
    (Y : Fin n → ℝ) : Measure ℝ :=
  (betaMeasure (betaShapeAlpha G w X Y) (betaShapeBeta G w X Y)).map fun t =>
    linearStatMin G w X Y + (linearStatMax G w X Y - linearStatMin G w X Y) * t

/-- The left p-value of the scaled beta reference,
`p_L = P{Beta(α, β) ≤ (T̂ - A) / (B - A)}`, as the real measure under `betaMeasure α β` of
`(-∞, (T̂ - A) / (B - A)]`, where `T̂ = linearStat G w X Y 1` is the observed statistic,
`A = linearStatMin`, `B = linearStatMax`, `α = betaShapeAlpha` and `β = betaShapeBeta`. -/
noncomputable def betaLeftPValue (G : Finset ι) (w : ι → ℝ) (X : ι → Fin n → ℝ)
    (Y : Fin n → ℝ) : ℝ :=
  (betaMeasure (betaShapeAlpha G w X Y) (betaShapeBeta G w X Y)).real
    (Set.Iic ((linearStat G w X Y 1 - linearStatMin G w X Y) /
      (linearStatMax G w X Y - linearStatMin G w X Y)))

/-- The shrinkage level `ε = ∏ₖ nₖ! / n!` for a row `Y` of `n` entries taking its distinct values
`n₁, …, n_K` times each: the product, over the distinct values `v` of `Y`, of the factorial of the
number of entries equal to `v`, divided by `n!`. It is meant as the smallest attainable
permutation p-value; that is not proved here. -/
noncomputable def minPermPValue (Y : Fin n → ℝ) : ℝ :=
  (∏ v ∈ Finset.univ.image Y, ((Finset.univ.filter fun i => Y i = v).card.factorial : ℝ)) /
    (n.factorial : ℝ)

/-- The shrunk left p-value `ε + (1 - 2ε) p_L` of the scaled beta reference, with
`ε = minPermPValue Y` and `p_L = betaLeftPValue G w X Y`.

Source: J. L. Larson and A. B. Owen, *Moment based gene set tests*, BMC Bioinformatics 16:132
(2015), Equations 2-5 and the sections on moment based reference distributions. -/
noncomputable def shrunkLeftPValue (G : Finset ι) (w : ι → ℝ) (X : ι → Fin n → ℝ)
    (Y : Fin n → ℝ) : ℝ :=
  minPermPValue Y + (1 - 2 * minPermPValue Y) * betaLeftPValue G w X Y

/-- The degrees of freedom `ν = 2 (E C̃)² / var C̃` of the scaled chi-square reference, where
`E C̃` is the average of `quadraticStat G w X Y` over all permutations and `var C̃` its variance
under the uniform law on permutations. Real division by zero gives `0`. -/
noncomputable def chiSquareDegrees (G : Finset ι) (w : ι → ℝ) (X : ι → Fin n → ℝ)
    (Y : Fin n → ℝ) : ℝ :=
  2 * (𝔼 π, quadraticStat G w X Y π) ^ 2 / Var[quadraticStat G w X Y; uniformOn Set.univ]

/-- The scale `σ² = E C̃ / ν` of the scaled chi-square reference, with `ν = chiSquareDegrees` and
`E C̃` the average of `quadraticStat G w X Y` over all permutations. Real division by zero gives
`0`; `chiSquareScale_eq` gives the second form `var C̃ / (2 E C̃)`. -/
noncomputable def chiSquareScale (G : Finset ι) (w : ι → ℝ) (X : ι → Fin n → ℝ)
    (Y : Fin n → ℝ) : ℝ :=
  (𝔼 π, quadraticStat G w X Y π) / chiSquareDegrees G w X Y

/-- The two forms of the chi-square scale agree: `σ² = E C̃ / ν = var C̃ / (2 E C̃)`. With real
division by zero giving `0`, this holds with no hypothesis (both sides are `0` when `E C̃ = 0` or
`var C̃ = 0`). -/
theorem chiSquareScale_eq (G : Finset ι) (w : ι → ℝ) (X : ι → Fin n → ℝ) (Y : Fin n → ℝ) :
    chiSquareScale G w X Y =
      Var[quadraticStat G w X Y; uniformOn Set.univ] / (2 * (𝔼 π, quadraticStat G w X Y π)) := by
  unfold chiSquareScale chiSquareDegrees
  generalize (𝔼 π, quadraticStat G w X Y π) = m
  generalize Var[quadraticStat G w X Y; uniformOn Set.univ] = v
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  field_simp

/-- **Scaled chi-square reference for the quadratic statistic.** The law `σ² χ²_(ν)` of `σ² Z`
for `Z` with the chi-square law with `ν` degrees of freedom, `ν = chiSquareDegrees` a real
number: the image under `x ↦ σ² x` (`σ² = chiSquareScale`) of the gamma law with shape `ν / 2`
and rate `1 / 2` (Mathlib's `gammaMeasure (ν / 2) (1 / 2)`; main's `chiSquareMeasure p` is this
law for a natural number `ν = p`). When `E C̃ > 0` and `var C̃ > 0` it is main's gamma moment
fit `gammaMeasureOfMoments (E C̃) (var C̃)` (`scaledChiSquareReference_eq_gammaMeasureOfMoments`,
from `gammaMeasure_map_const_mul_eq_gammaMeasureOfMoments`). It is meant to be fitted by its first
two moments, `E = σ² ν` and `var = 2 σ⁴ ν`; that matching,
and the positivity of `ν` (which makes the gamma law a probability law), are not proved here.

Source: J. L. Larson and A. B. Owen, *Moment based gene set tests*, BMC Bioinformatics 16:132
(2015), Equations 2-5 and the sections on moment based reference distributions. -/
noncomputable def scaledChiSquareReference (G : Finset ι) (w : ι → ℝ) (X : ι → Fin n → ℝ)
    (Y : Fin n → ℝ) : Measure ℝ :=
  (gammaMeasure (chiSquareDegrees G w X Y / 2) (1 / 2)).map fun x => chiSquareScale G w X Y * x

/-- When the permutation mean `E C̃` and variance `var C̃` of the quadratic statistic are both
positive, the scaled chi-square reference is main's gamma law fitted to that mean and variance:
`scaledChiSquareReference G w X Y = gammaMeasureOfMoments (E C̃) (var C̃)`, the gamma law with
shape `(E C̃)² / var C̃` and rate `E C̃ / var C̃`. -/
theorem scaledChiSquareReference_eq_gammaMeasureOfMoments (G : Finset ι) (w : ι → ℝ)
    (X : ι → Fin n → ℝ) (Y : Fin n → ℝ) (hm : 0 < (𝔼 π, quadraticStat G w X Y π))
    (hv : 0 < Var[quadraticStat G w X Y; uniformOn Set.univ]) :
    scaledChiSquareReference G w X Y =
      gammaMeasureOfMoments (𝔼 π, quadraticStat G w X Y π)
        (Var[quadraticStat G w X Y; uniformOn Set.univ]) := by
  rw [scaledChiSquareReference, chiSquareScale_eq, chiSquareDegrees]
  exact gammaMeasure_map_const_mul_eq_gammaMeasureOfMoments hm hv

/-- The right p-value `P{σ² χ²_(ν) ≥ Ĉ}` of the scaled chi-square reference: the real measure
under `scaledChiSquareReference G w X Y` of `[Ĉ, ∞)`, where `Ĉ = quadraticStat G w X Y 1` is the
observed statistic. -/
noncomputable def chiSquareRightPValue (G : Finset ι) (w : ι → ℝ) (X : ι → Fin n → ℝ)
    (Y : Fin n → ℝ) : ℝ :=
  (scaledChiSquareReference G w X Y).real (Set.Ici (quadraticStat G w X Y 1))

end Domains.Biology.Omics.GeneSetMomentReference
