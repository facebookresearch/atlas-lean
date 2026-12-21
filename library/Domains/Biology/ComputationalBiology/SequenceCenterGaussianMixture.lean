/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.LatentVariable.ExpectationMaximization
public import MathlibExt.Probability.Distributions.Dirichlet
public import MathlibExt.Probability.Distributions.GaussianTwoSigma
public import MathlibExt.Probability.Distributions.InverseGamma
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Distance-based Gaussian mixture with sequence centers

The CROP model of Hao, Jiang and Chen clusters marker-gene sequences `x₁, …, x_N` with pairwise
dissimilarities `D(xᵢ, xⱼ)` (in percent). The sequences are independent draws from a mixture
with `k` clusters,
`p(xᵢ | k, π, μ, σ²) = ∑ⱼ πⱼ f(xᵢ; μⱼ, σⱼ²)` with
`f(xᵢ; μⱼ, σⱼ²) = (2 π σⱼ²)^(-1/2) exp (-D(xᵢ, μⱼ)² / (2 σⱼ²))`,
where each center `μⱼ` is one of the observed sequences, chosen without replacement. Latent labels
`Zᵢ` with `Pr(Zᵢ = j) = πⱼ` give `p(xᵢ | Zᵢ = j) = f(xᵢ; μⱼ, σⱼ²)`. The priors are a symmetric
Dirichlet law on the weights, independent inverse-gamma laws restricted to `[L, U]` on the
variances, a uniform choice of center sequences without replacement and a Poisson law on `k`.

## Conventions

* A parameter for `k` clusters is a triple `θ = (π, σ², c)` in
  `(Fin k → ℝ) × (Fin k → ℝ) × (Fin k → Fin N)`; cluster `j` has weight `π j`, variance `σ² j`
  and center `x (c j)`, the `c j`-th observed sequence. Centers chosen without replacement are
  injective maps `c`.
* The mixture density, the label posteriors (responsibilities) and the log-likelihood are the
  `marginal`, `posterior` and `logLik` of the latent-variable model `joint D x` from
  `CSLibExt/MachineLearning/LatentVariable/ExpectationMaximization`.
* Priors and posteriors are stated for `k = n + 1 ≥ 1` clusters, as `dirichletMeasure` needs a
  nonempty index type. An empty mixture has likelihood `0` on nonempty data
  (`likelihood_eq_zero_of_isEmpty`), and the posterior on the number of clusters is built from
  point masses at the numbers `k = n + 1` only.
* Distances are in percent. The source's resolution settings `[L, U] = [1, 2.25]` and
  `[2.25, 6.25]` are written `[1, 9/4]` and `[9/4, 25/4]`.

## Main definitions

* `kernel`, `truncKernel`: the distance-based Gaussian kernel and its cut-off at distance `15`.
* `joint`, `likelihood`, `labelProb`, `condLikelihood`: the mixture model with latent labels.
* `weightPrior`, `varPrior`, `centerPrior`, `prior`: the priors for `n + 1` clusters.
* `evidence`, `paramPosterior`, `clusterWeight`, `clusterPosterior`: the posterior given the number
  of clusters and the posterior on the number of clusters.

## Main results

* `marginal_joint`, `sum_labelProb_mul_condLikelihood`: the mixture density, and the
  marginalization of the latent labels.
* `labelProb_mul_condLikelihood_div_likelihood`: the posterior probability of a label vector is
  the product of the responsibilities of its labels.
* `kernel_lt_kernel`: for `s > 0` the kernel decreases strictly in `|D(x, c)|`;
  `kernel_sub_truncKernel_le`: for `s > 0` the cut-off lowers the kernel by at most
  `(2 π s)^(-1/2) exp (-15 ^ 2 / (2 s))`.
* `sqrt_mem_Icc_one_iff`, `sqrt_mem_Icc_nine_quarters_iff`: the two variance ranges as standard
  deviation ranges; `gaussianReal_Ioo_neg_three_three_gt` (for `0 < s ≤ 9/4`) and
  `gaussianReal_Ioo_neg_five_five_gt` (for `0 < s ≤ 25/4`): the centered normal law with
  variance `s` gives `(-3, 3)` (resp. `(-5, 5)`) probability greater than `19 / 20`.
* `isProbabilityMeasure_paramPosterior`: for `γ, a, b > 0`, `0 < L < U` and `n + 1 ≤ N` the
  posterior given `n + 1` clusters is a probability measure;
  `isProbabilityMeasure_clusterPosterior`: under the same conditions on `γ, a, b, L, U`, for a
  positive Poisson rate and nonempty data the posterior on the number of clusters is a
  probability measure.

## References

* X. Hao, R. Jiang and T. Chen, "Clustering 16S rRNA for OTU prediction: a method of
  unsupervised Bayesian clustering", *Bioinformatics* 27(5) (2011), 611–618, Section 2.1
  ("Gaussian mixture model"), Section 2.2 ("The birth–death process"), Section 2.4 ("Prior
  setting") and Section 2.6 ("Computation"), <https://doi.org/10.1093/bioinformatics/btq725>,
  PMCID PMC3042185.
* M. Stephens, "Bayesian analysis of mixture models with an unknown number of components — an
  alternative to reversible jump methods", *Annals of Statistics* 28 (2000), 40–74,
  <https://doi.org/10.1214/aos/1016120364>.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SequenceCenterGaussianMixture

open MeasureTheory ProbabilityTheory Real Set
open Cslib.MachineLearning.LatentVariable.ExpectationMaximization (marginal posterior logLik)
open scoped ENNReal NNReal

variable {X : Type*} {N k : ℕ}

/-! ## The kernel -/

/-- **Distance-based Gaussian kernel.** For a dissimilarity `D : X → X → ℝ` on sequences, a
variance `s` and sequences `x` and `c`, the kernel is
`kernel D s x c = gaussianPDFReal 0 s (D x c)`, the density at `D(x, c)` of the centered normal law
with variance `s`. For `s > 0` this is `(2 π s)^(-1/2) exp (-D(x, c) ^ 2 / (2 s))`. The variance is
read through `Real.toNNReal`, so a variance `s ≤ 0` gives the kernel `0`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
noncomputable def kernel (D : X → X → ℝ) (s : ℝ) (x c : X) : ℝ :=
  gaussianPDFReal 0 s.toNNReal (D x c)

/-- **Closed form of the kernel.** Let `D : X → X → ℝ` be a dissimilarity, `s` a positive real
number and `x`, `c` sequences. Then `kernel D s x c = (2 π s)^(-1/2) exp (-D(x, c) ^ 2 / (2 s))`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem kernel_eq (D : X → X → ℝ) {s : ℝ} (hs : 0 < s) (x c : X) :
    kernel D s x c = (√(2 * π * s))⁻¹ * exp (-(D x c) ^ 2 / (2 * s)) := by
  simp [kernel, gaussianPDFReal, Real.coe_toNNReal _ hs.le]

/-- **The kernel vanishes at nonpositive variance.** Let `D : X → X → ℝ` be a dissimilarity,
`s ≤ 0` a real number and `x`, `c` sequences. Then `kernel D s x c = 0`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem kernel_of_nonpos (D : X → X → ℝ) {s : ℝ} (hs : s ≤ 0) (x c : X) : kernel D s x c = 0 := by
  simp [kernel, Real.toNNReal_of_nonpos hs]

/-- **The kernel is positive.** Let `D : X → X → ℝ` be a dissimilarity, `s` a positive real number
and `x`, `c` sequences. Then `0 < kernel D s x c`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem kernel_pos (D : X → X → ℝ) {s : ℝ} (hs : 0 < s) (x c : X) : 0 < kernel D s x c :=
  gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.mpr hs).ne'

/-- **The kernel is at most its value at distance zero.** Let `D : X → X → ℝ` be a dissimilarity,
`s` a positive real number and `x`, `c` sequences. Then `kernel D s x c ≤ (2 π s)^(-1/2)`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem kernel_le (D : X → X → ℝ) {s : ℝ} (hs : 0 < s) (x c : X) :
    kernel D s x c ≤ (√(2 * π * s))⁻¹ := by
  rw [kernel_eq D hs]
  have h : exp (-(D x c) ^ 2 / (2 * s)) ≤ 1 := by
    rw [exp_le_one_iff, neg_div]
    exact neg_nonpos.mpr (by positivity)
  calc (√(2 * π * s))⁻¹ * exp (-(D x c) ^ 2 / (2 * s)) ≤ (√(2 * π * s))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (√(2 * π * s))⁻¹ := mul_one _

/-- **Closer sequences get a larger kernel.** Let `D : X → X → ℝ` be a dissimilarity, `s` a
positive real number and `x`, `y`, `c` sequences with `|D(x, c)| < |D(y, c)|`. Then
`kernel D s y c < kernel D s x c`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem kernel_lt_kernel (D : X → X → ℝ) {s : ℝ} (hs : 0 < s) {x y c : X}
    (h : |D x c| < |D y c|) : kernel D s y c < kernel D s x c := by
  rw [kernel_eq D hs, kernel_eq D hs]
  refine mul_lt_mul_of_pos_left (exp_lt_exp.mpr ?_) (by positivity)
  rw [neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_right (sq_lt_sq.mpr h) (by positivity)

/-- **Kernel cut off at distance 15.** For a dissimilarity `D : X → X → ℝ` (in percent), a variance
`s` and sequences `x` and `c`, `truncKernel D s x c` is `kernel D s x c` when `D(x, c) < 15` and
`0` when `D(x, c) ≥ 15`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.6
("Computation"), first operation, doi:10.1093/bioinformatics/btq725. -/
noncomputable def truncKernel (D : X → X → ℝ) (s : ℝ) (x c : X) : ℝ :=
  if D x c < 15 then kernel D s x c else 0

/-- **Bound on the cut-off error.** Let `D : X → X → ℝ` be a dissimilarity, `s` a positive real
number and `x`, `c` sequences. Then `0 ≤ kernel D s x c - truncKernel D s x c` and
`kernel D s x c - truncKernel D s x c ≤ (2 π s)^(-1/2) exp (-15 ^ 2 / (2 s))`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.6
("Computation"), first operation, doi:10.1093/bioinformatics/btq725. -/
theorem kernel_sub_truncKernel_le (D : X → X → ℝ) {s : ℝ} (hs : 0 < s) (x c : X) :
    0 ≤ kernel D s x c - truncKernel D s x c ∧
      kernel D s x c - truncKernel D s x c ≤ (√(2 * π * s))⁻¹ * exp (-15 ^ 2 / (2 * s)) := by
  unfold truncKernel
  split_ifs with h
  · simp only [sub_self, le_refl, true_and]
    positivity
  · rw [sub_zero, kernel_eq D hs]
    refine ⟨by positivity, mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)⟩
    rw [neg_div, neg_div, neg_le_neg_iff]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [not_lt.mp h]

/-! ## The mixture with latent labels -/

/-- **Weight of a sequence and a cluster label.** For a dissimilarity `D`, observed sequences
`x : Fin N → X`, a parameter `θ = (π, σ², c)` for `k` clusters, a sequence `y` and a cluster `j`,
`joint D x θ y j = π j * f(y; x (c j), σ² j)` with `f = kernel D`: the weight of label `j` times
the kernel of `y` around the center sequence `x (c j)` with variance `σ² j`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
noncomputable def joint (D : X → X → ℝ) (x : Fin N → X)
    (θ : (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → Fin N)) (y : X) (j : Fin k) : ℝ :=
  θ.1 j * kernel D (θ.2.1 j) y (x (θ.2.2 j))

/-- **The mixture density.** Let `D` be a dissimilarity, `x : Fin N → X` observed sequences,
`θ = (π, σ², c)` a parameter for `k` clusters and `y` a sequence. Then the marginal of the
latent-variable model `joint D x` at `y` is the mixture density
`p(y | θ) = ∑ⱼ π j * f(y; x (c j), σ² j)` with `f = kernel D`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem marginal_joint (D : X → X → ℝ) (x : Fin N → X)
    (θ : (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → Fin N)) (y : X) :
    marginal (joint D x) θ y = ∑ j, θ.1 j * kernel D (θ.2.1 j) y (x (θ.2.2 j)) :=
  rfl

/-- **Likelihood of the observed sequences.** For a dissimilarity `D`, observed sequences
`x : Fin N → X` and a parameter `θ = (π, σ², c)` for `k` clusters, `likelihood D x θ` is the
product over `i` of the mixture densities `p(x i | θ) = ∑ⱼ π j * f(x i; x (c j), σ² j)`, the
marginals of `joint D x` at the observed sequences.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
noncomputable def likelihood (D : X → X → ℝ) (x : Fin N → X)
    (θ : (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → Fin N)) : ℝ :=
  ∏ i, marginal (joint D x) θ (x i)

/-- **Probability of a label vector.** For a parameter `θ = (π, σ², c)` for `k` clusters and a label
vector `z : Fin N → Fin k`, `labelProb θ z = ∏ᵢ π (z i)`: the probability that independent labels
`Zᵢ` with `Pr(Zᵢ = j) = π j` take the values `z i`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
def labelProb (θ : (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → Fin N)) (z : Fin N → Fin k) : ℝ :=
  ∏ i, θ.1 (z i)

/-- **Likelihood of the sequences given the labels.** For a dissimilarity `D`, observed sequences
`x : Fin N → X`, a parameter `θ = (π, σ², c)` for `k` clusters and a label vector
`z : Fin N → Fin k`, `condLikelihood D x θ z = ∏ᵢ f(x i; x (c (z i)), σ² (z i))` with
`f = kernel D`: each sequence is scored by the kernel of its labelled cluster.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
noncomputable def condLikelihood (D : X → X → ℝ) (x : Fin N → X)
    (θ : (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → Fin N)) (z : Fin N → Fin k) : ℝ :=
  ∏ i, kernel D (θ.2.1 (z i)) (x i) (x (θ.2.2 (z i)))

/-- **The labels have total probability one.** Let `θ = (π, σ², c)` be a parameter for `k`
clusters whose weights sum to `1`. Then `∑_z labelProb θ z = 1`, the sum over all label vectors
`z : Fin N → Fin k`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem sum_labelProb (θ : (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → Fin N))
    (hsum : ∑ j, θ.1 j = 1) : ∑ z : Fin N → Fin k, labelProb θ z = 1 := by
  simp only [labelProb]
  rw [← Fintype.prod_sum (fun (_ : Fin N) j => θ.1 j)]
  simp [hsum]

/-- **Marginalizing the labels gives the mixture likelihood.** Let `D` be a dissimilarity,
`x : Fin N → X` observed sequences and `θ` a parameter for `k` clusters. Then
`∑_z labelProb θ z * condLikelihood D x θ z = likelihood D x θ`, the sum over all label vectors
`z : Fin N → Fin k`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem sum_labelProb_mul_condLikelihood (D : X → X → ℝ) (x : Fin N → X)
    (θ : (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → Fin N)) :
    ∑ z : Fin N → Fin k, labelProb θ z * condLikelihood D x θ z = likelihood D x θ := by
  simp only [labelProb, condLikelihood, likelihood, marginal, joint, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i j => θ.1 j * kernel D (θ.2.1 j) (x i) (x (θ.2.2 j))).symm

/-- **Posterior of the labels factorizes into responsibilities.** Let `D` be a dissimilarity,
`x : Fin N → X` observed sequences, `θ` a parameter for `k` clusters and `z : Fin N → Fin k` a
label vector. Then `labelProb θ z * condLikelihood D x θ z / likelihood D x θ` is the product over
`i` of the responsibilities `posterior (joint D x) θ (x i) (z i)` (all quotients are read as `0`
when their denominator is `0`).

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem labelProb_mul_condLikelihood_div_likelihood (D : X → X → ℝ) (x : Fin N → X)
    (θ : (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → Fin N)) (z : Fin N → Fin k) :
    labelProb θ z * condLikelihood D x θ z / likelihood D x θ =
      ∏ i, posterior (joint D x) θ (x i) (z i) := by
  simp only [labelProb, condLikelihood, likelihood, posterior, joint, ← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib]

/-- **The mixture density is positive.** Let `D` be a dissimilarity, `x : Fin N → X` observed
sequences and `θ = (π, σ², c)` a parameter for `k` clusters with nonnegative weights summing to
`1` and positive variances. Then the mixture density `marginal (joint D x) θ y` is positive at
every sequence `y`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem marginal_joint_pos (D : X → X → ℝ) (x : Fin N → X)
    {θ : (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → Fin N)} (hw : ∀ j, 0 ≤ θ.1 j)
    (hsum : ∑ j, θ.1 j = 1) (hv : ∀ j, 0 < θ.2.1 j) (y : X) :
    0 < marginal (joint D x) θ y := by
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt
    (show ∑ _j : Fin k, (0 : ℝ) < ∑ j, θ.1 j by simp [hsum])
  refine Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (kernel_pos D (hv j) _ _).le)
    ⟨j, Finset.mem_univ _, mul_pos hj (kernel_pos D (hv j) _ _)⟩

/-- **Responsibilities sum to one.** Let `D` be a dissimilarity, `x : Fin N → X` observed sequences,
`θ` a parameter for `k` clusters and `y` a sequence with nonzero mixture density
`marginal (joint D x) θ y`. Then `∑ⱼ posterior (joint D x) θ y j = 1`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem sum_posterior_joint (D : X → X → ℝ) (x : Fin N → X)
    (θ : (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → Fin N)) {y : X}
    (hy : marginal (joint D x) θ y ≠ 0) : ∑ j, posterior (joint D x) θ y j = 1 := by
  simp only [posterior]
  rw [← Finset.sum_div]
  exact div_self hy

/-- **Log-likelihood of the mixture.** Let `D` be a dissimilarity, `x : Fin N → X` observed
sequences and `θ = (π, σ², c)` a parameter for `k` clusters with nonnegative weights summing to `1`
and positive variances. Then `logLik (joint D x) x θ = log (likelihood D x θ)`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem logLik_joint (D : X → X → ℝ) (x : Fin N → X)
    {θ : (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → Fin N)} (hw : ∀ j, 0 ≤ θ.1 j)
    (hsum : ∑ j, θ.1 j = 1) (hv : ∀ j, 0 < θ.2.1 j) :
    logLik (joint D x) x θ = log (likelihood D x θ) := by
  rw [likelihood, Real.log_prod]
  · rfl
  · exact fun i _ => (marginal_joint_pos D x hw hsum hv (x i)).ne'

/-- **An empty mixture has likelihood zero.** Let `D` be a dissimilarity and `x : Fin N → X`
nonempty data, `0 < N`. For the parameter `θ` of a mixture with no clusters, `likelihood D x θ = 0`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem likelihood_eq_zero_of_isEmpty (D : X → X → ℝ) (x : Fin N → X) (hN : 0 < N)
    (θ : (Fin 0 → ℝ) × (Fin 0 → ℝ) × (Fin 0 → Fin N)) : likelihood D x θ = 0 := by
  rw [likelihood]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hN⟩) (by simp [marginal])

/-! ## Variance bounds and resolution -/

private theorem mem_Icc_iff_sqrt_mem_Icc {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (s : ℝ) :
    s ∈ Icc (a ^ 2) (b ^ 2) ↔ √s ∈ Icc a b := by
  simp only [mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Real.le_sqrt_of_sq_le h1, (Real.sqrt_le_left hb).mpr h2⟩
  · rintro ⟨h1, h2⟩
    have hs : 0 < s := Real.sqrt_pos.mp (ha.trans_le h1)
    exact ⟨(Real.le_sqrt ha.le hs.le).mp h1, (Real.sqrt_le_left hb).mp h2⟩

/-- **Variances in `[1, 9/4]` are standard deviations in `[1, 3/2]`.** For every real number `s`,
`s ∈ [1, 9/4]` if and only if `√s ∈ [1, 3/2]`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.4
("Prior setting"), doi:10.1093/bioinformatics/btq725. -/
theorem sqrt_mem_Icc_one_iff (s : ℝ) : s ∈ Icc 1 (9 / 4) ↔ √s ∈ Icc 1 (3 / 2) := by
  have h := mem_Icc_iff_sqrt_mem_Icc (a := 1) (b := 3 / 2) (by norm_num) (by norm_num) s
  rwa [show (1 : ℝ) ^ 2 = 1 by norm_num, show ((3 : ℝ) / 2) ^ 2 = 9 / 4 by norm_num] at h

/-- **Variances in `[9/4, 25/4]` are standard deviations in `[3/2, 5/2]`.** For every real number
`s`, `s ∈ [9/4, 25/4]` if and only if `√s ∈ [3/2, 5/2]`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.4
("Prior setting"), doi:10.1093/bioinformatics/btq725. -/
theorem sqrt_mem_Icc_nine_quarters_iff (s : ℝ) :
    s ∈ Icc (9 / 4) (25 / 4) ↔ √s ∈ Icc (3 / 2) (5 / 2) := by
  have h := mem_Icc_iff_sqrt_mem_Icc (a := 3 / 2) (b := 5 / 2) (by norm_num) (by norm_num) s
  rwa [show ((3 : ℝ) / 2) ^ 2 = 9 / 4 by norm_num, show ((5 : ℝ) / 2) ^ 2 = 25 / 4 by norm_num]
    at h

private theorem gaussianReal_Ioo_gt_of_le {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hst : s ≤ (t / 2) ^ 2) : 19 / 20 < (gaussianReal 0 s.toNNReal).real (Ioo (-t) t) := by
  have hv : s.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs).ne'
  have h2 : 2 * √(s.toNNReal : ℝ) ≤ t := by
    rw [Real.coe_toNNReal _ hs.le]
    have : √s ≤ t / 2 := Real.sqrt_le_iff.mpr ⟨by positivity, hst⟩
    linarith
  have h := gaussianReal_Ioo_gt_of_two_sqrt_le 0 hv h2
  simpa using h

/-- **Variances at most `9/4` keep more than 95% of the kernel's law within distance 3.** Let `s` be
a real number with `0 < s ≤ 9/4`. The centered normal law with variance `s`, whose density at
`D(x, c)` is `kernel D s x c`, gives the distance interval `(-3, 3)` probability greater than
`19 / 20`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.4
("Prior setting"), doi:10.1093/bioinformatics/btq725. -/
theorem gaussianReal_Ioo_neg_three_three_gt {s : ℝ} (hs : 0 < s) (hU : s ≤ 9 / 4) :
    19 / 20 < (gaussianReal 0 s.toNNReal).real (Ioo (-3) 3) :=
  gaussianReal_Ioo_gt_of_le hs (by norm_num) (by norm_num; linarith)

/-- **Variances at most `25/4` keep more than 95% of the kernel's law within distance 5.** Let `s`
be a real number with `0 < s ≤ 25/4`. The centered normal law with variance `s`, whose density at
`D(x, c)` is `kernel D s x c`, gives the distance interval `(-5, 5)` probability greater than
`19 / 20`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.4
("Prior setting"), doi:10.1093/bioinformatics/btq725. -/
theorem gaussianReal_Ioo_neg_five_five_gt {s : ℝ} (hs : 0 < s) (hU : s ≤ 25 / 4) :
    19 / 20 < (gaussianReal 0 s.toNNReal).real (Ioo (-5) 5) :=
  gaussianReal_Ioo_gt_of_le hs (by norm_num) (by norm_num; linarith)

/-! ## Priors -/

/-- **Symmetric Dirichlet prior on the weights.** For `k = n + 1` clusters and a concentration `γ`,
`weightPrior n γ` is the Dirichlet law `Dir(γ, …, γ)`, that is `dirichletMeasure (fun _ => γ)` on
`Fin (n + 1) → ℝ`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
noncomputable def weightPrior (n : ℕ) (γ : ℝ) : Measure (Fin (n + 1) → ℝ) :=
  dirichletMeasure fun _ => γ

/-- **Prior on the cluster variances.** For `k` clusters, a shape `a`, a rate `b` and bounds `L`
and `U`, `varPrior k a b L U` is the product law `Measure.pi` of `k` copies of
`truncInvGammaMeasure a b L U`: independent variances, each inverse-gamma with shape `a` and rate
`b` conditioned on `[L, U]`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model") and Section 2.4 ("Prior setting"), doi:10.1093/bioinformatics/btq725. -/
noncomputable def varPrior (k : ℕ) (a b L U : ℝ) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ => truncInvGammaMeasure a b L U

/-- **Prior on the center sequences.** For `N` observed sequences and `k` clusters,
`centerPrior N k` is the counting measure on the injective maps `c : Fin k → Fin N` scaled by
`(N (N - 1) ⋯ (N - k + 1))⁻¹ = (N.descFactorial k)⁻¹`, computed in `[0, ∞]`: centers drawn from the
observed sequences without replacement, uniformly.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
noncomputable def centerPrior (N k : ℕ) : Measure (Fin k → Fin N) :=
  ((N.descFactorial k : ℝ≥0∞))⁻¹ • Measure.count.restrict {c | Function.Injective c}

/-- **Joint prior for `n + 1` clusters.** For `N` observed sequences, a Dirichlet concentration
`γ`, an inverse-gamma shape `a` and rate `b` and variance bounds `L` and `U`, `prior N n γ a b L U`
is the product of `weightPrior n γ`, `varPrior (n + 1) a b L U` and `centerPrior N (n + 1)` on the
parameters `(π, σ², c)`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
noncomputable def prior (N n : ℕ) (γ a b L U : ℝ) :
    Measure ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin N)) :=
  (weightPrior n γ).prod ((varPrior (n + 1) a b L U).prod (centerPrior N (n + 1)))

/-- **Masses of single center maps.** For `N` observed sequences, `k` clusters and a map
`c : Fin k → Fin N`, `centerPrior N k {c}` is `(N.descFactorial k)⁻¹` when `c` is injective and `0`
otherwise.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem centerPrior_singleton (c : Fin k → Fin N) :
    centerPrior N k {c} = if Function.Injective c then ((N.descFactorial k : ℝ≥0∞))⁻¹ else 0 := by
  rw [centerPrior, smul_apply, Measure.restrict_apply (measurableSet_singleton c)]
  split_ifs with hc
  · rw [Set.singleton_inter_of_mem (show c ∈ {c | Function.Injective c} from hc),
      Measure.count_singleton, smul_eq_mul, mul_one]
  · rw [Set.singleton_inter_of_notMem (show c ∉ {c | Function.Injective c} from hc),
      measure_empty, smul_zero]

private theorem count_injective (N k : ℕ) :
    Measure.count {c : Fin k → Fin N | Function.Injective c} = (N.descFactorial k : ℝ≥0∞) := by
  classical
  rw [show {c : Fin k → Fin N | Function.Injective c} =
      ((Finset.univ.filter fun c : Fin k → Fin N => Function.Injective c : Finset _) : Set _) by
    ext c; simp, Measure.count_apply_finset, ← Fintype.card_subtype,
    Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin k) (Fin N)),
    Fintype.card_embedding_eq]
  simp

private theorem centerPrior_univ_le_one (N k : ℕ) : centerPrior N k univ ≤ 1 := by
  rw [centerPrior, smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    count_injective, smul_eq_mul]
  rcases Nat.eq_zero_or_pos (N.descFactorial k) with h | h
  · simp [h]
  · rw [ENNReal.inv_mul_cancel (by exact_mod_cast h.ne') (ENNReal.natCast_ne_top _)]

/-- **The center prior is a probability measure.** For `N` observed sequences and `k ≤ N` clusters,
`centerPrior N k` is a probability measure.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem isProbabilityMeasure_centerPrior (hk : k ≤ N) : IsProbabilityMeasure (centerPrior N k) := by
  constructor
  have h : 0 < N.descFactorial k := Nat.pos_of_ne_zero (by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)
  rw [centerPrior, smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    count_injective, smul_eq_mul,
    ENNReal.inv_mul_cancel (by exact_mod_cast h.ne') (ENNReal.natCast_ne_top _)]

/-- **The joint prior is carried by valid parameters.** Let `N` and `n` be natural numbers and `γ`,
`a`, `b`, `L`, `U` real numbers with `0 < a`, `0 < b` and `0 < L < U`. Then
`prior N n γ a b L U`-almost every parameter `(π, σ², c)` has positive weights summing to `1`,
variances in `[L, U]` and an injective center map.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model") and Section 2.4 ("Prior setting"), doi:10.1093/bioinformatics/btq725. -/
theorem ae_prior (N n : ℕ) (γ : ℝ) {a b L U : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : 0 < L)
    (hLU : L < U) :
    ∀ᵐ θ ∂prior N n γ a b L U, ((∀ j, 0 < θ.1 j) ∧ ∑ j, θ.1 j = 1) ∧
      (∀ j, θ.2.1 j ∈ Icc L U) ∧ Function.Injective θ.2.2 := by
  have hP : IsProbabilityMeasure (truncInvGammaMeasure a b L U) :=
    isProbabilityMeasure_truncInvGammaMeasure ha hb hL hLU
  have hV : IsProbabilityMeasure (varPrior (n + 1) a b L U) := by
    unfold varPrior
    infer_instance
  have hC : IsFiniteMeasure (centerPrior N (n + 1)) :=
    ⟨(centerPrior_univ_le_one N (n + 1)).trans_lt ENNReal.one_lt_top⟩
  have hw : ∀ᵐ w ∂weightPrior n γ, (∀ j, 0 < w j) ∧ ∑ j, w j = 1 := ae_dirichletMeasure _
  have hv : ∀ᵐ v ∂varPrior (n + 1) a b L U, ∀ j, v j ∈ Icc L U := by
    rw [ae_all_iff]
    intro j
    exact Measure.tendsto_eval_ae_ae (ae_mem_truncInvGammaMeasure a b L U)
  have hc : ∀ᵐ c ∂centerPrior N (n + 1), Function.Injective c := by
    rw [centerPrior]
    refine Measure.ae_smul_measure ?_ _
    exact ae_restrict_mem (Set.toFinite _).measurableSet
  refine (Measure.quasiMeasurePreserving_fst.ae hw).and ?_
  refine Measure.quasiMeasurePreserving_snd.ae
    (p := fun y : (Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin N) =>
      (∀ j, y.1 j ∈ Icc L U) ∧ Function.Injective y.2) ?_
  exact (Measure.quasiMeasurePreserving_fst.ae hv).and (Measure.quasiMeasurePreserving_snd.ae hc)

private theorem prior_univ_le_one (N n : ℕ) {γ a b L U : ℝ} (hγ : 0 < γ) (ha : 0 < a)
    (hb : 0 < b) (hL : 0 < L) (hLU : L < U) : prior N n γ a b L U univ ≤ 1 := by
  have hP : IsProbabilityMeasure (truncInvGammaMeasure a b L U) :=
    isProbabilityMeasure_truncInvGammaMeasure ha hb hL hLU
  have hW : IsProbabilityMeasure (weightPrior n γ) :=
    isProbabilityMeasure_dirichletMeasure fun _ => hγ
  have hV : IsProbabilityMeasure (varPrior (n + 1) a b L U) := by
    unfold varPrior
    infer_instance
  have hC : IsFiniteMeasure (centerPrior N (n + 1)) :=
    ⟨(centerPrior_univ_le_one N (n + 1)).trans_lt ENNReal.one_lt_top⟩
  rw [prior, ← univ_prod_univ, Measure.prod_prod, ← univ_prod_univ, Measure.prod_prod]
  simp only [measure_univ, one_mul]
  exact centerPrior_univ_le_one N (n + 1)

/-- **The joint prior is a probability measure.** Let `N` and `n` be natural numbers with
`n + 1 ≤ N` and `γ`, `a`, `b`, `L`, `U` real numbers with `0 < γ`, `0 < a`, `0 < b` and
`0 < L < U`. Then `prior N n γ a b L U` is a probability measure.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem isProbabilityMeasure_prior {N n : ℕ} (hk : n + 1 ≤ N) {γ a b L U : ℝ} (hγ : 0 < γ)
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hLU : L < U) :
    IsProbabilityMeasure (prior N n γ a b L U) := by
  have hP : IsProbabilityMeasure (truncInvGammaMeasure a b L U) :=
    isProbabilityMeasure_truncInvGammaMeasure ha hb hL hLU
  have hW : IsProbabilityMeasure (weightPrior n γ) :=
    isProbabilityMeasure_dirichletMeasure fun _ => hγ
  have hC : IsProbabilityMeasure (centerPrior N (n + 1)) := isProbabilityMeasure_centerPrior hk
  have hV : IsProbabilityMeasure (varPrior (n + 1) a b L U) := by
    unfold varPrior
    infer_instance
  unfold prior
  infer_instance

/-! ## Likelihood bounds and posteriors -/

/-- **Upper bound on the likelihood.** Let `D` be a dissimilarity, `x : Fin N → X` observed
sequences, `L` a positive real number and `θ = (π, σ², c)` a parameter for `k` clusters with
nonnegative weights summing to `1` and all variances at least `L`. Then
`likelihood D x θ ≤ ((2 π L)^(-1/2)) ^ N`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem likelihood_le (D : X → X → ℝ) (x : Fin N → X) {L : ℝ} (hL : 0 < L)
    {θ : (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → Fin N)} (hw : ∀ j, 0 ≤ θ.1 j)
    (hsum : ∑ j, θ.1 j = 1) (hv : ∀ j, L ≤ θ.2.1 j) :
    likelihood D x θ ≤ ((√(2 * π * L))⁻¹) ^ N := by
  have hterm : ∀ i, marginal (joint D x) θ (x i) ≤ (√(2 * π * L))⁻¹ := by
    intro i
    calc marginal (joint D x) θ (x i)
        ≤ ∑ j, θ.1 j * (√(2 * π * L))⁻¹ := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j)
          refine (kernel_le D (hL.trans_le (hv j)) _ _).trans ?_
          gcongr
          exact hv j
      _ = (√(2 * π * L))⁻¹ := by rw [← Finset.sum_mul, hsum, one_mul]
  calc likelihood D x θ ≤ ∏ _i : Fin N, (√(2 * π * L))⁻¹ :=
        Finset.prod_le_prod₀ (fun i _ => (marginal_joint_pos D x hw hsum
          (fun j => hL.trans_le (hv j)) (x i)).le) fun i _ => hterm i
    _ = ((√(2 * π * L))⁻¹) ^ N := by simp

/-- **Lower bound on the likelihood.** Let `D` be a dissimilarity, `x : Fin N → X` observed
sequences with `|D(x i, x i')| ≤ M` for all `i`, `i'`, let `L` and `U` be real numbers with
`0 < L`, and let `θ = (π, σ², c)` be a parameter for `k` clusters with nonnegative weights summing
to `1` and variances in `[L, U]`. Then
`((2 π U)^(-1/2) exp (-M ^ 2 / (2 L))) ^ N ≤ likelihood D x θ`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem le_likelihood (D : X → X → ℝ) (x : Fin N → X) {M L U : ℝ}
    (hM : ∀ i i', |D (x i) (x i')| ≤ M) (hL : 0 < L)
    {θ : (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → Fin N)} (hw : ∀ j, 0 ≤ θ.1 j)
    (hsum : ∑ j, θ.1 j = 1) (hv : ∀ j, θ.2.1 j ∈ Icc L U) :
    ((√(2 * π * U))⁻¹ * exp (-M ^ 2 / (2 * L))) ^ N ≤ likelihood D x θ := by
  have hker : ∀ i j, (√(2 * π * U))⁻¹ * exp (-M ^ 2 / (2 * L)) ≤
      kernel D (θ.2.1 j) (x i) (x (θ.2.2 j)) := by
    intro i j
    have hs : 0 < θ.2.1 j := hL.trans_le (hv j).1
    rw [kernel_eq D hs]
    have hd : (D (x i) (x (θ.2.2 j))) ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.mp (hM _ _)).1
      (abs_le.mp (hM _ _)).2
    refine mul_le_mul ?_ (exp_le_exp.mpr ?_) (by positivity) (by positivity)
    · gcongr
      exact (hv j).2
    · rw [neg_div, neg_div, neg_le_neg_iff]
      calc D (x i) (x (θ.2.2 j)) ^ 2 / (2 * θ.2.1 j) ≤ D (x i) (x (θ.2.2 j)) ^ 2 / (2 * L) := by
            gcongr
            exact (hv j).1
        _ ≤ M ^ 2 / (2 * L) := by gcongr
  have hterm : ∀ i, (√(2 * π * U))⁻¹ * exp (-M ^ 2 / (2 * L)) ≤ marginal (joint D x) θ (x i) := by
    intro i
    calc (√(2 * π * U))⁻¹ * exp (-M ^ 2 / (2 * L))
        = ∑ j, θ.1 j * ((√(2 * π * U))⁻¹ * exp (-M ^ 2 / (2 * L))) := by
          rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ marginal (joint D x) θ (x i) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hker i j) (hw j)
  calc ((√(2 * π * U))⁻¹ * exp (-M ^ 2 / (2 * L))) ^ N
      = ∏ _i : Fin N, (√(2 * π * U))⁻¹ * exp (-M ^ 2 / (2 * L)) := by simp
    _ ≤ likelihood D x θ :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => hterm i

/-- **Evidence for `n + 1` clusters.** For a dissimilarity `D`, observed sequences
`x : Fin N → X`, a number of clusters `n + 1` and prior hyperparameters `γ`, `a`, `b`, `L`, `U`,
`evidence D x n γ a b L U` is the integral of `ENNReal.ofReal (likelihood D x θ)` over the joint
prior `prior N n γ a b L U`, in `[0, ∞]`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
noncomputable def evidence (D : X → X → ℝ) (x : Fin N → X) (n : ℕ) (γ a b L U : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ, ENNReal.ofReal (likelihood D x θ) ∂prior N n γ a b L U

/-- **Posterior given the number of clusters.** For a dissimilarity `D`, observed sequences
`x : Fin N → X`, a number of clusters `n + 1` and prior hyperparameters `γ`, `a`, `b`, `L`, `U`,
`paramPosterior D x n γ a b L U` is the prior `prior N n γ a b L U` weighted by the density
`θ ↦ ENNReal.ofReal (likelihood D x θ)` and scaled by `(evidence D x n γ a b L U)⁻¹`, computed in
`[0, ∞]`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
noncomputable def paramPosterior (D : X → X → ℝ) (x : Fin N → X) (n : ℕ) (γ a b L U : ℝ) :
    Measure ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin N)) :=
  (evidence D x n γ a b L U)⁻¹ •
    (prior N n γ a b L U).withDensity fun θ => ENNReal.ofReal (likelihood D x θ)

/-- **The evidence is finite.** Let `D` be a dissimilarity, `x : Fin N → X` observed sequences,
`n` a natural number and `γ`, `a`, `b`, `L`, `U` real numbers with `0 < γ`, `0 < a`, `0 < b` and
`0 < L < U`. Then `evidence D x n γ a b L U ≤ ((2 π L)^(-1/2)) ^ N`, embedded in `[0, ∞]`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem evidence_le (D : X → X → ℝ) (x : Fin N → X) (n : ℕ) {γ a b L U : ℝ} (hγ : 0 < γ)
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hLU : L < U) :
    evidence D x n γ a b L U ≤ ENNReal.ofReal (((√(2 * π * L))⁻¹) ^ N) := by
  calc evidence D x n γ a b L U
      ≤ ∫⁻ _θ, ENNReal.ofReal (((√(2 * π * L))⁻¹) ^ N) ∂prior N n γ a b L U := by
        refine lintegral_mono_ae ((ae_prior N n γ ha hb hL hLU).mono fun θ hθ => ?_)
        exact ENNReal.ofReal_le_ofReal (likelihood_le D x hL (fun j => (hθ.1.1 j).le) hθ.1.2
          fun j => (hθ.2.1 j).1)
    _ = ENNReal.ofReal (((√(2 * π * L))⁻¹) ^ N) * prior N n γ a b L U univ := lintegral_const _
    _ ≤ ENNReal.ofReal (((√(2 * π * L))⁻¹) ^ N) * 1 :=
        mul_le_mul_of_nonneg_left (prior_univ_le_one N n hγ ha hb hL hLU) zero_le
    _ = ENNReal.ofReal (((√(2 * π * L))⁻¹) ^ N) := mul_one _

/-- **The evidence is positive.** Let `D` be a dissimilarity, `x : Fin N → X` observed sequences,
`n` a natural number with `n + 1 ≤ N` and `γ`, `a`, `b`, `L`, `U` real numbers with `0 < γ`,
`0 < a`, `0 < b` and `0 < L < U`. Then `0 < evidence D x n γ a b L U`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem evidence_pos (D : X → X → ℝ) (x : Fin N → X) {n : ℕ} (hk : n + 1 ≤ N) {γ a b L U : ℝ}
    (hγ : 0 < γ) (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hLU : L < U) :
    0 < evidence D x n γ a b L U := by
  have hpr := isProbabilityMeasure_prior hk hγ ha hb hL hLU
  set M : ℝ := ∑ i, ∑ i', |D (x i) (x i')|
  have hM : ∀ i i', |D (x i) (x i')| ≤ M := fun i i' =>
    (Finset.single_le_sum (f := fun i' => |D (x i) (x i')|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i')).trans
      (Finset.single_le_sum (f := fun i => ∑ i', |D (x i) (x i')|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hU : 0 < U := hL.trans hLU
  set c : ℝ := ((√(2 * π * U))⁻¹ * exp (-M ^ 2 / (2 * L))) ^ N
  have hc : 0 < c := by positivity
  calc (0 : ℝ≥0∞) < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc
    _ = ∫⁻ _θ, ENNReal.ofReal c ∂prior N n γ a b L U := by simp
    _ ≤ evidence D x n γ a b L U := by
        refine lintegral_mono_ae ((ae_prior N n γ ha hb hL hLU).mono fun θ hθ => ?_)
        exact ENNReal.ofReal_le_ofReal (le_likelihood D x hM hL (fun j => (hθ.1.1 j).le) hθ.1.2
          hθ.2.1)

/-- **The posterior given the number of clusters is a probability measure.** Let `D` be a
dissimilarity, `x : Fin N → X` observed sequences, `n` a natural number with `n + 1 ≤ N` and `γ`,
`a`, `b`, `L`, `U` real numbers with `0 < γ`, `0 < a`, `0 < b` and `0 < L < U`. Then
`paramPosterior D x n γ a b L U` is a probability measure.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem isProbabilityMeasure_paramPosterior (D : X → X → ℝ) (x : Fin N → X) {n : ℕ}
    (hk : n + 1 ≤ N) {γ a b L U : ℝ} (hγ : 0 < γ) (ha : 0 < a) (hb : 0 < b) (hL : 0 < L)
    (hLU : L < U) : IsProbabilityMeasure (paramPosterior D x n γ a b L U) := by
  constructor
  rw [paramPosterior, smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (evidence_pos D x hk hγ ha hb hL hLU).ne'
    ((evidence_le D x n hγ ha hb hL hLU).trans_lt ENNReal.ofReal_lt_top).ne

/-- **Unnormalized posterior weight of `n + 1` clusters.** For a Poisson rate `r`, a dissimilarity
`D`, observed sequences `x : Fin N → X`, prior hyperparameters `γ`, `a`, `b`, `L`, `U` and a natural
number `n`, `clusterWeight r D x γ a b L U n` is the Poisson prior mass of `{n + 1}` times
`evidence D x n γ a b L U`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.2
("The birth–death process"), doi:10.1093/bioinformatics/btq725. -/
noncomputable def clusterWeight (r : ℝ≥0) (D : X → X → ℝ) (x : Fin N → X) (γ a b L U : ℝ)
    (n : ℕ) : ℝ≥0∞ :=
  poissonMeasure r {n + 1} * evidence D x n γ a b L U

/-- **Posterior on the number of clusters.** For a Poisson rate `r`, a dissimilarity `D`, observed
sequences `x : Fin N → X` and prior hyperparameters `γ`, `a`, `b`, `L`, `U`, the measure
`clusterPosterior r D x γ a b L U` on `ℕ` puts mass `clusterWeight r D x γ a b L U n` on `n + 1`
for each `n`, scaled by the inverse of the total `∑' n, clusterWeight r D x γ a b L U n`, computed
in `[0, ∞]`: a combination of the point masses at the numbers `n + 1`, `n ∈ ℕ`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.2
("The birth–death process"), doi:10.1093/bioinformatics/btq725. -/
noncomputable def clusterPosterior (r : ℝ≥0) (D : X → X → ℝ) (x : Fin N → X)
    (γ a b L U : ℝ) : Measure ℕ :=
  (∑' n, clusterWeight r D x γ a b L U n)⁻¹ •
    Measure.sum fun n => clusterWeight r D x γ a b L U n • Measure.dirac (n + 1)

/-- **The posterior on the number of clusters is a probability measure.** Let `r` be a positive
Poisson rate, `D` a dissimilarity, `x : Fin N → X` nonempty data, `0 < N`, and `γ`, `a`, `b`, `L`,
`U` real numbers with `0 < γ`, `0 < a`, `0 < b` and `0 < L < U`. Then
`clusterPosterior r D x γ a b L U` is a probability measure on `ℕ`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.2
("The birth–death process"), doi:10.1093/bioinformatics/btq725. -/
theorem isProbabilityMeasure_clusterPosterior {r : ℝ≥0} (hr : 0 < r) (D : X → X → ℝ)
    (x : Fin N → X) (hN : 0 < N) {γ a b L U : ℝ} (hγ : 0 < γ) (ha : 0 < a) (hb : 0 < b)
    (hL : 0 < L) (hLU : L < U) : IsProbabilityMeasure (clusterPosterior r D x γ a b L U) := by
  set C : ℝ≥0∞ := ENNReal.ofReal (((√(2 * π * L))⁻¹) ^ N)
  have hpos : 0 < clusterWeight r D x γ a b L U 0 := by
    refine ENNReal.mul_pos ?_ (evidence_pos D x (by omega) hγ ha hb hL hLU).ne'
    rw [poissonMeasure_singleton]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hne0 : ∑' n, clusterWeight r D x γ a b L U n ≠ 0 :=
    (hpos.trans_le (le_tsum _ 0)).ne'
  have hle : ∑' n, clusterWeight r D x γ a b L U n ≤ C := by
    calc ∑' n, clusterWeight r D x γ a b L U n ≤ ∑' n, poissonMeasure r {n + 1} * C :=
          tsum_le_tsum fun n =>
            mul_le_mul_of_nonneg_left (evidence_le D x n hγ ha hb hL hLU) zero_le
      _ = (∑' n, poissonMeasure r {n + 1}) * C := ENNReal.tsum_mul_right
      _ ≤ (∑' m, poissonMeasure r {m}) * C :=
          mul_le_mul_of_nonneg_right
            (tsum_comp_le_tsum_of_injective (add_left_injective 1) fun m => poissonMeasure r {m})
            zero_le
      _ = C := by
          have h := congrArg (fun μ : Measure ℕ => μ univ)
            (Measure.sum_smul_dirac (poissonMeasure r))
          simp only [Measure.sum_apply _ MeasurableSet.univ, smul_apply, measure_univ,
            smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one] at h
          rw [h, one_mul]
  constructor
  rw [clusterPosterior, smul_apply, Measure.sum_apply _ MeasurableSet.univ, smul_eq_mul]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel hne0 (hle.trans_lt ENNReal.ofReal_lt_top).ne

end Domains.Biology.ComputationalBiology.SequenceCenterGaussianMixture
