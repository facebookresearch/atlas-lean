/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianMLE

/-!
# Products of multivariate Gaussian densities

Write $\mathcal N(x \mid \mu, S)$ for the multivariate Gaussian density with mean $\mu$ and
covariance matrix $S$ (`multivariateGaussianPDFReal`). A product of such densities with positive
definite covariance matrices, each raised to a real power, is a positive constant times one
Gaussian density as soon as the weighted sum of the precision matrices is positive definite: the
precision matrices add with the exponents as weights, and the mean is the precision-weighted
combination of the means.

## Main results

* `prod_rpow_multivariateGaussianPDFReal`: for positive definite covariance matrices $S_i$ and
  real exponents $c_i$, $i$ in a finite set $s$, such that $P = \sum_{i \in s} c_i S_i^{-1}$ is
  positive definite, there is a constant $w > 0$ with
  $\prod_{i \in s} \mathcal N(x \mid \mu_i, S_i)^{c_i} =
  w \, \mathcal N(x \mid P^{-1} \sum_{i \in s} c_i S_i^{-1} \mu_i, P^{-1})$ for every $x$.
* `prod_multivariateGaussianPDFReal`: for a nonempty finite set $s$ and positive definite
  covariance matrices $Q_i$, $i \in s$, the product $\prod_{i \in s} \mathcal N(x \mid \mu_i, Q_i)$
  is a positive constant times $\mathcal N(x \mid a, B)$, where
  $B = (\sum_{i \in s} Q_i^{-1})^{-1}$ and $a = B \sum_{i \in s} Q_i^{-1} \mu_i$.

The module also proves `integral_multivariateGaussianPDFReal`: for a positive definite covariance
matrix the density integrates to $1$ with respect to Lebesgue measure.

## References

* [S. R. White, T. Kypraios and S. P. Preston, *Piecewise Approximate Bayesian Computation: fast
  inference for discretely observed Markov models using a factorised posterior distribution*
  (§2.1, (5)–(9); §2.3, (19)–(21))][white2015piecewise]
-/

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt

open Real Matrix WithLp MeasureTheory Finset

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

-- Completing the square in a finite sum of quadratic forms with symmetric matrices `P i`: if
-- `(∑ i ∈ s, P i) a = ∑ i ∈ s, P i (m i)`, the sum of the forms centred at the points `m i` is
-- the form of `∑ i ∈ s, P i` centred at `a`, plus a term free of `x`.
omit [DecidableEq ι] in
private theorem sum_quad_sub_eq (s : Finset α) (P : α → Matrix ι ι ℝ)
    (hP : ∀ i ∈ s, (P i).IsSymm) (m : α → ι → ℝ) {a : ι → ℝ}
    (ha : (∑ i ∈ s, P i) *ᵥ a = ∑ i ∈ s, P i *ᵥ m i) (x : ι → ℝ) :
    ∑ i ∈ s, (x - m i) ⬝ᵥ P i *ᵥ (x - m i) =
      (x - a) ⬝ᵥ (∑ i ∈ s, P i) *ᵥ (x - a) +
        (∑ i ∈ s, m i ⬝ᵥ P i *ᵥ m i - a ⬝ᵥ (∑ i ∈ s, P i) *ᵥ a) := by
  have expand : ∀ Q : Matrix ι ι ℝ, Q.IsSymm → ∀ u v : ι → ℝ,
      (u - v) ⬝ᵥ Q *ᵥ (u - v) = u ⬝ᵥ Q *ᵥ u - 2 * (u ⬝ᵥ Q *ᵥ v) + v ⬝ᵥ Q *ᵥ v := by
    intro Q hQ u v
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub]
    rw [hQ.dotProduct_mulVec_comm (x := v) (y := u)]
    ring
  have hsymm : (∑ i ∈ s, P i).IsSymm := by
    change (∑ i ∈ s, P i)ᵀ = _
    rw [transpose_sum]
    exact Finset.sum_congr rfl hP
  have h1 : ∑ i ∈ s, x ⬝ᵥ P i *ᵥ x = x ⬝ᵥ (∑ i ∈ s, P i) *ᵥ x := by
    rw [sum_mulVec, dotProduct_sum]
  have h2 : ∑ i ∈ s, 2 * (x ⬝ᵥ P i *ᵥ m i) = 2 * (x ⬝ᵥ (∑ i ∈ s, P i) *ᵥ a) := by
    rw [ha, dotProduct_sum, Finset.mul_sum]
  rw [expand _ hsymm, Finset.sum_congr rfl fun i hi => expand _ (hP i hi) x (m i),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2]
  ring

-- For a positive definite covariance matrix the multivariate Gaussian density integrates to `1`
-- with respect to Lebesgue measure (the total mass of `multivariateGaussian_eq_withDensity`).
theorem integral_multivariateGaussianPDFReal (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : ∫ x, multivariateGaussianPDFReal μ S x = 1 := by
  have hcont : Continuous (multivariateGaussianPDFReal μ S) := by
    unfold multivariateGaussianPDFReal; fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => (multivariateGaussianPDFReal_pos μ hS x).le)
    hcont.aestronglyMeasurable, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← multivariateGaussian_eq_withDensity μ hS, measure_univ, ENNReal.toReal_one]

/-- **Products of powers of multivariate Gaussian densities.** Let $\iota$ be a finite set of size
$d$ and let $s$ be a finite index set. For $i \in s$ let $\mu_i \in \mathbb{R}^\iota$, let $S_i$ be
a positive definite real $\iota \times \iota$ matrix and let $c_i$ be a real number, and suppose
that the matrix $P = \sum_{i \in s} c_i S_i^{-1}$ is positive definite. For
$\mu, x \in \mathbb{R}^\iota$ and a positive definite real $\iota \times \iota$ matrix $S$, write
$\mathcal N(x \mid \mu, S) = (2\pi)^{-d/2} (\det S)^{-1/2}
\exp\big(-\tfrac12 (x - \mu)^\top S^{-1} (x - \mu)\big)$, the density of the multivariate Gaussian
law with mean $\mu$ and covariance matrix $S$. Then there is a constant $w > 0$ such that for every
$x \in \mathbb{R}^\iota$

$$\prod_{i \in s} \mathcal N(x \mid \mu_i, S_i)^{c_i} =
  w \, \mathcal N\Big(x \mid P^{-1} \sum_{i \in s} c_i S_i^{-1} \mu_i, P^{-1}\Big).$$

Source: [S. R. White, T. Kypraios and S. P. Preston, *Piecewise Approximate Bayesian Computation:
fast inference for discretely observed Markov models using a factorised posterior distribution*
(§2.1, (7)–(9); §2.3, (19)–(21))][white2015piecewise], for the two cases used there: every exponent
equal to $1$, and every exponent equal to $1$ except an exponent $2 - n$ on a Gaussian prior
density, $n$ being the number of observations. The source does not prove them, and the general
statement and its proof are derived here. -/
theorem prod_rpow_multivariateGaussianPDFReal {s : Finset α} {μ : α → EuclideanSpace ℝ ι}
    {S : α → Matrix ι ι ℝ} (hS : ∀ i ∈ s, (S i).PosDef) (c : α → ℝ)
    (hP : (∑ i ∈ s, c i • (S i)⁻¹).PosDef) :
    ∃ w > 0, ∀ x, ∏ i ∈ s, multivariateGaussianPDFReal (μ i) (S i) x ^ c i =
      w * multivariateGaussianPDFReal
        (toLp 2 ((∑ i ∈ s, c i • (S i)⁻¹)⁻¹ *ᵥ ∑ i ∈ s, c i • ((S i)⁻¹ *ᵥ ofLp (μ i))))
        (∑ i ∈ s, c i • (S i)⁻¹)⁻¹ x := by
  set P := ∑ i ∈ s, c i • (S i)⁻¹ with hPdef
  set a := P⁻¹ *ᵥ ∑ i ∈ s, c i • ((S i)⁻¹ *ᵥ ofLp (μ i)) with hadef
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  have hsymm : ∀ i ∈ s, (c i • (S i)⁻¹).IsSymm := fun i hi =>
    (hS i hi).inv.isHermitian.isSymm.smul (c i)
  have hPa : (∑ i ∈ s, c i • (S i)⁻¹) *ᵥ a = ∑ i ∈ s, (c i • (S i)⁻¹) *ᵥ ofLp (μ i) := by
    rw [hadef, mulVec_mulVec, ← hPdef, mul_nonsing_inv _ hPu, one_mulVec]
    exact Finset.sum_congr rfl fun i _ => (smul_mulVec (c i) (S i)⁻¹ (ofLp (μ i))).symm
  set C := ∑ i ∈ s, ofLp (μ i) ⬝ᵥ (c i • (S i)⁻¹) *ᵥ ofLp (μ i) - a ⬝ᵥ P *ᵥ a with hCdef
  set A : ℝ := -(Fintype.card ι / 2) * log (2 * π) with hAdef
  set D := ∑ i ∈ s, (A - log (S i).det / 2) * c i - C / 2 - (A - log P⁻¹.det / 2) with hDdef
  refine ⟨exp D, exp_pos D, fun x => ?_⟩
  have hpos : ∀ i ∈ s, 0 < multivariateGaussianPDFReal (μ i) (S i) x := fun i hi =>
    multivariateGaussianPDFReal_pos _ (hS i hi) x
  rw [Finset.prod_congr rfl fun i hi => rpow_def_of_pos (hpos i hi) (c i), ← exp_sum,
    ← exp_log (multivariateGaussianPDFReal_pos (toLp 2 a) hP.inv x), ← exp_add]
  congr 1
  rw [log_multivariateGaussianPDFReal _ hP.inv, nonsing_inv_nonsing_inv _ hPu,
    Finset.sum_congr rfl fun i hi => by rw [log_multivariateGaussianPDFReal _ (hS i hi)]]
  have hq : ∑ i ∈ s, ofLp (x - μ i) ⬝ᵥ (S i)⁻¹ *ᵥ ofLp (x - μ i) * c i =
      (ofLp x - a) ⬝ᵥ P *ᵥ (ofLp x - a) + C := by
    rw [← sum_quad_sub_eq s (fun i => c i • (S i)⁻¹) hsymm (fun i => ofLp (μ i)) hPa (ofLp x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ofLp_sub, mul_comm]
  have hsplit : ∀ i ∈ s, (A - log (S i).det / 2 -
      ofLp (x - μ i) ⬝ᵥ (S i)⁻¹ *ᵥ ofLp (x - μ i) / 2) * c i =
      (A - log (S i).det / 2) * c i - ofLp (x - μ i) ⬝ᵥ (S i)⁻¹ *ᵥ ofLp (x - μ i) * c i / 2 :=
    fun i _ => by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_div, hq, ofLp_sub,
    ofLp_toLp, hDdef]
  ring

/-- **Product of multivariate Gaussian densities.** Let $\iota$ be a finite set of size $d$ and let
$s$ be a nonempty finite index set. For $i \in s$ let $\mu_i \in \mathbb{R}^\iota$ and let $Q_i$ be
a positive definite real $\iota \times \iota$ matrix. Let $B$ be the inverse of the matrix
$\sum_{i \in s} Q_i^{-1}$ and let $a = B \sum_{i \in s} Q_i^{-1} \mu_i$. For
$\mu, x \in \mathbb{R}^\iota$ and a positive definite real $\iota \times \iota$ matrix $S$, write
$\mathcal N(x \mid \mu, S) = (2\pi)^{-d/2} (\det S)^{-1/2}
\exp\big(-\tfrac12 (x - \mu)^\top S^{-1} (x - \mu)\big)$, the density of the multivariate Gaussian
law with mean $\mu$ and covariance matrix $S$. Then there is a constant $w > 0$ such that
$\prod_{i \in s} \mathcal N(x \mid \mu_i, Q_i) = w \, \mathcal N(x \mid a, B)$ for every
$x \in \mathbb{R}^\iota$. The index set is assumed nonempty: for the empty set the sum
$\sum_{i \in s} Q_i^{-1}$ is the zero matrix, which is not invertible when $d \ge 1$.

Source: [S. R. White, T. Kypraios and S. P. Preston, *Piecewise Approximate Bayesian Computation:
fast inference for discretely observed Markov models using a factorised posterior distribution*
(§2.1, (7)–(9))][white2015piecewise], which states it for Gaussian approximations of factor
densities whose means and covariance matrices are the sample means and sample covariance matrices
of samples; the source does not prove it, and the proof is derived here. -/
theorem prod_multivariateGaussianPDFReal {s : Finset α} (hs : s.Nonempty)
    {μ : α → EuclideanSpace ℝ ι} {Q : α → Matrix ι ι ℝ} (hQ : ∀ i ∈ s, (Q i).PosDef) :
    ∃ w > 0, ∀ x, ∏ i ∈ s, multivariateGaussianPDFReal (μ i) (Q i) x =
      w * multivariateGaussianPDFReal
        (toLp 2 ((∑ i ∈ s, (Q i)⁻¹)⁻¹ *ᵥ ∑ i ∈ s, (Q i)⁻¹ *ᵥ ofLp (μ i)))
        (∑ i ∈ s, (Q i)⁻¹)⁻¹ x := by
  have hP : (∑ i ∈ s, (1 : ℝ) • (Q i)⁻¹).PosDef := by
    simpa only [one_smul] using posDef_sum hs fun i hi => (hQ i hi).inv
  obtain ⟨w, hw, h⟩ := prod_rpow_multivariateGaussianPDFReal hQ (fun _ => 1) hP
  refine ⟨w, hw, fun x => ?_⟩
  simpa only [rpow_one, one_smul] using h x

end MetaMathlibExt
