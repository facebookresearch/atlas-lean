/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Robustness.RandomizedSmoothing
public import MathlibExt.Probability.Distributions.GaussianDensity

/-!
# The Neyman–Pearson halfspace extremizer and tightness of the randomized-smoothing radius

For shifted isotropic Gaussians `N(x, σ² I)` and `N(x + δ, σ² I)` the likelihood ratio is a strictly
increasing function of the scalar projection on `δ`, so a halfspace perpendicular to `δ` is the
exact Neyman–Pearson extremizer. The halfspace base classifier then shows that the certified
radius `σ Φ⁻¹(p_A)` of randomized smoothing
(`Cslib.MachineLearning.Robustness.smoothedProb_lt_of_norm_lt_quantile`) cannot be enlarged.

Source: J. M. Cohen, E. Rosenfeld and J. Z. Kolter, "Certified adversarial robustness via
randomized smoothing", Proceedings of the 36th International Conference on Machine Learning
(ICML 2019), PMLR 97, 1310–1320, https://proceedings.mlr.press/v97/cohen19c.html; numbering as in
arXiv:1902.02918v2, https://arxiv.org/abs/1902.02918v2: Lemmas 3–4, Theorems 1–2 and Appendix A.
-/

@[expose] public section

namespace Cslib.MachineLearning.Robustness

open MeasureTheory ProbabilityTheory
open MetaMathlibExt (multivariateGaussianPDFReal)
open scoped RealInnerProductSpace

/-- **Neyman–Pearson halfspace optimality and tightness of the randomized-smoothing `ℓ²` radius**
(Cohen, Rosenfeld and Kolter, Lemmas 3–4 and Theorem 2). Let `ι` be a nonempty finite type, so that
`ℝ^ι` has dimension `d ≥ 1`, and let `σ > 0`. Write `Φ = cdf (gaussianReal 0 1)` and
`Φ⁻¹ = cdfQuantile (gaussianReal 0 1)` for the standard normal CDF and quantile function, and, for
`μ ∈ ℝ^ι`, `p_μ = multivariateGaussianPDFReal μ (σ² • 1)` for the density of
`N(μ, σ² I) = multivariateGaussian μ (σ² • 1)` with respect to Lebesgue measure
(`MetaMathlibExt.multivariateGaussian_eq_withDensity`).

1. *(Halfspace extremizer.)* Let `x ∈ ℝ^ι` and `δ ≠ 0`, `X ~ N(x, σ² I)`, `Y ~ N(x + δ, σ² I)`, and
   `T(z) = ⟪δ / ‖δ‖, (z - x) / σ⟫`.
   * The likelihood ratio is
     `Λ(z) = p_{x+δ}(z) / p_x(z) = exp((⟪δ, z - x⟫ - ‖δ‖² / 2) / σ²)` for every `z`, a strictly
     increasing function of `T(z)`.
   * For every `p_A ∈ (0, 1)`, the halfspace `H = {z | T(z) ≤ Φ⁻¹(p_A)}` has `P(X ∈ H) = p_A` and
     `P(Y ∈ H) = Φ(Φ⁻¹(p_A) - ‖δ‖ / σ)`.
   * Every measurable `h : ℝ^ι → [0, 1]` with `E[h(X)] ≥ p_A` has `E[h(Y)] ≥ P(Y ∈ H)`.
2. *(Exact tightness of the certified radius.)* Let `p_A ∈ (1/2, 1)`, let `x, δ ∈ ℝ^ι` with
   `‖δ‖ > σ Φ⁻¹(p_A)`, and let `a ≠ b` be classes. The halfspace classifier `f_H`, equal to `a` on
   `H = {z | ⟪δ / ‖δ‖, (z - x) / σ⟫ ≤ Φ⁻¹(p_A)}` and to `b` off it, satisfies
   `P(f_H(x + σZ) = a) = p_A` and `P(f_H(x + δ + σZ) = a) = Φ(Φ⁻¹(p_A) - ‖δ‖ / σ) < 1/2` for
   `Z ~ N(0, I)` (`smoothedProb`). So `b` is strictly more probable than `a` at `x + δ`, and the
   smoothed prediction there is not `a`.
3. *(No larger certified radius.)* Hence, for `p_A ∈ (1/2, 1)` and classes `a ≠ b`, no certified
   radius `R > σ Φ⁻¹(p_A)` holds for all measurable base classifiers `f` with
   `P(f(x + σZ) = a) ≥ p_A`: it is not the case that, for all such `f`, every `δ` with `‖δ‖ < R`
   and every class `c ≠ a`, `c` is strictly less probable than `a` at `x + δ`.

The source's companion claim for the radius `σ / 2 (Φ⁻¹(p_A) - Φ⁻¹(p_B))` with a runner-up bound
`p_B` (Theorem 2 with `p_A + p_B ≤ 1`) is not stated: its classifier assigns the region between
the two halfspaces to "other classes", each of which must have probability at most `p_B`, and that
needs enough classes, a condition the source does not state.

Source: J. M. Cohen, E. Rosenfeld and J. Z. Kolter, ICML 2019, PMLR 97, 1310–1320,
https://proceedings.mlr.press/v97/cohen19c.html; numbering as in arXiv:1902.02918v2: Lemma 3
(Neyman–Pearson), Lemma 4 (Neyman–Pearson for Gaussians with different means) and its proof, the
two-class proof sketch of Theorem 1 with the classifier (3), and Theorem 2 with its proof in
Appendix A. -/
theorem_wanted gaussian_halfspace_extremizer {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {σ : ℝ} (hσ : 0 < σ) :
    (∀ (x δ : EuclideanSpace ℝ ι), δ ≠ 0 →
      let T : EuclideanSpace ℝ ι → ℝ := fun z => ⟪‖δ‖⁻¹ • δ, σ⁻¹ • (z - x)⟫
      let pX := multivariateGaussianPDFReal x (σ ^ 2 • (1 : Matrix ι ι ℝ))
      let pY := multivariateGaussianPDFReal (x + δ) (σ ^ 2 • (1 : Matrix ι ι ℝ))
      let X := multivariateGaussian x (σ ^ 2 • (1 : Matrix ι ι ℝ))
      let Y := multivariateGaussian (x + δ) (σ ^ 2 • (1 : Matrix ι ι ℝ))
      (∀ z, pY z / pX z = Real.exp ((⟪δ, z - x⟫ - ‖δ‖ ^ 2 / 2) / σ ^ 2)) ∧
      (∃ g : ℝ → ℝ, StrictMono g ∧ ∀ z, pY z / pX z = g (T z)) ∧
      ∀ pA : ℝ, pA ∈ Set.Ioo (0 : ℝ) 1 →
        let H := {z | T z ≤ cdfQuantile (gaussianReal 0 1) pA}
        X.real H = pA ∧
        Y.real H = cdf (gaussianReal 0 1) (cdfQuantile (gaussianReal 0 1) pA - ‖δ‖ / σ) ∧
        ∀ h : EuclideanSpace ℝ ι → ℝ, Measurable h → (∀ z, 0 ≤ h z ∧ h z ≤ 1) →
          pA ≤ ∫ z, h z ∂X → Y.real H ≤ ∫ z, h z ∂Y) ∧
    (∀ {Y' : Type*} [MeasurableSpace Y'] [MeasurableSingletonClass Y'] (pA : ℝ),
      pA ∈ Set.Ioo (1 / 2 : ℝ) 1 → ∀ (x δ : EuclideanSpace ℝ ι),
      σ * cdfQuantile (gaussianReal 0 1) pA < ‖δ‖ → ∀ (a b : Y'), a ≠ b →
        let fH : EuclideanSpace ℝ ι → Y' := fun z =>
          if ⟪‖δ‖⁻¹ • δ, σ⁻¹ • (z - x)⟫ ≤ cdfQuantile (gaussianReal 0 1) pA then a else b
        smoothedProb fH σ x a = pA ∧
        smoothedProb fH σ (x + δ) a =
          cdf (gaussianReal 0 1) (cdfQuantile (gaussianReal 0 1) pA - ‖δ‖ / σ) ∧
        smoothedProb fH σ (x + δ) a < 1 / 2 ∧
        smoothedProb fH σ (x + δ) a < smoothedProb fH σ (x + δ) b) ∧
    ∀ {Y' : Type*} [MeasurableSpace Y'] [MeasurableSingletonClass Y'] (pA : ℝ),
      pA ∈ Set.Ioo (1 / 2 : ℝ) 1 → ∀ (x : EuclideanSpace ℝ ι) (a b : Y'), a ≠ b →
      ∀ R : ℝ, σ * cdfQuantile (gaussianReal 0 1) pA < R →
        ¬ ∀ f : EuclideanSpace ℝ ι → Y', Measurable f → pA ≤ smoothedProb f σ x a →
          ∀ δ : EuclideanSpace ℝ ι, ‖δ‖ < R → ∀ c, c ≠ a →
            smoothedProb f σ (x + δ) c < smoothedProb f σ (x + δ) a

end Cslib.MachineLearning.Robustness
