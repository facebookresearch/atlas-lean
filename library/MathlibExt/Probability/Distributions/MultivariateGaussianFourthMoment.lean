/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import MathlibExt.Probability.BrownianQuadraticVariation
import MathlibExt.Probability.Statistics.MultivariateCLTCovarianceMatrix
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matrix fourth moment of a centered Gaussian vector

For a centered Gaussian vector `X` with covariance matrix `Λ` and a fixed real square matrix `B`,
the entrywise expectation of `X Xᵀ B X Xᵀ` is `Λ (B + Bᵀ) Λ + tr (B Λ) Λ`. This is a known identity,
formalized here; the formalization makes no claim of independence or priority.

## References

* R. Zhang, S. Frei and P. L. Bartlett, *Trained transformers learn linear models in-context*,
  Journal of Machine Learning Research 25(49) (2024), 1–55, Appendix D, p. 50, the Gaussian
  fourth-moment identity immediately preceding Lemma 31 (not read; unverified)
-/

public section

open MeasureTheory Matrix
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {Λ : Matrix ι ι ℝ} {X : Ω → EuclideanSpace ℝ ι}

-- The linear form `⟪X, t⟫` has law `N(0, tᵀ Λ t)`, whose fourth moment is `3 (tᵀ Λ t)²`.
private lemma inner_pow_four (hΛ : Λ.PosSemidef) (hX : HasLaw X (multivariateGaussian 0 Λ) P)
    (t : EuclideanSpace ℝ ι) :
    Integrable (fun ω => ⟪X ω, t⟫ ^ 4) P ∧ ∫ ω, ⟪X ω, t⟫ ^ 4 ∂P = 3 * (t ⬝ᵥ Λ *ᵥ t) ^ 2 := by
  have h := CDIS.hasLaw_inner_multivariateGaussian hΛ hX t
  have ht : 0 ≤ t ⬝ᵥ Λ *ᵥ t := by simpa using hΛ.dotProduct_mulVec_nonneg t
  constructor
  · exact h.integrable_comp (f := fun y : ℝ => y ^ 4)
      (integrable_pow_of_mem_interior_integrableExpSet (X := id)
        (by simp [integrableExpSet_id_gaussianReal]) 4)
  · exact (h.integral_comp (f := fun y : ℝ => y ^ 4) (by fun_prop)).trans
      (by rw [integral_pow_four_gaussianReal, Real.coe_toNNReal _ ht])

-- Isserlis' formula for four coordinates. The product `x y z w` is the sum, over the signs
-- `a, b, c`, of `a b c (x + a y + b z + c w)⁴ / 192`.
private lemma four_coordinates (hΛ : Λ.PosSemidef) (hX : HasLaw X (multivariateGaussian 0 Λ) P)
    (i j k l : ι) :
    Integrable (fun ω => X ω i * X ω j * X ω k * X ω l) P ∧
    ∫ ω, X ω i * X ω j * X ω k * X ω l ∂P = Λ i j * Λ k l + Λ i k * Λ j l + Λ i l * Λ j k := by
  have hs (p q : ι) : Λ p q = Λ q p := by simpa using hΛ.isHermitian.apply q p
  let S : Finset ℝ := {1, -1}
  let t (a b c : ℝ) : EuclideanSpace ℝ ι := .single i 1 + a • .single j 1 + b • .single k 1 +
    c • .single l 1
  have ht (a b c : ℝ) (ω : Ω) :
      ⟪X ω, t a b c⟫ = X ω i + a * X ω j + b * X ω k + c * X ω l := by
    simp [t, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]
  have polar (ω : Ω) : X ω i * X ω j * X ω k * X ω l =
      (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, a * b * c * ⟪X ω, t a b c⟫ ^ 4) / 192 := by
    norm_num [S, ht]
    ring
  have hi (a b c : ℝ) : Integrable (fun ω => a * b * c * ⟪X ω, t a b c⟫ ^ 4) P :=
    (inner_pow_four hΛ hX _).1.const_mul _
  simp_rw [polar]
  refine ⟨(integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    integrable_finsetSum _ fun c _ => hi a b c).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    integrable_finsetSum _ fun c _ => hi a b c]
  simp_rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => hi _ b c,
    integral_finsetSum _ fun c _ => hi _ _ c, integral_const_mul, (inner_pow_four hΛ hX _).2]
  norm_num [S, t, mulVec_add, mulVec_smul, add_dotProduct, hs j i, hs k i, hs l i, hs k j, hs l j,
    hs l k]
  ring

/-- **Matrix fourth moment of a centered Gaussian vector.** Let $I$ be a finite set, let $\Lambda$
be a real symmetric positive semidefinite $I \times I$ matrix, possibly singular, and let $X$ be a
random vector with law $\mathcal N(0, \Lambda)$. For every fixed real $I \times I$ matrix $B$, with
no symmetry assumption on $B$, all entries of the random matrix $X X^\top B X X^\top$ are
integrable, and its entrywise expectation is

$$\mathbb E[X X^\top B X X^\top] =
\Lambda (B + B^\top) \Lambda + \operatorname{tr}(B \Lambda) \Lambda.$$

Source: R. Zhang, S. Frei and P. L. Bartlett, *Trained transformers learn linear models in-context*,
Journal of Machine Learning Research 25(49) (2024), 1–55, Appendix D, p. 50, the Gaussian
fourth-moment identity immediately preceding Lemma 31 (not read; unverified). -/
theorem matrix_fourth_moment_multivariateGaussian (hΛ : Λ.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 Λ) P) (B : Matrix ι ι ℝ) :
    (∀ i j, Integrable
      (fun ω => (vecMulVec (X ω) (X ω) * B * vecMulVec (X ω) (X ω)) i j) P) ∧
    (Matrix.of fun i j => ∫ ω, (vecMulVec (X ω) (X ω) * B * vecMulVec (X ω) (X ω)) i j ∂P) =
      Λ * (B + Bᵀ) * Λ + (B * Λ).trace • Λ := by
  have entry (ω : Ω) (i j : ι) : (vecMulVec (X ω) (X ω) * B * vecMulVec (X ω) (X ω)) i j =
      ∑ k, ∑ l, B k l * (X ω i * X ω k * X ω l * X ω j) := by
    simp only [Matrix.mul_apply, vecMulVec_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hi (i j k l : ι) : Integrable (fun ω => B k l * (X ω i * X ω k * X ω l * X ω j)) P :=
    (four_coordinates hΛ hX i k l j).1.const_mul _
  simp_rw [entry]
  refine ⟨fun i j => integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    hi i j k l, ?_⟩
  ext i j
  rw [of_apply, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi i j k l]
  simp_rw [integral_finsetSum _ fun l _ => hi i j _ l, integral_const_mul,
    (four_coordinates hΛ hX _ _ _ _).2]
  simp only [mul_add, Matrix.add_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, transpose_apply, trace, diag_apply, Finset.sum_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun l k => Λ i k * B k l * Λ l j)]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;>
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  · ring
  · ring
  · rw [show Λ k l = Λ l k by simpa using hΛ.isHermitian.apply l k]
    ring

end ProbabilityTheory
