/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.LeastSquaresMinimizers
public import MathlibExt.Analysis.Matrix.MoorePenroseRegularization

/-!
# Minimum-norm least-squares regression

This file defines the minimum-Euclidean-norm least-squares estimator of a response vector for an
arbitrary finite real design matrix. It is the Moore–Penrose inverse of the design matrix applied to
the response. The estimator is the unique least-squares minimizer having minimum Euclidean norm and
is the limit, as the positive regularization parameter tends to zero, of both standard matrix forms
of ridge regression.

## References

* T. Hastie, A. Montanari, S. Rosset and R. J. Tibshirani, *Surprises in high-dimensional
  ridgeless least squares interpolation*, Ann. Statist. 50(2) (2022), 949–986, Section 2.2,
  Equation (6), p. 958, <https://doi.org/10.1214/21-AOS2133>.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Cslib.MachineLearning.LeastSquares

open Filter Matrix
open scoped Topology

/-- **Minimum-norm ridgeless least-squares estimator.** For a real design matrix
`X : Matrix (Fin n) (Fin p) ℝ` and responses `y : Fin n → ℝ`, this is `X⁺ y`, where `X⁺` is the
Moore–Penrose inverse. For `n, p ≥ 1`, it is the source's estimator

`argmin {‖b‖₂ : b minimizes ‖y - X b‖₂²}`.

The definition also covers a zero-dimensional row or parameter space, where the same formula is
well-defined.

Source: Hastie, Montanari, Rosset and Tibshirani (2022), Section 2.2, Equation (6), p. 958. -/
def minimumNormEstimator {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    Fin p → ℝ :=
  X.moorePenrose *ᵥ y

private theorem minimumNormEstimator_normal {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) :
    Xᵀ *ᵥ (X *ᵥ minimumNormEstimator X y) = Xᵀ *ᵥ y := by
  obtain ⟨hABA, _, hAB, _⟩ := X.isMoorePenroseInverse_moorePenrose
  have hG : Xᵀ * X * X.moorePenrose = Xᵀ := by
    calc
      Xᵀ * X * X.moorePenrose = Xᵀ * (X * X.moorePenrose)ᵀ := by
        rw [hAB, Matrix.mul_assoc]
      _ = (X * X.moorePenrose * X)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = Xᵀ := by rw [hABA]
  rw [minimumNormEstimator, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hG]

private theorem minimumNormEstimator_orthogonal {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) {v : Fin p → ℝ} (hv : X *ᵥ v = 0) :
    inner ℝ (WithLp.toLp 2 (minimumNormEstimator X y) : EuclideanSpace ℝ (Fin p))
      (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin p)) = 0 := by
  obtain ⟨_, hBAB, _, hBA⟩ := X.isMoorePenroseInverse_moorePenrose
  have hproj : (X.moorePenrose * X) *ᵥ minimumNormEstimator X y =
      minimumNormEstimator X y := by
    rw [minimumNormEstimator, Matrix.mulVec_mulVec, hBAB]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change v ⬝ᵥ minimumNormEstimator X y = 0
  rw [dotProduct_comm, ← hproj, Cslib.MachineLearning.LeastSquares.mulVec_dotProduct_eq, hBA,
    ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, dotProduct_zero]

private theorem norm_minimumNormEstimator_le_of_mem {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {b : Fin p → ℝ}
    (hb : b ∈ rssMinimizers X y) :
    ‖(WithLp.toLp 2 (minimumNormEstimator X y) : EuclideanSpace ℝ (Fin p))‖ ≤
      ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin p))‖ := by
  let bhat := minimumNormEstimator X y
  let v := b - bhat
  have hfit : X *ᵥ b = X *ᵥ bhat :=
    (mem_rssMinimizers_iff_fit_eq (minimumNormEstimator_normal X y) b).mp hb
  have hv : X *ᵥ v = 0 := by
    change X *ᵥ (b - bhat) = 0
    rw [Matrix.mulVec_sub, hfit, sub_self]
  have horth := minimumNormEstimator_orthogonal X y hv
  have hbdecomp : (WithLp.toLp 2 b : EuclideanSpace ℝ (Fin p)) =
      (WithLp.toLp 2 bhat : EuclideanSpace ℝ (Fin p)) +
        (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin p)) := by
    ext i
    simp [v, bhat]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [← hbdecomp] at hpyth
  nlinarith [sq_nonneg ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin p))‖,
    norm_nonneg (WithLp.toLp 2 bhat : EuclideanSpace ℝ (Fin p)),
    norm_nonneg (WithLp.toLp 2 b : EuclideanSpace ℝ (Fin p))]

/-- **Minimum-norm characterization of ridgeless least squares.** The Moore–Penrose estimator
`X⁺ y` minimizes residual sum of squares, has no greater Euclidean norm than any other least-squares
minimizer, and is the unique coefficient vector with both properties.

For `n, p ≥ 1`, this is the source's identity
`X⁺ y = argmin {‖b‖₂ : b minimizes ‖y - X b‖₂²}`. The hypotheses `_hn` and `_hp` record
that stated parameter range; their proof terms do not enter the formula.

Source: Hastie, Montanari, Rosset and Tibshirani (2022), Section 2.2, Equation (6), p. 958. -/
theorem minimumNormEstimator_spec {n p : ℕ} (_hn : 0 < n) (_hp : 0 < p)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    let bhat := minimumNormEstimator X y
    (bhat ∈ rssMinimizers X y ∧
      ∀ b ∈ rssMinimizers X y,
        ‖(WithLp.toLp 2 bhat : EuclideanSpace ℝ (Fin p))‖ ≤
          ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin p))‖) ∧
      ∀ b, b ∈ rssMinimizers X y →
        (∀ c ∈ rssMinimizers X y,
          ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin p))‖ ≤
            ‖(WithLp.toLp 2 c : EuclideanSpace ℝ (Fin p))‖) →
        b = bhat := by
  dsimp only
  have hmin : minimumNormEstimator X y ∈ rssMinimizers X y :=
    rss_le_of_normal (minimumNormEstimator_normal X y)
  refine ⟨⟨hmin, fun b hb => norm_minimumNormEstimator_le_of_mem X y hb⟩, ?_⟩
  intro b hb hbnorm
  let bhat := minimumNormEstimator X y
  let v := b - bhat
  have hfit : X *ᵥ b = X *ᵥ bhat :=
    (mem_rssMinimizers_iff_fit_eq (minimumNormEstimator_normal X y) b).mp hb
  have hv : X *ᵥ v = 0 := by
    change X *ᵥ (b - bhat) = 0
    rw [Matrix.mulVec_sub, hfit, sub_self]
  have horth := minimumNormEstimator_orthogonal X y hv
  have hbdecomp : (WithLp.toLp 2 b : EuclideanSpace ℝ (Fin p)) =
      (WithLp.toLp 2 bhat : EuclideanSpace ℝ (Fin p)) +
        (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin p)) := by
    ext i
    simp [v, bhat]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [← hbdecomp] at hpyth
  have hle := hbnorm bhat hmin
  have hvnorm : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin p))‖ = 0 := by
    nlinarith [norm_nonneg (WithLp.toLp 2 bhat : EuclideanSpace ℝ (Fin p)),
      norm_nonneg (WithLp.toLp 2 b : EuclideanSpace ℝ (Fin p)),
      norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin p))]
  have hvzero : v = 0 := by
    exact (WithLp.toLp_injective 2) (norm_eq_zero.mp hvnorm)
  change b - bhat = 0 at hvzero
  exact sub_eq_zero.mp hvzero

/-- **Ridgeless limits of ridge regression.** As `ε` tends to zero through positive values, both the
ridge estimate `(Xᵀ X + ε I)⁻¹ Xᵀ y` and `Xᵀ (X Xᵀ + ε I)⁻¹ y` converge to the minimum-norm
estimator `X⁺ y`. Each identity matrix has the size of the Gram matrix to which it is added.

For `n, p ≥ 1`, these are the two limits stated on the planned page. The hypotheses `_hn` and
`_hp` record that stated parameter range; their proof terms do not enter the formulas.

Source: Hastie, Montanari, Rosset and Tibshirani (2022), the zero-ridge limit in Section 1,
p. 950; the minimum-norm estimator and ridge objective in Section 2.2, Equations (6)–(7), p. 958;
and the second displayed ridge form in Section 7.2, Equation (53), p. 978. Their ridge objective
uses `n * ε`; for `n ≥ 1`, this positive reparameterization has the same limit at zero as the
page's parameter `ε`. -/
theorem tendsto_ridgeFormulas_minimumNormEstimator {n p : ℕ} (_hn : 0 < n) (_hp : 0 < p)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    Tendsto (fun ε : ℝ => ridgeEstimate X y ε) (𝓝[>] 0)
      (𝓝 (minimumNormEstimator X y)) ∧
    Tendsto (fun ε : ℝ => (Xᵀ * (X * Xᵀ + ε • 1)⁻¹) *ᵥ y) (𝓝[>] 0)
      (𝓝 (minimumNormEstimator X y)) := by
  have hcont : Continuous (fun A : Matrix (Fin p) (Fin n) ℝ => A *ᵥ y) :=
    continuous_id.matrix_mulVec continuous_const
  have h := And.imp (hcont.continuousAt.tendsto.comp ·) (hcont.continuousAt.tendsto.comp ·)
    X.tendsto_regularized_gram_inverses_moorePenrose
  refine ⟨h.1.congr fun ε => ?_, h.2⟩
  simp [ridgeEstimate, Matrix.mulVec_mulVec]

end Cslib.MachineLearning.LeastSquares
