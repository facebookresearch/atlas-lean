/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Moments.Covariance

@[expose] public section

namespace WantedExt.Biology.MorrisLecarAveragingWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ProbabilityTheory Matrix Matrix.Norms.Frobenius

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The source's change of coordinates at a stable focus: the matrix
`!![-ω, M 0 0 + lam; 0, M 1 0]`, with rows `(-ω, m₁₁ + λ)` and `(0, m₂₁)`. -/
def focusBasis (M : Matrix (Fin 2) (Fin 2) ℝ) (lam ω : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![-ω, M 0 0 + lam; 0, M 1 0]

/-- The diffusion matrix `!![0, 0; 0, σ]`: noise of amplitude `σ` acting only on the second
(potassium gating) coordinate. -/
def gatingNoise (σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, σ]

/-- Positive-angle rotation, using Mathlib's conformal matrix. -/
noncomputable def rotationMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.planeConformalMatrix (Real.cos θ) (Real.sin θ)
    (by rw [Real.cos_sq_add_sin_sq]; exact one_ne_zero)

/-- The covariance `Q⁻¹ * G * Gᵀ * (Q⁻¹)ᵀ` of the diffusion after the source's change of
coordinates, where `Q = focusBasis M lam ω` and `G = gatingNoise σ`. -/
noncomputable def transformedCovariance (M : Matrix (Fin 2) (Fin 2) ℝ)
    (lam ω σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (focusBasis M lam ω)⁻¹ * gatingNoise σ * (gatingNoise σ)ᵀ *
    ((focusBasis M lam ω)⁻¹)ᵀ

/-- The averaging scale `√(trace B / 2)` (the nonnegative real square root), where
`B = transformedCovariance M lam ω σ`. -/
noncomputable def averagingScale (M : Matrix (Fin 2) (Fin 2) ℝ) (lam ω σ : ℝ) : ℝ :=
  Real.sqrt ((transformedCovariance M lam ω σ).trace / 2)

/-- Covariance kernel of the continuous Gaussian solution of `dX = M X dt + G dB`
from a deterministic initial state. -/
noncomputable def linearCovariance (M G : Matrix (Fin 2) (Fin 2) ℝ)
    (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∫ u in (0 : ℝ)..min s t,
    NormedSpace.exp ((s - u) • M) * G * Gᵀ *
      (NormedSpace.exp ((t - u) • M))ᵀ

/-- Stochastic averaging for the linearized Morris–Lecar diffusion near its stable focus. For any
sequence of stable-focus matrices with eigenvalues `-λ n ± i ω n`, positive `λ n`, `ω n`, and
gating-noise amplitudes `σ n`, assume `λ n / ω n → 0`. The eigenvalue condition is expressed by the
real trace and determinant identities. The source's `Q n = focusBasis (M n) (lam n) (ω n)` is
invertible and conjugates the drift to the damped clockwise rotation
`(Q n)⁻¹ * M n * Q n = !![-lam n, ω n; -ω n, -lam n]`. With
`B n = transformedCovariance (M n) (lam n) (ω n) (σ n)`, the scale
`τ n = averagingScale (M n) (lam n) (ω n) (σ n)` is positive and
`τ n ^ 2 = trace (B n) / 2 = -(σ n ^ 2 * M n 0 1) / (2 * ω n ^ 2 * M n 1 0)`.

The linear SDE is specified by its equivalent continuous Gaussian solution law:
`hXGaussian`, `hXMean`, and `hXCovariance` give joint Gaussianity, the matrix-exponential
mean from the scaled deterministic initial state, and the stochastic-convolution
covariance. Probability measures, almost surely continuous paths, and measurable
continuous-path random variables are explicit standard probabilistic conditions.
The limit's joint Gaussianity, mean, and coordinate cross-covariances specify the
standard two-dimensional OU law from the same arbitrary fixed `x`, including independent
coordinate noises. These conditions specify laws rather than assuming averaging.

The initial state is `X n 0 = (τ n / √(lam n)) • Q n x`, and almost surely
`U n t = (√(lam n) / τ n) • (rotationMatrix (ω n * t / lam n) * (Q n)⁻¹) (X n (t / lam n))` for
`t ∈ [0,T]`, so `U n 0 = x`. On every finite interval `[0,T]`, these paths `U n` converge in law to
this OU process in `C([0,T], Plane)`, whose compact-open topology is the uniform topology. The final
identity reconstructs the original process exactly from `U n` at slow time; replacing `U n` by its
OU limit is the distributional meaning of `X_t ≈ (τ / √λ) Q R_{-ωt} S_{λt}`, not an exact equality
with `S` or a pathwise limit.

Source: Susanne Ditlevsen and Priscilla Greenwood, "The Morris–Lecar neuron model embeds
a leaky integrate-and-fire model", Journal of Mathematical Biology 67 (2013), 239–259,
https://doi.org/10.1007/s00285-012-0552-7; preprint arXiv:1108.0073 (2011), Sections 3–4,
linear system, equations (tau2), (dUt), Theorem 1 (Baxendale–Greenwood averaging), and
equation (Xapprox), https://doi.org/10.48550/arXiv.1108.0073. -/
public theorem_wanted morris_lecar_ou_modulated_rotation
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Ω' : Type*) [MeasurableSpace Ω']
    (P' : Measure Ω') [IsProbabilityMeasure P']
    (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (lam ω σ : ℕ → ℝ)
    (hlam : ∀ n, 0 < lam n) (hω : ∀ n, 0 < ω n) (hσ : ∀ n, 0 < σ n)
    (hTrace : ∀ n, (M n).trace = -2 * lam n)
    (hDet : ∀ n, (M n).det = lam n ^ 2 + ω n ^ 2)
    (hRatio : Tendsto (fun n ↦ lam n / ω n) atTop (𝓝 0))
    (x : Plane) (X : (n : ℕ) → ℝ≥0 → Ω n → Plane)
    (hXContinuous : ∀ n, ∀ᵐ a ∂P n, Continuous (fun t ↦ X n t a))
    (hXGaussian : ∀ n, IsGaussianProcess (X n) (P n))
    (hXInitial : ∀ n, ∀ᵐ a ∂P n,
      X n 0 a = (averagingScale (M n) (lam n) (ω n) (σ n) / Real.sqrt (lam n)) •
        (focusBasis (M n) (lam n) (ω n)).toEuclideanLin x)
    (hXMean : ∀ n (t : ℝ≥0) (i : Fin 2),
      (∫ a, X n t a i ∂P n) =
        ((NormedSpace.exp ((t : ℝ) • M n)).toEuclideanLin
          ((averagingScale (M n) (lam n) (ω n) (σ n) / Real.sqrt (lam n)) •
            (focusBasis (M n) (lam n) (ω n)).toEuclideanLin x)) i)
    (hXCovariance : ∀ n (s t : ℝ≥0) (i j : Fin 2),
      cov[fun a ↦ X n s a i, fun a ↦ X n t a j; P n] =
        linearCovariance (M n) (gatingNoise (σ n)) s t i j)
    (T : ℝ) (hT : 0 ≤ T)
    (U : (n : ℕ) → Ω n → C(Set.Icc (0 : ℝ) T, Plane))
    (hUMeasurable : ∀ n, AEMeasurable (U n) (P n))
    (hU : ∀ n, ∀ᵐ a ∂P n, ∀ t : Set.Icc (0 : ℝ) T,
      U n a t = (Real.sqrt (lam n) / averagingScale (M n) (lam n) (ω n) (σ n)) •
        (rotationMatrix (ω n * (t : ℝ) / lam n) *
          (focusBasis (M n) (lam n) (ω n))⁻¹).toEuclideanLin
            (X n ((t : ℝ) / lam n).toNNReal a))
    (S : Ω' → C(Set.Icc (0 : ℝ) T, Plane))
    (hSMeasurable : AEMeasurable S P')
    (hSGaussian : IsGaussianProcess (fun t a ↦ S a t) P')
    (hSInitial : ∀ᵐ a ∂P', S a ⟨0, le_rfl, hT⟩ = x)
    (hSMean : ∀ (t : Set.Icc (0 : ℝ) T) (i : Fin 2),
      (∫ a, S a t i ∂P') = Real.exp (-(t : ℝ)) * x i)
    (hSCovariance : ∀ (s t : Set.Icc (0 : ℝ) T) (i j : Fin 2),
      cov[fun a ↦ S a s i, fun a ↦ S a t j; P'] =
        if i = j then
          (Real.exp (-|(t : ℝ) - (s : ℝ)|) - Real.exp (-((s : ℝ) + (t : ℝ)))) / 2
        else 0) :
    (∀ n, (focusBasis (M n) (lam n) (ω n)).det ≠ 0 ∧
      (focusBasis (M n) (lam n) (ω n))⁻¹ * M n * focusBasis (M n) (lam n) (ω n) =
        !![-lam n, ω n; -ω n, -lam n] ∧
      0 < averagingScale (M n) (lam n) (ω n) (σ n) ∧
      averagingScale (M n) (lam n) (ω n) (σ n) ^ 2 =
        (transformedCovariance (M n) (lam n) (ω n) (σ n)).trace / 2 ∧
      averagingScale (M n) (lam n) (ω n) (σ n) ^ 2 =
        -(σ n ^ 2 * M n 0 1) / (2 * ω n ^ 2 * M n 1 0)) ∧
    (∀ n, ∀ᵐ a ∂P n, U n a ⟨0, le_rfl, hT⟩ = x) ∧
    TendstoInDistribution U atTop S P P' ∧
    (∀ n, ∀ᵐ a ∂P n, ∀ t : Set.Icc (0 : ℝ) T,
      X n ((t : ℝ) / lam n).toNNReal a =
        (averagingScale (M n) (lam n) (ω n) (σ n) / Real.sqrt (lam n)) •
          (focusBasis (M n) (lam n) (ω n) *
            rotationMatrix (-ω n * (t : ℝ) / lam n)).toEuclideanLin (U n a t))

end WantedExt.Biology.MorrisLecarAveragingWanted
