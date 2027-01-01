/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.Analysis.Fourier.CrossSpectralDensity
public import MathlibExt.LinearAlgebra.Matrix.Factorizations.Cholesky

/-!
# Linear projections and recursive identification

The observations at each date are a vector of elements of real $L^2$. Keeping the constant
in the information spaces allows nonzero means. The index of a variable also gives the number
of contemporaneous controls preceding it in the recursive ordering.

## References

* [M. Plagborg-Møller and C. K. Wolf, *Local Projections and VARs Estimate the Same Impulse
  Responses* (§2.1, Assumptions 1–2, equations (1) and (3), Definitions 1–2 and footnotes 9
  and 11)][plagborgmoller2021local] (not read; unverified).
-/

public noncomputable section

open MeasureTheory Matrix
open scoped Matrix.Norms.Elementwise
open MathlibExt.Analysis.Fourier.CrossSpectralDensity

namespace Domains.Economics.LocalProjections

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}

/-- The constant regressor $1$ in real $L^2(μ)$. -/
@[expose]
def intercept (μ : Measure Ω) [IsProbabilityMeasure μ] : Lp ℝ 2 μ :=
  (memLp_const (1 : ℝ)).toLp (fun _ => 1)

variable (w : ℤ → Fin n → Lp ℝ 2 μ)

/-- Closed linear span of the intercept, the strict past and the first `k` entries at `t`.
In particular `k = 0` includes no contemporaneous regressors. -/
@[expose]
def information (t : ℤ) (k : ℕ) : ClosedSubmodule ℝ (Lp ℝ 2 μ) :=
  (Submodule.span ℝ (insert (intercept μ)
    {z | ∃ s i, (s < t ∨ (s = t ∧ i.val < k)) ∧ w s i = z})).closure

/-- The one-step forecast error from the entire past, coordinate by coordinate. -/
@[expose]
def innovation (t : ℤ) (i : Fin n) : Lp ℝ 2 μ :=
  w t i - (information w t 0).toSubmodule.starProjection (w t i)

/-- The residual at `i` after also controlling for all entries before `i` at the same date. -/
@[expose]
def lpInnovation (t : ℤ) (i : Fin n) : Lp ℝ 2 μ :=
  w t i - (information w t i.val).toSubmodule.starProjection (w t i)

/-- Covariances of the entries at dates `s` (rows) and `t` (columns). Compare
`MathlibExt.Probability.Statistics.LinearModel.AffineMMSE.crossCovariance` for random vectors. -/
@[expose]
def crossCovariance (s t : ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ProbabilityTheory.covariance (w s i) (w t j) μ

/-- A Wold expansion of the demeaned series in its own one-step innovations, normalized at
lag zero and with absolutely summable matrix coefficients. -/
@[expose]
def HasSummableWold : Prop :=
  ∃ D : ℕ → Matrix (Fin n) (Fin n) ℝ, D 0 = 1 ∧ (Summable fun k => ‖D k‖) ∧
    ∀ t i, HasSum (fun k : ℕ => ∑ j, D k i j • innovation w (t - k) j)
      (w t i - (∫ ω, w t i ω ∂μ) • intercept μ) (SummationFilter.conditional ℕ)

/-- The VAR lag polynomial as a formal matrix series with constant term $I$. For each $k ≥ 0$,
`A k` is the VAR matrix at lag $k+1$, so the coefficient of $L^{k+1}$ is `-A k`. -/
@[expose]
def lagPolynomial (A : ℕ → Matrix (Fin n) (Fin n) ℝ) : PowerSeries (Matrix (Fin n) (Fin n) ℝ) :=
  PowerSeries.mk (fun | 0 => 1 | k + 1 => -A k)

/-- Index of the impulse variable following `r` controls, with `q` controls after the response. -/
@[expose]
def xIndex (r q : ℕ) : Fin (r + 2 + q) := ⟨r, by omega⟩

/-- Index of the response, immediately after the impulse variable. -/
@[expose]
def yIndex (r q : ℕ) : Fin (r + 2 + q) := ⟨r + 1, by omega⟩

/-- The linear-projection setting for a series ordered as $(r_t', x_t, y_t, q_t')'$.
Both control blocks may be empty. Means are constant and covariances depend only on lag.
The remote past consists just of constants. The spectral matrix (Fourier transform of the
lag covariances, without a $1/(2π)$ factor) is invertible at every real frequency. The Wold
coefficients are absolutely summable. The VAR projection with intercept `c` converges in
lag order in $L^2$, and its lag polynomial has two-sided inverse `C` with absolutely summable
coefficients. The one-step innovation Gram matrix `innovationCov` is positive definite and the LP
innovation in $x$ has positive second moment. These projection and innovation conditions are
assumptions; there is no Gaussianity requirement.

Source: [M. Plagborg-Møller and C. K. Wolf, *Local Projections and VARs Estimate the Same
Impulse Responses* (§2.1, Assumptions 1–2, equations (1) and (3), Definitions 1–2 and
footnotes 9 and 11)][plagborgmoller2021local] (not read; unverified). -/
structure Setup (μ : Measure Ω) [IsProbabilityMeasure μ] (r q : ℕ) where
  w : ℤ → Fin (r + 2 + q) → Lp ℝ 2 μ
  mean_eq : ∀ t i, (∫ ω, w t i ω ∂μ) = ∫ ω, w 0 i ω ∂μ
  cov_eq : ∀ s t, crossCovariance w s t = crossCovariance w (s - t) 0
  remotePast : (⨅ t, (information w t 0).toSubmodule) = ℝ ∙ intercept μ
  spectrum : ∀ ω, IsUnit (crossSpectralDensityMatrix (fun k => crossCovariance w k 0) ω)
  wold : HasSummableWold w
  c : Fin (r + 2 + q) → ℝ
  A : ℕ → Matrix (Fin (r + 2 + q)) (Fin (r + 2 + q)) ℝ
  projection : ∀ t i, HasSum (fun k : ℕ => ∑ j, A k i j • w (t - (k + 1 : ℤ)) j)
    ((information w t 0).toSubmodule.starProjection (w t i) - c i • intercept μ)
    (SummationFilter.conditional ℕ)
  C : ℕ → Matrix (Fin (r + 2 + q)) (Fin (r + 2 + q)) ℝ
  left_inv : PowerSeries.mk C * lagPolynomial A = 1
  right_inv : lagPolynomial A * PowerSeries.mk C = 1
  summable : Summable fun k => ‖C k‖
  innovationCov : Matrix (Fin (r + 2 + q)) (Fin (r + 2 + q)) ℝ
  gram_eq : ∀ t, gram ℝ (innovation w t) = innovationCov
  posDef : innovationCov.PosDef
  lp_pos : ∀ t, 0 < ‖lpInnovation w t (xIndex r q)‖ ^ 2

namespace Setup

variable {r q : ℕ} (S : Setup μ r q)

/-- Lower Cholesky factor of the innovation covariance, with positive diagonal. -/
@[expose]
def cholesky : Matrix (Fin (r + 2 + q)) (Fin (r + 2 + q)) ℝ :=
  ((Matrix.cholesky_factorization S.innovationCov).1 S.posDef).exists.chooseᵀ

/-- The lower triangular factor has positive diagonal and gives $Σ_u = BB'$.
This is the lower triangular form of `Matrix.cholesky_factorization`. -/
theorem cholesky_spec : S.cholesky.IsLowerTriangular ∧ (∀ i, 0 < S.cholesky i i) ∧
    S.cholesky * S.choleskyᵀ = S.innovationCov := by
  obtain ⟨ht, hd, he⟩ :=
    ((Matrix.cholesky_factorization S.innovationCov).1 S.posDef).exists.choose_spec
  refine ⟨ht.transpose, hd, ?_⟩
  unfold cholesky
  rw [transpose_transpose]
  exact he

/-- The structural shock $η_t = B^{-1} u_t$ in recursive order. -/
@[expose]
def shock (t : ℤ) (i : Fin (r + 2 + q)) : Lp ℝ 2 μ :=
  ∑ j, S.cholesky⁻¹ i j • innovation S.w t j

/-- Projection of $y_{t+h}$ on the intercept, the strict past, $r_t$ and $x_t$. -/
@[expose]
def fitted (t : ℤ) (h : ℕ) : Lp ℝ 2 μ :=
  (information S.w t (r + 1)).toSubmodule.starProjection (S.w (t + h) (yIndex r q))

/-- The LP projection error $ξ_{h,t}$ at date `t` and horizon `h`. -/
@[expose]
def residual (t : ℤ) (h : ℕ) : Lp ℝ 2 μ :=
  S.w (t + h) (yIndex r q) - S.fitted t h

end Setup

end Domains.Economics.LocalProjections
