/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Signal and noise correlations in the two-photon state-space model

The forward model of two-photon calcium imaging of Rupasinghe et al. (2021): for `N` neurons,
`T` frames and `L` independent repeated trials of a fixed stimulus sequence `s_t ∈ ℝ^M`, the
fluorescence is `y = A z + w` with `A ∈ ℝ^{N×N}` and `w` i.i.d. `N(0, Σw)`, the calcium
follows `z_t = α z_{t-1} + n_t` with `0 ≤ α < 1`, and the spikes `n ∈ {0,1}^N` are Bernoulli
with logistic rates driven by latent covariates `x ~ N(μx, Σx)` and receptive-field kernels
`d_j ∈ ℝ^M`. The signal and noise correlation matrices are the normalizations of the signal
covariance `Σs = Dᵀ cov(s, s) D` and of the noise covariance `Σx`.

## References

* A. Rupasinghe, N. Francis, J. Liu, Z. Bowen, P. O. Kanold, B. Babadi, "Direct extraction of
  signal and noise correlations from two-photon calcium imaging of ensemble neuronal
  activity", eLife 10 (2021) e68046, Results ("Signal and noise correlations") and Methods
  ("Proposed forward model"), https://doi.org/10.7554/eLife.68046.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.TwoPhotonCorrelations

open MeasureTheory ProbabilityTheory Matrix Finset

/-- **Empirical mean.** The mean `(1/T) ∑_t u_t` of `T` frames of vectors in `ℝ^d`, taken to
be `0` when `T = 0`. -/
noncomputable def empiricalMean {T d : ℕ} (u : Fin T → (Fin d → ℝ)) : Fin d → ℝ :=
  fun j => (∑ t, u t j) / T

/-- **Empirical covariance.** The `d × e` matrix
`cov(u, v) = (1/T) ∑_t (u_t - ū) (v_t - v̄)ᵀ` over `T` frames, with divisor `T` (Rupasinghe
et al. 2021, Results, after Eq. (1)), taken to be `0` when `T = 0`. -/
noncomputable def empiricalCov {T d e : ℕ} (u : Fin T → (Fin d → ℝ))
    (v : Fin T → (Fin e → ℝ)) : Matrix (Fin d) (Fin e) ℝ :=
  Matrix.of fun i j =>
    (∑ t, (u t i - empiricalMean u i) * (v t j - empiricalMean v j)) / T

/-- **Signal covariance.** The matrix `Σs = Dᵀ cov(s, s) D` for a stimulus sequence `s` over
`T` frames and a kernel matrix `D = [d_1, …, d_N]`. -/
noncomputable def signalCov {T M N : ℕ} (s : Fin T → (Fin M → ℝ))
    (D : Matrix (Fin M) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Dᵀ * empiricalCov s s * D

/-- **Correlation normalization.** For a square matrix `Σ`, the matrix
`S_ij = Σ_ij / √(Σ_ii Σ_jj)`, taken with `x / 0 = 0` and `√x = 0` for `x ≤ 0`. -/
noncomputable def correlationOf {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => C i j / Real.sqrt (C i i * C j j)

/-- **Two-photon forward model** (Rupasinghe et al. 2021, Methods). Frames are indexed by
`Fin T`, trials by `Fin L`, neurons by `Fin N` and stimulus dimensions by `Fin M`. The stimulus
`s` is a fixed sequence and `D = [d_1, …, d_N]` holds the receptive-field kernels as columns.
The fluorescence `y_{t,l} = A z_{t,l} + w_{t,l}` has observation matrix `A ∈ ℝ^{N×N}`; the
calcium `z` is indexed by `Fin (T + 1)`, with `z 0` the initial frame, and satisfies
`z_{t,l} = α z_{t-1,l} + n_{t,l}` with `0 ≤ α < 1`. The spikes take values in `{0, 1}`, and
conditionally on the latent covariates `x_{t,l}` the mean spike of neuron `j` is the logistic
rate `σ(x^{(j)}_{t,l} + d_jᵀ s_t)`. The noise `w_{t,l}` is `N(0, Σw)`, independent over frames
and trials; the covariates `x_{t,l}` are `N(μx, Σx)`, with `Σw` and `Σx` positive
semidefinite; and the per-trial bundles of covariates, noise, spikes, fluorescence and
calcium are independent across trials. -/
structure TwoPhotonForwardModel (N T L M : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] where
  /-- Stimulus sequence `s_t ∈ ℝ^M`. -/
  s : Fin T → (Fin M → ℝ)
  /-- Kernel matrix `D = [d_1, …, d_N]`; column `j` is the kernel `d_j` of neuron `j`. -/
  D : Matrix (Fin M) (Fin N) ℝ
  /-- Fluorescence observation matrix, `A ∈ ℝ^{N×N}`. -/
  A : Matrix (Fin N) (Fin N) ℝ
  /-- Calcium decay factor. -/
  α : ℝ
  /-- `0 ≤ α < 1`. -/
  hα : 0 ≤ α ∧ α < 1
  /-- Observation-noise covariance. -/
  SigW : Matrix (Fin N) (Fin N) ℝ
  /-- Latent (noise) covariance. -/
  SigX : Matrix (Fin N) (Fin N) ℝ
  /-- Latent mean. -/
  μx : EuclideanSpace ℝ (Fin N)
  /-- `Σw` is positive semidefinite. -/
  hw_psd : SigW.PosSemidef
  /-- `Σx` is positive semidefinite. -/
  hx_psd : SigX.PosSemidef
  /-- Fluorescence traces over frames and trials. -/
  y : Fin T → Fin L → Ω → (Fin N → ℝ)
  /-- Calcium concentrations (`z 0` is the initial frame). -/
  z : Fin (T + 1) → Fin L → Ω → (Fin N → ℝ)
  /-- Spike indicators, valued in `{0, 1}`. -/
  n : Fin T → Fin L → Ω → (Fin N → ℝ)
  /-- Latent trial-dependent covariates. -/
  x : Fin T → Fin L → Ω → (Fin N → ℝ)
  /-- Observation noise. -/
  w : Fin T → Fin L → Ω → (Fin N → ℝ)
  /-- `y_{t,l} = A z_{t,l} + w_{t,l}`. -/
  fluor : ∀ (t : Fin T) (l : Fin L) (ω : Ω), y t l ω = A *ᵥ z t.succ l ω + w t l ω
  /-- `z_{t,l} = α z_{t-1,l} + n_{t,l}`. -/
  calcium : ∀ (t : Fin T) (l : Fin L) (ω : Ω),
    z t.succ l ω = α • z t.castSucc l ω + n t l ω
  /-- Spikes take values in `{0, 1}`. -/
  spikes_binary : ∀ (t : Fin T) (l : Fin L) (ω : Ω) (j : Fin N),
    n t l ω j = 0 ∨ n t l ω j = 1
  /-- Conditionally on the latent input `x_{t,l}`, the mean spike of neuron `j` is the
  logistic rate at `x^{(j)}_{t,l} + d_jᵀ s_t`; for binary spikes this is
  `n^{(j)}_{t,l} ~ Bernoulli(λ^{(j)}_{t,l})`. -/
  spike_mean : ∀ (t : Fin T) (l : Fin L) (j : Fin N),
    condExp (MeasurableSpace.comap (fun ω => x t l ω) inferInstance) μ
      (fun ω => n t l ω j) =ᵐ[μ]
      fun ω => Real.sigmoid (x t l ω j + ((fun i => D i j) ⬝ᵥ s t))
  /-- `w_{t,l} ~ N(0, Σw)` for each frame and trial. -/
  noise_law : ∀ (i : Fin T × Fin L),
    HasLaw (fun ω => (EuclideanSpace.equiv (Fin N) ℝ).symm (w i.1 i.2 ω))
      (multivariateGaussian 0 SigW) μ
  /-- The `w_{t,l}` are independent over frames and trials. -/
  noise_indep : iIndepFun
    (fun i : Fin T × Fin L =>
      fun ω => (EuclideanSpace.equiv (Fin N) ℝ).symm (w i.1 i.2 ω)) μ
  /-- `x_{t,l} ~ N(μx, Σx)` for each frame and trial. -/
  latent_law : ∀ (t : Fin T) (l : Fin L),
    HasLaw (fun ω => (EuclideanSpace.equiv (Fin N) ℝ).symm (x t l ω))
      (multivariateGaussian μx SigX) μ
  /-- The per-trial bundles of latent covariates, noise, spikes, fluorescence and calcium
  are independent across trials. -/
  trial_indep : iIndepFun (fun l : Fin L => fun ω : Ω =>
    (fun t => x t l ω, fun t => w t l ω, fun t => n t l ω,
      fun t => y t l ω, fun t => z t l ω)) μ

/-- **Signal and noise correlations in the two-photon state-space model** (Rupasinghe et al.
2021, Results and Methods). For a forward model `F`, the pair `(S, N)` of the signal
correlation matrix `S = correlationOf (signalCov F.s F.D)` and the noise correlation matrix
`N = correlationOf F.SigX`, that is `S_ij = (Σs)_ij / √((Σs)_ii (Σs)_jj)` with
`Σs = Dᵀ cov(s, s) D`, and `N_ij = (Σx)_ij / √((Σx)_ii (Σx)_jj)`. When the diagonal entries
of `Σs` and `Σx` are positive, these are the source's normalizations. -/
noncomputable def signalNoiseCorrelations {N T L M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (F : TwoPhotonForwardModel N T L M Ω μ) :
    Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ :=
  (correlationOf (signalCov F.s F.D), correlationOf F.SigX)

end Domains.Biology.Neuroscience.TwoPhotonCorrelations
