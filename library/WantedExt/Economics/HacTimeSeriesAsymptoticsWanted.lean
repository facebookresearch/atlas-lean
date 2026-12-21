/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# HAC covariance estimation, unit-root asymptotics and GARCH stationarity

The Newey–West theorem, the Dickey–Fuller and Phillips unit-root limit theorem, and the
Engle–Bollerslev–Nelson–Bougerol–Picard stationarity and moment theorem for GARCH processes.
-/

set_option autoImplicit false

namespace WantedExt.Economics.HacTimeSeriesAsymptoticsWanted

open MeasureTheory ProbabilityTheory Filter Matrix

noncomputable section

-- The sample autocovariance `(1/n) ∑_{t=0}^{n-j-1} g (t + j) g tᵀ` of observations
-- `g 0, …, g (n - 1)` at lag `j`.
private def sampleAutocov {k : ℕ} (n j : ℕ) (g : ℕ → Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (1 / (n : ℝ)) • ∑ t ∈ Finset.range (n - j), Matrix.vecMulVec (g (t + j)) (g t)

-- The Bartlett-kernel (Newey–West) estimator with lag truncation `m`,
-- `Ω̂_0 + ∑_{j=1}^m (1 - j/(m+1)) (Ω̂_j + Ω̂_jᵀ)`.
private def neweyWest {k : ℕ} (n m : ℕ) (g : ℕ → Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  sampleAutocov n 0 g + ∑ j ∈ Finset.range m, (1 - ((j : ℝ) + 1) / ((m : ℝ) + 1)) •
    (sampleAutocov n (j + 1) g + (sampleAutocov n (j + 1) g)ᵀ)

-- The past σ-algebra `σ(X s : s ≤ t)`.
@[instance_reducible]
private def pastSigma {Ω E : Type*} [mE : MeasurableSpace E] (X : ℕ → Ω → E) (t : ℕ) :
    MeasurableSpace Ω :=
  ⨆ s, ⨆ (_ : s ≤ t), MeasurableSpace.comap (X s) mE

-- The future σ-algebra `σ(X s : s ≥ t)`.
@[instance_reducible]
private def futureSigma {Ω E : Type*} [mE : MeasurableSpace E] (X : ℕ → Ω → E) (t : ℕ) :
    MeasurableSpace Ω :=
  ⨆ s, ⨆ (_ : t ≤ s), MeasurableSpace.comap (X s) mE

-- `α` bounds the strong-mixing coefficients of `X`:
-- `|P(A ∩ B) - P(A)P(B)| ≤ α m` for `A ∈ σ(X s : s ≤ t)` and `B ∈ σ(X s : s ≥ t + m)`.
private def IsAlphaMixingBound {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (X : ℕ → Ω → E) (α : ℕ → ℝ) : Prop :=
  ∀ (t m : ℕ) (A B : Set Ω), @MeasurableSet Ω (pastSigma X t) A →
    @MeasurableSet Ω (futureSigma X (t + m)) B →
    |(P (A ∩ B)).toReal - (P A).toReal * (P B).toReal| ≤ α m

-- `φ` bounds the uniform-mixing coefficients of `X`:
-- `|P(A ∩ B) - P(A)P(B)| ≤ φ m * P(A)` for `A ∈ σ(X s : s ≤ t)` and `B ∈ σ(X s : s ≥ t + m)`.
private def IsPhiMixingBound {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (X : ℕ → Ω → E) (φ : ℕ → ℝ) : Prop :=
  ∀ (t m : ℕ) (A B : Set Ω), @MeasurableSet Ω (pastSigma X t) A →
    @MeasurableSet Ω (futureSigma X (t + m)) B →
    |(P (A ∩ B)).toReal - (P A).toReal * (P B).toReal| ≤ φ m * (P A).toReal

-- Mixing coefficients of size `-a`: `c m ≤ C * m ^ (-λ)` for all `m ≥ 1`, for some `λ > a`
-- and some constant `C`.
private def HasMixingSize (c : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ lam : ℝ, a < lam ∧ ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → c m ≤ C * (m : ℝ) ^ (-lam)

-- `sup_t E‖h (z t) θ0‖ ^ q < ∞`, with each moment finite.
private def MomentBound {Ω Z : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k p : ℕ}
    (z : ℕ → Ω → Z) (h : Z → (Fin p → ℝ) → Fin k → ℝ) (θ0 : Fin p → ℝ) (q : ℝ) : Prop :=
  ∃ C : ℝ, ∀ t, Integrable (fun ω => ‖h (z t ω) θ0‖ ^ q) P ∧
    ∫ ω, ‖h (z t ω) θ0‖ ^ q ∂P ≤ C

-- Convergence in probability: `P(|X n - c| ≥ ε) → 0` for every `ε > 0`.
private def TendstoInProbability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ε ≤ |X n ω - c|}) atTop (nhds 0)

-- Convergence in distribution of measurable `X n` to `μ`: `E f(X n) → ∫ f dμ` for every
-- bounded continuous `f`.
private def ConvergesInDistribution {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [MeasurableSpace E] (P : Measure Ω) (X : ℕ → Ω → E) (μ : Measure E) : Prop :=
  (∀ n, Measurable (X n)) ∧ ∀ f : BoundedContinuousFunction E ℝ,
    Tendsto (fun n => ∫ ω, f (X n ω) ∂P) atTop (nhds (∫ x, f x ∂μ))

-- `μ = N(0, V)` for positive semidefinite `V`: every linear form `x ↦ t ⬝ᵥ x` has law
-- `N(0, t ⬝ᵥ V t)`.
private def IsCenteredGaussian {ι : Type*} [Fintype ι] (μ : Measure (ι → ℝ))
    (V : Matrix ι ι ℝ) : Prop :=
  V.PosSemidef ∧ ∀ t : ι → ℝ, μ.map (fun x => t ⬝ᵥ x) = gaussianReal 0 (t ⬝ᵥ (V *ᵥ t)).toNNReal

/-- **Newey–West HAC covariance matrix estimator consistency theorem.** Newey and West (1987,
Theorems 1 and 2; not read; unverified) state that the Bartlett-weighted autocovariance estimator of
a long-run covariance matrix is positive semidefinite in every sample, and that under mixing and
moment conditions, with estimated parameters and a lag truncation that grows suitably slowly with
the sample size, it is consistent.

The statement to prove here: let
$(\Omega, \mathcal{F}, \mathbb{P})$ be a probability space, $Z$ a measurable space,
$z_0, z_1, \dots$ random elements of $Z$, $h : Z \times \mathbb{R}^p \to \mathbb{R}^k$ a moment
function, $\theta_0 \in \mathbb{R}^p$, $\hat\theta_1, \hat\theta_2, \dots$ random vectors in
$\mathbb{R}^p$, $\Gamma_0, \Gamma_1, \dots$ and $S$ real $k \times k$ matrices, and
$m : \mathbb{N} \to \mathbb{N}$ a lag truncation. For vectors $g_0, g_1, \dots$ in
$\mathbb{R}^k$, a sample size $n$ and a lag $j$, the sample autocovariance is
$\hat\Omega_j = \frac{1}{n} \sum_{t=0}^{n-j-1} g_{t+j}\, g_t^\top$, and the Bartlett
(Newey–West) estimator with lag truncation $M \ge 0$ is
$\hat S_{n,M} = \hat\Omega_0 + \sum_{j=1}^{M} \bigl(1 - \frac{j}{M+1}\bigr)
(\hat\Omega_j + \hat\Omega_j^\top)$. A sequence $(\alpha_m)$ bounds the strong-mixing
coefficients of $(z_t)$ when
$\lvert \mathbb{P}(A \cap B) - \mathbb{P}(A)\mathbb{P}(B) \rvert \le \alpha_m$ for all $t, m$,
every $A \in \sigma(z_s : s \le t)$ and every $B \in \sigma(z_s : s \ge t + m)$; a sequence
$(\phi_m)$ bounds its uniform-mixing coefficients when the same difference is at most
$\phi_m\, \mathbb{P}(A)$. A sequence $(c_m)$ is of size $-a$ when there are $\lambda > a$ and a
constant $C$ with $c_m \le C m^{-\lambda}$ for every $m \ge 1$. Write
$h_t = h(z_t, \theta_0)$ and $\hat h_t = h(z_t, \hat\theta_n)$.

Then (1) for every $n$, every $M \ge 0$ and all vectors $g_0, g_1, \dots$, the matrix
$\hat S_{n,M}$ is symmetric positive semidefinite.

(2) Suppose that every $z_t$ is measurable, $h$ is jointly measurable and every
$\hat\theta_n$ is measurable; that $\mathbb{E}[h_t] = 0$ for every $t$; that
$\mathbb{E}[h_{t,a}\, h_{t-j,b}] = \Gamma_j(a, b)$ for all $j \le t$ and all coordinates
$a, b$; that $\sum_{j \ge 1} (\Gamma_j + \Gamma_j^\top)$ converges entrywise to
$S - \Gamma_0$; that either for some $r > 1$ the strong-mixing coefficients of $(z_t)$ are
bounded by a sequence of size $-2r/(r-1)$, or for some $r \ge 1$ its uniform-mixing
coefficients are bounded by a sequence of size $-2r/(2r-1)$, and in either case every
$\lVert h_t \rVert^{4r}$ is integrable with $\sup_t \mathbb{E}\lVert h_t \rVert^{4r} < \infty$;
that $\hat\theta_n - \theta_0 = O_p(n^{-1/2})$, that is, for every $\varepsilon > 0$ there is
$M$ with $\mathbb{P}(\sqrt{n}\, \lVert \hat\theta_n - \theta_0 \rVert > M) \le \varepsilon$ for
all large $n$; that there are an open neighborhood $N$ of $\theta_0$ and a function
$D : Z \to \mathbb{R}$ such that for every $x \in Z$ the map $\theta \mapsto h(x, \theta)$ is
differentiable at every point of $N$ with derivative continuous on $N$ and of operator norm at
most $D(x)$ there, and every $D(z_t)^2$ is integrable with
$\sup_t \mathbb{E}[D(z_t)^2] < \infty$; and that $m(n) \to \infty$ and
$m(n) / n^{1/4} \to 0$. Then every entry of $\hat S_{n, m(n)}$ computed from
$\hat h_0, \dots, \hat h_{n-1}$ converges in probability to the corresponding entry of $S$.

Source: Whitney K. Newey and Kenneth D. West, *A Simple, Positive Semi-Definite,
Heteroskedasticity and Autocorrelation Consistent Covariance Matrix*, Econometrica
55(3):703–708, 1987, https://doi.org/10.2307/1913610, Theorem 1 (item 1) and Theorem 2
(item 2) (not read; unverified). -/
public theorem_wanted newey_west_hac_consistency_psd {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] (P : Measure Ω) [IsProbabilityMeasure P] {k p : ℕ} (z : ℕ → Ω → Z)
    (h : Z → (Fin p → ℝ) → Fin k → ℝ) (θ0 : Fin p → ℝ) (θh : ℕ → Ω → Fin p → ℝ)
    (Γ : ℕ → Matrix (Fin k) (Fin k) ℝ) (S : Matrix (Fin k) (Fin k) ℝ) (m : ℕ → ℕ) :
    (∀ (n M : ℕ) (g : ℕ → Fin k → ℝ), (neweyWest n M g).PosSemidef) ∧
    ((∀ t, Measurable (z t)) → Measurable (Function.uncurry h) → (∀ n, Measurable (θh n)) →
      (∀ t a, ∫ ω, h (z t ω) θ0 a ∂P = 0) →
      (∀ j t a b, j ≤ t → ∫ ω, h (z t ω) θ0 a * h (z (t - j) ω) θ0 b ∂P = Γ j a b) →
      (∀ a b, HasSum (fun j => Γ (j + 1) a b + Γ (j + 1) b a) (S a b - Γ 0 a b)) →
      ((∃ r : ℝ, 1 < r ∧ (∃ α, IsAlphaMixingBound P z α ∧ HasMixingSize α (2 * r / (r - 1)))
          ∧ MomentBound P z h θ0 (4 * r)) ∨
        (∃ r : ℝ, 1 ≤ r ∧
          (∃ φ, IsPhiMixingBound P z φ ∧ HasMixingSize φ (2 * r / (2 * r - 1))) ∧
          MomentBound P z h θ0 (4 * r))) →
      (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
        P {ω | M < Real.sqrt (n : ℝ) * ‖θh n ω - θ0‖} ≤ ENNReal.ofReal ε) →
      (∃ N : Set (Fin p → ℝ), IsOpen N ∧ θ0 ∈ N ∧
        (∀ x, ∀ θ ∈ N, DifferentiableAt ℝ (h x) θ) ∧
        (∀ x, ContinuousOn (fun θ => fderiv ℝ (h x) θ) N) ∧
        ∃ D : Z → ℝ, (∀ x, ∀ θ ∈ N, ‖fderiv ℝ (h x) θ‖ ≤ D x) ∧
          ∃ C : ℝ, ∀ t, Integrable (fun ω => D (z t ω) ^ 2) P ∧
            ∫ ω, D (z t ω) ^ 2 ∂P ≤ C) →
      Tendsto m atTop atTop →
      Tendsto (fun n => (m n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 4)) atTop (nhds 0) →
      ∀ a b, TendstoInProbability P
        (fun n ω => neweyWest n (m n) (fun t => h (z t ω) (θh n ω)) a b) (S a b))

-- `W` is a standard Brownian motion on `[0, 1]`: measurable coordinates, continuous paths on
-- `[0, 1]`, and centered Gaussian finite-dimensional laws with covariance `min r s`.
private def IsStandardBrownianMotion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℝ → Ω → ℝ) : Prop :=
  (∀ r, Measurable (W r)) ∧ (∀ ω, ContinuousOn (fun r => W r ω) (Set.Icc 0 1)) ∧
    ∀ (m : ℕ) (τ : Fin m → ℝ), (∀ i, τ i ∈ Set.Icc (0 : ℝ) 1) →
      IsCenteredGaussian (P.map (fun ω i => W (τ i) ω)) (Matrix.of fun i j => min (τ i) (τ j))

-- The unit-root level `y t = ∑_{s=1}^t u s`, so `y t = y (t - 1) + u t` and `y 0 = 0`.
private def level (u : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.range t, u (s + 1)

-- `∑_{t=1}^n y (t - 1) ^ 2`.
private def sumSqLag (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, level u t ^ 2

-- `∑_{t=1}^n y (t - 1) * u t`.
private def crossLag (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, level u t * u (t + 1)

-- The least-squares estimator `ρ̂ = ∑ y (t - 1) y t / ∑ y (t - 1) ^ 2`.
private def rhoHat (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ t ∈ Finset.range n, level u t * level u (t + 1)) / sumSqLag u n

-- The least-squares residual `û (t + 1) = y (t + 1) - ρ̂ y t`.
private def resid (u : ℕ → ℝ) (n t : ℕ) : ℝ :=
  level u (t + 1) - rhoHat u n * level u t

-- The residual variance `s² = (1/n) ∑_{t=1}^n û t ^ 2`.
private def residVar (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, resid u n t ^ 2

-- The Bartlett-weighted residual variance with `l` lags,
-- `(1/n) ∑_{t=1}^n û t ^ 2 + (2/n) ∑_{τ=1}^l (1 - τ/(l+1)) ∑_{t=τ+1}^n û t û (t - τ)`.
private def bartlettResidVar (u : ℕ → ℝ) (n l : ℕ) : ℝ :=
  residVar u n + (2 / (n : ℝ)) * ∑ τ ∈ Finset.range l, (1 - ((τ : ℝ) + 1) / ((l : ℝ) + 1)) *
    ∑ t ∈ Finset.range (n - (τ + 1)), resid u n (t + (τ + 1)) * resid u n t

-- The `t`-statistic `(ρ̂ - 1) (∑ y (t - 1) ^ 2)^(1/2) / s` for `ρ = 1`.
private def tStat (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (rhoHat u n - 1) * Real.sqrt (sumSqLag u n) / Real.sqrt (residVar u n)

-- The Phillips corrected statistic `n(ρ̂ - 1) - (s2 - su2) / (2 n⁻² ∑ y (t - 1) ^ 2)`.
private def phillipsZAlpha (u : ℕ → ℝ) (n : ℕ) (s2 su2 : ℝ) : ℝ :=
  n * (rhoHat u n - 1) - (s2 - su2) / (2 * (sumSqLag u n / (n : ℝ) ^ 2))

-- The partial-sum process `r ↦ n^(-1/2) y ⌊n r⌋`.
private def partialSumProcess (u : ℕ → ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  level u ⌊(n : ℝ) * r⌋₊ / Real.sqrt n

-- `∫_0^1 x(r)² dr`.
private def integralSqUnit (x : ℝ → ℝ) : ℝ :=
  integral (volume.restrict (Set.Icc (0 : ℝ) 1)) fun r => x r ^ 2

-- The statistics `(n⁻² ∑ y (t - 1) ^ 2, n⁻¹ ∑ y (t - 1) u t, n(ρ̂ - 1), t_ρ̂)`.
private def unitRootStats (u : ℕ → ℝ) (n : ℕ) : Fin 4 → ℝ :=
  ![sumSqLag u n / (n : ℝ) ^ 2, crossLag u n / n, n * (rhoHat u n - 1), tStat u n]

-- The Phillips limits of `unitRootStats` for a path `x` of the Brownian motion.
private def unitRootLimits (σsq σusq : ℝ) (x : ℝ → ℝ) : Fin 4 → ℝ :=
  ![σsq * integralSqUnit x, (σsq * x 1 ^ 2 - σusq) / 2,
    (x 1 ^ 2 - σusq / σsq) / (2 * integralSqUnit x),
    (σsq * x 1 ^ 2 - σusq) /
      (2 * Real.sqrt σsq * Real.sqrt σusq * Real.sqrt (integralSqUnit x))]

-- The Dickey–Fuller limits `((x 1 ^ 2 - 1) / 2 / ∫ x², (x 1 ^ 2 - 1) / 2 / (∫ x²)^(1/2))`.
private def dickeyFullerLimits (x : ℝ → ℝ) : Fin 2 → ℝ :=
  ![(x 1 ^ 2 - 1) / 2 / integralSqUnit x, (x 1 ^ 2 - 1) / 2 / Real.sqrt (integralSqUnit x)]

/-- **Dickey–Fuller and Phillips unit-root functional limit theorem.** Dickey and Fuller (1979,
Theorem 1; not read; unverified) state the limit laws of the least-squares estimator and its
$t$-statistic in a first-order autoregression with a unit root and independent identically
distributed errors, and Phillips (1987, Theorem 3.1 and Sections 4 and 5; not read; unverified)
states that for weakly dependent, heterogeneously distributed errors these statistics converge in
distribution to functionals of a Brownian motion that involve two variance parameters, that these
parameters can be estimated consistently, and that a corrected statistic has the Dickey–Fuller
limit.

The statement to prove here: let
$(\Omega, \mathcal{F}, \mathbb{P})$ be a probability space carrying real innovations
$u_0, u_1, u_2, \dots$, and let $(\Omega_2, \mathcal{F}_2, Q)$ be a measure space carrying a
standard Brownian motion $W$ on $[0,1]$: every $W(r)$ is measurable, every path is continuous
on $[0,1]$, and for all $r_1, \dots, r_m \in [0,1]$ the vector $(W(r_1), \dots, W(r_m))$ is
centered Gaussian with covariance $\min(r_i, r_j)$, a centered Gaussian law with covariance
$V$ being a law under which every linear form $t^\top x$ is $\mathcal{N}(0, t^\top V t)$.
Let $\beta, \sigma^2, \sigma_u^2 \in \mathbb{R}$ and let $(\alpha_m)$ be a real sequence.
Define the unit-root levels $y_0 = 0$ and $y_t = y_{t-1} + u_t$, the least-squares estimator
$\hat\rho = \sum_{t=1}^{n} y_{t-1} y_t / \sum_{t=1}^{n} y_{t-1}^2$, the residuals
$\hat u_t = y_t - \hat\rho\, y_{t-1}$, the residual variance
$s^2 = \frac{1}{n} \sum_{t=1}^{n} \hat u_t^2$, the $t$-statistic
$t_{\hat\rho} = (\hat\rho - 1) \bigl(\sum_{t=1}^{n} y_{t-1}^2\bigr)^{1/2} / s$, the
partial-sum process $X_n(r) = n^{-1/2} y_{\lfloor n r \rfloor}$ for $r \in [0,1]$, the
Bartlett-weighted variance with $l$ lags
$s^2_{nl} = \frac{1}{n} \sum_{t=1}^{n} \hat u_t^2 + \frac{2}{n} \sum_{\tau=1}^{l}
\bigl(1 - \frac{\tau}{l+1}\bigr) \sum_{t=\tau+1}^{n} \hat u_t \hat u_{t-\tau}$, and, for
estimators $\hat\sigma^2, \hat\sigma_u^2$, the corrected statistic
$Z_\alpha = n(\hat\rho - 1) - (\hat\sigma^2 - \hat\sigma_u^2) / \bigl(2 n^{-2}
\sum_{t=1}^{n} y_{t-1}^2\bigr)$. Write $T_n = \bigl(n^{-2} \sum_{t=1}^{n} y_{t-1}^2,\
n^{-1} \sum_{t=1}^{n} y_{t-1} u_t,\ n(\hat\rho - 1),\ t_{\hat\rho}\bigr)$ for the vector of
statistics and $\Lambda = \bigl(\sigma^2 \int_0^1 W^2,\ \frac{1}{2}(\sigma^2 W(1)^2 -
\sigma_u^2),\ \frac{W(1)^2 - \sigma_u^2/\sigma^2}{2 \int_0^1 W^2},\ \frac{\sigma^2 W(1)^2 -
\sigma_u^2}{2 \sigma \sigma_u (\int_0^1 W^2)^{1/2}}\bigr)$ for its Phillips limit, where
$\int_0^1 W^2 = \int_0^1 W(r)^2\, dr$, and
$\Lambda_{DF} = \bigl(\frac{(W(1)^2 - 1)/2}{\int_0^1 W^2},\
\frac{(W(1)^2 - 1)/2}{(\int_0^1 W^2)^{1/2}}\bigr)$ for the Dickey–Fuller limits.
Convergence in distribution of measurable random vectors means convergence of the
expectations of every bounded continuous function, and convergence in probability to a
constant $c$ means $\mathbb{P}(\lvert X_n - c \rvert \ge \varepsilon) \to 0$ for every
$\varepsilon > 0$.

Assume that every $u_t$ is measurable and integrable with $\mathbb{E}[u_t] = 0$; that
$\beta > 2$ and every $\lvert u_t \rvert^{\beta}$ is integrable with
$\sup_t \mathbb{E}\lvert u_t \rvert^{\beta} < \infty$; that $\sigma^2 > 0$ and
$n^{-1} \mathbb{E}[y_n^2] \to \sigma^2$; that $\sigma_u^2 > 0$ and
$n^{-1} \sum_{t=1}^{n} \mathbb{E}[u_t^2] \to \sigma_u^2$; and that
$\lvert \mathbb{P}(A \cap B) - \mathbb{P}(A)\mathbb{P}(B) \rvert \le \alpha_m$ for all $t, m$,
every $A \in \sigma(u_s : s \le t)$ and every $B \in \sigma(u_s : s \ge t + m)$, with
$\sum_{m} \alpha_m^{1 - 2/\beta} < \infty$. Then, as $n \to \infty$:
(1) for all $r_1, \dots, r_m \in [0,1]$, the vector $(X_n(r_1), \dots, X_n(r_m), T_n)$
converges in distribution to $(\sigma W(r_1), \dots, \sigma W(r_m), \Lambda)$; this gives the
finite-dimensional part of the functional limit $X_n \Rightarrow \sigma W$ jointly with the
limits of the sample moments, of $n(\hat\rho - 1)$ and of $t_{\hat\rho}$;
(2) for all $\varepsilon, \eta > 0$ there is $\delta > 0$ such that for all large $n$, the
probability that $\lvert X_n(r) - X_n(s) \rvert > \varepsilon$ for some
$r, s \in [0,1]$ with $\lvert r - s \rvert < \delta$ is at most $\eta$, the asymptotic
equicontinuity that completes the functional limit theorem;
(3) $s^2 \to \sigma_u^2$ in probability;
(4) if moreover $u_1, u_2, \dots$ are independent and identically distributed, then
$\sigma_u^2 = \sigma^2$ and $(n(\hat\rho - 1), t_{\hat\rho})$ converges in distribution to
$\Lambda_{DF}$;
(5) for all measurable estimators $\hat\sigma^2 \to \sigma^2$ and
$\hat\sigma_u^2 \to \sigma_u^2$ in probability, $(T_n, Z_\alpha)$ converges in distribution to
$\bigl(\Lambda, \frac{(W(1)^2 - 1)/2}{\int_0^1 W^2}\bigr)$;
(6) if moreover every $\lvert u_t \rvert^{2\beta}$ is integrable with
$\sup_t \mathbb{E}\lvert u_t \rvert^{2\beta} < \infty$, then for every lag sequence
$l(n) \to \infty$ with $l(n)/n^{1/4} \to 0$, $s^2_{n\,l(n)} \to \sigma^2$ in probability, so
$\hat\sigma^2 = s^2_{n\,l(n)}$ and $\hat\sigma_u^2 = s^2$ are admissible in (5).

Sources: David A. Dickey and Wayne A. Fuller, *Distribution of the Estimators for
Autoregressive Time Series with a Unit Root*, Journal of the American Statistical
Association 74(366a):427–431, 1979, https://doi.org/10.1080/01621459.1979.10482531,
Theorem 1 (item 4) (not read; unverified). P. C. B. Phillips, *Time Series Regression with a
Unit Root*, Econometrica 55(2):277–301, 1987, https://doi.org/10.2307/1913237,
Assumption 2.1 and Section 3, Theorem 3.1 (items 1 to 3), Section 4 (items 3 and 6) and
Section 5 (item 5) (not read; unverified). -/
public theorem_wanted dickey_fuller_phillips_unit_root_limits {Ω Ω2 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω2] (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure Ω2) (W : ℝ → Ω2 → ℝ) (u : ℕ → Ω → ℝ) (β σsq σusq : ℝ) (α : ℕ → ℝ) :
    IsStandardBrownianMotion Q W →
    (∀ t, Measurable (u t)) → (∀ t, Integrable (u t) P ∧ ∫ ω, u t ω ∂P = 0) → 2 < β →
    (∃ C : ℝ, ∀ t, Integrable (fun ω => |u t ω| ^ β) P ∧ ∫ ω, |u t ω| ^ β ∂P ≤ C) →
    0 < σsq →
    Tendsto (fun n : ℕ => (∫ ω, level (fun s => u s ω) n ^ 2 ∂P) / n) atTop (nhds σsq) →
    0 < σusq →
    Tendsto (fun n : ℕ => (∑ t ∈ Finset.range n, ∫ ω, u (t + 1) ω ^ 2 ∂P) / n) atTop
      (nhds σusq) →
    IsAlphaMixingBound P u α → Summable (fun m => α m ^ (1 - 2 / β)) →
    (∀ (m : ℕ) (τ : Fin m → ℝ), (∀ i, τ i ∈ Set.Icc (0 : ℝ) 1) →
      ConvergesInDistribution P
        (fun n ω => Sum.elim (fun i => partialSumProcess (fun s => u s ω) n (τ i))
          (unitRootStats (fun s => u s ω) n))
        (Q.map fun ω => Sum.elim (fun i => Real.sqrt σsq * W (τ i) ω)
          (unitRootLimits σsq σusq (fun r => W r ω)))) ∧
    (∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      P {ω | ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ Set.Icc (0 : ℝ) 1, |r - s| < δ ∧
        ε < |partialSumProcess (fun i => u i ω) n r -
          partialSumProcess (fun i => u i ω) n s|} ≤ ENNReal.ofReal η) ∧
    TendstoInProbability P (fun n ω => residVar (fun s => u s ω) n) σusq ∧
    ((iIndepFun (fun t => u (t + 1)) P ∧ ∀ t, P.map (u (t + 1)) = P.map (u 1)) →
      σusq = σsq ∧ ConvergesInDistribution P
        (fun n ω => ![n * (rhoHat (fun s => u s ω) n - 1), tStat (fun s => u s ω) n])
        (Q.map fun ω => dickeyFullerLimits (fun r => W r ω))) ∧
    (∀ s2 su2 : ℕ → Ω → ℝ, (∀ n, Measurable (s2 n)) → (∀ n, Measurable (su2 n)) →
      TendstoInProbability P s2 σsq → TendstoInProbability P su2 σusq →
      ConvergesInDistribution P
        (fun n ω => Sum.elim (unitRootStats (fun s => u s ω) n)
          ![phillipsZAlpha (fun s => u s ω) n (s2 n ω) (su2 n ω)])
        (Q.map fun ω => Sum.elim (unitRootLimits σsq σusq (fun r => W r ω))
          ![dickeyFullerLimits (fun r => W r ω) 0])) ∧
    ((∃ C : ℝ, ∀ t, Integrable (fun ω => |u t ω| ^ (2 * β)) P ∧
        ∫ ω, |u t ω| ^ (2 * β) ∂P ≤ C) →
      ∀ l : ℕ → ℕ, Tendsto l atTop atTop →
        Tendsto (fun n => (l n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 4)) atTop (nhds 0) →
        TendstoInProbability P (fun n ω => bartlettResidVar (fun s => u s ω) n (l n)) σsq)

-- The past σ-algebra `σ(z s : s ≤ t)` of an integer-indexed sequence.
@[instance_reducible]
private def pastSigmaZ {Ω : Type*} (z : ℤ → Ω → ℝ) (t : ℤ) : MeasurableSpace Ω :=
  ⨆ s, ⨆ (_ : s ≤ t), MeasurableSpace.comap (z s) inferInstance

-- `z` is i.i.d. with `E z = 0` and `E z² = 1`.
private def IsIidInnovation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (z : ℤ → Ω → ℝ) :
    Prop :=
  (∀ t, Measurable (z t)) ∧ iIndepFun z P ∧ (∀ t, P.map (z t) = P.map (z 0)) ∧
    Integrable (z 0) P ∧ Integrable (fun ω => z 0 ω ^ 2) P ∧ ∫ ω, z 0 ω ∂P = 0 ∧
    ∫ ω, z 0 ω ^ 2 ∂P = 1

-- `(ε, s2)` solves the GARCH(p,q) equations almost surely: `s2 t ≥ 0`,
-- `ε t = sqrt (s2 t) * z t`, and
-- `s2 t = w + ∑_{i=1}^q a i ε (t - i) ^ 2 + ∑_{j=1}^p b j s2 (t - j)`.
private def IsGarchSolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p q : ℕ} (w : ℝ)
    (a : Fin q → ℝ) (b : Fin p → ℝ) (z ε s2 : ℤ → Ω → ℝ) : Prop :=
  ∀ᶠ ω in ae P, ∀ t : ℤ, 0 ≤ s2 t ω ∧ ε t ω = Real.sqrt (s2 t ω) * z t ω ∧
    s2 t ω = w + ∑ i : Fin q, a i * ε (t - ((i.val + 1 : ℕ) : ℤ)) ω ^ 2 +
      ∑ j : Fin p, b j * s2 (t - ((j.val + 1 : ℕ) : ℤ)) ω

-- The solution is nonanticipative: `ε t` is `σ(z s : s ≤ t)`-measurable and `s2 t` is
-- `σ(z s : s ≤ t - 1)`-measurable.
private def IsNonanticipative {Ω : Type*} (z ε s2 : ℤ → Ω → ℝ) : Prop :=
  ∀ t, @Measurable Ω ℝ (pastSigmaZ z t) _ (ε t) ∧
    @Measurable Ω ℝ (pastSigmaZ z (t - 1)) _ (s2 t)

-- Covariance stationarity: finite second moments, constant mean, and `E ε t ε (t + h)`
-- independent of `t`.
private def IsCovStationary {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : ℤ → Ω → ℝ) :
    Prop :=
  (∀ t, Integrable (ε t) P ∧ Integrable (fun ω => ε t ω ^ 2) P) ∧
    (∀ t s, ∫ ω, ε t ω ∂P = ∫ ω, ε s ω ∂P) ∧
    ∀ t s h : ℤ, ∫ ω, ε t ω * ε (t + h) ω ∂P = ∫ ω, ε s ω * ε (s + h) ω ∂P

-- Strict stationarity: the path law is invariant under the shift `t ↦ t + 1`.
private def IsStrictlyStationary {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ε : ℤ → Ω → ℝ) : Prop :=
  ∀ S : Set (ℤ → ℝ), MeasurableSet S →
    P {ω | (fun t => ε (t + 1) ω) ∈ S} = P {ω | (fun t => ε t ω) ∈ S}

-- Ergodicity: every shift-invariant measurable set of paths has probability `0` or `1`.
private def IsErgodicProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ε : ℤ → Ω → ℝ) : Prop :=
  ∀ S : Set (ℤ → ℝ), MeasurableSet S → (∀ x : ℤ → ℝ, (fun t => x (t + 1)) ∈ S ↔ x ∈ S) →
    P {ω | (fun t => ε t ω) ∈ S} = 0 ∨ P {ω | (fun t => ε t ω) ∈ S} = 1

-- Martingale difference: `ε t` is integrable and `∫_A ε t = 0` for `A ∈ σ(z s : s ≤ t - 1)`.
private def IsMartingaleDifference {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (z ε : ℤ → Ω → ℝ) : Prop :=
  ∀ t, Integrable (ε t) P ∧
    ∀ A : Set Ω, @MeasurableSet Ω (pastSigmaZ z (t - 1)) A → integral (P.restrict A) (ε t) = 0

-- `μ(a1, b1, m) = ∑_{j=0}^m C(m,j) c_j a1^j b1^(m-j)` with `c_j = ∏_{i=1}^j (2i - 1)`.
private def garchMomentIndex (a1 b1 : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
    (∏ i ∈ Finset.range j, (2 * (i : ℝ) + 1)) * a1 ^ j * b1 ^ (m - j)

-- The kurtosis `E X⁴ / (E X²)²`.
private def kurtosis {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) : ℝ :=
  (∫ ω, X ω ^ 4 ∂P) / (∫ ω, X ω ^ 2 ∂P) ^ 2

/-- **Engle ARCH and Bollerslev GARCH stationarity and moment existence theorem.** Engle (1982,
Theorem 1 and Section 2) and Bollerslev (1986, Theorems 1 and 2; both not read; unverified) state
that an ARCH or GARCH process with nonnegative coefficients is covariance stationary exactly when
the sum of its coefficients is less than one, with the resulting unconditional variance and zero
autocovariances, and give conditions for the existence of its even moments and its kurtosis under
normal innovations; Nelson (1990, Theorem 2) and Bougerol and Picard (1992, Theorem 1.3; both not
read; unverified) state conditions for strict stationarity and ergodicity.

The statement to prove here: let
$(\Omega, \mathcal{F}, \mathbb{P})$ be a probability space and let $(z_t)_{t \in \mathbb{Z}}$
be measurable, independent and identically distributed real innovations, integrable with
$z_0^2$ integrable, $\mathbb{E}[z_t] = 0$ and $\mathbb{E}[z_t^2] = 1$. For $p, q \ge 0$,
$\omega \in \mathbb{R}$, $\alpha_1, \dots, \alpha_q$ and $\beta_1, \dots, \beta_p$, a pair of
real processes $(\varepsilon_t, \sigma_t^2)_{t \in \mathbb{Z}}$ solves the
$\mathrm{GARCH}(p,q)$ equations when almost surely, for every $t$, $\sigma_t^2 \ge 0$,
$\varepsilon_t = \sigma_t z_t$ and
$\sigma_t^2 = \omega + \sum_{i=1}^{q} \alpha_i \varepsilon_{t-i}^2 +
\sum_{j=1}^{p} \beta_j \sigma_{t-j}^2$ (the case $p = 0$ is $\mathrm{ARCH}(q)$). The
solution is nonanticipative when every $\varepsilon_t$ is $\sigma(z_s : s \le t)$-measurable
and every $\sigma_t^2$ is $\sigma(z_s : s \le t - 1)$-measurable. A process is covariance
stationary when every $\varepsilon_t$ and $\varepsilon_t^2$ is integrable, the mean is
constant and $\mathbb{E}[\varepsilon_t \varepsilon_{t+h}]$ does not depend on $t$; it is
strictly stationary when the law of its path is invariant under the time shift; it is ergodic
when every shift-invariant measurable set of paths has probability $0$ or $1$; and it is a
martingale difference sequence when every $\varepsilon_t$ is integrable with
$\int_A \varepsilon_t \, d\mathbb{P} = 0$ for every $A \in \sigma(z_s : s \le t - 1)$. Write
$A(1) = \sum_{i=1}^{q} \alpha_i$, $B(1) = \sum_{j=1}^{p} \beta_j$, $c_j = \prod_{i=1}^{j}
(2i - 1)$, $\mu(\alpha_1, \beta_1, m) = \sum_{j=0}^{m} \binom{m}{j} c_j\, \alpha_1^{j}
\beta_1^{m-j}$, and $\kappa(X) = \mathbb{E}[X^4] / (\mathbb{E}[X^2])^2$ for the kurtosis.

Then:
(1) for all $p, q$, $\omega > 0$, $\alpha_i \ge 0$ and $\beta_j \ge 0$, a nonanticipative,
covariance-stationary solution of the $\mathrm{GARCH}(p,q)$ equations exists if and only if
$A(1) + B(1) < 1$;
(2) in that case, every nonanticipative, covariance-stationary solution
$(\varepsilon_t, \sigma_t^2)$ is strictly stationary, ergodic and a martingale difference
sequence, with $\mathbb{E}[\varepsilon_t] = 0$,
$\mathbb{E}[\varepsilon_t^2] = \omega / (1 - A(1) - B(1))$ for every $t$ and
$\mathbb{E}[\varepsilon_t \varepsilon_s] = 0$ for $t \ne s$, and every other
nonanticipative, covariance-stationary solution agrees with it almost surely at every $t$;
(3) if moreover every $z_t$ is standard normal, then for all $\omega > 0$,
$\alpha_1 \ge 0$, $\beta_1 \ge 0$ and every strictly stationary nonanticipative
$\mathrm{GARCH}(1,1)$ solution, for every $m \ge 1$ every $\varepsilon_t^{2m}$ is
integrable if and only if $\mu(\alpha_1, \beta_1, m) < 1$;
(4) $\mu(\alpha_1, \beta_1, 2) = \beta_1^2 + 2\alpha_1\beta_1 + 3\alpha_1^2$ for all real
$\alpha_1, \beta_1$;
(5) if every $z_t$ is standard normal, then for all $\omega > 0$, $\alpha_1 \ge 0$ and every
strictly stationary nonanticipative $\mathrm{ARCH}(1)$ solution, for every $m \ge 1$ every
$\varepsilon_t^{2m}$ is integrable if and only if $\alpha_1^m \prod_{j=1}^{m} (2j - 1) < 1$,
and if $3\alpha_1^2 < 1$ then for every $t$,
$\kappa(\varepsilon_t) = 3(1 - \alpha_1^2)/(1 - 3\alpha_1^2)$, $\kappa(\varepsilon_t) \ge 3$,
and $\kappa(\varepsilon_t) = 3$ if and only if $\alpha_1 = 0$.

Sources: Robert F. Engle, *Autoregressive Conditional Heteroscedasticity with Estimates of the
Variance of United Kingdom Inflation*, Econometrica 50(4):987–1007, 1982,
https://doi.org/10.2307/1912773, Theorem 1 and the fourth-moment formula of Section 2
(item 5) (not read; unverified). Tim Bollerslev, *Generalized autoregressive conditional
heteroskedasticity*, Journal of Econometrics 31(3):307–327, 1986,
https://doi.org/10.1016/0304-4076(86)90063-1, Theorem 1 (items 1 and 2), Theorem 2 (item 3)
and the fourth-moment condition after Theorem 2 (item 4) (not read; unverified).
Daniel B. Nelson, *Stationarity and Persistence in the GARCH(1,1) Model*, Econometric Theory
6(3):318–334, 1990, https://doi.org/10.1017/s0266466600005296, Theorem 2 (strict
stationarity and ergodicity for $\mathrm{GARCH}(1,1)$) (not read; unverified).
Philippe Bougerol and Nico Picard, *Stationarity of GARCH processes and of some nonnegative
time series*, Journal of Econometrics 52(1–2):115–127, 1992,
https://doi.org/10.1016/0304-4076(92)90067-2, Theorem 1.3 (strict stationarity and ergodicity
for $\mathrm{GARCH}(p,q)$) (not read; unverified). -/
public theorem_wanted engle_bollerslev_garch_stationarity_moments {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (z : ℤ → Ω → ℝ) :
    IsIidInnovation P z →
    (∀ (p q : ℕ) (w : ℝ) (a : Fin q → ℝ) (b : Fin p → ℝ), 0 < w → (∀ i, 0 ≤ a i) →
      (∀ j, 0 ≤ b j) →
      ((∃ ε s2 : ℤ → Ω → ℝ, IsGarchSolution P w a b z ε s2 ∧ IsNonanticipative z ε s2 ∧
          IsCovStationary P ε) ↔ ∑ i, a i + ∑ j, b j < 1) ∧
      (∑ i, a i + ∑ j, b j < 1 → ∀ ε s2 : ℤ → Ω → ℝ, IsGarchSolution P w a b z ε s2 →
        IsNonanticipative z ε s2 → IsCovStationary P ε →
        IsStrictlyStationary P ε ∧ IsErgodicProcess P ε ∧ IsMartingaleDifference P z ε ∧
        (∀ t, ∫ ω, ε t ω ∂P = 0 ∧
          ∫ ω, ε t ω ^ 2 ∂P = w / (1 - (∑ i, a i + ∑ j, b j))) ∧
        (∀ t s, t ≠ s → ∫ ω, ε t ω * ε s ω ∂P = 0) ∧
        ∀ e2 v2 : ℤ → Ω → ℝ, IsGarchSolution P w a b z e2 v2 →
          IsNonanticipative z e2 v2 → IsCovStationary P e2 →
          ∀ᶠ ω in ae P, ∀ t, e2 t ω = ε t ω ∧ v2 t ω = s2 t ω)) ∧
    ((∀ t, P.map (z t) = gaussianReal 0 1) →
      ∀ w a1 b1 : ℝ, 0 < w → 0 ≤ a1 → 0 ≤ b1 → ∀ ε s2 : ℤ → Ω → ℝ,
        IsGarchSolution P w ![a1] ![b1] z ε s2 → IsNonanticipative z ε s2 →
        IsStrictlyStationary P ε → ∀ m : ℕ, 1 ≤ m →
          ((∀ t, Integrable (fun ω => ε t ω ^ (2 * m)) P) ↔ garchMomentIndex a1 b1 m < 1)) ∧
    (∀ a1 b1 : ℝ, garchMomentIndex a1 b1 2 = b1 ^ 2 + 2 * a1 * b1 + 3 * a1 ^ 2) ∧
    ((∀ t, P.map (z t) = gaussianReal 0 1) →
      ∀ w a1 : ℝ, 0 < w → 0 ≤ a1 → ∀ ε s2 : ℤ → Ω → ℝ,
        IsGarchSolution P w ![a1] (![] : Fin 0 → ℝ) z ε s2 → IsNonanticipative z ε s2 →
        IsStrictlyStationary P ε →
        (∀ m : ℕ, 1 ≤ m → ((∀ t, Integrable (fun ω => ε t ω ^ (2 * m)) P) ↔
          a1 ^ m * ∏ j ∈ Finset.range m, (2 * (j : ℝ) + 1) < 1)) ∧
        (3 * a1 ^ 2 < 1 → ∀ t, kurtosis P (ε t) = 3 * (1 - a1 ^ 2) / (1 - 3 * a1 ^ 2) ∧
          3 ≤ kurtosis P (ε t) ∧ (kurtosis P (ε t) = 3 ↔ a1 = 0)))

end

end WantedExt.Economics.HacTimeSeriesAsymptoticsWanted
