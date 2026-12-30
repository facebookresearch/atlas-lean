/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Physics.JosephFormCovariance
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Algebra.Module.FiniteDimension
import MathlibExt.Probability.Distributions.PoissonKernel

/-!
# The Poisson Kalman filter: unbiasedness and the optimal gain

A hidden state $x_k \in \mathbb R^n$ evolves by $x_k = F x_{k-1} + b_k + w_{k-1}$, with known
matrices $F$ and $B$, known forcing $b_k$ and dynamical noise $w_k$ of mean zero, and counts
$y_k \in \mathbb N^p$ are observed, each component Poisson with rate $(B x_k)_j$ given the state.
A filter forecasts $\hat x_k^- = F \hat x_{k-1}^+ + b_k$ and assimilates
$\hat x_k^+ = \hat x_k^- + K_k (y_k - B \hat x_k^-)$ with gain matrices $K_k$.

The Poisson observation noise $z - \lambda$ of a count $z$ that is Poisson with rate $\lambda$
given some information is uncorrelated with every function of that information. Hence a filter
started with the mean of the initial state is unbiased for every choice of gains. When the counts
are Poisson given the whole history, the posterior error covariance at a step is the Joseph form of
the Gaussian Kalman filter and, when $B P B^{\mathsf T} + R$ is invertible, with $P$ and $R$ the
covariance matrices of the forecast error and of the count noise, the Kalman gain is stationary for
it and, for an unbiased forecast, minimizes the mean squared error. If moreover distinct counts are
conditionally independent, the count noise has covariance $\operatorname{diag}(B\,\mathbb E x_k)$.

## Main results

* `integral_mul_count_sub_rate`: the Poisson observation noise is uncorrelated with the
  conditioning information.
* `poissonFilter_unbiased`: a filter started with the mean of the initial state is unbiased for
  every choice of gains.
* `poissonKalman_gain`: the Joseph form, stationarity and minimality of the Kalman gain.
* `poissonNoise_covariance`: conditionally independent count noise has covariance
  $\operatorname{diag}(B\,\mathbb E x)$.

## References

* [Donald Ebeigbe, Tyrus Berry, Steven J. Schiff and Timothy Sauer, *Poisson Kalman filter for
  disease surveillance* (Lemma 2.1, Theorems 2.2 and 2.3 (Section 2), Theorems A.1 and A.2
  (Appendix A))][ebeigbe2020poisson] (not read; unverified)
-/

public section

namespace Domains.Biology.Epidemiology.PoissonKalmanFilter

open MeasureTheory ProbabilityTheory Matrix Cslib.MachineLearning.Sequence.KalmanFilter
open scoped NNReal

/-- Integrals of functions of a random element and of a quantity whose conditional law given it
is known. -/
private theorem integral_comp_of_condDistrib {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β} (hX : Measurable X)
    (hY : Measurable Y) {κ : α → Measure β} (hcond : condDistrib Y X μ =ᵐ[μ.map X] κ)
    {ψ : α × β → ℝ} (hψ : Measurable ψ) (hint : Integrable (fun ω => ψ (X ω, Y ω)) μ) :
    ∫ ω, ψ (X ω, Y ω) ∂μ = ∫ a, ∫ b, ψ (a, b) ∂(κ a) ∂(μ.map X) := by
  have hXY : Measurable fun ω => (X ω, Y ω) := hX.prodMk hY
  have hint' : Integrable ψ (μ.map fun ω => (X ω, Y ω)) :=
    (integrable_map_measure hψ.aestronglyMeasurable hXY.aemeasurable).2 hint
  rw [← compProd_map_condDistrib hX.aemeasurable hY.aemeasurable] at hint'
  calc ∫ ω, ψ (X ω, Y ω) ∂μ = ∫ q, ψ q ∂(μ.map fun ω => (X ω, Y ω)) :=
        (integral_map hXY.aemeasurable hψ.aestronglyMeasurable).symm
    _ = ∫ q, ψ q ∂((μ.map X) ⊗ₘ condDistrib Y X μ) := by
        rw [compProd_map_condDistrib hX.aemeasurable hY.aemeasurable]
    _ = ∫ a, ∫ b, ψ (a, b) ∂(condDistrib Y X μ a) ∂(μ.map X) := Measure.integral_compProd hint'
    _ = ∫ a, ∫ b, ψ (a, b) ∂(κ a) ∂(μ.map X) := by
        refine integral_congr_ae ?_
        filter_upwards [hcond] with a ha
        rw [ha]

/-- **Poisson observation noise is uncorrelated with its conditioning information.** Let $X$
be a random element and $z$ a count whose conditional law given $X$ is the Poisson law with rate
$\lambda(X)$, for a measurable rate function $\lambda \ge 0$. Then for every measurable real
function $\varphi$ with $\varphi(X)\,(z - \lambda(X))$ integrable,

$$\mathbb E\bigl[\varphi(X)\,(z - \lambda(X))\bigr] = 0 .$$

With $X = \lambda$ and $\varphi(\lambda) = \lambda - \mathbb E \lambda$ this is
$\mathbb E[(\lambda - \mathbb E \lambda)(z - \lambda)] = 0$.

Conditioning on a random element of which the rate is a function, rather than on the rate itself,
is introduced here.

Source: Derived here from the repository page
[Optimal linear filter for Poisson case counts](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/metapopulation-and-mobility-models/spatial-spread-and-epidemic-data/poisson-kalman-filter-for-disease-surveillance/optimal-linear-filter-for-poisson-case-counts.md),
which credits [Donald Ebeigbe, Tyrus Berry, Steven J. Schiff and Timothy Sauer, *Poisson Kalman
filter for disease surveillance* (Lemma 2.1, Theorems 2.2 and 2.3 (Section 2), Theorems A.1 and A.2
(Appendix A))][ebeigbe2020poisson] (not read; unverified). -/
theorem integral_mul_count_sub_rate {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} {z : Ω → ℕ} (hX : Measurable X)
    (hz : Measurable z) {lam : α → ℝ≥0} (hlam : Measurable lam)
    (hcond : condDistrib z X μ =ᵐ[μ.map X] fun a => poissonMeasure (lam a)) {φ : α → ℝ}
    (hφ : Measurable φ) (hint : Integrable (fun ω => φ (X ω) * ((z ω : ℝ) - lam (X ω))) μ) :
    ∫ ω, φ (X ω) * ((z ω : ℝ) - lam (X ω)) ∂μ = 0 := by
  have hψ : Measurable fun q : α × ℕ => φ q.1 * ((q.2 : ℝ) - lam q.1) :=
    (hφ.comp measurable_fst).mul ((measurable_from_nat.comp measurable_snd).sub
      (measurable_coe_nnreal_real.comp (hlam.comp measurable_fst)))
  rw [integral_comp_of_condDistrib hX hz hcond hψ hint]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)).trans (integral_zero _ _)
  simp only
  rw [integral_const_mul, integral_sub (integrable_natCast_poissonMeasure _) (integrable_const _),
    integral_natCast_poissonMeasure, integral_const]
  simp

/-- The mean of a coordinate of a matrix image of a random vector. -/
private theorem integral_toEuclideanLin_apply {Ω m n : Type*} [MeasurableSpace Ω] [Fintype n]
    [DecidableEq n] {μ : Measure Ω} (A : Matrix m n ℝ) {U : Ω → EuclideanSpace ℝ n}
    (hU : ∀ l, Integrable (fun ω => U ω l) μ) (i : m) :
    Integrable (fun ω => toEuclideanLin A (U ω) i) μ ∧
      ∫ ω, toEuclideanLin A (U ω) i ∂μ = ∑ l, A i l * ∫ ω, U ω l ∂μ := by
  have h : ∀ ω, toEuclideanLin A (U ω) i = ∑ l, A i l * U ω l := fun ω => by
    simp [Matrix.mulVec, dotProduct]
  simp_rw [h]
  refine ⟨integrable_finsetSum _ fun l _ => (hU l).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun l _ => (hU l).const_mul _]
  simp only [integral_const_mul]

/-- **Unbiasedness of the Poisson Kalman filter.** Let $F$ be a real $n \times n$ matrix, $B$ a
real $p \times n$ matrix and $b_1, b_2, \dots$ vectors in $\mathbb R^n$, and let the states $x_k$
in $\mathbb R^n$ follow $x_{k+1} = F x_k + b_{k+1} + w_k$, where $x_0$ has integrable coordinates
and the dynamical noise $w_k$ has integrable coordinates of mean zero. Let the counts
$y_k \in \mathbb N^p$ have integrable components and, for each component $j$, conditional law given
$x_k$ the Poisson law with rate $(B x_k)_j \ge 0$. For arbitrary gain matrices $K_k$ let the
estimates follow

$$\hat x_{k+1} = \hat x_{k+1}^- + K_{k+1} \bigl(y_{k+1} - B \hat x_{k+1}^-\bigr), \qquad
  \hat x_{k+1}^- = F \hat x_k + b_{k+1},$$

where $\hat x_0$ has integrable coordinates and $\mathbb E \hat x_0 = \mathbb E x_0$. Then
$\mathbb E \hat x_k = \mathbb E x_k$ for every $k$.

Reading unbiasedness as equality of the means of the estimate and of the state is introduced here.

Source: Derived here from the repository page
[Optimal linear filter for Poisson case counts](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/metapopulation-and-mobility-models/spatial-spread-and-epidemic-data/poisson-kalman-filter-for-disease-surveillance/optimal-linear-filter-for-poisson-case-counts.md),
which credits [Donald Ebeigbe, Tyrus Berry, Steven J. Schiff and Timothy Sauer, *Poisson Kalman
filter for disease surveillance* (Lemma 2.1, Theorems 2.2 and 2.3 (Section 2), Theorems A.1 and A.2
(Appendix A))][ebeigbe2020poisson] (not read; unverified). -/
theorem poissonFilter_unbiased {Ω n p : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Matrix n n ℝ)
    (B : Matrix p n ℝ) (b : ℕ → EuclideanSpace ℝ n) (K : ℕ → Matrix n p ℝ)
    (x w xhat : ℕ → Ω → EuclideanSpace ℝ n) (y : ℕ → Ω → p → ℕ)
    (hx : ∀ k ω, x (k + 1) ω = toEuclideanLin F (x k ω) + b (k + 1) + w k ω)
    (hxm : ∀ k, Measurable (x k)) (hym : ∀ k j, Measurable fun ω => y k ω j)
    (hrate : ∀ k ω j, 0 ≤ toEuclideanLin B (x k ω) j)
    (hcond : ∀ k j, condDistrib (fun ω => y k ω j) (x k) μ =ᵐ[μ.map (x k)]
      fun a => poissonMeasure (Real.toNNReal (toEuclideanLin B a j)))
    (hx0 : ∀ i, Integrable (fun ω => x 0 ω i) μ)
    (hw : ∀ k i, Integrable (fun ω => w k ω i) μ ∧ ∫ ω, w k ω i ∂μ = 0)
    (hy : ∀ k j, Integrable (fun ω => (y k ω j : ℝ)) μ)
    (hfilter : ∀ k ω, xhat (k + 1) ω =
      toEuclideanLin F (xhat k ω) + b (k + 1) +
        toEuclideanLin (K (k + 1)) (WithLp.toLp 2 (fun j => (y (k + 1) ω j : ℝ)) -
          toEuclideanLin B (toEuclideanLin F (xhat k ω) + b (k + 1))))
    (hxhat0 : ∀ i, Integrable (fun ω => xhat 0 ω i) μ)
    (hstart : ∀ i, ∫ ω, xhat 0 ω i ∂μ = ∫ ω, x 0 ω i ∂μ) :
    ∀ k i, ∫ ω, xhat k ω i ∂μ = ∫ ω, x k ω i ∂μ := by
  -- The mean count is the mean rate.
  have hcount : ∀ k (hxk : ∀ i, Integrable (fun ω => x k ω i) μ) j,
      ∫ ω, (y k ω j : ℝ) ∂μ = ∑ l, B j l * ∫ ω, x k ω l ∂μ := by
    intro k hxk j
    have hlam : Measurable fun a : EuclideanSpace ℝ n => Real.toNNReal (toEuclideanLin B a j) :=
      (continuous_real_toNNReal.comp ((PiLp.continuous_apply 2 _ j).comp
        (LinearMap.continuous_of_finiteDimensional _))).measurable
    have hB := integral_toEuclideanLin_apply B hxk j
    have hr : ∀ ω, ((Real.toNNReal (toEuclideanLin B (x k ω) j) : ℝ≥0) : ℝ) =
        toEuclideanLin B (x k ω) j := fun ω => Real.coe_toNNReal _ (hrate k ω j)
    have h := integral_mul_count_sub_rate (hxm k) (hym k j) hlam (hcond k j)
      (φ := fun _ => (1 : ℝ)) measurable_const
      (((hy k j).sub hB.1).congr (Filter.Eventually.of_forall fun ω => by
        simp only [Pi.sub_apply]
        rw [hr, one_mul]))
    simp only [one_mul, hr] at h
    rw [integral_sub (hy k j) hB.1, sub_eq_zero] at h
    rw [h, hB.2]
  have key : ∀ k, (∀ i, Integrable (fun ω => x k ω i) μ) ∧
      (∀ i, Integrable (fun ω => xhat k ω i) μ) ∧
      ∀ i, ∫ ω, xhat k ω i ∂μ = ∫ ω, x k ω i ∂μ := by
    intro k
    induction k with
    | zero => exact ⟨hx0, hxhat0, hstart⟩
    | succ k ih =>
      obtain ⟨hxk, hxhk, hk⟩ := ih
      -- the forecast and the innovation
      set f : Ω → EuclideanSpace ℝ n := fun ω => toEuclideanLin F (xhat k ω) + b (k + 1)
        with hf_def
      have hf : ∀ l, Integrable (fun ω => f ω l) μ ∧
          ∫ ω, f ω l ∂μ = ∑ m, F l m * ∫ ω, x k ω m ∂μ + b (k + 1) l := by
        intro l
        have h := integral_toEuclideanLin_apply F hxhk l
        simp only [hf_def, PiLp.add_apply]
        refine ⟨h.1.add (integrable_const _), ?_⟩
        rw [integral_add h.1 (integrable_const _), h.2, integral_const]
        simp [hk]
      have hxs : ∀ i, Integrable (fun ω => x (k + 1) ω i) μ ∧
          ∫ ω, x (k + 1) ω i ∂μ = ∑ m, F i m * ∫ ω, x k ω m ∂μ + b (k + 1) i := by
        intro i
        have h := integral_toEuclideanLin_apply F hxk i
        simp only [hx, PiLp.add_apply]
        have h1 : Integrable (fun ω => toEuclideanLin F (x k ω) i + b (k + 1) i) μ :=
          h.1.add (integrable_const _)
        refine ⟨h1.add (hw k i).1, ?_⟩
        rw [integral_add h1 (hw k i).1, integral_add h.1 (integrable_const _), h.2,
          integral_const, (hw k i).2]
        simp
      set u : Ω → EuclideanSpace ℝ p := fun ω => WithLp.toLp 2 (fun j => (y (k + 1) ω j : ℝ)) -
        toEuclideanLin B (f ω) with hu_def
      have hu : ∀ j, Integrable (fun ω => u ω j) μ ∧ ∫ ω, u ω j ∂μ = 0 := by
        intro j
        have h := integral_toEuclideanLin_apply B (fun l => (hf l).1) j
        simp only [hu_def, PiLp.sub_apply]
        refine ⟨(hy (k + 1) j).sub h.1, ?_⟩
        rw [integral_sub (hy (k + 1) j) h.1, h.2, hcount (k + 1) (fun i => (hxs i).1) j]
        simp only [(hxs _).2, (hf _).2]
        ring
      refine ⟨fun i => (hxs i).1, fun i => ?_, fun i => ?_⟩
      · have h := integral_toEuclideanLin_apply (K (k + 1)) (fun j => (hu j).1) i
        simp only [hfilter, PiLp.add_apply]
        exact ((hf i).1).add h.1
      · have h := integral_toEuclideanLin_apply (K (k + 1)) (fun j => (hu j).1) i
        have hfi := hf i
        simp only [hf_def, PiLp.add_apply] at hfi
        simp only [hfilter, PiLp.add_apply]
        rw [integral_add hfi.1 h.1, hfi.2, h.2, (hxs i).2]
        simp [(hu _).2]
  exact fun k => (key k).2.2

/-- **Optimal gain of the Poisson Kalman filter.** Let $B$ be a real $p \times n$ matrix and $X$ a
random element, the history of the filter, and let the state $x$ in $\mathbb R^n$ and the forecast
$\hat x^-$ be such that the forecast error $x - \hat x^-$ is a measurable function of $X$. Let the
counts $y \in \mathbb N^p$ have, for each component $j$, conditional law given $X$ the Poisson law
with rate $(B x)_j$, a measurable function of $X$. Let the forecast error and the count noise
$v = y - B x$ have square-integrable coordinates and covariance matrices $P$ and $R$, both positive
semidefinite. For a gain $K$ let $\hat x^+_K = \hat x^- + K (y - B \hat x^-)$ and
$J(K) = (I - K B) P (I - K B)^{\mathsf T} + K R K^{\mathsf T}$, with $I$ the identity matrix, and
let $K^\ast = P B^{\mathsf T} (B P B^{\mathsf T} + R)^{-1}$ be the Kalman gain. Then:

1. for every gain $K$, the covariance matrix of the posterior error $x - \hat x^+_K$ is $J(K)$, and
   $J(K)$ is positive semidefinite;
2. if $B P B^{\mathsf T} + R$ is invertible, the derivative of $J$ vanishes at $K^\ast$ and
   $J(K^\ast) = (I - K^\ast B) P$;
3. if moreover the forecast is unbiased, $\mathbb E (x - \hat x^-) = 0$, then $K^\ast$ minimizes the
   mean squared error: $\mathbb E \|x - \hat x^+_{K^\ast}\|^2 \le \mathbb E \|x - \hat x^+_K\|^2$
   for every gain $K$.

Requiring the counts to be Poisson given the whole history $X$, which may contain the earlier
counts, and not only given the current state, is introduced here.

Source: Derived here from the repository page
[Optimal linear filter for Poisson case counts](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/metapopulation-and-mobility-models/spatial-spread-and-epidemic-data/poisson-kalman-filter-for-disease-surveillance/optimal-linear-filter-for-poisson-case-counts.md),
which credits [Donald Ebeigbe, Tyrus Berry, Steven J. Schiff and Timothy Sauer, *Poisson Kalman
filter for disease surveillance* (Lemma 2.1, Theorems 2.2 and 2.3 (Section 2), Theorems A.1 and A.2
(Appendix A))][ebeigbe2020poisson] (not read; unverified). -/
theorem poissonKalman_gain {Ω α n p : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Matrix p n ℝ) (P : Matrix n n ℝ)
    (R : Matrix p p ℝ) (X : Ω → α) (hX : Measurable X) (x xPrior : Ω → EuclideanSpace ℝ n)
    (y : Ω → p → ℕ) (hym : ∀ j, Measurable fun ω => y ω j)
    (e : α → EuclideanSpace ℝ n) (he : Measurable e) (hxe : ∀ ω, x ω - xPrior ω = e (X ω))
    (lam : α → p → ℝ≥0) (hlam : ∀ j, Measurable fun a => lam a j)
    (hrate : ∀ ω j, (lam (X ω) j : ℝ) = toEuclideanLin B (x ω) j)
    (hcond : ∀ j, condDistrib (fun ω => y ω j) X μ =ᵐ[μ.map X]
      fun a => poissonMeasure (lam a j))
    (hPrior₂ : ∀ i, MemLp (fun ω => (x ω - xPrior ω) i) 2 μ)
    (hNoise₂ : ∀ j, MemLp (fun ω => (y ω j : ℝ) - toEuclideanLin B (x ω) j) 2 μ)
    (hPriorCov : ∀ i j,
      cov[fun ω => (x ω - xPrior ω) i, fun ω => (x ω - xPrior ω) j; μ] = P i j)
    (hNoiseCov : ∀ i j, cov[fun ω => (y ω i : ℝ) - toEuclideanLin B (x ω) i,
      fun ω => (y ω j : ℝ) - toEuclideanLin B (x ω) j; μ] = R i j)
    (hP : P.PosSemidef) (hR : R.PosSemidef) :
    let xPost := fun (K : Matrix n p ℝ) ω =>
      xPrior ω + toEuclideanLin K
        (WithLp.toLp 2 (fun j => (y ω j : ℝ)) - toEuclideanLin B (xPrior ω))
    let J := fun (K : Matrix n p ℝ) => (1 - K * B) * P * (1 - K * B)ᵀ + K * R * Kᵀ
    let Kstar := gain B R ⟨0, P⟩
    (∀ K : Matrix n p ℝ, (Matrix.of fun i j =>
      cov[fun ω => (x ω - xPost K ω) i, fun ω => (x ω - xPost K ω) j; μ]) = J K ∧
        (J K).PosSemidef) ∧
    (IsUnit (B * P * Bᵀ + R).det →
      HasFDerivAt (𝕜 := ℝ) J 0 Kstar ∧ J Kstar = (1 - Kstar * B) * P) ∧
    ((∀ i, ∫ ω, (x ω - xPrior ω) i ∂μ = 0) → IsUnit (B * P * Bᵀ + R).det →
      ∀ K : Matrix n p ℝ,
        ∫ ω, ‖x ω - xPost Kstar ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖x ω - xPost K ω‖ ^ 2 ∂μ) := by
  intro xPost J Kstar
  set v : Ω → EuclideanSpace ℝ p :=
    fun ω => WithLp.toLp 2 (fun j => (y ω j : ℝ)) - toEuclideanLin B (x ω) with hv_def
  have hvj : ∀ ω j, v ω j = (y ω j : ℝ) - toEuclideanLin B (x ω) j := fun ω j => by
    simp [hv_def]
  have hNoise₂' : ∀ j, MemLp (fun ω => v ω j) 2 μ := fun j => by
    simpa only [hvj] using hNoise₂ j
  have hNoiseCov' : ∀ i j, cov[fun ω => v ω i, fun ω => v ω j; μ] = R i j := fun i j => by
    simpa only [hvj] using hNoiseCov i j
  -- The Poisson noise has mean zero and is uncorrelated with the forecast error.
  have hmeanv : ∀ j, ∫ ω, v ω j ∂μ = 0 := by
    intro j
    have h := integral_mul_count_sub_rate hX (hym j) (hlam j) (hcond j)
      (φ := fun _ => (1 : ℝ)) measurable_const
      (((hNoise₂ j).integrable one_le_two).congr (Filter.Eventually.of_forall fun ω => by
        simp only
        rw [hrate, one_mul]))
    simp only [one_mul, hrate] at h
    simpa only [hvj] using h
  have hUnc : ∀ i j, cov[fun ω => (x ω - xPrior ω) i, fun ω => v ω j; μ] = 0 := by
    intro i j
    set c := μ[fun ω => (x ω - xPrior ω) i]
    have hφ : Measurable fun a => e a i - c :=
      ((PiLp.continuous_apply 2 _ i).measurable.comp he).sub measurable_const
    have hprod : Integrable (fun ω => (e (X ω) i - c) * ((y ω j : ℝ) - lam (X ω) j)) μ := by
      have h1 : MemLp (fun ω => (x ω - xPrior ω) i - c) 2 μ := (hPrior₂ i).sub (memLp_const c)
      have h2 := h1.integrable_mul (hNoise₂ j)
      refine h2.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Pi.mul_apply]
      rw [hxe ω, hrate ω j]
    have h := integral_mul_count_sub_rate hX (hym j) (hlam j) (hcond j) hφ hprod
    rw [covariance, hmeanv j]
    simp only [sub_zero, hvj]
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only
    rw [hxe ω, hrate ω j]
  have hJ := CSLibExt.Physics.josephFormCovariance μ x xPrior v P R B hPrior₂ hNoise₂'
    hPriorCov hNoiseCov' hUnc hP hR
  have hz : ∀ ω, toEuclideanLin B (x ω) + v ω = WithLp.toLp 2 (fun j => (y ω j : ℝ)) :=
    fun ω => add_sub_cancel _ _
  simp only [hz] at hJ
  obtain ⟨h1, h2⟩ := hJ
  refine ⟨fun K => ⟨(h1 K).2.1, (h1 K).2.2.2⟩, fun hS => ⟨(h2 hS).1, (h2 hS).2.1⟩,
    fun hunb hS K => ?_⟩
  -- For an unbiased forecast, the mean squared error is the trace of the posterior covariance.
  have hmse : ∀ K : Matrix n p ℝ, ∫ ω, ‖x ω - xPost K ω‖ ^ 2 ∂μ = (J K).trace := by
    intro K
    have hlinn : ∀ (A : Matrix n n ℝ) (u : EuclideanSpace ℝ n) i,
        toEuclideanLin A u i = ∑ l, A i l * u l := fun A u i => by
      simp [Matrix.mulVec, dotProduct]
    have hlinp : ∀ (A : Matrix n p ℝ) (u : EuclideanSpace ℝ p) i,
        toEuclideanLin A u i = ∑ l, A i l * u l := fun A u i => by
      simp [Matrix.mulVec, dotProduct]
    have hcoord : ∀ ω i, (x ω - xPost K ω) i =
        ∑ l, ((1 : Matrix n n ℝ) - K * B) i l * (x ω - xPrior ω) l - ∑ j, K i j * v ω j := by
      intro ω i
      rw [(h1 K).1 ω, PiLp.sub_apply, hlinn, hlinp]
    have hmem : ∀ i, MemLp (fun ω => (x ω - xPost K ω) i) 2 μ := by
      intro i
      simp_rw [hcoord]
      exact (memLp_finsetSum _ fun l _ => (hPrior₂ l).const_mul _).sub
        (memLp_finsetSum _ fun j _ => (hNoise₂' j).const_mul _)
    have hmean0 : ∀ i, ∫ ω, (x ω - xPost K ω) i ∂μ = 0 := by
      intro i
      simp_rw [hcoord]
      rw [integral_sub (integrable_finsetSum _ fun l _ =>
          ((hPrior₂ l).integrable one_le_two).const_mul _)
        (integrable_finsetSum _ fun j _ => ((hNoise₂' j).integrable one_le_two).const_mul _),
        integral_finsetSum _ fun l _ => ((hPrior₂ l).integrable one_le_two).const_mul _,
        integral_finsetSum _ fun j _ => ((hNoise₂' j).integrable one_le_two).const_mul _]
      simp only [integral_const_mul, hunb, hmeanv, mul_zero, Finset.sum_const_zero, sub_zero]
    calc ∫ ω, ‖x ω - xPost K ω‖ ^ 2 ∂μ = ∫ ω, ∑ i, ((x ω - xPost K ω) i) ^ 2 ∂μ := by
          simp_rw [EuclideanSpace.real_norm_sq_eq]
      _ = ∑ i, ∫ ω, ((x ω - xPost K ω) i) ^ 2 ∂μ :=
          integral_finsetSum _ fun i _ => (hmem i).integrable_sq
      _ = ∑ i, J K i i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hc := congrFun (congrFun (h1 K).2.1 i) i
          rw [Matrix.of_apply, covariance_self (hmem i).aestronglyMeasurable.aemeasurable,
            variance_eq_integral (hmem i).aestronglyMeasurable.aemeasurable] at hc
          simp only [hmean0 i, sub_zero] at hc
          exact hc
      _ = (J K).trace := rfl
  -- Completing the square around the Kalman gain.
  set S := B * P * Bᵀ + R with hS_def
  have hPt : Pᵀ = P := by
    have h := hP.1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hRt : Rᵀ = R := by
    have h := hR.1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hSt : Sᵀ = S := by
    rw [hS_def, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hPt, hRt, Matrix.mul_assoc]
  have hKS : Kstar * S = P * Bᵀ := Matrix.nonsing_inv_mul_cancel_right S (P * Bᵀ) hS
  have hSK : S * Kstarᵀ = B * P := by
    have h := congrArg Matrix.transpose hKS
    rwa [Matrix.transpose_mul, hSt, Matrix.transpose_mul, Matrix.transpose_transpose, hPt] at h
  have hsq : (K - Kstar) * S * (K - Kstar)ᵀ =
      K * S * Kᵀ - K * (B * P) - P * Bᵀ * Kᵀ + P * Bᵀ * Kstarᵀ := by
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_assoc K S Kstarᵀ, hSK, hKS]
    abel
  have hJK : J K = P - P * Bᵀ * Kstarᵀ + (K - Kstar) * S * (K - Kstar)ᵀ := by
    rw [hsq]
    simp only [J, hS_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hJs : J Kstar = (1 - Kstar * B) * P := (h2 hS).2.1
  have ht : (P * Bᵀ * Kstarᵀ).trace = (Kstar * B * P).trace := by
    rw [← Matrix.trace_transpose (P * Bᵀ * Kstarᵀ), Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, hPt, Matrix.mul_assoc]
  have htr : (J K).trace = (J Kstar).trace + ((K - Kstar) * S * (K - Kstar)ᵀ).trace := by
    rw [hJK, Matrix.trace_add, hJs, Matrix.sub_mul (1 : Matrix n n ℝ) (Kstar * B) P,
      Matrix.one_mul, Matrix.trace_sub, Matrix.trace_sub, ht]
  have hpsd : ((K - Kstar) * S * (K - Kstar)ᵀ).PosSemidef := by
    have hBP : (B * P * Bᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.mul_mul_conjTranspose_same B
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hBP.add hR).mul_mul_conjTranspose_same (K - Kstar)
  rw [hmse, hmse, htr]
  linarith [hpsd.trace_nonneg]

/-- **Covariance of Poisson count noise.** Let $B$ be a real $p \times n$ matrix, $X$ a random
element and $x$ a random vector in $\mathbb R^n$, and let the counts $y \in \mathbb N^p$ have, for
each component $j$, conditional law given $X$ the Poisson law with rate $(B x)_j$, a measurable
function of $X$, and for distinct components $i \ne j$ conditional law of $(y_i, y_j)$ given $X$
the product of the two Poisson laws. If the count noise $v = y - B x$ has square-integrable
coordinates, then its covariance matrix is

$$\operatorname{Cov}(v) = \operatorname{diag}\bigl(B\,\mathbb E x\bigr).$$

Requiring distinct counts to be conditionally independent given $X$, and reading the matrix
$\operatorname{diag}(B x_k)$ in the Kalman gain as the covariance
$\operatorname{diag}(B\,\mathbb E x_k)$ of the count noise, are introduced here.

Source: Derived here from the repository page
[Optimal linear filter for Poisson case counts](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/metapopulation-and-mobility-models/spatial-spread-and-epidemic-data/poisson-kalman-filter-for-disease-surveillance/optimal-linear-filter-for-poisson-case-counts.md),
which credits [Donald Ebeigbe, Tyrus Berry, Steven J. Schiff and Timothy Sauer, *Poisson Kalman
filter for disease surveillance* (Lemma 2.1, Theorems 2.2 and 2.3 (Section 2), Theorems A.1 and A.2
(Appendix A))][ebeigbe2020poisson] (not read; unverified). -/
theorem poissonNoise_covariance {Ω α n p : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype n] [DecidableEq n] [DecidableEq p]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Matrix p n ℝ) (X : Ω → α) (hX : Measurable X)
    (x : Ω → EuclideanSpace ℝ n) (y : Ω → p → ℕ) (hym : ∀ j, Measurable fun ω => y ω j)
    (lam : α → p → ℝ≥0) (hlam : ∀ j, Measurable fun a => lam a j)
    (hrate : ∀ ω j, (lam (X ω) j : ℝ) = toEuclideanLin B (x ω) j)
    (hcond : ∀ j, condDistrib (fun ω => y ω j) X μ =ᵐ[μ.map X]
      fun a => poissonMeasure (lam a j))
    (hpair : ∀ i j, i ≠ j → condDistrib (fun ω => (y ω i, y ω j)) X μ =ᵐ[μ.map X]
      fun a => (poissonMeasure (lam a i)).prod (poissonMeasure (lam a j)))
    (hNoise₂ : ∀ j, MemLp (fun ω => (y ω j : ℝ) - toEuclideanLin B (x ω) j) 2 μ) :
    (Matrix.of fun i j => cov[fun ω => (y ω i : ℝ) - toEuclideanLin B (x ω) i,
      fun ω => (y ω j : ℝ) - toEuclideanLin B (x ω) j; μ]) =
      Matrix.diagonal fun j => ∫ ω, toEuclideanLin B (x ω) j ∂μ := by
  -- the noise written with the rates
  have hv : ∀ j, (fun ω => (y ω j : ℝ) - toEuclideanLin B (x ω) j) =
      fun ω => (y ω j : ℝ) - lam (X ω) j := fun j => funext fun ω => by rw [hrate]
  have hmem : ∀ j, MemLp (fun ω => (y ω j : ℝ) - lam (X ω) j) 2 μ := fun j => by
    rw [← hv j]; exact hNoise₂ j
  have hmean : ∀ j, ∫ ω, ((y ω j : ℝ) - lam (X ω) j) ∂μ = 0 := by
    intro j
    have h := integral_mul_count_sub_rate hX (hym j) (hlam j) (hcond j)
      (φ := fun _ => (1 : ℝ)) measurable_const (by simpa using (hmem j).integrable one_le_two)
    simpa using h
  ext i j
  rw [Matrix.of_apply, hv i, hv j, covariance, hmean i, hmean j]
  simp only [sub_zero]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    have hψ : Measurable fun q : α × ℕ => ((q.2 : ℝ) - lam q.1 i) * ((q.2 : ℝ) - lam q.1 i) :=
      ((measurable_from_nat.comp measurable_snd).sub
        (measurable_coe_nnreal_real.comp ((hlam i).comp measurable_fst))).mul
        ((measurable_from_nat.comp measurable_snd).sub
        (measurable_coe_nnreal_real.comp ((hlam i).comp measurable_fst)))
    have hint : Integrable (fun ω => ((y ω i : ℝ) - lam (X ω) i) *
        ((y ω i : ℝ) - lam (X ω) i)) μ := by
      simpa [sq] using (hmem i).integrable_sq
    rw [integral_comp_of_condDistrib hX (hym i) (hcond i) hψ hint]
    have hrhs : ∫ ω, toEuclideanLin B (x ω) i ∂μ = ∫ a, (lam a i : ℝ) ∂(μ.map X) := by
      have hm : AEStronglyMeasurable (fun a => (lam a i : ℝ)) (μ.map X) :=
        (measurable_coe_nnreal_real.comp (hlam i)).aestronglyMeasurable
      rw [integral_map hX.aemeasurable hm]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (hrate ω i).symm)
    rw [hrhs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    have hm2 : MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure (lam a i)) :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_natCast_sq_poissonMeasure _)
    have hv := variance_natCast_poissonMeasure (lam a i)
    rw [variance_eq_integral hm2.aestronglyMeasurable.aemeasurable] at hv
    simpa only [sq, integral_natCast_poissonMeasure] using hv
  · rw [Matrix.diagonal_apply_ne _ hij]
    have hψ : Measurable fun q : α × (ℕ × ℕ) =>
        ((q.2.1 : ℝ) - lam q.1 i) * ((q.2.2 : ℝ) - lam q.1 j) :=
      ((measurable_from_nat.comp (measurable_fst.comp measurable_snd)).sub
        (measurable_coe_nnreal_real.comp ((hlam i).comp measurable_fst))).mul
        ((measurable_from_nat.comp (measurable_snd.comp measurable_snd)).sub
        (measurable_coe_nnreal_real.comp ((hlam j).comp measurable_fst)))
    have hint : Integrable (fun ω => ((y ω i : ℝ) - lam (X ω) i) *
        ((y ω j : ℝ) - lam (X ω) j)) μ := (hmem i).integrable_mul (hmem j)
    rw [integral_comp_of_condDistrib hX ((hym i).prodMk (hym j)) (hpair i j hij) hψ hint]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)).trans
      (integral_zero _ _)
    simp only
    rw [integral_prod_mul (fun m : ℕ => (m : ℝ) - lam a i) (fun m : ℕ => (m : ℝ) - lam a j),
      integral_sub (integrable_natCast_poissonMeasure _) (integrable_const _),
      integral_natCast_poissonMeasure]
    simp

end Domains.Biology.Epidemiology.PoissonKalmanFilter
