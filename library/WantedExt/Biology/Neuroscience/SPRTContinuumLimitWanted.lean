/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.TwoBoundaryWienerDiffusion
public import MathlibExt.Probability.Martingale.FunctionalCLT
public import MathlibExt.Probability.Statistics.SequentialAnalysis
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

/-!
# Continuum limit of the Gaussian sequential probability ratio test

The target `sprt_continuum_limit`: for two symmetric Gaussian sensory hypotheses, the exact
log-likelihood ratio of a sensory increment is linear in the increment and its partial sums have
explicit mean and variance; as the time step tends to zero, the log-likelihood process converges in
distribution to a Wiener diffusion, and the decision of the sequential probability ratio test to
that of the two-boundary Wiener drift–diffusion process.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace WantedExt.Biology.SPRTContinuumLimitWanted

open WantedExt.Biology.TwoBoundaryWienerDiffusionWanted StatMech.SLE
open MathlibExt.Probability.Martingale

-- `L ⌊t / Δt⌋` is `L 0` plus the jumps `L (k + 1) - L k` at the grid times `(k + 1) Δt ≤ T`.
private lemma floorStep_eq (T Δt : ℝ) (L : ℕ → ℝ) (t : Set.Icc (0 : ℝ) T) :
    L ⌊(t : ℝ) / Δt⌋₊ = L 0 + ∑ k ∈ Finset.range ⌊T / Δt⌋₊,
      (L (k + 1) - L k) * stepInd T (((k : ℝ) + 1) * Δt) t := by
  have hT : 0 ≤ T := t.2.1.trans t.2.2
  rcases le_or_gt Δt 0 with hΔ | hΔ
  · rw [Nat.floor_of_nonpos (div_nonpos_of_nonneg_of_nonpos t.2.1 hΔ),
      Nat.floor_of_nonpos (div_nonpos_of_nonneg_of_nonpos hT hΔ)]
    simp
  have ht0 : 0 ≤ (t : ℝ) / Δt := div_nonneg t.2.1 hΔ.le
  have hm : ⌊(t : ℝ) / Δt⌋₊ ≤ ⌊T / Δt⌋₊ :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right t.2.2 hΔ.le)
  have hiff (k : ℕ) : ((k : ℝ) + 1) * Δt ≤ (t : ℝ) ↔ k < ⌊(t : ℝ) / Δt⌋₊ := by
    rw [← le_div_iff₀ hΔ, Nat.lt_iff_add_one_le, Nat.le_floor_iff ht0]
    push_cast
    rfl
  calc L ⌊(t : ℝ) / Δt⌋₊
      = L 0 + ∑ k ∈ Finset.range ⌊(t : ℝ) / Δt⌋₊, (L (k + 1) - L k) := by
        rw [Finset.sum_range_sub]
        ring
    _ = L 0 + ∑ k ∈ Finset.range ⌊T / Δt⌋₊,
          if k < ⌊(t : ℝ) / Δt⌋₊ then L (k + 1) - L k else 0 := by
        rw [← Finset.sum_filter]
        congr 2
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => ⟨h.trans_le hm, h⟩, fun h => h.2⟩
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [stepInd, hiff k]
        split_ifs <;> simp

-- The step path `t ↦ L ⌊t / Δt⌋` on `[0, T]` is càdlàg, as a finite sum of unit steps. Public
-- because the target's statement builds the step path in `D([0, T])` with it.
theorem isCadlag_floorStep (T Δt : ℝ) (L : ℕ → ℝ) :
    IsCadlag (fun t : Set.Icc (0 : ℝ) T => L ⌊(t : ℝ) / Δt⌋₊) := by
  have hsum : ∀ s : Finset ℕ, IsCadlag (fun t : Set.Icc (0 : ℝ) T =>
      ∑ k ∈ s, (L (k + 1) - L k) * stepInd T (((k : ℝ) + 1) * Δt) t) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact ((isCadlag_stepInd T _).continuous_comp (continuous_const_mul _)).add ih
  have h := (hsum (Finset.range ⌊T / Δt⌋₊)).continuous_comp (continuous_const_add (L 0))
  convert h using 1
  funext t
  exact floorStep_eq T Δt L t

-- Gaussian laws with the same positive variance are mutually absolutely continuous. Public, as
-- `toNNReal_sq_mul_ne_zero` below, because the target's statement passes it to `llrSum`.
theorem gaussianReal_absolutelyContinuous_gaussianReal (m m' : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal m v ≪ gaussianReal m' v :=
  (gaussianReal_absolutelyContinuous m hv).trans (gaussianReal_absolutelyContinuous' m' hv)

-- The variance `σ² Δt` of a sensory increment is positive.
theorem toNNReal_sq_mul_ne_zero {σ Δt : ℝ} (hσ : 0 < σ) (hΔt : 0 < Δt) :
    (σ ^ 2 * Δt).toNNReal ≠ 0 := by
  simpa using mul_pos (pow_pos hσ 2) hΔt

open scoped Classical in
/-- **Continuum limit of the Gaussian SPRT to the two-boundary drift–diffusion model.** Fix a
signal mean $\mu > 0$, a noise standard deviation $\sigma > 0$ and log-likelihood thresholds
$a < 0 < b$, and put $v = 2\mu^2/\sigma^2$ and $s = 2\mu/\sigma$. For a step size $\Delta t > 0$,
the sensory increments $\Delta X_1, \Delta X_2, \ldots$ are independent with law
$\mathcal N(+\mu\Delta t, \sigma^2\Delta t)$ under $H_1$ and $\mathcal N(-\mu\Delta t,
\sigma^2\Delta t)$ under $H_0$, with densities $p_1$ and $p_0$. Let $\Lambda_n$ be the
log-likelihood ratio of the first $n$ increments, the sum of the logarithms of the density of the
$H_1$ law with respect to the $H_0$ law at these increments (`llrSum`). Under $H_1$ the sign
$\pm$ below is $+$, and under $H_0$ it is $-$.

1. For every $\Delta t > 0$ and every real $x$,

   $$
   \ln\frac{p_1(x)}{p_0(x)} = \frac{2\mu}{\sigma^2}\,x,
   $$

   and for every $t \ge 0$ the partial sum $\Lambda_{\lfloor t/\Delta t\rfloor}$ has mean
   $\pm v\lfloor t/\Delta t\rfloor\Delta t$ and variance
   $\frac{4\mu^2}{\sigma^2}\lfloor t/\Delta t\rfloor\Delta t$.
2. Let $W$ be a standard Brownian motion and $Y_t = \pm vt + sW_t$, which starts at $Y_0 = 0$.
   - For every $T > 0$, $Y$ has a continuous version on $[0, T]$, and as $\Delta t \to 0^+$ the
     interpolated log-likelihood process $t \mapsto \Lambda_{\lfloor t/\Delta t\rfloor}$ on
     $[0, T]$ converges to it in distribution, as random paths in the Skorokhod space
     $D([0, T])$ with its $J_1$ topology.
   - As $\Delta t \to 0^+$, the decision of Wald's sequential probability ratio test with
     thresholds $a$ and $b$, that is whether it stops at an index $N$ with
     $\Lambda_N \ge b$ and so accepts $H_1$, converges in distribution, jointly with its
     decision time $N\Delta t$ ($\infty$ if it never stops), to the choice of the upper boundary
     and the decision time of the two-boundary Wiener diffusion decision process of $Y$ on
     $(a, b)$. That process is the shifted process $Y_t - a$ on $(0, b - a)$, started at $-a$,
     with drift $\pm v$ and diffusion coefficient $s$; its paths are continuous, so it decides
     exactly at a boundary.

The page's convergence of the process in distribution as random functions on $[0, T]$ is read
here as weak convergence of the laws of the step paths in $D([0, T])$. Its limit on $(a, b)$, the
two-boundary decision process with zero boundary overshoot, is read as the convergence of the
decision and decision time in the second item. The rescaled evidence
$\frac{\sigma^2}{2\mu}Y_t$, with drift $\pm\mu$, diffusion $\sigma$ and boundaries
$\frac{\sigma^2}{2\mu}a$ and $\frac{\sigma^2}{2\mu}b$, is the same statement in other units and
is not stated separately.

Source: as stated on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`part-02/part-04/perceptual-decision-and-predictive-coding/sequential-decision-and-ddm/`
`sprt-continuum-limit-to-drift-diffusion.md`, which credits [R. Bogacz, E. Brown, J. Moehlis,
P. Holmes and J. D. Cohen, *The physics of optimal decision making: a formal analysis of models of
performance in two-alternative forced-choice tasks* (Appendix A, "The Continuum Limit of the
SPRT", Eqs. (A17)–(A25))][bogacz2006physics] (not read; unverified) and [M. Stone, *Models for
choice-reaction time*][stone1960models] (not read; unverified). -/
theorem_wanted sprt_continuum_limit (μ σ a b : ℝ) (hμ : 0 < μ) (hσ : 0 < σ) (ha : a < 0)
    (hb : 0 < b) :
    (∀ Δt : ℝ, 0 < Δt → ∀ x : ℝ,
      Real.log (gaussianPDFReal (μ * Δt) (σ ^ 2 * Δt).toNNReal x /
        gaussianPDFReal (-(μ * Δt)) (σ ^ 2 * Δt).toNNReal x) = 2 * μ / σ ^ 2 * x) ∧
    (∀ Δt : ℝ, ∀ hΔt : 0 < Δt, ∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      (∫ ω, llrSum (gaussianReal (-(μ * Δt)) (σ ^ 2 * Δt).toNNReal)
          (gaussianReal (μ * Δt) (σ ^ 2 * Δt).toNNReal)
          (gaussianReal_absolutelyContinuous_gaussianReal _ _ (toNNReal_sq_mul_ne_zero hσ hΔt))
          (gaussianReal_absolutelyContinuous_gaussianReal _ _ (toNNReal_sq_mul_ne_zero hσ hΔt))
          ⌊t / Δt⌋₊ ω
        ∂Measure.infinitePi fun _ : ℕ => gaussianReal (ε * (μ * Δt)) (σ ^ 2 * Δt).toNNReal) =
        ε * (2 * μ ^ 2 / σ ^ 2) * (⌊t / Δt⌋₊ * Δt) ∧
      Var[llrSum (gaussianReal (-(μ * Δt)) (σ ^ 2 * Δt).toNNReal)
          (gaussianReal (μ * Δt) (σ ^ 2 * Δt).toNNReal)
          (gaussianReal_absolutelyContinuous_gaussianReal _ _ (toNNReal_sq_mul_ne_zero hσ hΔt))
          (gaussianReal_absolutelyContinuous_gaussianReal _ _ (toNNReal_sq_mul_ne_zero hσ hΔt))
          ⌊t / Δt⌋₊;
        Measure.infinitePi fun _ : ℕ => gaussianReal (ε * (μ * Δt)) (σ ^ 2 * Δt).toNNReal] =
        4 * μ ^ 2 / σ ^ 2 * (⌊t / Δt⌋₊ * Δt)) ∧
    (∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      ∀ (Ω : Type) [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (W : ℝ → Ω → ℝ) (hW : IsStandardBrownianMotion W Q),
      (∀ T : ℝ, 0 < T → ∃ Y : Ω → C(Set.Icc (0 : ℝ) T, ℝ),
        (∀ᵐ ω ∂Q, ∀ t : Set.Icc (0 : ℝ) T,
          Y ω t = ε * (2 * μ ^ 2 / σ ^ 2) * t + 2 * μ / σ * W t ω) ∧
        TendstoInDistribution
          (fun (d : {Δt : ℝ // 0 < Δt}) (ω : ℕ → ℝ) => SkorokhodSpace.mk
            (fun t : Set.Icc (0 : ℝ) T =>
              llrSum (gaussianReal (-(μ * d)) (σ ^ 2 * d).toNNReal)
                (gaussianReal (μ * d) (σ ^ 2 * d).toNNReal)
                (gaussianReal_absolutelyContinuous_gaussianReal _ _
                  (toNNReal_sq_mul_ne_zero hσ d.2))
                (gaussianReal_absolutelyContinuous_gaussianReal _ _
                  (toNNReal_sq_mul_ne_zero hσ d.2))
                ⌊(t : ℝ) / d⌋₊ ω)
            (isCadlag_floorStep T d fun n =>
              llrSum (gaussianReal (-(μ * d)) (σ ^ 2 * d).toNNReal)
                (gaussianReal (μ * d) (σ ^ 2 * d).toNNReal)
                (gaussianReal_absolutelyContinuous_gaussianReal _ _
                  (toNNReal_sq_mul_ne_zero hσ d.2))
                (gaussianReal_absolutelyContinuous_gaussianReal _ _
                  (toNNReal_sq_mul_ne_zero hσ d.2))
                n ω))
          (comap Subtype.val (𝓝[>] 0)) (fun ω => SkorokhodSpace.ofContinuous (Y ω))
          (fun d => Measure.infinitePi fun _ : ℕ =>
            gaussianReal (ε * (μ * d)) (σ ^ 2 * d).toNNReal) Q) ∧
      TendstoInDistribution
        (fun (d : {Δt : ℝ // 0 < Δt}) (ω : ℕ → ℝ) =>
          (decide (ω ∈ sprtAcceptOne (gaussianReal (-(μ * d)) (σ ^ 2 * d).toNNReal)
              (gaussianReal (μ * d) (σ ^ 2 * d).toNNReal)
              (gaussianReal_absolutelyContinuous_gaussianReal _ _
                (toNNReal_sq_mul_ne_zero hσ d.2))
              (gaussianReal_absolutelyContinuous_gaussianReal _ _
                (toNNReal_sq_mul_ne_zero hσ d.2)) a b),
          ENat.toENNReal (sprtTime (gaussianReal (-(μ * d)) (σ ^ 2 * d).toNNReal)
              (gaussianReal (μ * d) (σ ^ 2 * d).toNNReal)
              (gaussianReal_absolutelyContinuous_gaussianReal _ _
                (toNNReal_sq_mul_ne_zero hσ d.2))
              (gaussianReal_absolutelyContinuous_gaussianReal _ _
                (toNNReal_sq_mul_ne_zero hσ d.2)) a b ω) *
            ENNReal.ofReal d))
        (comap Subtype.val (𝓝[>] 0))
        (fun ω =>
          (decide (((twoBoundaryWienerDiffusionDecisionProcess Ω Q (ε * (2 * μ ^ 2 / σ ^ 2))
              (b - a) (-a) (2 * μ / σ) (by linarith) ⟨by linarith, by linarith⟩ (by positivity)
              W hW).1 ω).1 = Sum.inl true),
            ((twoBoundaryWienerDiffusionDecisionProcess Ω Q (ε * (2 * μ ^ 2 / σ ^ 2))
              (b - a) (-a) (2 * μ / σ) (by linarith) ⟨by linarith, by linarith⟩ (by positivity)
              W hW).1 ω).2))
        (fun d => Measure.infinitePi fun _ : ℕ =>
          gaussianReal (ε * (μ * d)) (σ ^ 2 * d).toNNReal) Q)

end WantedExt.Biology.SPRTContinuumLimitWanted
