/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Strong and weak order of convergence of time-stepping schemes for SDEs

Fix a time `T > 0`. For each number of steps `N ≥ 1`, a scheme for an Itô stochastic differential
equation produces an approximation on the grid `t_k = k T / N`; its value at `t_N = T` is compared
with the value `X_T` of the solution. The scheme has *strong order* `γ > 0` if
`E |X̂_T^{(N)} - X_T| ≤ C N^{-γ}` for all large `N`, the approximations being defined on the
probability space of `X_T`. It has *weak order* `β > 0` for a class `𝒢` of test functions if
`|E g(X̂_T^{(N)}) - E g(X_T)| ≤ C N^{-β}` for all large `N`, for each `g ∈ 𝒢`, the constants
depending on `g`; only the laws enter.

## Main definitions and results

* `HasStrongOrder`, `HasWeakOrder`: strong and weak order of convergence at a fixed time.
* `hasStrongOrder_iff_step`, `hasWeakOrder_iff_step`: the same bounds in powers of the step
  `Δ = T / N`.
* `hasStrongOrder_of_meanSquare`: a mean-square bound `E |X̂_T^{(N)} - X_T|² ≤ C N^{-2γ}` gives
  strong order `γ`, by the Cauchy–Schwarz inequality.
* `lintegral_eNorm_lipschitz_sub_sq_le`: for a `K`-Lipschitz payoff, the second moment of the
  difference of the payoffs of two approximations coupled with `X_T` is at most `2 K²` times the
  sum of their mean-square errors.

## References

* [D. J. Higham, *An algorithmic introduction to numerical simulation of stochastic differential
  equations* (§5)][higham2001algorithmic]
* [S. Larsson, *Numerical Methods for Stochastic ODEs* (§§1.2, 2.2)][larsson2009numerical]
* [M. B. Giles, *Multilevel Monte Carlo methods* (§5.1, p. 29)][giles2015multilevel]
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.SDEScheme

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Strong order of convergence at a fixed time.** Let `X` be a real random variable and
`Xh N`, for `N : ℕ`, real random variables on the same space, with measure `P`. In the intended
application, `X` is the value $X_T$ at a fixed time $T > 0$ of a strong solution of an Itô
stochastic differential equation, and `Xh N` is the value $\widehat X^{(N)}_T$ at $t_N = T$ of a
scheme's approximation on the grid $t_k = k T / N$, built on the same probability space (in
practice from the same Brownian motion). The approximations have *strong order of convergence*
$\gamma$ if $\gamma > 0$ and there are a real $C$ and a natural number $N_0$ such that
$$\mathbb E\,\bigl|\widehat X^{(N)}_T - X_T\bigr| \le C\, N^{-\gamma}$$
for every $N \ge 1$ with $N \ge N_0$. The expectation is the lower Lebesgue integral of
$\bigl|\widehat X^{(N)}_T - X_T\bigr|$, so the bound includes its finiteness. The definition
records the coupling only through the common probability space; it does not say how the
approximations are built, and the value `Xh 0` does not enter. The constants may depend on
everything except $N$.

Sources: [D. J. Higham, *An algorithmic introduction to numerical simulation of stochastic
differential equations* (§5, equation (5.1), p. 534)][higham2001algorithmic] defines strong order
$\gamma$ by $\mathbb E\,|X_n - X(\tau)| \le C \Delta t^{\gamma}$ at each fixed grid time $\tau = n
\Delta t$ for all sufficiently small $\Delta t$; this definition takes the endpoint $\tau = T$, as
Higham's endpoint error (5.2) does. [S. Larsson, *Numerical Methods for Stochastic ODEs* (§1.2,
Theorem 5, bound (26), p. 5, and the sentence introducing (27), p. 6)][larsson2009numerical] bounds
$\mathbb E\,|Y_n - X(t_n)|$ by $C h^{1/2}$ for Euler's method and calls this strong (pathwise)
convergence of order $h^{1/2}$. The conditions $\gamma > 0$, $N \ge 1$ and $N \ge N_0$, and the
steps $\Delta = T / N$, are this definition's conventions.
[M. B. Giles, *Multilevel Monte Carlo methods* (§5.1, p. 29)][giles2015multilevel] uses the strong
error of the Euler–Maruyama discretisation in its mean-square form.

Source claims: Higham states that the Euler–Maruyama method has strong order $1/2$ under
suitable conditions on the coefficients, and order $1$ when there is no noise and the initial
value is constant (§5, p. 534). Larsson proves the order $1/2$ for Euler's method under the
standing assumptions of §1.1 (continuous coefficients with the global Lipschitz condition (4) and
the linear growth bound (5), p. 1), for the strong solution of the existence theorem, which
assumes the initial value independent of the Brownian motion (Theorem 1, p. 2), and under a
Lipschitz condition in time (22), a second-moment bound on the initial value and a bound on the
initial error, and the order $1$ when $\sigma = 0$ (§1.2, Theorem 5, the sentence introducing
(27) and the remark after it, pp. 5–7). -/
def HasStrongOrder (P : Measure Ω) (X : Ω → ℝ) (Xh : ℕ → Ω → ℝ) (γ : ℝ) : Prop :=
  0 < γ ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
    ∫⁻ ω, ‖Xh N ω - X ω‖ₑ ∂P ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-γ))

/-- **Weak order of convergence at a fixed time.** Let `μ N`, for `N : ℕ`, and `ν` be measures
on `ℝ`, and let `𝒢` be a set of functions `ℝ → ℝ`, the test functions. In the intended
application, `ν` is the law of the value $X_T$ at a fixed time $T > 0$ of a strong solution of an
Itô stochastic differential equation, and `μ N` the law of the value $\widehat X^{(N)}_T$ at
$t_N = T$ of a scheme's approximation on the grid $t_k = k T / N$; the approximations may live on
other probability spaces and need not use the same Brownian motion. The scheme has *weak order of
convergence* $\beta$ with respect to $\mathcal G$ if $\beta > 0$ and for every $g \in \mathcal G$,
$g$ is integrable for `ν` and there are a real $C$ and a natural number $N_0$ such that, for every
$N \ge 1$ with $N \ge N_0$, $g$ is integrable for `μ N` and
$$\Bigl|\int g \, d\mu_N - \int g \, d\nu\Bigr| \le C\, N^{-\beta},$$
that is, $\bigl|\mathbb E\, g(\widehat X^{(N)}_T) - \mathbb E\, g(X_T)\bigr| \le C N^{-\beta}$
when `μ N` and `ν` are these laws. The constants $C$ and $N_0$ may depend on $g$: no uniformity
over $\mathcal G$ is required. The measure `μ 0` does not enter. For the empty class every
$\beta > 0$ qualifies.

Sources: [D. J. Higham, *An algorithmic introduction to numerical simulation of stochastic
differential equations* (§5, equation (5.5) and the sentence after it, p.
537)][higham2001algorithmic] defines weak order $\gamma$ by $|\mathbb E\, p(X_n) - \mathbb E\,
p(X(\tau))| \le C \Delta t^{\gamma}$ for all functions $p$ in some class, at each fixed grid time
$\tau = n \Delta t$ for all sufficiently small $\Delta t$, with one constant $C$ named before the
class. [S. Larsson, *Numerical Methods for Stochastic ODEs* (§2, the opening of Lecture 2, p. 8, and
§2.2, Theorem 7, bound (43), p. 10)][larsson2009numerical] calls a bound on $|\mathbb E\, g(Y(T)) -
\mathbb E\, g(X(T))|$ for smooth $g$ weak convergence, and proves it for one fixed test function $g$
at a time. This definition follows the fixed-test-function reading and the endpoint $\tau = T$. The
conditions $\beta > 0$, $N \ge 1$ and $N \ge N_0$, the steps $\Delta = T / N$ and the integrability
of each $g$ are this definition's conventions.

Source claims: Higham states that the test functions typically have to satisfy smoothness and
polynomial growth conditions, and that the Euler–Maruyama method has weak order $1$ under
suitable conditions on the coefficients (§5, p. 537). Larsson proves the weak order $1$ for
Euler's method when the coefficients and the test function are sufficiently smooth and decay
sufficiently fast, and the initial value is deterministic (§2.2, Theorem 7, p. 10). -/
def HasWeakOrder (μ : ℕ → Measure ℝ) (ν : Measure ℝ) (𝒢 : Set (ℝ → ℝ)) (β : ℝ) : Prop :=
  0 < β ∧ ∀ g ∈ 𝒢, Integrable g ν ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
    Integrable g (μ N) ∧ |∫ x, g x ∂μ N - ∫ x, g x ∂ν| ≤ C * (N : ℝ) ^ (-β)

/-- **Strong order in powers of the step.** For $T > 0$, writing $X_T$ for `X` and
$\widehat X^{(N)}_T$ for `Xh N`, the approximations have strong order $\gamma$
(`HasStrongOrder`) if and only if $\gamma > 0$ and there are a real $C$ and a natural
number $N_0$ with $\mathbb E\,|\widehat X^{(N)}_T - X_T| \le C\, \Delta^{\gamma}$ for every
$N \ge 1$ with $N \ge N_0$, where $\Delta = T / N$.

Sources: derived here, from $N^{-\gamma} = T^{-\gamma} \Delta^{\gamma}$. [D. J. Higham, *An
algorithmic introduction to numerical simulation of stochastic differential equations* (§5, equation
(5.1), p. 534)][higham2001algorithmic] writes the strong bound in powers of the step. -/
theorem hasStrongOrder_iff_step (P : Measure Ω) (X : Ω → ℝ) (Xh : ℕ → Ω → ℝ) (γ : ℝ) {T : ℝ}
    (hT : 0 < T) :
    HasStrongOrder P X Xh γ ↔ 0 < γ ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∫⁻ ω, ‖Xh N ω - X ω‖ₑ ∂P ≤ ENNReal.ofReal (C * (T / N) ^ γ) := by
  have key : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ^ (-γ) = T ^ (-γ) * (T / N) ^ γ := by
    intro N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Real.div_rpow hT.le hN'.le, Real.rpow_neg hT.le, Real.rpow_neg hN'.le]
    field_simp [(Real.rpow_pos_of_pos hT γ).ne', (Real.rpow_pos_of_pos hN' γ).ne']
  constructor
  · rintro ⟨hγ, C, N₀, h⟩
    refine ⟨hγ, C * T ^ (-γ), N₀, fun N hN hN₀ ↦ (h N hN hN₀).trans_eq ?_⟩
    rw [key N hN, mul_assoc]
  · rintro ⟨hγ, C, N₀, h⟩
    refine ⟨hγ, C * T ^ γ, N₀, fun N hN hN₀ ↦ (h N hN hN₀).trans_eq ?_⟩
    rw [key N hN, ← mul_assoc, mul_assoc C, ← Real.rpow_add hT, add_neg_cancel, Real.rpow_zero,
      mul_one]

/-- **Weak order in powers of the step.** For $T > 0$, a scheme has weak order $\beta$ with
respect to $\mathcal G$ (`HasWeakOrder`) if and only if $\beta > 0$ and for every
$g \in \mathcal G$, $g$ is integrable for `ν` and there are a real $C$ and a natural number $N_0$
such that, for every $N \ge 1$ with $N \ge N_0$, $g$ is integrable for `μ N` and
$\bigl|\int g \, d\mu_N - \int g \, d\nu\bigr| \le C\, \Delta^{\beta}$, where $\Delta = T / N$.

Sources: derived here, from $N^{-\beta} = T^{-\beta} \Delta^{\beta}$. [D. J. Higham, *An algorithmic
introduction to numerical simulation of stochastic differential equations* (§5, equation (5.5), p.
537)][higham2001algorithmic] writes the weak bound in powers of the step. -/
theorem hasWeakOrder_iff_step (μ : ℕ → Measure ℝ) (ν : Measure ℝ) (𝒢 : Set (ℝ → ℝ)) (β : ℝ)
    {T : ℝ} (hT : 0 < T) :
    HasWeakOrder μ ν 𝒢 β ↔ 0 < β ∧ ∀ g ∈ 𝒢, Integrable g ν ∧ ∃ C : ℝ, ∃ N₀ : ℕ,
      ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
        Integrable g (μ N) ∧ |∫ x, g x ∂μ N - ∫ x, g x ∂ν| ≤ C * (T / N) ^ β := by
  have key : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ^ (-β) = T ^ (-β) * (T / N) ^ β := by
    intro N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Real.div_rpow hT.le hN'.le, Real.rpow_neg hT.le, Real.rpow_neg hN'.le]
    field_simp [(Real.rpow_pos_of_pos hT β).ne', (Real.rpow_pos_of_pos hN' β).ne']
  constructor
  · rintro ⟨hβ, h⟩
    refine ⟨hβ, fun g hg ↦ ?_⟩
    obtain ⟨hν, C, N₀, hC⟩ := h g hg
    refine ⟨hν, C * T ^ (-β), N₀, fun N hN hN₀ ↦ ⟨(hC N hN hN₀).1, ?_⟩⟩
    rw [mul_assoc, ← key N hN]
    exact (hC N hN hN₀).2
  · rintro ⟨hβ, h⟩
    refine ⟨hβ, fun g hg ↦ ?_⟩
    obtain ⟨hν, C, N₀, hC⟩ := h g hg
    refine ⟨hν, C * T ^ β, N₀, fun N hN hN₀ ↦ ⟨(hC N hN hN₀).1, ?_⟩⟩
    rw [key N hN, ← mul_assoc, mul_assoc C, ← Real.rpow_add hT, add_neg_cancel, Real.rpow_zero,
      mul_one]
    exact (hC N hN hN₀).2

/-- **A mean-square bound gives strong order.** Let `P` be a probability measure, `X` and
`Xh N`, for `N : ℕ`, real functions on its space, written $X_T$ and $\widehat X^{(N)}_T$, and
$\gamma > 0$. If there are a real $C$ and a
natural number $N_0$ with
$$\mathbb E\,\bigl|\widehat X^{(N)}_T - X_T\bigr|^2 \le C\, N^{-2\gamma}$$
for every $N \ge 1$ with $N \ge N_0$, then the approximations have strong order $\gamma$
(`HasStrongOrder`). The expectations are lower Lebesgue integrals, so no measurability is
assumed.

Source: [S. Larsson, *Numerical Methods for Stochastic ODEs* (§1.2, proof of Theorem 5, p.
5)][larsson2009numerical] derives the $L^1$ bound (26) from the mean-square bound (25) by the
Cauchy–Schwarz inequality, for Euler's method with $\gamma = 1/2$; the general form is derived here
by the same argument. -/
theorem hasStrongOrder_of_meanSquare {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    {Xh : ℕ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (h : ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∫⁻ ω, ‖Xh N ω - X ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-(2 * γ)))) :
    HasStrongOrder P X Xh γ := by
  obtain ⟨C, N₀, hC⟩ := h
  refine ⟨hγ, Real.sqrt (max C 0), N₀, fun N hN hN₀ ↦ ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  -- The Cauchy–Schwarz inequality for a measurable minorant with the same integral.
  obtain ⟨f, hfm, hf_le, hf_eq⟩ :=
    exists_measurable_le_lintegral_eq (μ := P) fun ω ↦ ‖Xh N ω - X ω‖ₑ
  have hCS : ∫⁻ ω, f ω ∂P ≤ (∫⁻ ω, f ω ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := by
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hfm.aemeasurable
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simpa [lintegral_const, measure_univ] using this
  have hsq : ∫⁻ ω, f ω ^ (2 : ℝ) ∂P ≤ ∫⁻ ω, ‖Xh N ω - X ω‖ₑ ^ 2 ∂P :=
    lintegral_mono fun ω ↦ by
      rw [ENNReal.rpow_two]
      exact pow_le_pow_left' (hf_le ω) 2
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  have hpow : 0 ≤ (N : ℝ) ^ (-(2 * γ)) := Real.rpow_nonneg hN'.le _
  have hbound : ∫⁻ ω, ‖Xh N ω - X ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (max C 0 * (N : ℝ) ^ (-(2 * γ))) :=
    (hC N hN hN₀).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left C 0) hpow))
  rw [hf_eq]
  calc ∫⁻ ω, f ω ∂P ≤ (∫⁻ ω, f ω ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := hCS
    _ ≤ (ENNReal.ofReal (max C 0 * (N : ℝ) ^ (-(2 * γ)))) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow (hsq.trans hbound) (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt (max C 0) * (N : ℝ) ^ (-γ)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC0 hpow) (by norm_num),
          Real.mul_rpow hC0 hpow, ← Real.rpow_mul hN'.le, Real.sqrt_eq_rpow]
        congr 3
        ring

/-- **Coupled payoff differences under a Lipschitz payoff.** Let `P` be a measure, `X`, `Y` and
`Z` real functions on its space with `X` and `Y` almost everywhere measurable, and `g` a
`K`-Lipschitz function. Then
$$\mathbb E\,|g(Y) - g(Z)|^2 \le 2 K^2 \bigl(\mathbb E\,|Y - X|^2 + \mathbb E\,|Z - X|^2\bigr).$$
With `X` the value $X_T$ of the solution and `Y`, `Z` the values at time $T$ of a fine and a
coarse approximation on the same probability space, a mean-square bound for each approximation
bounds the second moment of the difference of their payoffs; for `g = id` and `K = 1`, it
bounds $\mathbb E\,|Y - Z|^2$.

Source: [M. B. Giles, *Multilevel Monte Carlo methods* (§5.1, p. 29)][giles2015multilevel] bounds
the variance of $P - P_\ell$ by $K^2\, \mathbb E\, \|S - \widehat S_\ell\|^2$ for a $K$-Lipschitz
payoff, and the variance of $P_\ell - P_{\ell - 1}$ by twice the sum of the variances of $P -
P_\ell$ and $P - P_{\ell - 1}$; this second-moment form is derived here.

Source claims: Giles states that under the usual conditions on the equation the Euler–Maruyama
approximation with step $h$ satisfies $\mathbb E\,\|S - \widehat S\|^2 = O(h)$, so that for a
Lipschitz payoff the variance of $P_\ell - P_{\ell - 1}$ is $O(h_\ell)$ (§5.1, p. 29). -/
theorem lintegral_eNorm_lipschitz_sub_sq_le {P : Measure Ω} {X Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {g : ℝ → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) :
    ∫⁻ ω, ‖g (Y ω) - g (Z ω)‖ₑ ^ 2 ∂P ≤
      2 * (K : ℝ≥0∞) ^ 2 * (∫⁻ ω, ‖Y ω - X ω‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖Z ω - X ω‖ₑ ^ 2 ∂P) := by
  have hpt : ∀ ω, ‖g (Y ω) - g (Z ω)‖ₑ ^ 2 ≤
      2 * (K : ℝ≥0∞) ^ 2 * (‖Y ω - X ω‖ₑ ^ 2 + ‖Z ω - X ω‖ₑ ^ 2) := by
    intro ω
    have h1 : ‖g (Y ω) - g (Z ω)‖ₑ ≤ (K : ℝ≥0∞) * (‖Y ω - X ω‖ₑ + ‖Z ω - X ω‖ₑ) := by
      rw [← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub]
      calc edist (g (Y ω)) (g (Z ω)) ≤ K * edist (Y ω) (Z ω) := hg.edist_le_mul _ _
        _ ≤ K * (edist (Y ω) (X ω) + edist (Z ω) (X ω)) := by
            gcongr
            rw [edist_comm (Z ω)]
            exact edist_triangle _ _ _
    have h2 : (‖Y ω - X ω‖ₑ + ‖Z ω - X ω‖ₑ) ^ 2 ≤
        2 * (‖Y ω - X ω‖ₑ ^ 2 + ‖Z ω - X ω‖ₑ ^ 2) := by
      have := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖Y ω - X ω‖ₑ ‖Z ω - X ω‖ₑ
        (p := 2) (by norm_num)
      rwa [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_two, ENNReal.rpow_two,
        ENNReal.rpow_two] at this
    calc ‖g (Y ω) - g (Z ω)‖ₑ ^ 2 ≤ ((K : ℝ≥0∞) * (‖Y ω - X ω‖ₑ + ‖Z ω - X ω‖ₑ)) ^ 2 :=
          pow_le_pow_left' h1 2
      _ = (K : ℝ≥0∞) ^ 2 * (‖Y ω - X ω‖ₑ + ‖Z ω - X ω‖ₑ) ^ 2 := mul_pow _ _ _
      _ ≤ (K : ℝ≥0∞) ^ 2 * (2 * (‖Y ω - X ω‖ₑ ^ 2 + ‖Z ω - X ω‖ₑ ^ 2)) := by gcongr
      _ = 2 * (K : ℝ≥0∞) ^ 2 * (‖Y ω - X ω‖ₑ ^ 2 + ‖Z ω - X ω‖ₑ ^ 2) := by ring
  calc ∫⁻ ω, ‖g (Y ω) - g (Z ω)‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, 2 * (K : ℝ≥0∞) ^ 2 * (‖Y ω - X ω‖ₑ ^ 2 + ‖Z ω - X ω‖ₑ ^ 2) ∂P :=
        lintegral_mono hpt
    _ = 2 * (K : ℝ≥0∞) ^ 2 * (∫⁻ ω, ‖Y ω - X ω‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖Z ω - X ω‖ₑ ^ 2 ∂P) := by
        rw [lintegral_const_mul' _ _ (by finiteness)]
        congr 1
        exact lintegral_add_left' ((hY.sub hX).eNorm.pow_const 2) _

end MathlibExt.Probability.SDEScheme
