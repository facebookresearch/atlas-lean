/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Temporal differences with a nonlinear parametrization can diverge

On a Markov chain with three states, rewards $0$ and the uniform stationary law, the values
$V_\theta(s) = e^{\varepsilon\theta}\cos(\lambda\theta - 2\pi s/3)$ of one real parameter $\theta$
tend to the true values $0$ as $\theta \to -\infty$. Yet the expected temporal-difference update
$\theta' = \theta + \alpha\, g(\theta)$, with $g(\theta) = \sum_s \frac13\, \partial_\theta
V_\theta(s)\,(\gamma (PV_\theta)(s) - V_\theta(s))$, can push $\theta$ to $+\infty$, where the
values blow up. This example, for $\lambda = \sqrt3/2$ and small $\varepsilon > 0$, and its
divergence are due to Tsitsiklis and Van Roy (see the references). The parametrization is nonlinear,
the updates are on-policy, and when $g$ is positive no choice of nonnegative steps with an infinite
sum avoids the divergence.

## Statements

* `spiral_expectedTD_diverges`: the stationary law, the mean squared value, the exact
  direction $g(\theta) = e^{2\varepsilon\theta}(\pm\kappa - \delta)/2$ with
  $\kappa = \lambda\gamma\sqrt3/4$ and $\delta = \varepsilon(1 - \gamma/4)$ for the two orientations
  of the chain, and the divergence or the convergence to $-\infty$ of the iterations.

## Why it happens

As $\theta$ grows, the vector of values turns around the direction $(1, 1, 1)$ and grows by the
factor $e^{\varepsilon\theta}$: the curve of parameters is a spiral. For the chain that moves to the
previous state, the Bellman target $\gamma P V_\theta$ mixes $V_\theta$ with a copy of it rotated in
the direction in which the spiral turns as $\theta$ increases.

## Proof

* **Three angles.** The sums over the angles $\varphi_s = \lambda\theta - 2\pi s/3$ of
  $\cos^2\varphi_s$, of $\sin\varphi_s\cos\varphi_s$, of $\cos\varphi_s\cos\varphi_{s'}$ and of
  $\sin\varphi_s\cos\varphi_{s'}$ over neighbours $s'$ are $\frac32$, $0$, $-\frac34$ and
  $\mp\frac{3\sqrt3}{4}$; they give the direction exactly.
* **Iterations.** The direction has a constant sign. When it is positive, it is at least its value
  at the start, and the steps add up to infinity. When it is negative and the iteration stays above
  a level $M$, the direction is at most its value at $M$, which gives a contradiction.

## References

* J. N. Tsitsiklis and B. Van Roy, *An Analysis of Temporal-Difference Learning with Function
  Approximation*, IEEE Transactions on Automatic Control 42(5), 1997, Section X, pp. 687–688, Figure
  1 (not read; unverified).
-/

@[expose] public section

open Real Filter Finset Topology

namespace Cslib.Algorithms.Lean.MarkovDecision

/-! ### The chain, the values and the direction -/

/-- **Chain on three states that stays or moves by a fixed step.** For $d \in \{0, 1, 2\}$ and
states $s, s' \in \{0, 1, 2\}$, with sums taken modulo $3$, let $P_d(s, s') = \frac12 [s' = s] +
\frac12 [s' = s + d]$, where $[\cdot]$ is $1$ when the condition holds and $0$ otherwise: the chain
stays at $s$ with probability $\frac12$ and moves to $s + d$ with probability $\frac12$, and for
$d = 0$ it stays with probability $1$.

Source: for $d = 2$, that is a step to the previous state, the chain of J. N. Tsitsiklis and B. Van
Roy, *An Analysis of Temporal-Difference Learning with Function Approximation*, IEEE Transactions on
Automatic Control 42(5), 1997, Section X, pp. 687–688, Figure 1 (not read; unverified); here for
every step $d$. -/
noncomputable def rotationChain (d : Fin 3) (s s' : Fin 3) : ℝ :=
  (if s' = s then 1 / 2 else 0) + (if s' = s + d then 1 / 2 else 0)

/-- **Values on a spiral.** For real numbers $\varepsilon$, $\lambda$ and $\theta$ and a state $s
\in \{0, 1, 2\}$, $V_\theta(s) = e^{\varepsilon\theta} \cos(\lambda\theta - 2\pi s / 3)$.

Source: the values on a spiral of J. N. Tsitsiklis and B. Van Roy, *An Analysis of
Temporal-Difference Learning with Function Approximation*, IEEE Transactions on Automatic Control
42(5), 1997, Section X, pp. 687–688, Figure 1 (not read; unverified), which has $\lambda =
\sqrt3/2$; here for every real $\varepsilon$ and $\lambda$. -/
noncomputable def spiralValue (ε lam θ : ℝ) (s : Fin 3) : ℝ :=
  Real.exp (ε * θ) * Real.cos (lam * θ - 2 * π * (s : ℕ) / 3)

/-- **Expected temporal-difference direction with rewards $0$ under the uniform law on three
states.** For a real matrix $P(s, s')$ on the states $s, s' \in \{0, 1, 2\}$, a real $\gamma$ and
real values $V_\theta(s)$ that depend on a real parameter $\theta$, $g(\theta) = \sum_s \frac13\,
\partial_\theta V_\theta(s)\, \bigl(\gamma \sum_{s'} P(s, s')\, V_\theta(s') - V_\theta(s)\bigr)$,
where the derivative is read as $0$ at the parameters where $\theta \mapsto V_\theta(s)$ is not
differentiable.

Source: the expected direction of temporal differences TD(0) of J. N. Tsitsiklis and B. Van Roy, *An
Analysis of Temporal-Difference Learning with Function Approximation*, IEEE Transactions on
Automatic Control 42(5), 1997, Section X, pp. 687–688, Figure 1 (not read; unverified), with rewards
$0$; here for every real matrix $P$, every real $\gamma$ and every family of values. -/
noncomputable def expectedTDDirection (P : Fin 3 → Fin 3 → ℝ) (γ : ℝ) (V : ℝ → Fin 3 → ℝ)
    (θ : ℝ) : ℝ :=
  ∑ s, 1 / 3 * deriv (fun θ ↦ V θ s) θ * (γ * ∑ s', P s s' * V θ s' - V θ s)

-- The next value under the chain is the average of the value of the state and of its neighbour.
private theorem sum_rotationChain_mul (d s : Fin 3) (v : Fin 3 → ℝ) :
    ∑ s', rotationChain d s s' * v s' = v s / 2 + v (s + d) / 2 := by
  simp only [rotationChain, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-! ### Three angles -/

-- `cos (2π/3) = -1/2`.
private theorem cos_two_pi_div_three : Real.cos (2 * π / 3) = -(1 / 2) := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

-- `sin (2π/3) = √3/2`.
private theorem sin_two_pi_div_three : Real.sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

-- `cos (4π/3) = -1/2`.
private theorem cos_four_pi_div_three : Real.cos (4 * π / 3) = -(1 / 2) := by
  rw [show 4 * π / 3 = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]

-- `sin (4π/3) = -√3/2`.
private theorem sin_four_pi_div_three : Real.sin (4 * π / 3) = -(√3 / 2) := by
  rw [show 4 * π / 3 = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]

-- The cosine of `x - 2π/3`.
private theorem cos_sub_two (x : ℝ) :
    Real.cos (x - 2 * π / 3) = -(Real.cos x / 2) + √3 / 2 * Real.sin x := by
  rw [Real.cos_sub, cos_two_pi_div_three, sin_two_pi_div_three]
  ring

-- The sine of `x - 2π/3`.
private theorem sin_sub_two (x : ℝ) :
    Real.sin (x - 2 * π / 3) = -(Real.sin x / 2) - √3 / 2 * Real.cos x := by
  rw [Real.sin_sub, cos_two_pi_div_three, sin_two_pi_div_three]
  ring

-- The cosine of `x - 4π/3`.
private theorem cos_sub_four (x : ℝ) :
    Real.cos (x - 4 * π / 3) = -(Real.cos x / 2) - √3 / 2 * Real.sin x := by
  rw [Real.cos_sub, cos_four_pi_div_three, sin_four_pi_div_three]
  ring

-- The sine of `x - 4π/3`.
private theorem sin_sub_four (x : ℝ) :
    Real.sin (x - 4 * π / 3) = -(Real.sin x / 2) + √3 / 2 * Real.cos x := by
  rw [Real.sin_sub, cos_four_pi_div_three, sin_four_pi_div_three]
  ring

-- The sum of the squared cosines of the three angles `x`, `x - 2π/3`, `x - 4π/3`.
private theorem sum_cos_sq (x : ℝ) :
    Real.cos x ^ 2 + Real.cos (x - 2 * π / 3) ^ 2 + Real.cos (x - 4 * π / 3) ^ 2 = 3 / 2 := by
  rw [cos_sub_two, cos_sub_four]
  have hcs := Real.sin_sq_add_cos_sq x
  have hr : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (3 / 2) * hcs + (Real.sin x ^ 2 / 2) * hr

-- The sum of the products of the sine and the cosine of each of the three angles.
private theorem sum_sin_mul_cos (x : ℝ) :
    Real.sin x * Real.cos x + Real.sin (x - 2 * π / 3) * Real.cos (x - 2 * π / 3) +
      Real.sin (x - 4 * π / 3) * Real.cos (x - 4 * π / 3) = 0 := by
  rw [cos_sub_two, cos_sub_four, sin_sub_two, sin_sub_four]
  have hr : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (-(Real.cos x * Real.sin x / 2)) * hr

-- The sum of the products of the cosines of neighbouring angles.
private theorem sum_cos_mul_cos (x : ℝ) :
    Real.cos x * Real.cos (x - 4 * π / 3) + Real.cos (x - 2 * π / 3) * Real.cos x +
      Real.cos (x - 4 * π / 3) * Real.cos (x - 2 * π / 3) = -(3 / 4) := by
  rw [cos_sub_two, cos_sub_four]
  have hcs := Real.sin_sq_add_cos_sq x
  have hr : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (-(3 / 4)) * hcs + (-(Real.sin x ^ 2 / 4)) * hr

-- The sum of the sine of each angle times the cosine of the angle of the previous state.
private theorem sum_sin_mul_cos_prev (x : ℝ) :
    Real.sin x * Real.cos (x - 4 * π / 3) + Real.sin (x - 2 * π / 3) * Real.cos x +
      Real.sin (x - 4 * π / 3) * Real.cos (x - 2 * π / 3) = -(3 * √3 / 4) := by
  rw [cos_sub_two, cos_sub_four, sin_sub_two, sin_sub_four]
  have hcs := Real.sin_sq_add_cos_sq x
  have hr : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (Real.cos x * Real.sin x / 4) * hr + (-(3 * √3 / 4)) * hcs

-- The sum of the sine of each angle times the cosine of the angle of the next state.
private theorem sum_sin_mul_cos_next (x : ℝ) :
    Real.sin x * Real.cos (x - 2 * π / 3) + Real.sin (x - 2 * π / 3) * Real.cos (x - 4 * π / 3) +
      Real.sin (x - 4 * π / 3) * Real.cos x = 3 * √3 / 4 := by
  rw [cos_sub_two, cos_sub_four, sin_sub_two, sin_sub_four]
  have hcs := Real.sin_sq_add_cos_sq x
  have hr : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (Real.cos x * Real.sin x / 4) * hr + (3 * √3 / 4) * hcs

/-! ### The direction -/

-- The derivative of the value of a state in the parameter.
private theorem deriv_spiralValue (ε lam θ : ℝ) (s : Fin 3) :
    deriv (fun θ ↦ spiralValue ε lam θ s) θ =
      Real.exp (ε * θ) * (ε * Real.cos (lam * θ - 2 * π * (s : ℕ) / 3) -
        lam * Real.sin (lam * θ - 2 * π * (s : ℕ) / 3)) := by
  have h1 : HasDerivAt (fun θ ↦ Real.exp (ε * θ)) (Real.exp (ε * θ) * ε) θ := by
    simpa using ((hasDerivAt_id θ).const_mul ε).exp
  have h2 : HasDerivAt (fun θ ↦ Real.cos (lam * θ - 2 * π * (s : ℕ) / 3))
      (-Real.sin (lam * θ - 2 * π * (s : ℕ) / 3) * lam) θ := by
    simpa using (((hasDerivAt_id θ).const_mul lam).sub_const (2 * π * (s : ℕ) / 3)).cos
  have h3 : HasDerivAt (fun θ ↦ spiralValue ε lam θ s)
      (Real.exp (ε * θ) * ε * Real.cos (lam * θ - 2 * π * (s : ℕ) / 3) +
        Real.exp (ε * θ) * (-Real.sin (lam * θ - 2 * π * (s : ℕ) / 3) * lam)) θ := h1.mul h2
  rw [h3.deriv]
  ring

-- The angle of the state `0`.
private theorem angle_zero (x : ℝ) : x - 2 * π * (((0 : Fin 3) : ℕ) : ℝ) / 3 = x := by simp

-- The angle of the state `1`.
private theorem angle_one (x : ℝ) :
    x - 2 * π * (((1 : Fin 3) : ℕ) : ℝ) / 3 = x - 2 * π / 3 := by simp

-- The angle of the state `2`.
private theorem angle_two (x : ℝ) :
    x - 2 * π * (((2 : Fin 3) : ℕ) : ℝ) / 3 = x - 4 * π / 3 := by
  simp only [Fin.val_two, Nat.cast_ofNat]
  ring

-- `e^{2εθ} = (e^{εθ})²`.
private theorem exp_two_mul (ε θ : ℝ) : Real.exp (2 * ε * θ) = Real.exp (ε * θ) ^ 2 := by
  rw [sq, ← Real.exp_add]
  ring_nf

-- The direction for the chain that moves from `s` to `s - 1`.
private theorem expectedTDDirection_prev (γ ε lam θ : ℝ) :
    expectedTDDirection (rotationChain (-1)) γ (spiralValue ε lam) θ =
      Real.exp (2 * ε * θ) / 2 * (lam * γ * √3 / 4 - ε * (1 - γ / 4)) := by
  simp only [expectedTDDirection, sum_rotationChain_mul]
  simp only [deriv_spiralValue, Fin.sum_univ_three]
  have e0 : (0 : Fin 3) + -1 = 2 := by decide
  have e1 : (1 : Fin 3) + -1 = 0 := by decide
  have e2 : (2 : Fin 3) + -1 = 1 := by decide
  simp only [e0, e1, e2, spiralValue, angle_zero, angle_one, angle_two, exp_two_mul]
  linear_combination (Real.exp (ε * θ) ^ 2 / 3) * (ε * (γ / 2 - 1) * sum_cos_sq (lam * θ) +
    ε * (γ / 2) * sum_cos_mul_cos (lam * θ) - lam * (γ / 2 - 1) * sum_sin_mul_cos (lam * θ) -
    lam * (γ / 2) * sum_sin_mul_cos_prev (lam * θ))

-- The direction for the chain that moves from `s` to `s + 1`.
private theorem expectedTDDirection_next (γ ε lam θ : ℝ) :
    expectedTDDirection (rotationChain 1) γ (spiralValue ε lam) θ =
      Real.exp (2 * ε * θ) / 2 * (-(lam * γ * √3 / 4) - ε * (1 - γ / 4)) := by
  simp only [expectedTDDirection, sum_rotationChain_mul]
  simp only [deriv_spiralValue, Fin.sum_univ_three]
  have e0 : (0 : Fin 3) + 1 = 1 := by decide
  have e1 : (1 : Fin 3) + 1 = 2 := by decide
  have e2 : (2 : Fin 3) + 1 = 0 := by decide
  simp only [e0, e1, e2, spiralValue, angle_zero, angle_one, angle_two, exp_two_mul]
  linear_combination (Real.exp (ε * θ) ^ 2 / 3) * (ε * (γ / 2 - 1) * sum_cos_sq (lam * θ) +
    ε * (γ / 2) * sum_cos_mul_cos (lam * θ) - lam * (γ / 2 - 1) * sum_sin_mul_cos (lam * θ) -
    lam * (γ / 2) * sum_sin_mul_cos_next (lam * θ))

/-! ### The iterations -/

-- With a direction `e^{2εθ} c / 2` with `c > 0`, the iteration tends to `+∞`.
private theorem tendsto_atTop_of_pos {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) {g : ℝ → ℝ}
    (hg : ∀ θ, g θ = Real.exp (2 * ε * θ) / 2 * c) {α θ : ℕ → ℝ} (hα0 : ∀ n, 0 ≤ α n)
    (hα : Tendsto (fun N ↦ ∑ n ∈ range N, α n) atTop atTop)
    (hθ : ∀ n, θ (n + 1) = θ n + α n * g (θ n)) : Tendsto θ atTop atTop := by
  have hgpos : ∀ x, 0 ≤ g x := fun x ↦ by rw [hg]; positivity
  have hmono : Monotone θ := monotone_nat_of_le_succ fun n ↦ by
    rw [hθ]
    nlinarith [hα0 n, hgpos (θ n)]
  set κ := Real.exp (2 * ε * θ 0) / 2 * c with hκ
  have hκ0 : 0 < κ := by positivity
  have hgκ : ∀ n, κ ≤ g (θ n) := fun n ↦ by
    rw [hg, hκ]
    have : Real.exp (2 * ε * θ 0) ≤ Real.exp (2 * ε * θ n) :=
      Real.exp_le_exp.2 (by nlinarith [hmono (Nat.zero_le n)])
    nlinarith
  have hlow : ∀ N, θ 0 + κ * ∑ n ∈ range N, α n ≤ θ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, hθ]
      nlinarith [mul_le_mul_of_nonneg_left (hgκ N) (hα0 N)]
  refine tendsto_atTop_mono hlow ?_
  exact tendsto_atTop_add_const_left _ _ (hα.const_mul_atTop hκ0)

-- With a direction `e^{2εθ} c / 2` with `c < 0`, the iteration tends to `-∞`.
private theorem tendsto_atBot_of_neg {ε c : ℝ} (hε : 0 < ε) (hc : c < 0) {g : ℝ → ℝ}
    (hg : ∀ θ, g θ = Real.exp (2 * ε * θ) / 2 * c) {α θ : ℕ → ℝ} (hα0 : ∀ n, 0 ≤ α n)
    (hα : Tendsto (fun N ↦ ∑ n ∈ range N, α n) atTop atTop)
    (hθ : ∀ n, θ (n + 1) = θ n + α n * g (θ n)) : Tendsto θ atTop atBot := by
  have hgneg : ∀ x, g x ≤ 0 := fun x ↦ by
    rw [hg]
    have : 0 < Real.exp (2 * ε * x) / 2 := by positivity
    nlinarith
  have hanti : Antitone θ := antitone_nat_of_succ_le fun n ↦ by
    rw [hθ]
    nlinarith [hα0 n, hgneg (θ n)]
  rw [tendsto_atBot]
  intro M
  -- some term is at most `M`
  have hex : ∃ N, θ N ≤ M := by
    by_contra hcon
    push Not at hcon
    set κ := Real.exp (2 * ε * M) / 2 * c with hκ
    have hκ0 : κ < 0 := by
      have : 0 < Real.exp (2 * ε * M) / 2 := by positivity
      nlinarith
    have hgκ : ∀ n, g (θ n) ≤ κ := fun n ↦ by
      rw [hg, hκ]
      have : Real.exp (2 * ε * M) ≤ Real.exp (2 * ε * θ n) :=
        Real.exp_le_exp.2 (by nlinarith [hcon n])
      nlinarith
    have hup : ∀ N, θ N ≤ θ 0 + κ * ∑ n ∈ range N, α n := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, hθ]
        nlinarith [mul_le_mul_of_nonneg_left (hgκ N) (hα0 N)]
    have hlim : Tendsto (fun N ↦ θ 0 + κ * ∑ n ∈ range N, α n) atTop atBot :=
      tendsto_atBot_add_const_left _ _ (hα.const_mul_atTop_of_neg hκ0)
    obtain ⟨N, hN⟩ := (tendsto_atBot.1 hlim M).exists
    exact absurd ((hup N).trans hN) (not_le.2 (hcon N))
  obtain ⟨N, hN⟩ := hex
  exact Filter.eventually_atTop.2 ⟨N, fun n hn ↦ (hanti hn).trans hN⟩

-- The values tend to `0` when the parameter tends to `-∞`.
private theorem tendsto_spiralValue_zero {ι : Type*} {ε lam : ℝ} (hε : 0 < ε) {l : Filter ι}
    {θ : ι → ℝ}
    (hθ : Tendsto θ l atBot) (s : Fin 3) :
    Tendsto (fun i ↦ spiralValue ε lam (θ i) s) l (𝓝 0) := by
  have hexp : Tendsto (fun i ↦ Real.exp (ε * θ i)) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hθ.const_mul_atBot hε)
  refine squeeze_zero_norm (fun i ↦ ?_) hexp
  rw [spiralValue, Real.norm_eq_abs, abs_mul, Real.abs_exp]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

-- The mean squared value is `e^{2εθ}/2`.
private theorem mean_sq_spiralValue (ε lam θ : ℝ) :
    1 / 3 * ∑ s, spiralValue ε lam θ s ^ 2 = Real.exp (2 * ε * θ) / 2 := by
  simp only [Fin.sum_univ_three, spiralValue, angle_zero, angle_one, angle_two, exp_two_mul]
  linear_combination (Real.exp (ε * θ) ^ 2 / 3) * sum_cos_sq (lam * θ)

/-! ### The theorem -/

/-- **Temporal differences with a nonlinear parametrization can diverge although the values
tend to $0$ at one end.** On the three states $s = 0, 1, 2$ (modulo $3$), the chain $P$ stays with
probability $\frac12$ and moves to the previous state $s - 1$ with probability $\frac12$; the
chain $P'$ stays with probability $\frac12$ and moves to the next state $s + 1$ with probability
$\frac12$. For a discount $0 \le \gamma < 1$, a rate $\varepsilon > 0$ and a frequency
$\lambda \ge 0$, the values of one real parameter $\theta$ are
$V_\theta(s) = e^{\varepsilon\theta}\cos(\lambda\theta - 2\pi s/3)$, and the expected
temporal-difference direction with rewards $0$ under the uniform law on the states is
$$g_P(\theta) = \sum_s \frac13\, \partial_\theta V_\theta(s)\,
\Big(\gamma \sum_{s'} P(s, s')\, V_\theta(s') - V_\theta(s)\Big).$$
The iterations considered are $\theta_{n+1} = \theta_n + \alpha_n g(\theta_n)$ from any
$\theta_0$, with steps $\alpha_n \ge 0$ whose sum is infinite.

1. Each row of $P$ and of $P'$ sums to $1$, and the uniform law is stationary for both.
2. $\frac13 \sum_s V_\theta(s)^2 = e^{2\varepsilon\theta}/2$, and every $V_\theta(s)$ tends to $0$
   as $\theta \to -\infty$.
3. With $\kappa = \lambda\gamma\sqrt3/4$ and $\delta = \varepsilon(1 - \gamma/4)$,
   $g_P(\theta) = \frac{e^{2\varepsilon\theta}}{2}(\kappa - \delta)$ and
   $g_{P'}(\theta) = \frac{e^{2\varepsilon\theta}}{2}(-\kappa - \delta)$.
4. If $\lambda\gamma\sqrt3 > \varepsilon(4 - \gamma)$, the iteration with $g_P$ tends to $+\infty$
   and $\frac13 \sum_s V_{\theta_n}(s)^2$ tends to $+\infty$: the mean of the squared values,
   whose limit as $\theta \to -\infty$ is $0$, tends to infinity.
5. If $\lambda\gamma\sqrt3 < \varepsilon(4 - \gamma)$, the iteration with $g_P$ tends to $-\infty$
   and every $V_{\theta_n}(s)$ tends to $0$.
6. The iteration with $g_{P'}$ tends to $-\infty$ and every $V_{\theta_n}(s)$ tends to $0$.

Source: for $\lambda = \sqrt3/2$ and small $\varepsilon > 0$, the example and its divergence are
known: the chain $P$, the uniform stationary law, the values on a spiral, the expected direction of
temporal differences TD(0) and a proof that it is positive, so that $\theta_n$ and the values tend
to infinity, are in J. N. Tsitsiklis and B. Van Roy, *An Analysis of Temporal-Difference Learning
with Function Approximation*, IEEE Transactions on Automatic Control 42(5), 1997, Section X, pp.
687–688, Figure 1 (not read; unverified). Derived here: the exact directions of item 3, the
threshold $\lambda\gamma\sqrt3$ against $\varepsilon(4 - \gamma)$ in items 4 and 5 for every
$\lambda \ge 0$, the iterations with discrete steps, and items 5 and 6 (the opposite inequality and
the chain to $s + 1$), with their proofs. -/
theorem spiral_expectedTD_diverges (γ ε lam : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hε : 0 < ε)
    (hlam : 0 ≤ lam) :
    ((∀ d s, ∑ s', rotationChain d s s' = 1) ∧
      ∀ d s', ∑ s, 1 / 3 * rotationChain d s s' = 1 / 3) ∧
    ((∀ θ, 1 / 3 * ∑ s, spiralValue ε lam θ s ^ 2 = Real.exp (2 * ε * θ) / 2) ∧
      ∀ s, Tendsto (fun θ ↦ spiralValue ε lam θ s) atBot (𝓝 0)) ∧
    ((∀ θ, expectedTDDirection (rotationChain (-1)) γ (spiralValue ε lam) θ =
        Real.exp (2 * ε * θ) / 2 * (lam * γ * √3 / 4 - ε * (1 - γ / 4))) ∧
      ∀ θ, expectedTDDirection (rotationChain 1) γ (spiralValue ε lam) θ =
        Real.exp (2 * ε * θ) / 2 * (-(lam * γ * √3 / 4) - ε * (1 - γ / 4))) ∧
    (ε * (4 - γ) < lam * γ * √3 → ∀ α θ : ℕ → ℝ, (∀ n, 0 ≤ α n) →
      Tendsto (fun N ↦ ∑ n ∈ range N, α n) atTop atTop →
      (∀ n, θ (n + 1) = θ n +
        α n * expectedTDDirection (rotationChain (-1)) γ (spiralValue ε lam) (θ n)) →
      Tendsto θ atTop atTop ∧
        Tendsto (fun n ↦ 1 / 3 * ∑ s, spiralValue ε lam (θ n) s ^ 2) atTop atTop) ∧
    (lam * γ * √3 < ε * (4 - γ) → ∀ α θ : ℕ → ℝ, (∀ n, 0 ≤ α n) →
      Tendsto (fun N ↦ ∑ n ∈ range N, α n) atTop atTop →
      (∀ n, θ (n + 1) = θ n +
        α n * expectedTDDirection (rotationChain (-1)) γ (spiralValue ε lam) (θ n)) →
      Tendsto θ atTop atBot ∧ ∀ s, Tendsto (fun n ↦ spiralValue ε lam (θ n) s) atTop (𝓝 0)) ∧
    (∀ α θ : ℕ → ℝ, (∀ n, 0 ≤ α n) → Tendsto (fun N ↦ ∑ n ∈ range N, α n) atTop atTop →
      (∀ n, θ (n + 1) = θ n +
        α n * expectedTDDirection (rotationChain 1) γ (spiralValue ε lam) (θ n)) →
      Tendsto θ atTop atBot ∧ ∀ s, Tendsto (fun n ↦ spiralValue ε lam (θ n) s) atTop (𝓝 0)) := by
  refine ⟨⟨fun d s ↦ ?_, fun d s' ↦ ?_⟩, ⟨mean_sq_spiralValue ε lam,
    fun s ↦ tendsto_spiralValue_zero hε tendsto_id s⟩,
    ⟨expectedTDDirection_prev γ ε lam, expectedTDDirection_next γ ε lam⟩,
    fun h α θ hα0 hα hθ ↦ ?_, fun h α θ hα0 hα hθ ↦ ?_, fun α θ hα0 hα hθ ↦ ?_⟩
  · fin_cases d <;> fin_cases s <;> simp [rotationChain, Fin.sum_univ_three] <;> norm_num
  · fin_cases d <;> fin_cases s' <;> simp [rotationChain, Fin.sum_univ_three] <;> norm_num
  · have hc : 0 < lam * γ * √3 / 4 - ε * (1 - γ / 4) := by linarith
    have hT := tendsto_atTop_of_pos hε hc (expectedTDDirection_prev γ ε lam) hα0 hα hθ
    refine ⟨hT, ?_⟩
    simp only [mean_sq_spiralValue]
    exact (Real.tendsto_exp_atTop.comp
      (hT.const_mul_atTop (by positivity : (0 : ℝ) < 2 * ε))).atTop_div_const (by norm_num)
  · have hc : lam * γ * √3 / 4 - ε * (1 - γ / 4) < 0 := by linarith
    have hT := tendsto_atBot_of_neg hε hc (expectedTDDirection_prev γ ε lam) hα0 hα hθ
    exact ⟨hT, fun s ↦ tendsto_spiralValue_zero hε hT s⟩
  · have hc : -(lam * γ * √3 / 4) - ε * (1 - γ / 4) < 0 := by
      have : 0 ≤ lam * γ * √3 := by positivity
      nlinarith
    have hT := tendsto_atBot_of_neg hε hc (expectedTDDirection_next γ ε lam) hα0 hα hθ
    exact ⟨hT, fun s ↦ tendsto_spiralValue_zero hε hT s⟩

end Cslib.Algorithms.Lean.MarkovDecision
