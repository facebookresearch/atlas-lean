/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.SoftmaxEntropy
public import MathlibExt.Probability.FiniteProbability

/-!
# Sampling at another temperature in the policy gradient

A softmax policy on a finite set of answers has logits `θ` and probabilities `π = softmax θ`. The
answers are often sampled at a temperature `τ`, from `μ = softmax (θ / τ)`, while the update uses
the log-probabilities of `π` without importance weights. For a reward `r` and a baseline `b`, the
mean update direction is `d_z = E_{y ∼ μ}[(r(y) - b)(1{y = z} - π(z))]`, the expectation of
`(r(y) - b) ∇_θ log π(y)`. For `τ ≠ 0` it splits as

`d = τ ∇_θ E_μ[r] + (E_μ[r] - b)(μ - π)`.

With the mean reward of the samples as baseline, the update is `τ` times the gradient of the
expected reward of the sampling law `μ`; for `τ = 1`, where `μ = π`, it is the gradient for `π`.
With another baseline, the second term does not vanish in general, even for a constant reward `c`:
for every real `τ`, with `θ / 0 = 0`, the direction `(c - b)(μ - π)` vanishes exactly when `b = c`,
`τ = 1` or all logits are equal. For `c > b` and `0 < τ < 1`, the entropy of `π` has a nonpositive
derivative along it at the current logits, and the probability of every answer of largest logit does
not decrease, for every step size `η ≥ 0`; for `c > b` and `τ > 1` both signs are reversed. In this
sense, without a baseline a constant positive reward sharpens the policy when the sampling
temperature is between `0` and `1`.

## Statements

* `sampling_temperature_mean_update`: the decomposition and the case of the mean reward as
  baseline.
* `sampling_temperature_constant_reward`: the direction for a constant reward, when it vanishes,
  and its effect on the entropy and on the most likely answers.

## References

* R. J. Williams, *Simple Statistical Gradient-Following Algorithms for Connectionist
  Reinforcement Learning*, Machine Learning 8, 1992 (not read; unverified).
-/

@[expose] public section

open Finset MathlibExt.Probability.FiniteProbability
open Real (softmax negMulLog dotL)

namespace Cslib.MachineLearning.VerifiableRewards

/-! ### The mean update direction -/

-- The mean update direction at a coordinate:
-- `E_μ[(r - b)(1{y = z} - π z)] = μ z (r z - b) - π z (E_μ r - b)`.
private theorem direction_eq {Y : Type*} [Fintype Y] [DecidableEq Y] (μ π r : Y → ℝ)
    (hμ : ∑ y, μ y = 1) (b : ℝ) (z : Y) :
    expectation μ (fun y ↦ (r y - b) * ((if y = z then 1 else 0) - π z)) =
      μ z * (r z - b) - π z * (expectation μ r - b) := by
  simp only [expectation]
  have e : ∀ y, μ y * ((r y - b) * ((if y = z then 1 else 0) - π z)) =
      (if y = z then μ y * (r y - b) else 0) - π z * (μ y * r y) + π z * b * μ y := fun y ↦ by
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun y _ ↦ e y, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', ← Finset.mul_sum, ← Finset.mul_sum, hμ]
  simp only [mem_univ, ↓reduceIte]
  ring

/-! ### Chebyshev's sum inequality and the softmax -/

-- Two functions that increase together with `θ` vary in the same direction.
private theorem mul_nonneg_of_mono {Y : Type*} (θ f g : Y → ℝ)
    (hf : ∀ y z, θ y ≤ θ z → f y ≤ f z) (hg : ∀ y z, θ y ≤ θ z → g y ≤ g z) (y z : Y) :
    0 ≤ (f y - f z) * (g y - g z) := by
  rcases le_total (θ y) (θ z) with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hf y z h]) (by linarith [hg y z h])
  · exact mul_nonneg (by linarith [hf z y h]) (by linarith [hg z y h])

-- Chebyshev's sum inequality with weights: for `w ≥ 0` and `f`, `g` varying in the same
-- direction, `(∑ w f)(∑ w g) ≤ (∑ w)(∑ w f g)`.
private theorem chebyshev {Y : Type*} [Fintype Y] (w f g : Y → ℝ) (hw : ∀ y, 0 ≤ w y)
    (hfg : ∀ y z, 0 ≤ (f y - f z) * (g y - g z)) :
    (∑ y, w y * f y) * (∑ y, w y * g y) ≤ (∑ y, w y) * ∑ y, w y * f y * g y := by
  have h0 : 0 ≤ ∑ y, ∑ z, w y * w z * ((f y - f z) * (g y - g z)) :=
    Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun z _ ↦
      mul_nonneg (mul_nonneg (hw y) (hw z)) (hfg y z)
  have e : ∑ y, ∑ z, w y * w z * ((f y - f z) * (g y - g z)) =
      ∑ y, ∑ z, ((w y * f y * g y) * w z + w y * (w z * f z * g z) -
        (w y * f y) * (w z * g z) - (w y * g y) * (w z * f z)) :=
    Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
  rw [e] at h0
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul_sum] at h0
  linarith

-- Raising every logit by at most the increase of the logit of `m` raises the probability of `m`.
private theorem softmax_le_softmax_add {Y : Type*} [Fintype Y] (θ v : Y → ℝ) {m : Y}
    (hv : ∀ y, v y ≤ v m) : softmax θ m ≤ softmax (θ + v) m := by
  have hY : Nonempty Y := ⟨m⟩
  have h1 : 0 < ∑ j, Real.exp (θ j) := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) univ_nonempty
  have h2 : 0 < ∑ j, Real.exp (θ j + v j) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) univ_nonempty
  simp only [softmax, Pi.add_apply]
  rw [div_le_div_iff₀ h1 h2, Real.exp_add, mul_assoc, mul_comm (Real.exp (v m))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun y _ ↦ by
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hv y)) (Real.exp_pos _).le

-- Lowering every logit by at most the decrease of the logit of `m` lowers the probability of
-- `m`.
private theorem softmax_add_le_softmax {Y : Type*} [Fintype Y] (θ v : Y → ℝ) {m : Y}
    (hv : ∀ y, v m ≤ v y) : softmax (θ + v) m ≤ softmax θ m := by
  have h := softmax_le_softmax_add (θ + v) (-v) (m := m) fun y ↦ by
    simp only [Pi.neg_apply]; linarith [hv y]
  simpa using h

/-! ### The covariance of the logits and the change of probabilities -/

-- With `μ = π ρ`, the covariance `Cov_π(θ, μ - π)`, multiplied by `∑ π²`, splits into a
-- covariance under the weights `π²` and a product of two covariances under `π`.
private theorem cov_identity {Y : Type*} [Fintype Y] (π μ ρ θ : Y → ℝ)
    (hμ : ∀ y, μ y = π y * ρ y) :
    (∑ y, π y ^ 2) * (∑ y, π y * θ y * (μ y - π y) -
        (∑ y, π y * θ y) * ∑ y, π y * (μ y - π y)) =
      ((∑ y, π y ^ 2) * (∑ y, π y ^ 2 * ρ y * θ y) -
          (∑ y, π y ^ 2 * ρ y) * (∑ y, π y ^ 2 * θ y)) +
        ((∑ y, π y ^ 2 * ρ y) - ∑ y, π y ^ 2) *
          ((∑ y, π y ^ 2 * θ y) - (∑ y, π y * θ y) * ∑ y, π y ^ 2) := by
  have e1 : ∑ y, π y * θ y * (μ y - π y) = ∑ y, π y ^ 2 * ρ y * θ y - ∑ y, π y ^ 2 * θ y := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [hμ]; ring
  have e2 : ∑ y, π y * (μ y - π y) = ∑ y, π y ^ 2 * ρ y - ∑ y, π y ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [hμ]; ring
  rw [e1, e2]
  ring

-- The three covariances of the identity, as sums: `∑ π² ≤ ∑ π² ρ` and `(∑ π θ)(∑ π²) ≤ ∑ π² θ`
-- when `π` and `ρ`, resp. `π` and `θ`, vary in the same direction, for `∑ π = ∑ π ρ = 1`.
private theorem cov_pi {Y : Type*} [Fintype Y] (π f : Y → ℝ) (hπ0 : ∀ y, 0 ≤ π y)
    (hπ1 : ∑ y, π y = 1) (hf : ∀ y z, 0 ≤ (π y - π z) * (f y - f z)) :
    (∑ y, π y ^ 2) * (∑ y, π y * f y) ≤ ∑ y, π y ^ 2 * f y := by
  have h := chebyshev π π f hπ0 hf
  simp only [hπ1, one_mul, ← sq] at h
  exact h

-- The sign of `Cov_π(θ, μ - π)` when `μ = π ρ` with `ρ` increasing in `θ`: nonnegative.
private theorem cov_nonneg {Y : Type*} [Fintype Y] (π μ ρ θ : Y → ℝ) (hπ0 : ∀ y, 0 < π y)
    (hπ1 : ∑ y, π y = 1) (hρ1 : ∑ y, π y * ρ y = 1) (hμ : ∀ y, μ y = π y * ρ y)
    (hπ : ∀ y z, θ y ≤ θ z → π y ≤ π z) (hρ : ∀ y z, θ y ≤ θ z → ρ y ≤ ρ z) :
    0 ≤ ∑ y, π y * θ y * (μ y - π y) - (∑ y, π y * θ y) * ∑ y, π y * (μ y - π y) := by
  have hid := cov_identity π μ ρ θ hμ
  have h1 := chebyshev (fun y ↦ π y ^ 2) ρ θ (fun y ↦ sq_nonneg _)
    (mul_nonneg_of_mono θ ρ θ hρ fun _ _ h ↦ h)
  have h2 := cov_pi π ρ (fun y ↦ (hπ0 y).le) hπ1 (mul_nonneg_of_mono θ π ρ hπ hρ)
  have h3 := cov_pi π θ (fun y ↦ (hπ0 y).le) hπ1 (mul_nonneg_of_mono θ π θ hπ fun _ _ h ↦ h)
  rw [hρ1, mul_one] at h2
  beta_reduce at h1
  have hW : 0 < ∑ y, π y ^ 2 := by
    obtain ⟨y⟩ : Nonempty Y := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp [Finset.univ_eq_empty] at hπ1
    exact Finset.sum_pos (fun y _ ↦ by have := hπ0 y; positivity) ⟨y, mem_univ y⟩
  have hprod : 0 ≤ ((∑ y, π y ^ 2 * ρ y) - ∑ y, π y ^ 2) *
      ((∑ y, π y ^ 2 * θ y) - (∑ y, π y * θ y) * ∑ y, π y ^ 2) :=
    mul_nonneg (by linarith) (by linarith [mul_comm (∑ y, π y * θ y) (∑ y, π y ^ 2)])
  have : 0 ≤ (∑ y, π y ^ 2) * (∑ y, π y * θ y * (μ y - π y) -
      (∑ y, π y * θ y) * ∑ y, π y * (μ y - π y)) := by
    rw [hid]; linarith
  exact (mul_nonneg_iff_of_pos_left hW).1 this

-- The sign of `Cov_π(θ, μ - π)` when `μ = π ρ` with `ρ` decreasing in `θ`: nonpositive.
private theorem cov_nonpos {Y : Type*} [Fintype Y] (π μ ρ θ : Y → ℝ) (hπ0 : ∀ y, 0 < π y)
    (hπ1 : ∑ y, π y = 1) (hρ1 : ∑ y, π y * ρ y = 1) (hμ : ∀ y, μ y = π y * ρ y)
    (hπ : ∀ y z, θ y ≤ θ z → π y ≤ π z) (hρ : ∀ y z, θ y ≤ θ z → ρ z ≤ ρ y) :
    ∑ y, π y * θ y * (μ y - π y) - (∑ y, π y * θ y) * ∑ y, π y * (μ y - π y) ≤ 0 := by
  have hid := cov_identity π μ ρ θ hμ
  have hρ' : ∀ y z, θ y ≤ θ z → -ρ y ≤ -ρ z := fun y z h ↦ neg_le_neg (hρ y z h)
  have h1 := chebyshev (fun y ↦ π y ^ 2) (fun y ↦ -ρ y) θ (fun y ↦ sq_nonneg _)
    (mul_nonneg_of_mono θ _ θ hρ' fun _ _ h ↦ h)
  have h2 := cov_pi π (fun y ↦ -ρ y) (fun y ↦ (hπ0 y).le) hπ1 (mul_nonneg_of_mono θ π _ hπ hρ')
  have h3 := cov_pi π θ (fun y ↦ (hπ0 y).le) hπ1 (mul_nonneg_of_mono θ π θ hπ fun _ _ h ↦ h)
  beta_reduce at h1 h2
  simp only [mul_neg, Finset.sum_neg_distrib, neg_mul] at h1 h2
  rw [hρ1] at h2
  have hW : 0 < ∑ y, π y ^ 2 := by
    obtain ⟨y⟩ : Nonempty Y := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp [Finset.univ_eq_empty] at hπ1
    exact Finset.sum_pos (fun y _ ↦ by have := hπ0 y; positivity) ⟨y, mem_univ y⟩
  have hprod : ((∑ y, π y ^ 2 * ρ y) - ∑ y, π y ^ 2) *
      ((∑ y, π y ^ 2 * θ y) - (∑ y, π y * θ y) * ∑ y, π y ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith [mul_comm (∑ y, π y * θ y) (∑ y, π y ^ 2)])
  have : (∑ y, π y ^ 2) * (∑ y, π y * θ y * (μ y - π y) -
      (∑ y, π y * θ y) * ∑ y, π y * (μ y - π y)) ≤ 0 := by
    rw [hid]; linarith
  exact nonpos_of_mul_nonpos_right this hW

/-- **For sampling at a temperature $\tau \ne 0$, the mean policy-gradient update without importance
weights is $\tau$ times the gradient of the expected reward of the sampling law, plus the error of
the baseline times the difference of the two laws.** Let $Y$ be a finite set of answers, $\theta \in
\mathbb{R}^Y$ the logits of the softmax policy $\pi(y) = e^{\theta_y} / \sum_{y'} e^{\theta_{y'}}$,
$\tau \ne 0$ a real parameter (a temperature when $\tau > 0$), $\mu(y) = e^{\theta_y / \tau} /
\sum_{y'} e^{\theta_{y'} / \tau}$ the sampling law, $r$ a reward on $Y$ and $b$ a real baseline. Let
$$d_z = \sum_y \mu(y)\,(r(y) - b)\,(\mathbf{1}\{y = z\} - \pi(z))$$ be the mean update direction,
the expectation under $\mu$ of $(r(y) - b)$ times the gradient of $\log \pi(y)$ in $\theta$, and
$J(\theta) = \sum_y \mu(y)\, r(y)$ the expected reward of the sampling law, as a function of the
logits. Then:

1. $J$ is differentiable at $\theta$ with gradient $g_z = \mu(z)\,(r(z) - J(\theta)) / \tau$;
2. $d_z = \tau\, g_z + (J(\theta) - b)(\mu(z) - \pi(z))$ for every $z$;
3. if $b = J(\theta)$, the mean reward of the samples, then $d = \tau\, g$.

Source: for $\tau = 1$, where $\mu = \pi$, items 1 and 2 say that the mean of the update $(r(y) - b)
\nabla_\theta \log \pi(y)$ with any baseline $b$ is the gradient of the expected reward, which is
known: R. J. Williams, *Simple Statistical Gradient-Following Algorithms for Connectionist
Reinforcement Learning*, Machine Learning 8, 1992 (not read; unverified). Derived here: the case
$\tau \notin \{0,1\}$, with its proof. -/
theorem sampling_temperature_mean_update {Y : Type*} [Fintype Y] [DecidableEq Y]
    (θ r : Y → ℝ) {τ : ℝ} (hτ : τ ≠ 0) (b : ℝ) :
    let π := softmax θ
    let μ := softmax fun y ↦ θ y / τ
    let d : Y → ℝ := fun z ↦ expectation μ fun y ↦ (r y - b) * ((if y = z then 1 else 0) - π z)
    let g : Y → ℝ := fun z ↦ μ z * (r z - expectation μ r) / τ
    HasFDerivAt (fun w : Y → ℝ ↦ expectation (softmax fun y ↦ w y / τ) r) (dotL g) θ ∧
    (∀ z, d z = τ * g z + (expectation μ r - b) * (μ z - π z)) ∧
    (b = expectation μ r → ∀ z, d z = τ * g z) := by
  intro π μ d g
  rcases isEmpty_or_nonempty Y with hY | hY
  · refine ⟨?_, fun z ↦ isEmptyElim z, fun _ z ↦ isEmptyElim z⟩
    convert hasFDerivAt_of_subsingleton _ θ using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [dotProduct, Finset.univ_eq_empty]
  -- The decomposition, for every baseline.
  have hdec : ∀ z, d z = τ * g z + (expectation μ r - b) * (μ z - π z) := fun z ↦ by
    simp only [d, g]
    rw [direction_eq μ π r (Real.sum_softmax _) b z]
    field_simp
    ring
  refine ⟨?_, hdec, fun hb z ↦ by rw [hdec z, hb, sub_self, zero_mul, add_zero]⟩
  -- The gradient: the softmax gradient composed with the scaling by `1/τ`.
  set L : (Y → ℝ) →L[ℝ] (Y → ℝ) := τ⁻¹ • ContinuousLinearMap.id ℝ (Y → ℝ) with hL
  have hLw : ∀ w : Y → ℝ, (fun y ↦ w y / τ) = L w := fun w ↦ by
    funext y; simp [hL, div_eq_inv_mul]
  have h := (Real.hasFDerivAt_dotProduct_softmax r (L θ)).comp θ L.hasFDerivAt
  have hf : (fun w : Y → ℝ ↦ expectation (softmax fun y ↦ w y / τ) r) =
      (fun w ↦ r ⬝ᵥ softmax w) ∘ L := by
    funext w
    simp only [Function.comp, ← hLw, expectation, dotProduct]
    exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
  rw [hf]
  convert h using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, Real.dotL_apply, dotProduct, ← hLw, g, μ,
    expectation]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have : ∑ x, softmax (fun y ↦ θ y / τ) x * r x = ∑ j, r j * softmax (fun y ↦ θ y / τ) j :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [this]
  field_simp

/-- **For a constant reward above the baseline and a sampling temperature between 0 and 1, the
update does not lower the probability of a most likely answer, and the entropy has a nonpositive
derivative along it.** Let $Y$ be a finite set of answers, $\theta \in \mathbb{R}^Y$ the logits of
the softmax policy $\pi(y) = e^{\theta_y} / \sum_{y'} e^{\theta_{y'}}$, $\tau$ a real number,
$\mu(y) = e^{\theta_y / \tau} / \sum_{y'} e^{\theta_{y'} / \tau}$ the sampling law (with
$\theta_y / 0 = 0$), $c$ a constant reward and $b$ a real baseline. Let
$$d_z = \sum_y \mu(y)\,(c - b)\,(\mathbf{1}\{y = z\} - \pi(z))$$
be the mean update direction, and $H(q) = -\sum_y q(y) \log q(y)$ the entropy. Then:

1. $d_z = (c - b)(\mu(z) - \pi(z))$ for every $z$;
2. $d = 0$ if and only if $b = c$, $\tau = 1$ or all the logits are equal;
3. if $c > b$ and $0 < \tau < 1$: the map $t \mapsto H(\pi_{\theta + t d})$, where
   $\pi_{\theta'}$ is the softmax policy with logits $\theta'$, has a derivative at $t = 0$, and
   it is at most $0$; and for every answer $m$ of largest logit and every $\eta \ge 0$,
   $\pi_{\theta + \eta d}(m) \ge \pi(m)$;
4. if $c > b$ and $\tau > 1$: the same derivative exists and is at least $0$; and for every answer
   $m$ of largest logit and every $\eta \ge 0$, $\pi_{\theta + \eta d}(m) \le \pi(m)$.

Source: derived here. The update $(r(y) - b) \nabla_\theta \log \pi(y)$ with a baseline $b$ is the
one of R. J. Williams, *Simple Statistical Gradient-Following Algorithms for Connectionist
Reinforcement Learning*, Machine Learning 8, 1992 (not read; unverified). -/
theorem sampling_temperature_constant_reward {Y : Type*} [Fintype Y] [DecidableEq Y]
    (θ : Y → ℝ) (τ c b : ℝ) :
    let π := softmax θ
    let μ := softmax fun y ↦ θ y / τ
    let d : Y → ℝ := fun z ↦ expectation μ fun y ↦ (c - b) * ((if y = z then 1 else 0) - π z)
    (∀ z, d z = (c - b) * (μ z - π z)) ∧
    (d = 0 ↔ b = c ∨ τ = 1 ∨ ∀ y z, θ y = θ z) ∧
    (b < c → 0 < τ → τ < 1 →
      (∃ D, D ≤ 0 ∧ HasDerivAt (fun t : ℝ ↦ ∑ y, negMulLog (softmax (θ + t • d) y)) D 0) ∧
      ∀ m, (∀ y, θ y ≤ θ m) → ∀ η : ℝ, 0 ≤ η → π m ≤ softmax (θ + η • d) m) ∧
    (b < c → 1 < τ →
      (∃ D, 0 ≤ D ∧ HasDerivAt (fun t : ℝ ↦ ∑ y, negMulLog (softmax (θ + t • d) y)) D 0) ∧
      ∀ m, (∀ y, θ y ≤ θ m) → ∀ η : ℝ, 0 ≤ η → softmax (θ + η • d) m ≤ π m) := by
  intro π μ d
  rcases isEmpty_or_nonempty Y with hY | hY
  · have hent : HasDerivAt (fun t : ℝ ↦ ∑ y, negMulLog (softmax (θ + t • d) y)) 0 0 := by
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact hasDerivAt_const _ _
    refine ⟨fun z ↦ isEmptyElim z, ⟨fun _ ↦ Or.inr (Or.inr fun y ↦ isEmptyElim y),
      fun _ ↦ funext fun z ↦ isEmptyElim z⟩, fun _ _ _ ↦ ⟨⟨0, le_rfl, hent⟩,
      fun m ↦ isEmptyElim m⟩, fun _ _ ↦ ⟨⟨0, le_rfl, hent⟩, fun m ↦ isEmptyElim m⟩⟩
  have hπ1 : ∑ y, π y = 1 := Real.sum_softmax θ
  have hμ1 : ∑ y, μ y = 1 := Real.sum_softmax _
  have hπ0 : ∀ y, 0 < π y := Real.softmax_pos θ
  -- The direction for a constant reward.
  have hd : ∀ z, d z = (c - b) * (μ z - π z) := fun z ↦ by
    simp only [d]
    rw [direction_eq μ π (fun _ ↦ c) hμ1 b z, expectation_const hμ1]
    ring
  -- The ratio `ρ = μ / π`, a positive multiple of `e^{(1/τ - 1) θ}`.
  set K := (∑ j, Real.exp (θ j)) / ∑ j, Real.exp (θ j / τ) with hK
  have hK0 : 0 < K := div_pos (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) univ_nonempty)
    (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) univ_nonempty)
  set ρ : Y → ℝ := fun y ↦ Real.exp (θ y / τ - θ y) * K with hρdef
  have hρ : ∀ y, μ y = π y * ρ y := fun y ↦ by
    simp only [μ, π, ρ, hK, softmax, Real.exp_sub]
    have h1 : 0 < ∑ j, Real.exp (θ j) := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) univ_nonempty
    have h2 : 0 < ∑ j, Real.exp (θ j / τ) :=
      Finset.sum_pos (fun j _ ↦ Real.exp_pos _) univ_nonempty
    field_simp
  have hρ1 : ∑ y, π y * ρ y = 1 := by
    rw [← hμ1]; exact Finset.sum_congr rfl fun y _ ↦ (hρ y).symm
  have hπmono : ∀ y z, θ y ≤ θ z → π y ≤ π z := fun y z h ↦ by
    simp only [π, softmax]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 h)
      (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) univ_nonempty).le
  have hρexp : ∀ y, θ y / τ - θ y = (τ⁻¹ - 1) * θ y := fun y ↦ by ring
  -- The rate of change of the entropy, through `Cov_π(θ, μ - π)`.
  set C := ∑ y, π y * θ y * (μ y - π y) - (∑ y, π y * θ y) * ∑ y, π y * (μ y - π y) with hC
  have hent := Real.hasDerivAt_sum_negMulLog_softmax_line θ d
  have hD : -(∑ y, softmax θ y * Real.log (softmax θ y) * d y -
      (∑ y, softmax θ y * Real.log (softmax θ y)) * ∑ y, softmax θ y * d y) = -(c - b) * C := by
    simp only [Real.log_softmax, hd]
    set L := Real.logSumExp θ
    have e1 : ∑ y, softmax θ y * (θ y - L) * ((c - b) * (μ y - π y)) =
        (c - b) * ∑ y, π y * θ y * (μ y - π y) - (c - b) * L * ∑ y, π y * (μ y - π y) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    have e2 : ∑ y, softmax θ y * (θ y - L) = ∑ y, π y * θ y - L := by
      have : ∑ y, softmax θ y * (θ y - L) = ∑ y, π y * θ y - L * ∑ y, π y := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
      rw [this, hπ1, mul_one]
    have e3 : ∑ y, softmax θ y * ((c - b) * (μ y - π y)) =
        (c - b) * ∑ y, π y * (μ y - π y) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [e1, e2, e3, hC]
    ring
  rw [hD] at hent
  -- The probability of an answer of largest logit and the ratio there.
  have hρmax_ge : ∀ m, (∀ y, ρ y ≤ ρ m) → 1 ≤ ρ m := fun m h ↦ by
    calc (1 : ℝ) = ∑ y, π y * ρ y := hρ1.symm
      _ ≤ ∑ y, π y * ρ m := Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (h y) (hπ0 y).le
      _ = ρ m := by rw [← Finset.sum_mul, hπ1, one_mul]
  have hρmin_le : ∀ m, (∀ y, ρ m ≤ ρ y) → ρ m ≤ 1 := fun m h ↦ by
    calc ρ m = ∑ y, π y * ρ m := by rw [← Finset.sum_mul, hπ1, one_mul]
      _ ≤ ∑ y, π y * ρ y := Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (h y) (hπ0 y).le
      _ = 1 := hρ1
  refine ⟨hd, ⟨fun h0 ↦ ?_, fun h ↦ ?_⟩, fun hbc hτ0 hτ1 ↦ ?_, fun hbc hτ1 ↦ ?_⟩
  · -- A zero direction.
    by_cases hbc : b = c
    · exact Or.inl hbc
    by_cases hτ : τ = 1
    · exact Or.inr (Or.inl hτ)
    refine Or.inr (Or.inr fun y z ↦ ?_)
    have hρ1' : ∀ y, ρ y = 1 := fun y ↦ by
      have h := congrFun h0 y
      rw [hd y, Pi.zero_apply] at h
      have hμπ : μ y = π y := by
        rcases mul_eq_zero.1 h with h | h
        · exact absurd (by linarith) hbc
        · linarith
      have := hρ y
      rw [hμπ] at this
      have hp := (hπ0 y).ne'
      field_simp at this
      linarith
    have hyz : Real.exp (θ y / τ - θ y) = Real.exp (θ z / τ - θ z) := by
      have h1 := hρ1' y
      have h2 := hρ1' z
      simp only [ρ] at h1 h2
      exact mul_right_cancel₀ hK0.ne' (h1.trans h2.symm)
    rw [Real.exp_eq_exp, hρexp, hρexp] at hyz
    have hne : τ⁻¹ - 1 ≠ 0 := fun h ↦ hτ (inv_eq_one.1 (by linarith))
    exact mul_left_cancel₀ hne hyz
  · funext z
    rw [hd z, Pi.zero_apply]
    rcases h with h | h | h
    · rw [h, sub_self, zero_mul]
    · simp [μ, π, h]
    · -- All logits are equal: the ratio is constant, hence equal to `1`.
      have hconst : ∀ y, ρ y = ρ z := fun y ↦ by simp only [ρ, h y z]
      have h1 : ρ z = 1 := by
        rw [← hρ1, Finset.sum_congr rfl fun y _ ↦ by rw [hconst y], ← Finset.sum_mul, hπ1,
          one_mul]
      rw [hρ z, h1, mul_one, sub_self, mul_zero]
  · -- Temperature below `1`.
    have hs : 0 < τ⁻¹ - 1 := by
      have : 1 < τ⁻¹ := (one_lt_inv₀ hτ0).2 hτ1
      linarith
    have hρmono : ∀ y z, θ y ≤ θ z → ρ y ≤ ρ z := fun y z h ↦ by
      simp only [ρ, hρexp]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left h hs.le)) hK0.le
    have hC0 : 0 ≤ C := cov_nonneg π μ ρ θ hπ0 hπ1 hρ1 hρ hπmono hρmono
    refine ⟨⟨_, by nlinarith, hent⟩, fun m hm η hη ↦ ?_⟩
    refine softmax_le_softmax_add θ (η • d) fun y ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, hd]
    have hρm := hρmax_ge m fun y ↦ hρmono y m (hm y)
    have hρy := hρmono y m (hm y)
    have hπy := hπmono y m (hm y)
    have key : μ y - π y ≤ μ m - π m := by
      rw [hρ y, hρ m]
      rcases le_total (ρ y) 1 with h | h
      · nlinarith [hπ0 y, hπ0 m]
      · nlinarith [hπ0 y, hπ0 m]
    have : (c - b) * (μ y - π y) ≤ (c - b) * (μ m - π m) :=
      mul_le_mul_of_nonneg_left key (by linarith)
    exact mul_le_mul_of_nonneg_left this hη
  · -- Temperature above `1`.
    have hτ0 : 0 < τ := by linarith
    have hs : τ⁻¹ - 1 < 0 := by
      have : τ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hτ1
      linarith
    have hρanti : ∀ y z, θ y ≤ θ z → ρ z ≤ ρ y := fun y z h ↦ by
      simp only [ρ, hρexp]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
        (mul_le_mul_of_nonpos_left h hs.le)) hK0.le
    have hC0 : C ≤ 0 := cov_nonpos π μ ρ θ hπ0 hπ1 hρ1 hρ hπmono hρanti
    refine ⟨⟨_, by nlinarith, hent⟩, fun m hm η hη ↦ ?_⟩
    refine softmax_add_le_softmax θ (η • d) fun y ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, hd]
    have hρm := hρmin_le m fun y ↦ hρanti y m (hm y)
    have hρy := hρanti y m (hm y)
    have hπy := hπmono y m (hm y)
    have key : μ m - π m ≤ μ y - π y := by
      rw [hρ y, hρ m]
      rcases le_total (ρ y) 1 with h | h
      · nlinarith [hπ0 y, hπ0 m]
      · nlinarith [hπ0 y, hπ0 m]
    have : (c - b) * (μ m - π m) ≤ (c - b) * (μ y - π y) :=
      mul_le_mul_of_nonneg_left key (by linarith)
    exact mul_le_mul_of_nonneg_left this hη

end Cslib.MachineLearning.VerifiableRewards
