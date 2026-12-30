/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLRegularizedSensitivity
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The adaptive KL penalty

A policy is trained with a penalty `β · KL(policy ‖ reference)`, where the reference is the policy
before the training step. The coefficient `β` is hard to choose, so it is adapted to a target
divergence `κ`: if the divergence `k(β)` obtained with `β` is above `b κ` the coefficient is
multiplied by a factor `m`, if it is below `κ / b` it is divided by `m`, and otherwise it is kept
(`adaptStep`); the usual constants are `m = 2` and `b = 3/2`.

Two things are idealized. The reference policy is held fixed while `β` is adapted; replacing it by
the new policy after each step is not treated. And the divergences are exact ones: `k(β)` is the
divergence of the optimal policy with the coefficient `β`; a real training step only comes near it,
which is not treated.

* `adaptStep_iterate` (for `m > 0`, `b ≥ 1`, `κ ≥ 0` and `β₀ > 0`, any function `k`): the
  coefficients stay positive and the band `[κ/b, bκ]` is kept for ever once reached. If multiplying
  the coefficient by `m` divides the divergence at most by `b²` (`k(β) ≤ b² k(mβ)` for every
  `β > 0`; for `κ > 0`, `b²` is the ratio of the ends of the band), the divergence never jumps over
  the band; if moreover `k` is nonincreasing on `(0, ∞)`, the band is reached after at most `N`
  changes, where `β₀ m^N ≥ c` for some `c > 0` with `k(c) ≤ bκ` when starting above the band (and
  symmetrically below it). If instead `k(β₀) > bκ` and `k(mβ₀) < κ/b`, the coefficient cycles
  between `β₀` and `mβ₀` and the band is never reached from `β₀`.
* `klDiv_optimalPolicy_cycle`: two answers, the uniform reference law and the rewards `0` and
  `2 log 2`, with the exact optimal policies of KL-regularized reward maximization:
  `k(1) = (13/5) log 2 - log 5 > 3/20` and `k(2) = (5/3) log 2 - log 3 < 1/15`. With the target
  `κ = 1/10`, the factor `2` and the band `3/2`, the coefficient goes `1, 2, 1, 2, …` for ever from
  the start `1`, and from this start the band is never reached.

Why it can happen: for a reward that is not constant on the support of the reference, the
divergence decreases like a constant over `β²` as `β` grows, so doubling a large coefficient
divides the divergence by about `4`, more than the ratio `9/4` of the ends of the usual band (not
formalized).

## Proof outline

* Above the band `β' = mβ`, and `k(mβ) ≥ k(β)/b² > κ/b`; below it `β' = β/m`, and
  `k(β/m) ≤ b² k(β) < bκ`. In the band nothing changes. Starting above the band, the coefficient
  is `β₀ m^j` until it enters the band, and `k(β₀ m^N) ≤ k(c) ≤ bκ` by monotonicity, by induction
  on `N`.
* The divergences of the example follow from `klDiv_optimalPolicy`: with `t = e^{2 log 2/β}`,
  `k(β) = (t/(1 + t)) (2 log 2)/β - log((1 + t)/2)`, and `t = 4` for `β = 1`, `t = 2` for `β = 2`.
  The numerical bounds come from `e^3 < 27 < 2^52/5^20` and `2^25/3^15 < e`.

## References

* J. Schulman, F. Wolski, P. Dhariwal, A. Radford and O. Klimov, *Proximal Policy Optimization
  Algorithms*, preprint, 2017 (not read; unverified)
-/

@[expose] public section

open MeasureTheory InformationTheory Cslib.MachineLearning.KLRegularizedReward

namespace Cslib.MachineLearning.AdaptivePenalty

/-! ### The rule -/

-- One step of the adaptive rule with factor `m`, band `b` and target `κ`: the coefficient `β` is
-- multiplied by `m` if the divergence `k β` is above `b κ`, divided by `m` if it is below `κ / b`,
-- and kept otherwise.
@[nolint docBlame]
noncomputable def adaptStep (k : ℝ → ℝ) (m b κ : ℝ) (β : ℝ) : ℝ :=
  if b * κ < k β then m * β else if k β < κ / b then β / m else β

section Rule

variable (k : ℝ → ℝ) {m b κ : ℝ}

-- The band is not empty.
private theorem div_le_mul (hb : 1 ≤ b) (hκ : 0 ≤ κ) : κ / b ≤ b * κ := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hκ (by nlinarith : (0 : ℝ) ≤ b * b - 1)]

-- Above the band the coefficient is multiplied by `m`.
private theorem adaptStep_of_above {β : ℝ} (h : b * κ < k β) : adaptStep k m b κ β = m * β := by
  simp [adaptStep, h]

-- Below the band the coefficient is divided by `m`.
private theorem adaptStep_of_below (hb : 1 ≤ b) (hκ : 0 ≤ κ) {β : ℝ} (h : k β < κ / b) :
    adaptStep k m b κ β = β / m := by
  simp [adaptStep, not_lt.2 (h.le.trans (div_le_mul hb hκ)), h]

-- In the band the coefficient is kept.
private theorem adaptStep_of_band {β : ℝ} (h1 : κ / b ≤ k β) (h2 : k β ≤ b * κ) :
    adaptStep k m b κ β = β := by
  simp [adaptStep, not_lt.2 h1, not_lt.2 h2]

-- The coefficients stay positive.
private theorem adaptStep_pos (hm : 0 < m) {β : ℝ} (hβ : 0 < β) : 0 < adaptStep k m b κ β := by
  unfold adaptStep
  split_ifs
  · positivity
  · positivity
  · exact hβ

-- All the coefficients are positive.
private theorem iterate_pos (hm : 0 < m) {β : ℝ} (hβ : 0 < β) :
    ∀ n, 0 < (adaptStep k m b κ)^[n] β
  | 0 => hβ
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact adaptStep_pos k hm (iterate_pos hm hβ n)

-- Without a jump over the band, a step from above the band does not land below it.
private theorem le_adaptStep_of_above (hb : 0 < b) (hjump : ∀ β, 0 < β → k β ≤ b ^ 2 * k (m * β))
    {β : ℝ} (hβ : 0 < β) (h : b * κ < k β) : κ / b ≤ k (adaptStep k m b κ β) := by
  rw [adaptStep_of_above k h]
  have h1 := hjump β hβ
  rw [div_le_iff₀ hb]
  nlinarith

-- Without a jump over the band, a step from below the band does not land above it.
private theorem adaptStep_le_of_below (hm : 0 < m) (hb : 1 ≤ b) (hκ : 0 ≤ κ)
    (hjump : ∀ β, 0 < β → k β ≤ b ^ 2 * k (m * β)) {β : ℝ} (hβ : 0 < β) (h : k β < κ / b) :
    k (adaptStep k m b κ β) ≤ b * κ := by
  rw [adaptStep_of_below k hb hκ h]
  have h1 := hjump (β / m) (by positivity)
  rw [mul_div_cancel₀ _ hm.ne'] at h1
  have hb0 : 0 < b := by linarith
  have h2 : b ^ 2 * k β ≤ b ^ 2 * (κ / b) := mul_le_mul_of_nonneg_left h.le (by positivity)
  have h3 : b ^ 2 * (κ / b) = b * κ := by field_simp
  linarith

-- In the band the coefficient is kept for ever.
private theorem iterate_of_band {β : ℝ} (h1 : κ / b ≤ k β) (h2 : k β ≤ b * κ) (j : ℕ) :
    (adaptStep k m b κ)^[j] β = β :=
  Function.iterate_fixed (adaptStep_of_band k h1 h2) j

end Rule

/-- **When the adaptive penalty reaches its band, and when it cycles.** Let $k$ be a real function
of the coefficient $\beta$ (the divergence obtained with the coefficient $\beta$), $m > 0$ a
factor, $\kappa \ge 0$ the target and $b \ge 1$ a number, which gives the band
$[\kappa/b, b\kappa]$. The adaptive rule replaces $\beta$ by $m\beta$ if $k(\beta) > b\kappa$, by
$\beta/m$ if $k(\beta) < \kappa/b$, and keeps it otherwise; let $\beta_0 > 0$ and $\beta_{n+1}$ be
the result of the rule at $\beta_n$. Then:

1. every $\beta_n$ is positive;
2. once $k(\beta_n)$ is in the band $[\kappa/b, b\kappa]$, the coefficient is kept for ever;
3. if multiplying the coefficient by $m$ divides the divergence at most by $b^2$, that is,
   $k(\beta) \le b^2 k(m\beta)$ for every $\beta > 0$ (for $\kappa > 0$, $b^2$ is the ratio of the
   ends of the band), then:
   1. from above the band the next divergence is not below it: $k(\beta_n) > b\kappa$ implies
      $k(\beta_{n+1}) \ge \kappa/b$;
   2. from below the band the next divergence is not above it: $k(\beta_n) < \kappa/b$ implies
      $k(\beta_{n+1}) \le b\kappa$;
   3. if moreover $k$ is nonincreasing on $(0, \infty)$, $k(\beta_0) \ge \kappa/b$, $c > 0$,
      $k(c) \le b\kappa$ and $c \le \beta_0 m^N$, then $k(\beta_N)$ is in the band: the band is
      reached after at most $N$ changes;
   4. if moreover $k$ is nonincreasing on $(0, \infty)$, $k(\beta_0) \le b\kappa$, $c > 0$,
      $k(c) \ge \kappa/b$ and $\beta_0 \le c\, m^N$, then $k(\beta_N)$ is in the band;
4. if $k(\beta_0) > b\kappa$ and $k(m\beta_0) < \kappa/b$, then $\beta_{2n} = \beta_0$ and
   $\beta_{2n+1} = m\beta_0$ for every $n$, and no $k(\beta_n)$ is in the band: from this start the
   band is never reached.

Source: derived here. Background: J. Schulman, F. Wolski, P. Dhariwal, A. Radford and O. Klimov,
*Proximal Policy Optimization Algorithms*, preprint, 2017 (not read; unverified). -/
theorem adaptStep_iterate (k : ℝ → ℝ) {m b κ : ℝ} (hm : 0 < m) (hb : 1 ≤ b) (hκ : 0 ≤ κ)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    (∀ n, 0 < (adaptStep k m b κ)^[n] β₀) ∧
    (∀ n, κ / b ≤ k ((adaptStep k m b κ)^[n] β₀) → k ((adaptStep k m b κ)^[n] β₀) ≤ b * κ →
      ∀ j, (adaptStep k m b κ)^[n + j] β₀ = (adaptStep k m b κ)^[n] β₀) ∧
    ((∀ β, 0 < β → k β ≤ b ^ 2 * k (m * β)) →
      (∀ n, b * κ < k ((adaptStep k m b κ)^[n] β₀) →
        κ / b ≤ k ((adaptStep k m b κ)^[n + 1] β₀)) ∧
      (∀ n, k ((adaptStep k m b κ)^[n] β₀) < κ / b →
        k ((adaptStep k m b κ)^[n + 1] β₀) ≤ b * κ) ∧
      (AntitoneOn k (Set.Ioi 0) → ∀ c N, 0 < c → k c ≤ b * κ → c ≤ β₀ * m ^ N →
        κ / b ≤ k β₀ →
          κ / b ≤ k ((adaptStep k m b κ)^[N] β₀) ∧ k ((adaptStep k m b κ)^[N] β₀) ≤ b * κ) ∧
      (AntitoneOn k (Set.Ioi 0) → ∀ c N, 0 < c → κ / b ≤ k c → β₀ ≤ c * m ^ N →
        k β₀ ≤ b * κ →
          κ / b ≤ k ((adaptStep k m b κ)^[N] β₀) ∧ k ((adaptStep k m b κ)^[N] β₀) ≤ b * κ)) ∧
    (b * κ < k β₀ → k (m * β₀) < κ / b →
      (∀ n, (adaptStep k m b κ)^[2 * n] β₀ = β₀ ∧
        (adaptStep k m b κ)^[2 * n + 1] β₀ = m * β₀) ∧
      ∀ n, ¬(κ / b ≤ k ((adaptStep k m b κ)^[n] β₀) ∧
        k ((adaptStep k m b κ)^[n] β₀) ≤ b * κ)) := by
  have hb0 : 0 < b := by linarith
  have hpos := iterate_pos k (b := b) (κ := κ) hm hβ₀
  refine ⟨hpos, fun n h1 h2 j ↦ ?_, fun hjump ↦ ⟨fun n h ↦ ?_, fun n h ↦ ?_, fun hk ↦ ?_,
    fun hk ↦ ?_⟩, fun habove hbelow ↦ ?_⟩
  · rw [add_comm, Function.iterate_add_apply]
    exact iterate_of_band k h1 h2 j
  · rw [Function.iterate_succ_apply']
    exact le_adaptStep_of_above k hb0 hjump (hpos n) h
  · rw [Function.iterate_succ_apply']
    exact adaptStep_le_of_below k hm hb hκ hjump (hpos n) h
  · -- from above: the coefficient grows until the band is reached
    intro c N hc hk₁ hle h0
    induction N generalizing β₀ with
    | zero =>
      have := hk hc hβ₀ (by simpa using hle)
      exact ⟨h0, this.trans hk₁⟩
    | succ N ih =>
      by_cases ha : b * κ < k β₀
      · rw [Function.iterate_succ_apply, adaptStep_of_above k ha]
        exact ih (by positivity) (iterate_pos k hm (by positivity))
          (by rw [pow_succ] at hle; linarith) (by
            have := le_adaptStep_of_above k hb0 hjump hβ₀ ha
            rwa [adaptStep_of_above k ha] at this)
      · rw [iterate_of_band k h0 (not_lt.1 ha)]
        exact ⟨h0, not_lt.1 ha⟩
  · -- from below: the coefficient decreases until the band is reached
    intro c N hc hk₁ hle h0
    induction N generalizing β₀ with
    | zero =>
      have := hk hβ₀ hc (by simpa using hle)
      exact ⟨hk₁.trans this, h0⟩
    | succ N ih =>
      by_cases ha : k β₀ < κ / b
      · rw [Function.iterate_succ_apply, adaptStep_of_below k hb hκ ha]
        refine ih (by positivity) (iterate_pos k hm (by positivity)) ?_ (by
            have := adaptStep_le_of_below k hm hb hκ hjump hβ₀ ha
            rwa [adaptStep_of_below k hb hκ ha] at this)
        rw [div_le_iff₀ hm]
        calc β₀ ≤ c * m ^ (N + 1) := hle
          _ = c * m ^ N * m := by ring
      · rw [iterate_of_band k (not_lt.1 ha) h0]
        exact ⟨not_lt.1 ha, h0⟩
  · -- the cycle
    have hband : κ / b ≤ b * κ := div_le_mul hb hκ
    have h1 : adaptStep k m b κ β₀ = m * β₀ := adaptStep_of_above k habove
    have h2 : adaptStep k m b κ (m * β₀) = β₀ := by
      rw [adaptStep_of_below k hb hκ hbelow, mul_div_cancel_left₀ _ hm.ne']
    have hfix : (adaptStep k m b κ)^[2] β₀ = β₀ := by
      rw [Function.iterate_succ_apply', Function.iterate_one, h1, h2]
    have heven : ∀ n, (adaptStep k m b κ)^[2 * n] β₀ = β₀ := fun n ↦ by
      rw [Function.iterate_mul]
      exact Function.iterate_fixed hfix n
    have hodd : ∀ n, (adaptStep k m b κ)^[2 * n + 1] β₀ = m * β₀ := fun n ↦ by
      rw [Function.iterate_succ_apply', heven, h1]
    refine ⟨fun n ↦ ⟨heven n, hodd n⟩, fun n ⟨hn1, hn2⟩ ↦ ?_⟩
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [heven] at hn2
      linarith
    · rw [hodd] at hn1
      linarith

-- The reward of the example: `0` on the first answer, `2 log 2` on the second.
@[nolint docBlame]
noncomputable def exampleReward : Unit × Fin 2 → ℝ := fun p ↦ if p.2 = 1 then 2 * Real.log 2 else 0

-- The uniform reference law on two answers.
@[nolint docBlame]
noncomputable def uniformRef : Unit → PMF (Fin 2) := fun _ ↦
  PMF.ofFintype (fun _ ↦ 2⁻¹) (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

-- The divergence `KL(π_β ‖ π_ref)` of the optimal policy with the coefficient `β` in the example.
@[nolint docBlame]
noncomputable def exampleDiv (β : ℝ) : ℝ :=
  (klDiv (optimalPolicy exampleReward uniformRef β ()).toMeasure (uniformRef ()).toMeasure).toReal

/-! ### The example -/

-- The values of the uniform reference law.
private theorem uniformRef_toReal (y : Fin 2) : (uniformRef () y).toReal = 1 / 2 := by
  simp [uniformRef, PMF.ofFintype_apply]

-- The divergence of the optimal policy with the coefficient `β` in the example, in terms of
-- `t = exp (2 log 2 / β)`.
private theorem klDiv_example (β : ℝ) (t : ℝ) (ht : Real.exp (2 * Real.log 2 / β) = t) :
    (klDiv (optimalPolicy exampleReward uniformRef β ()).toMeasure
        (uniformRef ()).toMeasure).toReal =
      t / (1 + t) * (2 * Real.log 2) / β - Real.log ((1 + t) / 2) := by
  have hZ : partitionFunction exampleReward uniformRef β () = (1 + t) / 2 := by
    simp [partitionFunction, Fin.sum_univ_two, uniformRef_toReal, exampleReward, ht]
    ring
  rw [(klDiv_optimalPolicy exampleReward uniformRef () β).2, hZ]
  congr 1
  simp only [Fin.sum_univ_two, optimalPolicy_toReal, uniformRef_toReal, hZ, exampleReward]
  simp [ht]
  have h1t : (1 : ℝ) + t ≠ 0 := by rw [← ht]; positivity
  field_simp

-- The divergence with the coefficient `1`.
private theorem klDiv_example_one :
    (klDiv (optimalPolicy exampleReward uniformRef 1 ()).toMeasure
        (uniformRef ()).toMeasure).toReal = 13 / 5 * Real.log 2 - Real.log 5 := by
  have ht : Real.exp (2 * Real.log 2 / 1) = 4 := by
    rw [div_one, show 2 * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by norm_num)]
    norm_num
  rw [klDiv_example 1 4 ht, show ((1 : ℝ) + 4) / 2 = 5 / 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num)]
  ring

-- The divergence with the coefficient `2`.
private theorem klDiv_example_two :
    (klDiv (optimalPolicy exampleReward uniformRef 2 ()).toMeasure
        (uniformRef ()).toMeasure).toReal = 5 / 3 * Real.log 2 - Real.log 3 := by
  have ht : Real.exp (2 * Real.log 2 / 2) = 2 := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (by norm_num)]
  rw [klDiv_example 2 2 ht, show ((1 : ℝ) + 2) / 2 = 3 / 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num)]
  ring

/-- **With the usual constants and a fixed reference law, the adaptive penalty of KL-regularized
reward maximization can cycle for ever.** Consider one prompt with two answers, the uniform
reference law and the rewards $0$ and $2 \log 2$. For a coefficient $\beta > 0$ let $\pi_\beta$ be
the optimal policy of KL-regularized reward maximization, $\pi_\beta(y) \propto e^{r(y)/\beta}$,
and $k(\beta) = \mathrm{KL}(\pi_\beta \,\|\, \text{uniform})$ its Kullback–Leibler divergence from
the reference law. Let the adaptive rule with the target $\kappa = 1/10$, the factor $2$ and the
band $3/2$ replace $\beta$ by $2\beta$ if $k(\beta) > (3/2)\kappa$, by $\beta/2$ if
$k(\beta) < \kappa/(3/2)$, and keep it otherwise, starting from $\beta_0 = 1$. Then:

1. $k(1) > (3/2)\kappa$;
2. $k(2) < \kappa/(3/2)$;
3. for every $n$, $\beta_{2n} = 1$ and $\beta_{2n+1} = 2$, and $k(\beta_n)$ is not in the band
   $[\kappa/(3/2), (3/2)\kappa]$.

So from the start $\beta_0 = 1$ the coefficient goes $1, 2, 1, 2, \dots$ for ever, and the band is
never reached.

Source: derived here. Background: J. Schulman, F. Wolski, P. Dhariwal, A. Radford and O. Klimov,
*Proximal Policy Optimization Algorithms*, preprint, 2017 (not read; unverified). -/
theorem klDiv_optimalPolicy_cycle :
    3 / 2 * (1 / 10) < exampleDiv 1 ∧ exampleDiv 2 < 1 / 10 / (3 / 2) ∧
    ∀ n, (adaptStep exampleDiv 2 (3 / 2) (1 / 10))^[2 * n] 1 = 1 ∧
      (adaptStep exampleDiv 2 (3 / 2) (1 / 10))^[2 * n + 1] 1 = 2 ∧
      ¬(1 / 10 / (3 / 2) ≤ exampleDiv ((adaptStep exampleDiv 2 (3 / 2) (1 / 10))^[n] 1) ∧
        exampleDiv ((adaptStep exampleDiv 2 (3 / 2) (1 / 10))^[n] 1) ≤ 3 / 2 * (1 / 10)) := by
  have h1 : 3 / 2 * (1 / 10) < exampleDiv 1 := by
    rw [exampleDiv, klDiv_example_one]
    -- `3 < 52 log 2 - 20 log 5 = log (2^52 / 5^20)`, since `e^3 < 27 < 2^52 / 5^20`
    have he : Real.exp 3 < 2 ^ 52 / 5 ^ 20 := by
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have : Real.exp 1 ^ 3 < 3 ^ 3 :=
        pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num)) (Real.exp_pos 1).le
          (by norm_num)
      rw [h3]
      linarith [show (3 : ℝ) ^ 3 < 2 ^ 52 / 5 ^ 20 by norm_num]
    have hl := (Real.lt_log_iff_exp_lt (by positivity)).2 he
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
    push_cast at hl
    linarith
  have h2 : exampleDiv 2 < 1 / 10 / (3 / 2) := by
    rw [exampleDiv, klDiv_example_two]
    -- `25 log 2 - 15 log 3 = log (2^25 / 3^15) < 1`, since `2^25 / 3^15 < e`
    have he : (2 : ℝ) ^ 25 / 3 ^ 15 < Real.exp 1 :=
      lt_trans (by norm_num) Real.exp_one_gt_d9
    have hl := (Real.log_lt_iff_lt_exp (by positivity)).2 he
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
    push_cast at hl
    linarith
  have hcyc := (adaptStep_iterate exampleDiv (m := 2) (b := 3 / 2) (κ := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) one_pos).2.2.2 h1 (by rw [mul_one]; exact h2)
  refine ⟨h1, h2, fun n ↦ ⟨(hcyc.1 n).1, ?_, hcyc.2 n⟩⟩
  rw [(hcyc.1 n).2, mul_one]

end Cslib.MachineLearning.AdaptivePenalty
