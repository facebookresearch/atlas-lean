/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PreferenceGames.UnregularizedGame
public import MathlibExt.Probability.FiniteProbability

/-!
# A preference is a reward plus a game in which the sampling law is an equilibrium

Human preferences may be cyclic: $a$ beats $b$, $b$ beats $c$ and $c$ beats $a$, and then no reward
represents them. How much of a preference does the best reward explain, and what is left? Let $Y$
be a finite set of answers, $P(y, y')$ a preference, that is, real numbers with
$P(y, y') + P(y', y) = 1$ (when they lie in $[0, 1]$, the probability that $y$ is preferred to
$y'$), and $\mu$ a probability law on $Y$, the law from which the answers to compare are sampled.
The win rate of $y$ against $\mu$ is $w(y) = \sum_{y'} \mu(y') P(y, y')$. A reward $r$ is fitted by
least squares on the differences,
$E(r) = \sum_{y, y'} \mu(y)\mu(y')(P(y, y') - 1/2 - (r(y) - r(y')))^2$, not with the logistic loss.

* For every preference and every $\mu$, $E(r) = E(w) + 2\mathrm{Var}_\mu(r - w)$: the best rewards
  are the win rates against $\mu$ up to a constant on the answers that $\mu$ charges, and the
  smallest error is $\sum \mu\mu(P - 1/2)^2 - 2\mathrm{Var}_\mu(w)$.
* For every preference and every $\mu$, $P(y, y') = w(y) - w(y') + R(y, y')$, where
  $R(y, y') + R(y', y) = 1$ and every answer has the win rate $1/2$ against $\mu$ under $R$, so
  that $\mu$ is a von Neumann winner of $R$; this decomposition into a difference of rewards and
  such an $R$ is unique. The numbers $R(y, y')$ may lie outside $[0, 1]$.
* For every preference and every $\mu$, if $w$ is constant then $\mu$ is a von Neumann winner of
  $P$; when $\mu$ charges every answer, the converse holds.

So a reward model fitted by least squares on comparisons sampled from a policy that charges every
answer carries no information exactly when this policy is an equilibrium of the preference game.
Nothing is claimed about the dynamics of training.

## Main results

* `reward_fit_of_preference`: the error of every reward, the best rewards and the smallest error.
* `preference_decomposition`: the decomposition into the win rates and a preference with constant
  win rates, and its uniqueness.
* `constant_win_rate_iff_winner`: constant win rates and von Neumann winners.

## Implementation notes

The win rate is `winRate`, the error `fitError` and what is left `residual`; the variance is
`variance` of `MathlibExt.Probability.FiniteProbability`, and the von Neumann winners are those of
the unregularized preference game.

* With $D = P - 1/2$, antisymmetric, $\sum \mu\mu D(y, y')(f(y) - f(y')) = 2 \sum \mu f (w - 1/2)$
  and $\sum \mu\mu (f(y) - f(y'))^2 = 2 \mathrm{Var}_\mu(f)$, so
  $E(r) = \sum\mu\mu D^2 - 4\sum\mu r(w - 1/2) + 2\mathrm{Var}_\mu(r)$; with $\sum \mu w = 1/2$,
  this gives the first item. The variance of $r - w$ vanishes exactly when $r - w$ is constant on
  the answers that $\mu$ charges.
* $\sum_{y'} \mu(y') R(y, y') = w(y) - w(y) + \sum \mu w = 1/2$; for the uniqueness, the win rate of
  $s(y) - s(y') + R'(y, y')$ is $s(y) - \sum \mu s + 1/2$.
* A von Neumann winner has $w(y) \le 1/2$ for every $y$, and the average of $w$ against $\mu$ is
  $1/2$, so $w = 1/2$ where $\mu > 0$.

## References

* X. Jiang, L.-H. Lim, Y. Yao and Y. Ye, *Statistical Ranking and Combinatorial Hodge Theory*,
  Mathematical Programming 127 (2011) (not read; unverified)
* R. Munos et al., *Nash Learning from Human Feedback*, ICML 2024 (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.PreferenceDecomposition

open Finset MathlibExt.Probability.FiniteProbability
  Cslib.MachineLearning.PreferenceGame.Unregularized

variable {Y : Type*} [Fintype Y]

/-! ### Definitions -/

-- The win rate of `y` against the law `μ`: `w(y) = ∑_{y'} μ(y') P(y, y')`.
@[nolint docBlame]
noncomputable def winRate (P : Y → Y → ℝ) (μ : PMF Y) (y : Y) : ℝ :=
  ∑ y', (μ y').toReal * P y y'

-- The squared error of the differences of a reward `r`, for pairs drawn independently from `μ`.
@[nolint docBlame]
noncomputable def fitError (P : Y → Y → ℝ) (μ : PMF Y) (r : Y → ℝ) : ℝ :=
  ∑ y, ∑ y', (μ y).toReal * (μ y').toReal * (P y y' - 1 / 2 - (r y - r y')) ^ 2

-- What is left of the preference once the differences of the win rates are taken out.
@[nolint docBlame]
noncomputable def residual (P : Y → Y → ℝ) (μ : PMF Y) (y y' : Y) : ℝ :=
  P y y' - (winRate P μ y - winRate P μ y')

/-! ### Sums against the law -/

section Sums

variable {P : Y → Y → ℝ} (μ : PMF Y)

private theorem sum_mass : ∑ y, (μ y).toReal = 1 := sum_toReal_eq_one μ

-- The average win rate is `1 / 2`: the preference of `μ` over itself.
private theorem sum_winRate (hP : ∀ y y', P y y' + P y' y = 1) :
    ∑ y, (μ y).toReal * winRate P μ y = 1 / 2 :=
  PreferenceGame.Unregularized.preference_self hP μ

-- The win rate of the others against `y` is `1 - w(y)`.
private theorem sum_mul_swap (hP : ∀ y y', P y y' + P y' y = 1) (y : Y) :
    ∑ y', (μ y').toReal * P y' y = 1 - winRate P μ y := by
  have h : ∀ y', (μ y').toReal * P y' y = (μ y').toReal - (μ y').toReal * P y y' := by
    intro y'
    rw [show P y' y = 1 - P y y' by linarith [hP y y']]
    ring
  rw [sum_congr rfl fun y' _ => h y', sum_sub_distrib, sum_mass, winRate]

private theorem inner_sum (y : Y) :
    ∑ y', (μ y').toReal * (P y y' - 1 / 2) = winRate P μ y - 1 / 2 := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_mass, one_mul, winRate]

private theorem inner_sum' (hP : ∀ y y', P y y' + P y' y = 1) (y' : Y) :
    ∑ y, (μ y).toReal * (P y y' - 1 / 2) = 1 / 2 - winRate P μ y' := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_mass, one_mul, sum_mul_swap μ hP]
  ring

-- `∑ μ(y) μ(y') (P(y, y') - 1/2) (f(y) - f(y')) = 2 ∑ μ(y) f(y) (w(y) - 1/2)`.
private theorem sum_mul_diff (hP : ∀ y y', P y y' + P y' y = 1) (f : Y → ℝ) :
    ∑ y, ∑ y', (μ y).toReal * (μ y').toReal * (P y y' - 1 / 2) * (f y - f y') =
      2 * ∑ y, (μ y).toReal * f y * (winRate P μ y - 1 / 2) := by
  have h1 : ∀ y y', (μ y).toReal * (μ y').toReal * (P y y' - 1 / 2) * (f y - f y') =
      (μ y).toReal * f y * ((μ y').toReal * (P y y' - 1 / 2)) -
        (μ y').toReal * f y' * ((μ y).toReal * (P y y' - 1 / 2)) := by
    intro y y'
    ring
  simp_rw [h1, sum_sub_distrib]
  rw [sum_comm (f := fun y y' => (μ y').toReal * f y' * ((μ y).toReal * (P y y' - 1 / 2)))]
  simp_rw [← mul_sum, inner_sum, inner_sum' μ hP]
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by ring

-- `∑ μ(y) μ(y') (f(y) - f(y'))² = 2 (∑ μ f² - (∑ μ f)²)`.
private theorem sum_sq_diff (f : Y → ℝ) :
    ∑ y, ∑ y', (μ y).toReal * (μ y').toReal * (f y - f y') ^ 2 =
      2 * (∑ y, (μ y).toReal * f y ^ 2 - (∑ y, (μ y).toReal * f y) ^ 2) := by
  have h1 : ∀ y y', (μ y).toReal * (μ y').toReal * (f y - f y') ^ 2 =
      (μ y').toReal * ((μ y).toReal * f y ^ 2) -
        2 * ((μ y).toReal * f y * ((μ y').toReal * f y')) +
          (μ y).toReal * ((μ y').toReal * f y' ^ 2) := by
    intro y y'
    ring
  simp_rw [h1, sum_add_distrib, sum_sub_distrib]
  have e1 : ∑ y, ∑ y', (μ y').toReal * ((μ y).toReal * f y ^ 2) =
      ∑ y, (μ y).toReal * f y ^ 2 := by
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul, sum_mass, one_mul]
  have e2 : ∑ y, ∑ y', 2 * ((μ y).toReal * f y * ((μ y').toReal * f y')) =
      2 * (∑ y, (μ y).toReal * f y) ^ 2 := by
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
  have e3 : ∑ y, ∑ y', (μ y).toReal * ((μ y').toReal * f y' ^ 2) =
      ∑ y, (μ y).toReal * f y ^ 2 := by
    simp_rw [← mul_sum]
    rw [← sum_mul, sum_mass, one_mul]
  rw [e1, e2, e3]
  ring

-- The squared error of a reward, expanded.
private theorem fitError_eq (hP : ∀ y y', P y y' + P y' y = 1) (r : Y → ℝ) :
    fitError P μ r = ∑ y, ∑ y', (μ y).toReal * (μ y').toReal * (P y y' - 1 / 2) ^ 2 -
      4 * ∑ y, (μ y).toReal * r y * (winRate P μ y - 1 / 2) +
        2 * (∑ y, (μ y).toReal * r y ^ 2 - (∑ y, (μ y).toReal * r y) ^ 2) := by
  have h1 : ∀ y y', (μ y).toReal * (μ y').toReal * (P y y' - 1 / 2 - (r y - r y')) ^ 2 =
      (μ y).toReal * (μ y').toReal * (P y y' - 1 / 2) ^ 2 -
        2 * ((μ y).toReal * (μ y').toReal * (P y y' - 1 / 2) * (r y - r y')) +
          (μ y).toReal * (μ y').toReal * (r y - r y') ^ 2 := by
    intro y y'
    ring
  rw [fitError]
  simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_mul_diff μ hP, sum_sq_diff μ]
  ring

end Sums

/-! ### The theorems -/

/-- **Among all rewards, the win rates against the sampling law fit a preference best in least
squares.** Let $Y$ be a finite set of answers and $P(y, y')$, for $y, y' \in Y$, real numbers with
$P(y, y') + P(y', y) = 1$; when they lie in $[0, 1]$, $P(y, y')$ is read as the probability that
$y$ is preferred to $y'$. Let $\mu$ be a probability law on $Y$, the law from which the answers to
compare are sampled, and let $w(y) = \sum_{y'} \mu(y') P(y, y')$ be the win rate of $y$ against
$\mu$. The least-squares error of the differences of a reward $r$ on pairs sampled independently
from $\mu$ is
$$E(r) = \sum_{y, y'} \mu(y) \mu(y') \bigl(P(y, y') - 1/2 - (r(y) - r(y'))\bigr)^2;$$
this is the squared loss on the differences, not the logistic loss. For a function $f$ on $Y$,
$\mathrm{Var}_\mu(f) = \sum_y \mu(y) (f(y) - \sum_{y'} \mu(y') f(y'))^2$. Then:

1. $E(r) = E(w) + 2 \mathrm{Var}_\mu(r - w)$ for every reward $r$;
2. $E(w) = \sum_{y, y'} \mu(y) \mu(y') (P(y, y') - 1/2)^2 - 2 \mathrm{Var}_\mu(w)$;
3. $E(w) \le E(r)$ for every reward $r$;
4. $E(r) = E(w)$ if and only if there is a constant $c$ with $r(y) = w(y) + c$ for every $y$ with
   $\mu(y) > 0$.

So the best rewards are, on the answers that $\mu$ charges, the win rates against $\mu$ up to a
constant, whatever the preference; and the smallest error is the total
$\sum_{y, y'} \mu(y)\mu(y')(P(y, y') - 1/2)^2$ minus twice the variance of the win rate. None of
these items needs $\mu(y) > 0$.

Source: derived here. Background: X. Jiang, L.-H. Lim, Y. Yao and Y. Ye, *Statistical Ranking and
Combinatorial Hodge Theory*, Mathematical Programming 127 (2011) (not read; unverified); R. Munos et
al., *Nash Learning from Human Feedback*, ICML 2024 (not read; unverified). -/
theorem reward_fit_of_preference {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    (μ : PMF Y) :
    (∀ r, fitError P μ r = fitError P μ (winRate P μ) +
      2 * variance (fun y => (μ y).toReal) (fun y => r y - winRate P μ y)) ∧
    fitError P μ (winRate P μ) =
      ∑ y, ∑ y', (μ y).toReal * (μ y').toReal * (P y y' - 1 / 2) ^ 2 -
        2 * variance (fun y => (μ y).toReal) (winRate P μ) ∧
    (∀ r, fitError P μ (winRate P μ) ≤ fitError P μ r) ∧
    ∀ r, fitError P μ r = fitError P μ (winRate P μ) ↔
      ∃ c, ∀ y, μ y ≠ 0 → r y = winRate P μ y + c := by
  have hm := sum_mass μ
  have hw := sum_winRate μ hP
  set w := winRate P μ with hwdef
  -- the expansion in sums
  have key : ∀ r, fitError P μ r = fitError P μ w +
      2 * variance (fun y => (μ y).toReal) (fun y => r y - w y) := by
    intro r
    rw [fitError_eq μ hP, fitError_eq μ hP, variance_eq_sub hm]
    simp only [expectation]
    have e1 : ∑ y, (μ y).toReal * r y * (w y - 1 / 2) =
        ∑ y, (μ y).toReal * (r y * w y) - (∑ y, (μ y).toReal * r y) / 2 := by
      rw [sum_div, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by ring
    have e2 : ∑ y, (μ y).toReal * w y * (w y - 1 / 2) =
        ∑ y, (μ y).toReal * w y ^ 2 - (∑ y, (μ y).toReal * w y) / 2 := by
      rw [sum_div, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by ring
    have e3 : ∑ y, (μ y).toReal * (r y - w y) ^ 2 = ∑ y, (μ y).toReal * r y ^ 2 -
        2 * ∑ y, (μ y).toReal * (r y * w y) + ∑ y, (μ y).toReal * w y ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by ring
    have e4 : ∑ y, (μ y).toReal * (r y - w y) =
        ∑ y, (μ y).toReal * r y - ∑ y, (μ y).toReal * w y := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [e1, e2, e3, e4, hw]
    ring
  have hvar0 : ∀ f : Y → ℝ, 0 ≤ variance (fun y => (μ y).toReal) f :=
    fun f => variance_nonneg (fun y => ENNReal.toReal_nonneg) f
  refine ⟨key, ?_, fun r => ?_, fun r => ?_⟩
  · rw [fitError_eq μ hP, variance_eq_sub hm]
    simp only [expectation]
    have e2 : ∑ y, (μ y).toReal * w y * (w y - 1 / 2) =
        ∑ y, (μ y).toReal * w y ^ 2 - (∑ y, (μ y).toReal * w y) / 2 := by
      rw [sum_div, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [e2, hw]
    ring
  · rw [key r]
    linarith [hvar0 (fun y => r y - w y)]
  · rw [key r]
    set u : Y → ℝ := fun y => r y - w y with hu
    have hiff : variance (fun y => (μ y).toReal) u = 0 ↔ ∃ c, ∀ y, μ y ≠ 0 → r y = w y + c := by
      have hne : ∀ y, μ y ≠ 0 → 0 < (μ y).toReal := fun y hy =>
        ENNReal.toReal_pos hy (μ.apply_ne_top y)
      constructor
      · intro h0
        refine ⟨expectation (fun y => (μ y).toReal) u, fun y hy => ?_⟩
        have hsum := (sum_eq_zero_iff_of_nonneg fun y _ =>
          mul_nonneg (ENNReal.toReal_nonneg (a := μ y)) (sq_nonneg
            (u y - expectation (fun y => (μ y).toReal) u))).mp h0 y (mem_univ y)
        have hsq := (mul_eq_zero.mp hsum).resolve_left (hne y hy).ne'
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
        simp only [hu] at this
        linarith
      · rintro ⟨c, hc⟩
        have hmass0 : ∀ y, μ y = 0 → (μ y).toReal = 0 := fun y hy => by simp [hy]
        have hE : expectation (fun y => (μ y).toReal) u = c := by
          rw [expectation, ← expectation_const hm c, expectation]
          refine sum_congr rfl fun y _ => ?_
          by_cases hy : μ y = 0
          · simp [hmass0 y hy]
          · simp only [hu, hc y hy]
            ring
        rw [variance, hE, expectation]
        refine sum_eq_zero fun y _ => ?_
        by_cases hy : μ y = 0
        · simp [hmass0 y hy]
        · simp only [hu, hc y hy]
          ring
    constructor
    · intro h
      exact hiff.mp (by linarith)
    · intro h
      rw [hiff.mpr h]
      ring

/-- **Every preference splits, in one way, into the differences of a reward and a rest under which
every answer has the win rate $1/2$ against the sampling law.** Let $Y$ be a finite set of answers
and $P(y, y')$, for $y, y' \in Y$, real numbers with $P(y, y') + P(y', y) = 1$; when they lie in
$[0, 1]$, $P(y, y')$ is read as the probability that $y$ is preferred to $y'$. Let $\mu$ be a
probability law on $Y$, the law from which the answers to compare are sampled, and let
$w(y) = \sum_{y'} \mu(y') P(y, y')$ be the win rate of $y$ against $\mu$. Let
$R(y, y') = P(y, y') - (w(y) - w(y'))$, so that $P(y, y') = w(y) - w(y') + R(y, y')$; these numbers
may lie outside $[0, 1]$. Then:

1. $R(y, y') + R(y', y) = 1$ for all $y, y'$;
2. $\sum_{y'} \mu(y') R(y, y') = 1/2$ for every $y$: every answer has the win rate $1/2$ against
   $\mu$ under $R$;
3. $\mu$ is a von Neumann winner of $R$: $\sum_{y, y'} \mu(y) \pi(y') R(y, y') \ge 1/2$ for every
   probability law $\pi$ on $Y$;
4. if $P(y, y') = s(y) - s(y') + R'(y, y')$ for all $y, y'$, for a function $s$ and numbers
   $R'(y, y')$ with $\sum_{y'} \mu(y') R'(y, y') = 1/2$ for every $y$, then $s = w + c$ for a
   constant $c$, and $R' = R$.

So the sampling law is an equilibrium of the symmetric game with the payoffs $R$, which are left
once the best reward is taken out, and this decomposition is unique up to the constant $c$. None of
these items needs $\mu(y) > 0$.

Source: derived here. Background: X. Jiang, L.-H. Lim, Y. Yao and Y. Ye, *Statistical Ranking and
Combinatorial Hodge Theory*, Mathematical Programming 127 (2011) (not read; unverified); R. Munos et
al., *Nash Learning from Human Feedback*, ICML 2024 (not read; unverified). -/
theorem preference_decomposition {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    (μ : PMF Y) :
    (∀ y y', residual P μ y y' + residual P μ y' y = 1) ∧
    (∀ y, ∑ y', (μ y').toReal * residual P μ y y' = 1 / 2) ∧
    IsVonNeumannWinner (residual P μ) μ ∧
    ∀ (s : Y → ℝ) (R' : Y → Y → ℝ), (∀ y y', P y y' = s y - s y' + R' y y') →
      (∀ y, ∑ y', (μ y').toReal * R' y y' = 1 / 2) →
      (∃ c, ∀ y, s y = winRate P μ y + c) ∧ R' = residual P μ := by
  have hm := sum_mass μ
  have hw := sum_winRate μ hP
  have hsym : ∀ y y', residual P μ y y' + residual P μ y' y = 1 := by
    intro y y'
    simp only [residual]
    linarith [hP y y']
  have hhalf : ∀ y, ∑ y', (μ y').toReal * residual P μ y y' = 1 / 2 := by
    intro y
    have h : ∀ y', (μ y').toReal * residual P μ y y' = (μ y').toReal * P y y' -
        winRate P μ y * (μ y').toReal + (μ y').toReal * winRate P μ y' := by
      intro y'
      simp only [residual]
      ring
    rw [sum_congr rfl fun y' _ => h y', sum_add_distrib, sum_sub_distrib, ← mul_sum, hm, hw,
      ← winRate]
    ring
  refine ⟨hsym, hhalf, ?_, fun s R' hs hR' => ?_⟩
  · rw [isVonNeumannWinner_iff_forall_pure]
    intro y
    have h : ∀ y', (μ y').toReal * residual P μ y' y =
        (μ y').toReal - (μ y').toReal * residual P μ y y' := by
      intro y'
      rw [show residual P μ y' y = 1 - residual P μ y y' by linarith [hsym y y']]
      ring
    rw [sum_congr rfl fun y' _ => h y', sum_sub_distrib, hm, hhalf]
    norm_num
  · -- the win rates of the decomposition
    have hwin : ∀ y, winRate P μ y = s y - ∑ y', (μ y').toReal * s y' + 1 / 2 := by
      intro y
      have h : ∀ y', (μ y').toReal * P y y' =
          s y * (μ y').toReal - (μ y').toReal * s y' + (μ y').toReal * R' y y' := by
        intro y'
        rw [hs y y']
        ring
      rw [winRate, sum_congr rfl fun y' _ => h y', sum_add_distrib, sum_sub_distrib, ← mul_sum,
        hm, hR' y]
      ring
    refine ⟨⟨∑ y', (μ y').toReal * s y' - 1 / 2, fun y => ?_⟩, ?_⟩
    · rw [hwin y]
      ring
    · funext y y'
      rw [residual, hwin y, hwin y', hs y y']
      ring

/-- **For a sampling law that charges every answer, the best reward is constant exactly when the
law is a von Neumann winner.** Let $Y$ be a finite set of answers and $P(y, y')$, for
$y, y' \in Y$, real numbers with $P(y, y') + P(y', y) = 1$; when they lie in $[0, 1]$, $P(y, y')$
is read as the probability that $y$ is preferred to $y'$. Let $\mu$ be a probability law on $Y$,
the law from which the answers to compare are sampled, and let $w(y) = \sum_{y'} \mu(y') P(y, y')$
be the win rate of $y$ against $\mu$. The law $\mu$ is a von Neumann winner of $P$ if
$\sum_{y, y'} \mu(y) \pi(y') P(y, y') \ge 1/2$ for every probability law $\pi$ on $Y$. Then:

1. $\sum_y \mu(y) w(y) = 1/2$;
2. if $w$ is constant, then $\mu$ is a von Neumann winner of $P$;
3. if $\mu(y) > 0$ for every $y$, then $\mu$ is a von Neumann winner of $P$ if and only if $w$ is
   constant.

Source: derived here. Background: X. Jiang, L.-H. Lim, Y. Yao and Y. Ye, *Statistical Ranking and
Combinatorial Hodge Theory*, Mathematical Programming 127 (2011) (not read; unverified); R. Munos et
al., *Nash Learning from Human Feedback*, ICML 2024 (not read; unverified). -/
theorem constant_win_rate_iff_winner {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    (μ : PMF Y) :
    ∑ y, (μ y).toReal * winRate P μ y = 1 / 2 ∧
    ((∃ c, ∀ y, winRate P μ y = c) → IsVonNeumannWinner P μ) ∧
    ((∀ y, μ y ≠ 0) → (IsVonNeumannWinner P μ ↔ ∃ c, ∀ y, winRate P μ y = c)) := by
  have hm := sum_mass μ
  have hw := sum_winRate μ hP
  have hconst : (∃ c, ∀ y, winRate P μ y = c) → IsVonNeumannWinner P μ := by
    rintro ⟨c, hc⟩
    have hc2 : c = 1 / 2 := by
      rw [← hw]
      simp_rw [hc]
      rw [← sum_mul, hm, one_mul]
    rw [isVonNeumannWinner_iff_forall_pure]
    intro y
    rw [sum_mul_swap μ hP, hc y, hc2]
    norm_num
  refine ⟨hw, hconst, fun hpos => ⟨fun hwin => ?_, hconst⟩⟩
  rw [isVonNeumannWinner_iff_forall_pure] at hwin
  have hle : ∀ y, winRate P μ y ≤ 1 / 2 := by
    intro y
    have := hwin y
    rw [sum_mul_swap μ hP] at this
    linarith
  refine ⟨1 / 2, fun y => ?_⟩
  have hsum : ∑ y, (μ y).toReal * (1 / 2 - winRate P μ y) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hm, hw]
    ring
  have hterm := (sum_eq_zero_iff_of_nonneg fun y _ =>
    mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hle y))).mp hsum y (mem_univ y)
  have hpos' : 0 < (μ y).toReal := ENNReal.toReal_pos (hpos y) (μ.apply_ne_top y)
  have := (mul_eq_zero.mp hterm).resolve_left hpos'.ne'
  linarith

end Cslib.MachineLearning.PreferenceDecomposition
