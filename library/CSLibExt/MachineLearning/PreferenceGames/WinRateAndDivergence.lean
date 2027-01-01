/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PreferenceGames.RegularizedNash
public import CSLibExt.MachineLearning.RankRewards
public import MathlibExt.Probability.MarkovMixing
import MathlibExt.Probability.FiniteProbability
import MathlibExt.InformationTheory.DonskerVaradhanSubgaussian
import MathlibExt.Probability.FiniteStatisticalDistance
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.Probability.Statistics.GLM.Deviance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# How often can a policy that stays close to its reference win against it?

A policy $p$ is tuned against a reference policy $q$ with a penalty on the Kullback–Leibler
divergence. A judge compares one answer of $p$ with one independent answer of $q$. How often can $p$
win, whoever the judge is, when the divergence is at most $\kappa$?

**Setting.** A finite set $Y$ of answers to one prompt, probability laws $p$ and $q$ on $Y$, and a
preference function $s : Y \times Y \to \mathbb{R}$ with $s(x, y) \ge 0$ and $s(x, y) + s(y, x) = 1$
for all $x, y$: $s(x, y)$ is the probability that the judge prefers $x$ to $y$; ties count one half
and cycles are allowed. The win rate of $p$ against $q$ is $W = \sum_{x, y} p(x)\, q(y)\, s(x, y)$,
the probability that an answer drawn from $p$ is preferred to an independent answer drawn from $q$.
Divergences are in nats, in $[0, \infty]$.

* `scorePreference`: the preference function given by a real score, $1$, $1/2$ or $0$ as the score
  of $x$ is larger than, equal to or smaller than that of $y$.
* `score_against_reference`: for every preference function, the probability
  $g(x) = \sum_y q(y)\, s(x, y)$ that $x$ beats an answer of $q$ has mean $1/2$ under $q$, and
  $\sum_x q(x) \max(g(x) - t, 0) \le (1 - t)^2/2$ for every real $t$, as for a uniform variable on
  $[0, 1]$; hence $\sum_x q(x)\, e^{\lambda g(x)} \le (e^\lambda - 1)/\lambda$ for $\lambda \ne 0$
  and $\sum_x q(x)\, e^{\lambda (g(x) - 1/2)} \le e^{\lambda^2/24}$ for every real $\lambda$.
* `win_rate_and_divergence`: for every preference function, $6 (W - 1/2)^2 \le \min(D(p \| q), D(q
  \| p))$; so $|W - 1/2| \le \sqrt{\kappa/6}$ when one of the two divergences is at most $\kappa$.
  When both divergences are infinite this inequality gives no finite bound.
* `win_rate_and_total_variation`: for laws at total variation distance $t$ and every preference
  function, $|W - 1/2| \le t - t^2/2$, and the largest win rate over all preference functions is
  $1/2 + \frac12 \sum_{x, y} \max(p(x) q(y) - q(x) p(y), 0)$, attained by comparing $p(x) q(y)$ with
  $q(x) p(y)$.
* `total_variation_bound_attained`: for every $t \in [0, 1]$, three answers in a strict order with
  $p = (t, 1 - t, 0)$ and $q = (0, 1 - t, t)$ give total variation distance $t$ and
  $W = 1/2 + t - t^2/2$.
* `six_is_the_best_constant`: for every $c > 6$ there are a number $n$ of answers and laws $p$, $q$
  on them, with the strict order as judge, such that $D(p \| q) < c\, (W - 1/2)^2$.

**Reading.** For one prompt, answers drawn independently and every judge with $s \ge 0$ and $s(x,
y) + s(y, x) = 1$: a policy within divergence $0.1$ nat of its reference, in either direction, wins
at most $63\%$ of the comparisons with it, and within $0.01$ nat at most $54.1\%$; a win rate of
$90\%$ needs a divergence of at least $6 \cdot 0.4^2 = 0.96$ nat, in both directions. The best of
two independent answers of the reference, ranked by a score with ties broken by a fixed order, is
within divergence $\log 2 - 1/2$ nat of the reference (`BestOfN.klDiv_bestOfN_le`), so it wins less
than $68\%$ of the comparisons with the reference, for every judge. Pinsker's inequality, in the
form of Tsybakov, Introduction to Nonparametric Estimation (2009), Section 2.3 (not read;
unverified), applied to the score $g$ with values in $[0, 1]$, gives only $|W - 1/2| \le
\sqrt{\kappa/2}$ (not formalized), larger by the factor $\sqrt 3 \approx 1.73$ for every $\kappa >
0$. In total variation, laws at distance $0.1$ give a win rate of at most $0.595$, and three answers
in a strict order reach this value.

**Not claimed:** which policy reaches the bound for a given judge, win rates against another
opponent than the reference, and several prompts.

## References

* [R. Munos et al., *Nash Learning from Human Feedback*, ICML 2024 (Section 3)][munos2024nash] (not
  read; unverified), for the win rate of one policy against another.
* A. Xu and M. Raginsky, *Information-theoretic analysis of generalization capability of learning
  algorithms*, NeurIPS 30 (2017), the proof of Lemma 1 in Appendix A (p. 11) of arXiv:1705.07809v2
  (not read; unverified), for the step from an exponential moment bound to a divergence bound.
* Tsybakov, Introduction to Nonparametric Estimation (2009), Section 2.3 (not read; unverified), for
  Pinsker's inequality.
-/

@[expose] public section

namespace Cslib.MachineLearning.PreferenceGame.WinRateAndDivergence

open MeasureTheory ProbabilityTheory InformationTheory Real Finset
open MathlibExt.Probability.MarkovMixing (tvDist)
open MathlibExt.InformationTheory.DonskerVaradhanSubgaussian (abs_integral_sub_integral_le_sqrt)

variable {Y : Type*} [Fintype Y]

/-- **The preference function given by a score.** Let $Y$ be a set and $r : Y \to \mathbb{R}$ a
score. For $x, y \in Y$ the preference $s_r(x, y)$ is $1$ if $r(x) > r(y)$, $0$ if $r(x) < r(y)$ and
$1/2$ if $r(x) = r(y)$: the credit of the answer $x$ against the answer $y$ in the rewards by rank.

Source: introduced here. -/
noncomputable abbrev scorePreference (r : Y → ℝ) (x y : Y) : ℝ :=
  Cslib.MachineLearning.RankRewards.credit r x y

omit [Fintype Y] in
-- The preference by cases on the strict comparisons.
private theorem scorePreference_eq (r : Y → ℝ) (x y : Y) :
    scorePreference r x y = if r y < r x then 1 else if r x < r y then 0 else 1 / 2 := by
  unfold scorePreference Cslib.MachineLearning.RankRewards.credit
  rcases lt_trichotomy (r x) (r y) with h | h | h
  · simp [h, h.ne, not_lt.2 h.le]
  · simp [h]
  · simp [h]

omit [Fintype Y] in
/-- **The preference given by a score is a preference function.** For a set $Y$ and a score $r : Y
\to \mathbb{R}$, let $s_r(x, y)$ be $1$, $1/2$ or $0$ as $r(x)$ is larger than, equal to or smaller
than $r(y)$. Then $s_r(x, y) \ge 0$ and $s_r(x, y) + s_r(y, x) = 1$ for all $x, y \in Y$.

Source: derived here. -/
theorem scorePreference_spec (r : Y → ℝ) :
    (∀ x y, 0 ≤ scorePreference r x y) ∧
      ∀ x y, scorePreference r x y + scorePreference r y x = 1 := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [scorePreference_eq]
    split_ifs <;> norm_num
  · rw [scorePreference_eq, scorePreference_eq]
    rcases lt_trichotomy (r x) (r y) with h | h | h
    · simp [h, not_lt.2 h.le]
    · simp [h]
      norm_num
    · simp [h, not_lt.2 h.le]

/-! ### Analytic lemmas -/

-- `(2k + 1)! ≥ 6^k k!`.
private lemma six_pow_mul_factorial_le (k : ℕ) : 6 ^ k * k.factorial ≤ (2 * k + 1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    calc 6 ^ k * 6 * ((k + 1) * k.factorial)
        = 6 * (k + 1) * (6 ^ k * k.factorial) := by ring
      _ ≤ (2 * k + 1 + 1 + 1) * (2 * k + 1 + 1) * (2 * k + 1).factorial :=
        Nat.mul_le_mul (by nlinarith) ih
      _ = _ := by ring

-- `sinh u ≤ u e^{u²/6}` for `u ≥ 0`.
private lemma sinh_le_mul_exp {u : ℝ} (hu : 0 ≤ u) : sinh u ≤ u * exp (u ^ 2 / 6) := by
  rw [Real.sinh_eq_tsum, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ, ← tsum_mul_left]
  refine u.hasSum_sinh.summable.tsum_le_tsum (fun k ↦ ?_)
    ((NormedSpace.expSeries_summable' (u ^ 2 / 6)).mul_left u)
  simp only [div_pow, smul_eq_mul]
  rw [show u * ((k.factorial : ℝ)⁻¹ * ((u ^ 2) ^ k / 6 ^ k)) =
    u ^ (2 * k + 1) / (6 ^ k * k.factorial) by rw [← pow_mul, pow_succ]; field_simp]
  gcongr
  exact_mod_cast six_pow_mul_factorial_le k

-- `(e^λ - 1)/λ ≤ e^{λ/2 + λ²/24}` for `λ ≠ 0`, through `sinh u ≤ u e^{u²/6}`.
private lemma exp_sub_one_div_le {l : ℝ} (hl : l ≠ 0) :
    exp (-(l / 2)) * ((exp l - 1) / l) ≤ exp (l ^ 2 / 24) := by
  have key : exp (-(l / 2)) * ((exp l - 1) / l) = sinh (l / 2) / (l / 2) := by
    rw [Real.sinh_eq]
    have h2 : exp l = exp (l / 2) * exp (l / 2) := by rw [← Real.exp_add]; ring_nf
    rw [h2, Real.exp_neg]
    field_simp
  rw [key]
  rcases lt_or_gt_of_ne hl with h | h
  · have hu : 0 ≤ -(l / 2) := by linarith
    have := sinh_le_mul_exp hu
    rw [Real.sinh_neg, neg_sq] at this
    rw [div_le_iff_of_neg (by linarith)]
    have e : (l / 2) ^ 2 / 6 = l ^ 2 / 24 := by ring
    rw [e] at this
    linarith
  · have := sinh_le_mul_exp (show 0 ≤ l / 2 by linarith)
    rw [div_le_iff₀ (by linarith)]
    rw [show l ^ 2 / 24 = (l / 2) ^ 2 / 6 by ring]
    linarith

-- `∫₀¹ e^{λu} (x - u)₊ du = (e^{λx} - 1 - λx)/λ²` for `x ∈ [0, 1]` and `λ ≠ 0`.
private lemma integral_exp_mul_pos_part {l x : ℝ} (hl : l ≠ 0) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ u in (0 : ℝ)..1, exp (l * u) * max (x - u) 0 = (exp (l * x) - 1 - l * x) / l ^ 2 := by
  have hc : Continuous fun u ↦ exp (l * u) * max (x - u) 0 := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := x) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h2 : ∫ u in x..1, exp (l * u) * max (x - u) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun u hu ↦ ?_)]
    · simp
    · rw [Set.uIcc_of_le hx1] at hu
      simp [max_eq_right (by linarith [hu.1] : x - u ≤ 0)]
  have h1 : ∫ u in (0 : ℝ)..x, exp (l * u) * max (x - u) 0 =
      ∫ u in (0 : ℝ)..x, exp (l * u) * (x - u) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hx0] at hu
    simp only [max_eq_left (by linarith [hu.2] : 0 ≤ x - u)]
  rw [h2, add_zero, h1]
  have hF : ∀ u ∈ Set.uIcc 0 x, HasDerivAt (fun u ↦ exp (l * u) * ((x - u) / l + 1 / l ^ 2))
      (exp (l * u) * (x - u)) u := by
    intro u _
    have h := (((hasDerivAt_id u).const_mul l).exp).mul
      ((((hasDerivAt_id u).const_sub x).div_const l).add_const (1 / l ^ 2))
    convert h using 1
    · rfl
    · simp only [id]
      field_simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun u ↦ exp (l * u) * (x - u)).intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero, sub_self, zero_div, zero_add, one_mul, sub_zero]
  field_simp
  ring

-- `∫₀¹ e^{λu} (1 - u)²/2 du = (e^λ - 1 - λ - λ²/2)/λ³` for `λ ≠ 0`.
private lemma integral_exp_mul_sq {l : ℝ} (hl : l ≠ 0) :
    ∫ u in (0 : ℝ)..1, exp (l * u) * ((1 - u) ^ 2 / 2) = (exp l - 1 - l - l ^ 2 / 2) / l ^ 3 := by
  have hG : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun u ↦ exp (l * u) * ((1 - u) ^ 2 / (2 * l) + (1 - u) / l ^ 2 + 1 / l ^ 3))
      (exp (l * u) * ((1 - u) ^ 2 / 2)) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ 2 / (2 * l) + (1 - u) / l ^ 2 + 1 / l ^ 3)
        (-(1 - u) / l - 1 / l ^ 2) u := by
      have := ((((hasDerivAt_id u).const_sub 1).pow 2).div_const (2 * l)).add
        (((hasDerivAt_id u).const_sub 1).div_const (l ^ 2)) |>.add_const (1 / l ^ 3)
      convert this using 1
      · rfl
      · simp only [id]
        push_cast
        field_simp
        ring
    have h := (((hasDerivAt_id u).const_mul l).exp).mul h1
    convert h using 1
    · rfl
    · simp only [id]
      field_simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    ((by fun_prop : Continuous fun u ↦ exp (l * u) * ((1 - u) ^ 2 / 2)).intervalIntegrable _ _)]
  simp only [mul_one, mul_zero, Real.exp_zero, sub_self, one_mul, sub_zero]
  field_simp
  ring

/-! ### The score against the reference -/

omit [Fintype Y] in
-- The masses of a law are nonnegative and sum to one.
private lemma toReal_nonneg (q : PMF Y) (x : Y) : 0 ≤ (q x).toReal := ENNReal.toReal_nonneg

private lemma sum_toReal (q : PMF Y) : ∑ x, (q x).toReal = 1 :=
  MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one q

omit [Fintype Y] in
-- A preference function takes values in `[0, 1]`.
private lemma le_one_of_pref {s : Y → Y → ℝ} (hs0 : ∀ x y, 0 ≤ s x y)
    (hs : ∀ x y, s x y + s y x = 1) (x y : Y) : s x y ≤ 1 := by
  linarith [hs x y, hs0 y x]

-- The score against a law lies in `[0, 1]`.
private lemma score_mem {s : Y → Y → ℝ} (hs0 : ∀ x y, 0 ≤ s x y)
    (hs : ∀ x y, s x y + s y x = 1) (q : PMF Y) (x : Y) :
    0 ≤ preferenceAgainst s q x ∧ preferenceAgainst s q x ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (toReal_nonneg q y) (hs0 x y)
  · calc preferenceAgainst s q x ≤ ∑ y, (q y).toReal * 1 :=
          Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (le_one_of_pref hs0 hs x y) (toReal_nonneg q y)
      _ = 1 := by simp [sum_toReal]

-- The stop-loss bound: `∑ q (g - t)₊ ≤ (1 - t)²/2` for every real `t`.
private lemma stop_loss {s : Y → Y → ℝ} (hs0 : ∀ x y, 0 ≤ s x y)
    (hs : ∀ x y, s x y + s y x = 1) (q : PMF Y) (t : ℝ) :
    ∑ x, (q x).toReal * max (preferenceAgainst s q x - t) 0 ≤ (1 - t) ^ 2 / 2 := by
  classical
  set Q : Y → ℝ := fun x ↦ (q x).toReal with hQ
  have hQ0 : ∀ x, 0 ≤ Q x := toReal_nonneg q
  have hQ1 : ∑ x, Q x = 1 := sum_toReal q
  set A := univ.filter fun x ↦ t < preferenceAgainst s q x with hA
  set a := ∑ x ∈ A, Q x with ha
  have hg : ∀ x, preferenceAgainst s q x = ∑ y ∈ A, Q y * s x y + ∑ y ∈ univ.filter
      (fun x ↦ ¬ t < preferenceAgainst s q x), Q y * s x y := fun x ↦
    (Finset.sum_filter_add_sum_filter_not univ _ _).symm
  have hcompl : ∑ y ∈ univ.filter (fun x ↦ ¬ t < preferenceAgainst s q x), Q y = 1 - a := by
    rw [← hQ1, ← Finset.sum_filter_add_sum_filter_not univ (fun x ↦ t < preferenceAgainst s q x)]
    ring
  have h1 : ∑ x, Q x * max (preferenceAgainst s q x - t) 0 =
      ∑ x ∈ A, Q x * (preferenceAgainst s q x - t) := by
    rw [hA, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with h
    · rw [max_eq_left (by linarith)]
    · rw [max_eq_right (by linarith [not_lt.1 h]), mul_zero]
  have hAA : ∑ x ∈ A, Q x * ∑ y ∈ A, Q y * s x y = a ^ 2 / 2 := by
    have h2 : 2 * ∑ x ∈ A, Q x * ∑ y ∈ A, Q y * s x y = a ^ 2 := by
      have hsw : ∑ x ∈ A, Q x * ∑ y ∈ A, Q y * s x y =
          ∑ x ∈ A, Q x * ∑ y ∈ A, Q y * s y x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      calc 2 * ∑ x ∈ A, Q x * ∑ y ∈ A, Q y * s x y
          = ∑ x ∈ A, Q x * ∑ y ∈ A, Q y * s x y + ∑ x ∈ A, Q x * ∑ y ∈ A, Q y * s y x := by
            rw [← hsw]; ring
        _ = ∑ x ∈ A, Q x * ∑ y ∈ A, Q y := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [← mul_add, ← Finset.sum_add_distrib]
            congr 1
            exact Finset.sum_congr rfl fun y _ ↦ by rw [← mul_add, hs, mul_one]
        _ = a ^ 2 := by rw [← Finset.sum_mul, ← ha]; ring
    linarith
  have hAB : ∑ x ∈ A, Q x * ∑ y ∈ univ.filter (fun x ↦ ¬ t < preferenceAgainst s q x),
      Q y * s x y ≤ a * (1 - a) := by
    calc _ ≤ ∑ x ∈ A, Q x * ∑ y ∈ univ.filter (fun x ↦ ¬ t < preferenceAgainst s q x), Q y := by
          refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun y _ ↦ ?_) (hQ0 x)
          calc Q y * s x y ≤ Q y * 1 :=
                mul_le_mul_of_nonneg_left (le_one_of_pref hs0 hs x y) (hQ0 y)
            _ = Q y := mul_one _
      _ = a * (1 - a) := by rw [hcompl, ← Finset.sum_mul, ← ha]
  have h3 : ∑ x ∈ A, Q x * (preferenceAgainst s q x - t) ≤ a ^ 2 / 2 + a * (1 - a) - t * a := by
    have e : ∑ x ∈ A, Q x * (preferenceAgainst s q x - t) =
        ∑ x ∈ A, Q x * ∑ y ∈ A, Q y * s x y +
          ∑ x ∈ A, Q x * ∑ y ∈ univ.filter (fun x ↦ ¬ t < preferenceAgainst s q x),
            Q y * s x y - t * a := by
      rw [ha, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hg x]
      ring
    rw [e, hAA]
    linarith
  calc ∑ x, (q x).toReal * max (preferenceAgainst s q x - t) 0
      = ∑ x ∈ A, Q x * (preferenceAgainst s q x - t) := h1
    _ ≤ a ^ 2 / 2 + a * (1 - a) - t * a := h3
    _ ≤ (1 - t) ^ 2 / 2 := by nlinarith [sq_nonneg (1 - t - a)]

-- The exponential moment of the score: `∑ q e^{λ g} ≤ (e^λ - 1)/λ` for `λ ≠ 0`.
private lemma exp_moment {s : Y → Y → ℝ} (hs0 : ∀ x y, 0 ≤ s x y)
    (hs : ∀ x y, s x y + s y x = 1) (q : PMF Y) {l : ℝ} (hl : l ≠ 0) :
    ∑ x, (q x).toReal * exp (l * preferenceAgainst s q x) ≤ (exp l - 1) / l := by
  set g := preferenceAgainst s q with hgdef
  have hmem := score_mem hs0 hs q
  have hl2 : 0 < l ^ 2 := by positivity
  have hrep : ∀ x, exp (l * g x) = 1 + l * g x +
      l ^ 2 * ∫ u in (0 : ℝ)..1, exp (l * u) * max (g x - u) 0 := by
    intro x
    rw [integral_exp_mul_pos_part hl (hmem x).1 (hmem x).2]
    field_simp
    ring
  have hmean : ∑ x, (q x).toReal * g x = 1 / 2 := preference_self hs q
  have hint : ∀ x, IntervalIntegrable (fun u ↦ (q x).toReal *
      (exp (l * u) * max (g x - u) 0)) MeasureTheory.volume 0 1 := fun x ↦
    (by fun_prop : Continuous fun u ↦
      (q x).toReal * (exp (l * u) * max (g x - u) 0)).intervalIntegrable _ _
  have hsum' : ∑ x, (q x).toReal * ∫ u in (0 : ℝ)..1, exp (l * u) * max (g x - u) 0 =
      ∑ x, ∫ u in (0 : ℝ)..1, (q x).toReal * (exp (l * u) * max (g x - u) 0) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
  have hsum : ∑ x, (q x).toReal * ∫ u in (0 : ℝ)..1, exp (l * u) * max (g x - u) 0 =
      ∫ u in (0 : ℝ)..1, exp (l * u) * ∑ x, (q x).toReal * max (g x - u) 0 := by
    rw [hsum', ← intervalIntegral.integral_finsetSum fun x _ ↦ hint x]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hle : ∫ u in (0 : ℝ)..1, exp (l * u) * ∑ x, (q x).toReal * max (g x - u) 0 ≤
      ∫ u in (0 : ℝ)..1, exp (l * u) * ((1 - u) ^ 2 / 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun u _ ↦ ?_
    · exact (by fun_prop : Continuous fun u ↦
        exp (l * u) * ∑ x, (q x).toReal * max (g x - u) 0).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun u ↦
        exp (l * u) * ((1 - u) ^ 2 / 2)).intervalIntegrable _ _
    · exact mul_le_mul_of_nonneg_left (stop_loss hs0 hs q u) (Real.exp_pos _).le
  calc ∑ x, (q x).toReal * exp (l * g x)
      = ∑ x, (q x).toReal + l * ∑ x, (q x).toReal * g x +
          l ^ 2 * ∑ x, (q x).toReal * ∫ u in (0 : ℝ)..1, exp (l * u) * max (g x - u) 0 := by
        simp_rw [hrep, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
    _ ≤ 1 + l * (1 / 2) + l ^ 2 * ∫ u in (0 : ℝ)..1, exp (l * u) * ((1 - u) ^ 2 / 2) := by
        rw [sum_toReal, hmean, hsum]
        gcongr
    _ = (exp l - 1) / l := by
        rw [integral_exp_mul_sq hl]
        field_simp
        ring

/-- **For every preference function, the probability that an answer beats an answer of the reference
has mean 1/2 under the reference and is never more spread out than a uniform variable on [0, 1].**
Let $Y$ be a finite set, $q$ a probability law on $Y$ and $s : Y \times Y \to \mathbb{R}$ a
preference function: $s(x, y) \ge 0$ and $s(x, y) + s(y, x) = 1$ for all $x, y \in Y$. For $x \in Y$
let $g(x) = \sum_{y \in Y} q(y)\, s(x, y)$, the probability that $x$ is preferred to an answer drawn
from $q$. Then

1. $0 \le g(x) \le 1$ for every $x \in Y$;
2. $\sum_x q(x)\, g(x) = 1/2$;
3. $\sum_x q(x) \max(g(x) - t, 0) \le (1 - t)^2/2$ for every real $t$; for $0 \le t \le 1$ the right
   side is the mean of $\max(U - t, 0)$ for a variable $U$ uniform on $[0, 1]$;
4. $\sum_x q(x)\, e^{\lambda g(x)} \le (e^\lambda - 1)/\lambda$ for every real $\lambda \ne 0$; the
   right side is the mean of $e^{\lambda U}$;
5. $\sum_x q(x)\, e^{\lambda (g(x) - 1/2)} \le e^{\lambda^2/24}$ for every real $\lambda$.

Source: derived here. -/
theorem score_against_reference {s : Y → Y → ℝ} (hs0 : ∀ x y, 0 ≤ s x y)
    (hs : ∀ x y, s x y + s y x = 1) (q : PMF Y) :
    (∀ x, 0 ≤ preferenceAgainst s q x ∧ preferenceAgainst s q x ≤ 1) ∧
    ∑ x, (q x).toReal * preferenceAgainst s q x = 1 / 2 ∧
    (∀ t : ℝ, ∑ x, (q x).toReal * max (preferenceAgainst s q x - t) 0 ≤ (1 - t) ^ 2 / 2) ∧
    (∀ l : ℝ, l ≠ 0 →
      ∑ x, (q x).toReal * exp (l * preferenceAgainst s q x) ≤ (exp l - 1) / l) ∧
    ∀ l : ℝ, ∑ x, (q x).toReal * exp (l * (preferenceAgainst s q x - 1 / 2)) ≤
      exp (l ^ 2 / 24) := by
  refine ⟨score_mem hs0 hs q, preference_self hs q, stop_loss hs0 hs q,
    fun l hl ↦ exp_moment hs0 hs q hl, fun l ↦ ?_⟩
  rcases eq_or_ne l 0 with rfl | hl
  · simp [sum_toReal]
  · calc ∑ x, (q x).toReal * exp (l * (preferenceAgainst s q x - 1 / 2))
        = exp (-(l / 2)) * ∑ x, (q x).toReal * exp (l * preferenceAgainst s q x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
          ring_nf
      _ ≤ exp (-(l / 2)) * ((exp l - 1) / l) :=
          mul_le_mul_of_nonneg_left (exp_moment hs0 hs q hl) (Real.exp_pos _).le
      _ ≤ exp (l ^ 2 / 24) := exp_sub_one_div_le hl

-- One direction of the divergence bound: `|𝒫(p ≻ q) - 1/2| ≤ √(KL(p ‖ q)/6)`.
private lemma win_rate_le_sqrt [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {s : Y → Y → ℝ} (hs0 : ∀ x y, 0 ≤ s x y) (hs : ∀ x y, s x y + s y x = 1) (p q : PMF Y)
    (hKL : klDiv p.toMeasure q.toMeasure ≠ ⊤) :
    |preference s p q - 1 / 2| ≤ √((klDiv p.toMeasure q.toMeasure).toReal / 6) := by
  have hint : ∀ (r : PMF Y) (f : Y → ℝ), ∫ x, f x ∂r.toMeasure = ∑ x, (r x).toReal * f x :=
    fun r f ↦ by rw [PMF.integral_eq_sum]; simp [smul_eq_mul]
  have hq : ∫ x, preferenceAgainst s q x ∂q.toMeasure = 1 / 2 := by
    rw [hint]; exact preference_self hs q
  have hp : ∫ x, preferenceAgainst s q x ∂p.toMeasure = preference s p q := by
    rw [hint]; rfl
  have hsub : HasSubgaussianMGF (fun x ↦ preferenceAgainst s q x -
      ∫ y, preferenceAgainst s q y ∂q.toMeasure) (1 / 12) q.toMeasure := by
    refine ⟨fun t ↦ Integrable.of_finite, fun t ↦ ?_⟩
    rw [mgf, hint, hq]
    calc ∑ x, (q x).toReal * exp (t * (preferenceAgainst s q x - 1 / 2))
        ≤ exp (t ^ 2 / 24) := (score_against_reference hs0 hs q).2.2.2.2 t
      _ = exp (((1 / 12 : NNReal) : ℝ) * t ^ 2 / 2) := by
          congr 1; push_cast; ring
  have h := (abs_integral_sub_integral_le_sqrt hKL
    (measurable_of_finite _) hsub).2
  rw [hp, hq] at h
  calc |preference s p q - 1 / 2| ≤ √(2 * ((1 / 12 : NNReal) : ℝ) *
      (klDiv p.toMeasure q.toMeasure).toReal) := h
    _ = √((klDiv p.toMeasure q.toMeasure).toReal / 6) := by
        congr 1; push_cast; ring

-- The divergence bound in extended reals: `6 (𝒫(p ≻ q) - 1/2)² ≤ KL(p ‖ q)`.
private lemma win_rate_ofReal_le [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {s : Y → Y → ℝ} (hs0 : ∀ x y, 0 ≤ s x y) (hs : ∀ x y, s x y + s y x = 1) (p q : PMF Y) :
    ENNReal.ofReal (6 * (preference s p q - 1 / 2) ^ 2) ≤ klDiv p.toMeasure q.toMeasure := by
  by_cases hKL : klDiv p.toMeasure q.toMeasure = ⊤
  · rw [hKL]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal hKL]
  have h := win_rate_le_sqrt hs0 hs p q hKL
  have hsq := (Real.le_sqrt (abs_nonneg _) (by positivity)).1 h
  rw [sq_abs] at hsq
  linarith

/-- **If the Kullback–Leibler divergence between a law p and a reference law q on a finite set is at
most κ in one of its two directions, then for every preference function the win rate of p against q
is within √(κ/6) of 1/2.** Let $Y$ be a finite set, $p$ and $q$ probability laws on $Y$ and
$s : Y \times Y \to \mathbb{R}$ a preference function: $s(x, y) \ge 0$ and $s(x, y) + s(y, x) = 1$
for all $x, y \in Y$. Let $W = \sum_{x, y \in Y} p(x)\, q(y)\, s(x, y)$ be the win rate of $p$
against $q$, the probability that an answer drawn from $p$ is preferred to an independent answer
drawn from $q$, and let $D(p \| q) \in [0, \infty]$ be the Kullback–Leibler divergence of $p$ from
$q$ in nats. Then

1. $6 (W - 1/2)^2 \le \min(D(p \| q), D(q \| p))$;
2. for every real $\kappa$ with $D(p \| q) \le \kappa$ or $D(q \| p) \le \kappa$,
   $|W - 1/2| \le \sqrt{\kappa/6}$.

When both divergences are infinite, the theorem gives no bound.

Source: the step from the bound $\sum_x q(x)\, e^{\lambda (g(x) - 1/2)} \le e^{\lambda^2/24}$ for
every real $\lambda$, where $g(x) = \sum_y q(y)\, s(x, y)$, to the inequality $6 (W - 1/2)^2 \le D(p
\| q)$, and the same step with $p$ and $q$ exchanged, is the transport inequality for sub-Gaussian
functions: A. Xu and M. Raginsky, *Information-theoretic analysis of generalization capability of
learning algorithms*, NeurIPS 30 (2017), the proof of Lemma 1 in Appendix A (p. 11) of
arXiv:1705.07809v2, which is written there for the joint law of a pair of random variables and the
product of its marginals (not read; unverified). The win rate is the preference of one policy over
another of [R. Munos et al., *Nash Learning from Human Feedback*, ICML 2024 (Section
3)][munos2024nash] (not read; unverified). Derived here: the bound with $\lambda^2/24$, that is the
variance proxy $1/12$, which gives the constant $6$, with its proof. -/
theorem win_rate_and_divergence [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {s : Y → Y → ℝ} (hs0 : ∀ x y, 0 ≤ s x y) (hs : ∀ x y, s x y + s y x = 1) (p q : PMF Y) :
    ENNReal.ofReal (6 * (preference s p q - 1 / 2) ^ 2) ≤
      min (klDiv p.toMeasure q.toMeasure) (klDiv q.toMeasure p.toMeasure) ∧
    ∀ κ : ℝ, (klDiv p.toMeasure q.toMeasure ≤ ENNReal.ofReal κ ∨
      klDiv q.toMeasure p.toMeasure ≤ ENNReal.ofReal κ) →
        |preference s p q - 1 / 2| ≤ √(κ / 6) := by
  have h1 := win_rate_ofReal_le hs0 hs p q
  have h2 : ENNReal.ofReal (6 * (preference s p q - 1 / 2) ^ 2) ≤
      klDiv q.toMeasure p.toMeasure := by
    have h := win_rate_ofReal_le hs0 hs q p
    have hsw := preference_add_preference_swap hs p q
    rwa [show (preference s q p - 1 / 2) ^ 2 = (preference s p q - 1 / 2) ^ 2 by
      rw [show preference s q p = 1 - preference s p q by linarith]; ring] at h
  refine ⟨le_min h1 h2, fun κ hκ ↦ ?_⟩
  have hle : ENNReal.ofReal (6 * (preference s p q - 1 / 2) ^ 2) ≤ ENNReal.ofReal κ := by
    rcases hκ with h | h
    · exact h1.trans h
    · exact h2.trans h
  rcases le_or_gt 0 κ with hκ0 | hκ0
  · refine Real.abs_le_sqrt ?_
    have := (ENNReal.ofReal_le_ofReal_iff hκ0).1 hle
    linarith
  · rw [ENNReal.ofReal_of_nonpos hκ0.le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    have h0 : preference s p q - 1 / 2 = 0 := by nlinarith [sq_nonneg (preference s p q - 1 / 2)]
    rw [h0, abs_zero]
    exact Real.sqrt_nonneg _

/-! ### Total variation -/

-- The win rate as a double sum.
private lemma preference_eq_double_sum (s : Y → Y → ℝ) (p q : PMF Y) :
    preference s p q = ∑ x, ∑ y, (p x).toReal * (q y).toReal * s x y := by
  unfold preference preferenceAgainst
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

-- `𝒫(p ≻ q) - 1/2` is half the sum of `(p(x) q(y) - q(x) p(y)) s(x, y)`.
private lemma win_rate_sub_half {s : Y → Y → ℝ} (hs : ∀ x y, s x y + s y x = 1) (p q : PMF Y) :
    preference s p q - 1 / 2 =
      (∑ x, ∑ y, ((p x).toReal * (q y).toReal - (q x).toReal * (p y).toReal) * s x y) / 2 := by
  have hsw := preference_add_preference_swap hs p q
  have e : preference s q p = ∑ x, ∑ y, (q x).toReal * (p y).toReal * s x y :=
    preference_eq_double_sum s q p
  have e' : ∑ x, ∑ y, ((p x).toReal * (q y).toReal - (q x).toReal * (p y).toReal) * s x y =
      preference s p q - preference s q p := by
    rw [preference_eq_double_sum, e, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [e']
  linarith

-- The bound `D ≤ t - t²/2` through the overlap `min(p, q)`.
private lemma half_sum_pos_le (p q : PMF Y) :
    (∑ x, ∑ y, max ((p x).toReal * (q y).toReal - (q x).toReal * (p y).toReal) 0) / 2 ≤
      tvDist (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) -
        tvDist (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) ^ 2 / 2 := by
  set P : Y → ℝ := fun x ↦ (p x).toReal
  set Q : Y → ℝ := fun x ↦ (q x).toReal
  set t := tvDist P Q
  have hP1 : ∑ x, P x = 1 := sum_toReal p
  have hQ1 : ∑ x, Q x = 1 := sum_toReal q
  set m : Y → ℝ := fun x ↦ min (P x) (Q x)
  have hm : ∑ x, m x = 1 - t :=
    MathlibExt.Probability.FiniteStatisticalDistance.sum_min_eq_one_sub_tvDist hP1 hQ1
  set a : Y → ℝ := fun x ↦ P x - m x
  set b : Y → ℝ := fun x ↦ Q x - m x
  have ha0 : ∀ x, 0 ≤ a x := fun x ↦ by simp only [a, m]; linarith [min_le_left (P x) (Q x)]
  have hb0 : ∀ x, 0 ≤ b x := fun x ↦ by simp only [b, m]; linarith [min_le_right (P x) (Q x)]
  have hm0 : ∀ x, 0 ≤ m x := fun x ↦ le_min (toReal_nonneg p x) (toReal_nonneg q x)
  have ha : ∑ x, a x = t := by simp only [a, Finset.sum_sub_distrib, hP1, hm]; ring
  have hb : ∑ x, b x = t := by simp only [b, Finset.sum_sub_distrib, hQ1, hm]; ring
  have hpt : ∀ x y, max (P x * Q y - Q x * P y) 0 ≤ m x * b y + a x * m y + a x * b y := by
    intro x y
    have eP : P x = m x + a x := by simp only [a]; ring
    have eP' : P y = m y + a y := by simp only [a]; ring
    have eQ : Q x = m x + b x := by simp only [b]; ring
    have eQ' : Q y = m y + b y := by simp only [b]; ring
    rw [eP, eP', eQ, eQ']
    refine max_le ?_ (add_nonneg (add_nonneg (mul_nonneg (hm0 x) (hb0 y))
      (mul_nonneg (ha0 x) (hm0 y))) (mul_nonneg (ha0 x) (hb0 y)))
    nlinarith [mul_nonneg (hm0 x) (ha0 y), mul_nonneg (hb0 x) (hm0 y), mul_nonneg (hb0 x) (ha0 y)]
  have htot : ∑ x, ∑ y, (m x * b y + a x * m y + a x * b y) = 2 * t - t ^ 2 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hm, ha, hb]
    ring
  have := Finset.sum_le_sum fun x (_ : x ∈ univ) ↦ Finset.sum_le_sum fun y (_ : y ∈ univ) ↦ hpt x y
  rw [htot] at this
  linarith

/-- **For probability laws p and q on a finite set at total variation distance t and every
preference function, the win rate of p against q is within t − t²/2 of 1/2, and the largest win rate
over all preference functions is 1/2 plus half the sum of the positive parts of p(x)q(y) −
q(x)p(y).** Let $Y$ be a finite set, $p$ and $q$ probability laws on $Y$ and
$s : Y \times Y \to \mathbb{R}$ a preference function: $s(x, y) \ge 0$ and $s(x, y) + s(y, x) = 1$
for all $x, y \in Y$. Let $W = \sum_{x, y} p(x)\, q(y)\, s(x, y)$ be the win rate of $p$ against
$q$. Put $d(x, y) = p(x)\, q(y) - q(x)\, p(y)$, $D = \frac12 \sum_{x, y} \max(d(x, y), 0)$ and
$t = \frac12 \sum_x |p(x) - q(x)|$. Let $s^*$ be $1$ where $d > 0$, $0$ where $d < 0$ and $1/2$
where $d = 0$. Then

1. $W - 1/2 = \frac12 \sum_{x, y} d(x, y)\, s(x, y)$;
2. $W - 1/2 \le D$;
3. $s^*$ is a preference function, and its win rate is $1/2 + D$;
4. $D \le t - t^2/2$;
5. $|W - 1/2| \le t - t^2/2$.

Source: derived here. -/
theorem win_rate_and_total_variation {s : Y → Y → ℝ} (hs0 : ∀ x y, 0 ≤ s x y)
    (hs : ∀ x y, s x y + s y x = 1) (p q : PMF Y) :
    let d : Y → Y → ℝ := fun x y ↦ (p x).toReal * (q y).toReal - (q x).toReal * (p y).toReal
    let D : ℝ := (∑ x, ∑ y, max (d x y) 0) / 2
    let t : ℝ := tvDist (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal)
    let sMax : Y → Y → ℝ := fun x y ↦ if 0 < d x y then 1 else if d x y < 0 then 0 else 1 / 2
    preference s p q - 1 / 2 = (∑ x, ∑ y, d x y * s x y) / 2 ∧
    preference s p q - 1 / 2 ≤ D ∧
    ((∀ x y, 0 ≤ sMax x y ∧ sMax x y + sMax y x = 1) ∧ preference sMax p q - 1 / 2 = D) ∧
    D ≤ t - t ^ 2 / 2 ∧
    |preference s p q - 1 / 2| ≤ t - t ^ 2 / 2 := by
  intro d D t sMax
  have hle : ∀ (p q : PMF Y), preference s p q - 1 / 2 ≤
      (∑ x, ∑ y, max ((p x).toReal * (q y).toReal - (q x).toReal * (p y).toReal) 0) / 2 := by
    intro p q
    rw [win_rate_sub_half hs p q]
    gcongr with x _ y _
    rcases le_or_gt 0 ((p x).toReal * (q y).toReal - (q x).toReal * (p y).toReal) with h | h
    · rw [max_eq_left h]
      exact mul_le_of_le_one_right h (le_one_of_pref hs0 hs x y)
    · rw [max_eq_right h.le]
      exact mul_nonpos_of_nonpos_of_nonneg h.le (hs0 x y)
  have hsstar : ∀ x y, (if 0 < d x y then (1 : ℝ) else if d x y < 0 then 0 else 1 / 2) +
      (if 0 < d y x then 1 else if d y x < 0 then 0 else 1 / 2) = 1 := by
    intro x y
    have hd : d y x = -d x y := by simp only [d]; ring
    rw [hd]
    rcases lt_trichotomy (d x y) 0 with h | h | h
    · simp [h, not_lt.2 h.le, neg_pos.2 h]
    · simp [h]
      norm_num
    · simp [h, neg_neg_iff_pos.2 h, not_lt.2 (neg_nonpos.2 h.le)]
  refine ⟨win_rate_sub_half hs p q, hle p q, ⟨fun x y ↦ ⟨?_, hsstar x y⟩, ?_⟩,
    half_sum_pos_le p q, ?_⟩
  · change 0 ≤ (if 0 < d x y then (1 : ℝ) else if d x y < 0 then 0 else 1 / 2)
    split_ifs <;> norm_num
  · rw [win_rate_sub_half hsstar p q]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    change d x y * _ = max (d x y) 0
    rcases lt_trichotomy (d x y) 0 with h | h | h
    · simp [h, not_lt.2 h.le, max_eq_right h.le]
    · simp [h]
    · simp [h, max_eq_left h.le]
  · rw [abs_le]
    constructor
    · have h1 := hle q p
      have h2 := half_sum_pos_le q p
      have hsw := preference_add_preference_swap hs p q
      rw [MathlibExt.Probability.MarkovMixing.tvDist_comm] at h2
      linarith
    · exact (hle p q).trans (half_sum_pos_le p q)

-- A nonnegative vector of total one is the vector of masses of a law.
private lemma exists_pmf (v : Y → ℝ) (hv0 : ∀ x, 0 ≤ v x) (hv1 : ∑ x, v x = 1) :
    ∃ p : PMF Y, ∀ x, (p x).toReal = v x := by
  refine ⟨PMF.ofFintype (fun x ↦ ENNReal.ofReal (v x)) ?_, fun x ↦ ?_⟩
  · rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hv0 x, hv1, ENNReal.ofReal_one]
  · simp [ENNReal.toReal_ofReal (hv0 x)]

/-- **For every t in [0, 1], three answers in a strict order with laws (t, 1 − t, 0) and (0, 1 − t,
t) are at total variation distance t, and the win rate of the first law against the second is 1/2 +
t − t²/2.** Let the answers be $0, 1, 2$, judged by the score $(2, 1, 0)$: $s(x, y)$ is $1$, $1/2$
or $0$ as the score of $x$ is larger than, equal to or smaller than the score of $y$. For
$0 \le t \le 1$ there are probability laws $p = (t, 1 - t, 0)$ and $q = (0, 1 - t, t)$ on these
answers; they satisfy $\frac12 \sum_x |p(x) - q(x)| = t$ and
$\sum_{x, y} p(x)\, q(y)\, s(x, y) = 1/2 + t - t^2/2$.

Source: derived here. -/
theorem total_variation_bound_attained (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ p q : PMF (Fin 3),
      (∀ x, (p x).toReal = ![t, 1 - t, 0] x) ∧ (∀ x, (q x).toReal = ![0, 1 - t, t] x) ∧
      tvDist (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) = t ∧
      preference (scorePreference ![2, 1, 0]) p q = 1 / 2 + t - t ^ 2 / 2 := by
  obtain ⟨p, hp⟩ := exists_pmf (![t, 1 - t, 0] : Fin 3 → ℝ)
    (fun x ↦ by fin_cases x <;> simp <;> linarith) (by simp [Fin.sum_univ_three])
  obtain ⟨q, hq⟩ := exists_pmf (![0, 1 - t, t] : Fin 3 → ℝ)
    (fun x ↦ by fin_cases x <;> simp <;> linarith) (by simp [Fin.sum_univ_three])
  refine ⟨p, q, hp, hq, ?_, ?_⟩
  · rw [MathlibExt.Probability.MarkovMixing.tvDist, Fin.sum_univ_three]
    simp only [hp, hq]
    simp [abs_of_nonneg ht0]
    ring
  · rw [preference_eq_double_sum, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp only [hp, hq, scorePreference_eq]
    norm_num
    ring

/-! ### The constant six cannot be improved -/

-- `∑_{k<m} (2k + 1) = m²`.
private lemma sum_range_odd (m : ℕ) : ∑ k ∈ range m, (2 * (k : ℝ) + 1) = (m : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

-- `∑_{k<n} (2k + 1 - n) = 0`.
private lemma sum_range_centred (n : ℕ) : ∑ k ∈ range n, (2 * (k : ℝ) + 1 - n) = 0 := by
  rw [Finset.sum_sub_distrib, sum_range_odd]
  simp
  ring

-- `∑_{k<n} (2k + 1 - n)² = (n³ - n)/3`.
private lemma sum_range_centred_sq (n : ℕ) :
    ∑ k ∈ range n, (2 * (k : ℝ) + 1 - n) ^ 2 = ((n : ℝ) ^ 3 - n) / 3 := by
  have h2 : ∀ m : ℕ, ∑ k ∈ range m, (2 * (k : ℝ) + 1) ^ 2 = m * (4 * (m : ℝ) ^ 2 - 1) / 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  have e : ∀ k : ℕ, (2 * (k : ℝ) + 1 - n) ^ 2 =
      (2 * (k : ℝ) + 1) ^ 2 - 2 * n * (2 * (k : ℝ) + 1) + (n : ℝ) ^ 2 := fun k ↦ by ring
  rw [Finset.sum_congr rfl fun k _ ↦ e k, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, h2, sum_range_odd, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

-- The rank of `k` among `0, …, n - 1`, ties counted one half: `k + 1/2`.
private lemma sum_range_rank {n k : ℕ} (hk : k < n) :
    ∑ y ∈ range n, (if (y : ℝ) < k then (1 : ℝ) else if (k : ℝ) < y then 0 else 1 / 2) =
      k + 1 / 2 := by
  have key : ∀ m : ℕ, ∑ y ∈ range m,
      (if (y : ℝ) < k then (1 : ℝ) else if (k : ℝ) < y then 0 else 1 / 2) =
        if m ≤ k then (m : ℝ) else k + 1 / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih]
      rcases lt_trichotomy m k with h | h | h
      · have h' : (m : ℝ) < k := by exact_mod_cast h
        rw [ite_eq_left h.le, ite_eq_left h', ite_eq_left (by omega)]
        push_cast
        ring
      · subst h
        rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _),
          ite_eq_right (by omega)]
      · have h' : (k : ℝ) < m := by exact_mod_cast h
        rw [ite_eq_right (by omega), ite_eq_right (not_lt.2 h'.le), ite_eq_left h',
          ite_eq_right (by omega), add_zero]
  rw [key n, ite_eq_right (by omega)]

/-- **For every c > 6 there are a number n of answers and laws p, q on them, with the strict order
as judge, such that the Kullback–Leibler divergence of p from q is smaller than c times the square
of the win rate of p against q minus 1/2.** For a natural number $n$ let the answers be
$0, 1, \dots, n - 1$, judged by their order: $s(x, y)$ is $1$ if $x > y$, $1/2$ if $x = y$ and $0$
if $x < y$. For probability laws $p$ and $q$ on these answers let
$W = \sum_{x, y} p(x)\, q(y)\, s(x, y)$ and let $D(p \| q) \in [0, \infty]$ be the Kullback–Leibler
divergence of $p$ from $q$ in nats. For every real $c > 6$ there are $n$ and laws $p$, $q$ on
$\{0, \dots, n - 1\}$ with $D(p \| q) < c\, (W - 1/2)^2$.

Source: derived here. -/
theorem six_is_the_best_constant (c : ℝ) (hc : 6 < c) :
    ∃ (n : ℕ) (p q : PMF (Fin n)), klDiv p.toMeasure q.toMeasure <
      ENNReal.ofReal
        (c * (preference (scorePreference fun k : Fin n ↦ (k : ℝ)) p q - 1 / 2) ^ 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (c - 6))
  have hc6 : 0 < c - 6 := by linarith
  have hcpos : 0 < c := by linarith
  set N : ℝ := (n : ℝ) with hNdef
  have hN0 : 0 < N := lt_of_le_of_lt (div_nonneg hcpos.le hc6.le) hn
  have hN1 : 1 ≤ N := by
    have : n ≠ 0 := by rintro h; simp [hNdef, h] at hN0
    rw [hNdef]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hNc : c < N ^ 2 * (c - 6) := by
    have h1 : c < N * (c - 6) := by rwa [div_lt_iff₀ hc6] at hn
    nlinarith
  set V : ℝ := (N ^ 2 - 1) / (12 * N ^ 2) with hVdef
  have hV : 1 / 2 < c * V := by
    rw [hVdef, mul_div_assoc', lt_div_iff₀ (by positivity)]
    nlinarith
  have hV0 : 0 < V := by
    by_contra h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hcpos.le (not_lt.1 h)]
  set E0 := 16 * V * (c * V - 1 / 2) with hE0
  have hE0pos : 0 < E0 := by rw [hE0]; nlinarith
  set ε := min 1 (E0 / 2) with hεdef
  have hε0 : 0 < ε := lt_min one_pos (by linarith)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεE : ε < E0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set h : Fin n → ℝ := fun k ↦ (2 * ((k : ℕ) : ℝ) + 1 - N) / (2 * N) with hhdef
  have habs : ∀ k : Fin n, |h k| ≤ 1 / 2 := by
    intro k
    have hk : ((k : ℕ) : ℝ) + 1 ≤ N := by rw [hNdef]; exact_mod_cast Nat.succ_le_of_lt k.isLt
    have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    rw [hhdef, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * N), div_le_iff₀ (by positivity),
      abs_le]
    constructor <;> linarith
  have hsum_h : ∑ k, h k = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (2 * (k : ℝ) + 1 - N) / (2 * N)), ← Finset.sum_div,
      sum_range_centred, zero_div]
  have hsum_h2 : ∑ k, h k ^ 2 = N * V := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((2 * (k : ℝ) + 1 - N) / (2 * N)) ^ 2)]
    simp_rw [div_pow]
    rw [← Finset.sum_div, sum_range_centred_sq, hVdef]
    field_simp
    ring
  obtain ⟨q, hq⟩ := exists_pmf (fun _ : Fin n ↦ 1 / N) (fun _ ↦ by positivity) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    exact hNdef.symm)
  have hp0 : ∀ k, 0 ≤ 1 / N * (1 + ε * h k) := fun k ↦ by
    have := abs_le.1 (habs k)
    have : -(1 / 2) ≤ ε * h k := by nlinarith
    exact mul_nonneg (by positivity) (by linarith)
  obtain ⟨p, hp⟩ := exists_pmf (fun k ↦ 1 / N * (1 + ε * h k)) hp0 (by
    simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_h, mul_zero, add_zero]
    field_simp
    exact hNdef.symm)
  refine ⟨n, p, q, ?_⟩
  set s := scorePreference fun k : Fin n ↦ ((k : ℕ) : ℝ)
  have hg : ∀ k, preferenceAgainst s q k = h k + 1 / 2 := by
    intro k
    unfold preferenceAgainst
    simp only [hq, s, scorePreference_eq, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun y : ℕ ↦ if (y : ℝ) < ((k : ℕ) : ℝ) then (1 : ℝ)
      else if ((k : ℕ) : ℝ) < y then 0 else 1 / 2), sum_range_rank k.isLt, hhdef]
    field_simp
    ring
  have hW : preference s p q - 1 / 2 = ε * V := by
    unfold preference
    simp only [hp, hg]
    have e : ∀ k, 1 / N * (1 + ε * h k) * (h k + 1 / 2) =
        1 / N * (1 / 2) + (1 / N * (1 + ε / 2)) * h k + ε / N * h k ^ 2 := fun k ↦ by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hsum_h, hsum_h2]
    field_simp
    ring
  have hqne : ∀ a, q a = 0 → p a = 0 := by
    intro a ha
    have := hq a
    rw [ha, ENNReal.toReal_zero] at this
    exact absurd this (by positivity)
  have hKLne := klDiv_ne_top (toMeasure_absolutelyContinuous hqne)
    (Integrable.of_finite (f := llr p.toMeasure q.toMeasure))
  have hKL : (klDiv p.toMeasure q.toMeasure).toReal ≤ ε ^ 2 * V / 2 + ε ^ 3 / 16 := by
    rw [toReal_klDiv_toMeasure hqne]
    have hterm : ∀ k, (p k).toReal * log ((p k).toReal / (q k).toReal) ≤
        1 / N * (ε * h k + ε ^ 2 * h k ^ 2 / 2 + ε ^ 3 / 16) := by
      intro k
      rw [hp, hq, show 1 / N * (1 + ε * h k) / (1 / N) = 1 + ε * h k by field_simp]
      have hx : 0 ≤ 1 + ε * h k := by
        have := abs_le.1 (habs k)
        have : -(1 / 2) ≤ ε * h k := by nlinarith
        linarith
      have hcub := MathlibExt.Probability.Statistics.GLM.abs_two_mul_mul_log_add_one_sub_sq_le hx
      have hu : |1 + ε * h k - 1| ^ 3 ≤ ε ^ 3 / 8 := by
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hε0]
        have : ε * |h k| ≤ ε / 2 := by nlinarith [habs k]
        calc (ε * |h k|) ^ 3 ≤ (ε / 2) ^ 3 := by gcongr
          _ = ε ^ 3 / 8 := by ring
      have h2 := (abs_le.1 (hcub.trans hu)).2
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    calc ∑ k, (p k).toReal * log ((p k).toReal / (q k).toReal)
        ≤ ∑ k, 1 / N * (ε * h k + ε ^ 2 * h k ^ 2 / 2 + ε ^ 3 / 16) := Finset.sum_le_sum
          fun k _ ↦ hterm k
      _ = ε ^ 2 * V / 2 + ε ^ 3 / 16 := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          rw [hsum_h, show ∑ i, ε ^ 2 * h i ^ 2 / 2 = ε ^ 2 / 2 * ∑ i, h i ^ 2 by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring, hsum_h2, ← hNdef]
          field_simp
          ring
  rw [← ENNReal.ofReal_toReal hKLne, hW, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  calc (klDiv p.toMeasure q.toMeasure).toReal ≤ ε ^ 2 * V / 2 + ε ^ 3 / 16 := hKL
    _ < c * (ε * V) ^ 2 := by
        have : ε / 16 < V * (c * V - 1 / 2) := by linarith
        nlinarith [mul_pos (pow_pos hε0 2) (sub_pos.2 this)]

end Cslib.MachineLearning.PreferenceGame.WinRateAndDivergence
