/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomialTrials
public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.Statistics.Sequential.LeadThatCannotBeLost
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Cast

/-! # Discounting is averaging over a random end

An episode with rewards `x_0, x_1, …` ends at a random time `T ≥ 1` with `P(T > t) = γ^t`, that is
`P(T = n + 1) = (1 - γ) γ^n` (the geometric law of the number of trials with success probability
`1 - γ`), independently of the rewards. The undiscounted sum `S_T = ∑_{t < T} x_t` until the end
and the discounted sum `D = ∑_t γ^t x_t` of the infinite episode have the same mean, and the
undiscounted sum has a larger or equal variance, larger by exactly the mean of
`G = ∑_n P(T = n) (S_n - D)²`, the variance of `S_T` given the rewards (`partialSum`,
`discountedSum`, `endVariance`).

* `hasSum_geometric_partialSum`: for a fixed reward sequence with `|x_t| ≤ B` and `0 ≤ γ < 1`,
  `E S_T = D`, `E S_T² = D² + G` and `G ≥ 0`; for `0 < γ < 1`, `G = 0` exactly when `x_t = 0` for
  every `t ≥ 1`.
* `expectation_endSum`: for reward sequences drawn from a finite law, independently of `T`, whose
  rewards are bounded on each outcome of positive weight, and `0 ≤ γ < 1`: `E S_T = E D` and
  `Var S_T = Var D + E G` with `E G ≥ 0`; for `0 < γ < 1`, `E G = 0` exactly when the rewards after
  the first step vanish on every outcome of positive weight.
* `constant_rewards`: for constant rewards `x_t = 1` and `0 ≤ γ < 1`, `D = 1/(1 - γ)` and
  `G = γ/(1 - γ)²`.

For a simulation this means: an episode stopped with probability `1 - γ` at each step gives,
without discounting, an unbiased estimate of the discounted value, at the price of the extra
variance `E G`. The discounted sum of an infinite episode cannot be computed in practice, and
cutting it at a fixed time can introduce a bias, which is not treated here. Random reward sequences
with a general law are not treated either (not formalized).

The first identity comes from `∑_{n ≤ N} P(T = n) S_n = ∑_{t < N} γ^t x_t - γ^N S_N` and
`|γ^N S_N| ≤ B N γ^N → 0`; the second from `S_n² = (S_n - D)² + 2 D S_n - D²` and
`∑_n P(T = n) = 1`. Since `P(T = n) > 0` for every `n ≥ 1` when `0 < γ < 1`, `G = 0` forces
`S_n = D` for every `n ≥ 1`, so `x_n = S_{n+1} - S_n = 0`.

## References

* M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley,
  1994 (not read; unverified)
-/

@[expose] public section

open Finset Filter Topology ProbabilityTheory MathlibExt.Probability.FiniteProbability
open MathlibExt.Probability.Statistics.LeadStop (walk)

namespace Cslib.Algorithms.Lean.MarkovDecision.RandomTermination

/-! ### The sums -/

-- The undiscounted sum `S_n = ∑_{t < n} x_t` of the first `n` rewards, another name for `walk`.
@[nolint docBlame]
abbrev partialSum (x : ℕ → ℝ) (n : ℕ) : ℝ := walk x n

-- The discounted sum `D = ∑_t γ^t x_t`.
@[nolint docBlame]
noncomputable def discountedSum (γ : ℝ) (x : ℕ → ℝ) : ℝ := ∑' t, γ ^ t * x t

-- The variance `G = ∑_n P(T = n) (S_n - D)²` of the undiscounted sum until the random end `T`,
-- given the rewards.
@[nolint docBlame]
noncomputable def endVariance (γ : ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑' n, geometricTrialsPMF (1 - γ) n * (partialSum x n - discountedSum γ x) ^ 2

/-! ### Elementary facts -/

-- The law of the end: `P(T = 0) = 0` and `P(T = n + 1) = (1 - γ) γ^n`.
private theorem weight_succ (γ : ℝ) (n : ℕ) :
    geometricTrialsPMF (1 - γ) (n + 1) = (1 - γ) * γ ^ n := by
  simp [geometricTrialsPMF]

-- No episode ends at time `0`.
private theorem weight_zero (γ : ℝ) : geometricTrialsPMF (1 - γ) 0 = 0 := rfl

-- The weights of the law of the end are nonnegative.
private theorem weight_nonneg {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (n : ℕ) :
    0 ≤ geometricTrialsPMF (1 - γ) n := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [weight_succ]; exact mul_nonneg (by linarith) (pow_nonneg hγ0 n)

-- One more reward.
private theorem partialSum_succ (x : ℕ → ℝ) (n : ℕ) :
    partialSum x (n + 1) = partialSum x n + x n := by
  simp [walk, sum_range_succ]

-- The sum of `n` rewards bounded by `B` is bounded by `n B`.
private theorem abs_partialSum_le {x : ℕ → ℝ} {B : ℝ} (hx : ∀ t, |x t| ≤ B) (n : ℕ) :
    |partialSum x n| ≤ n * B := by
  calc |partialSum x n| ≤ ∑ t ∈ range n, |x t| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ range n, B := sum_le_sum fun t _ ↦ hx t
    _ = n * B := by simp

-- The second moment of the end is finite: `∑_n P(T = n) n²` converges.
private theorem summable_weight_sq {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Summable fun n : ℕ ↦ geometricTrialsPMF (1 - γ) n * (n : ℝ) ^ 2 := by
  have hr : ‖γ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hγ0]; exact hγ1
  rw [← summable_nat_add_iff 1]
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h0 := summable_pow_mul_geometric_of_norm_lt_one 0 hr
  have hsum := ((h2.add (h1.mul_left 2)).add h0).mul_left (1 - γ)
  refine hsum.congr fun d ↦ ?_
  rw [weight_succ]
  push_cast
  ring

-- The sums weighted by the law of the end converge.
private theorem summable_weighted {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {x : ℕ → ℝ} {B : ℝ}
    (hx : ∀ t, |x t| ≤ B) :
    Summable (fun n ↦ geometricTrialsPMF (1 - γ) n * partialSum x n) ∧
      Summable (fun n ↦ geometricTrialsPMF (1 - γ) n * partialSum x n ^ 2) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hx 0)
  have hmean := (hasSum_mul_geometricTrialsPMF (p := 1 - γ) (by linarith) (by linarith)).summable
  refine ⟨Summable.of_norm_bounded (hmean.mul_left B) fun n ↦ ?_,
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (weight_nonneg hγ0 hγ1 n) (sq_nonneg _))
      (fun n ↦ ?_) ((summable_weight_sq hγ0 hγ1).mul_left (B ^ 2))⟩
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg hγ0 hγ1 n)]
    have := mul_le_mul_of_nonneg_left (abs_partialSum_le hx n) (weight_nonneg hγ0 hγ1 n)
    linarith
  · have h := abs_partialSum_le hx n
    have hsq : partialSum x n ^ 2 ≤ (n * B) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have := mul_le_mul_of_nonneg_left hsq (weight_nonneg hγ0 hγ1 n)
    nlinarith

-- The finite identity `∑_{n ≤ N} P(T = n) S_n = ∑_{t < N} γ^t x_t - γ^N S_N`.
private theorem sum_weight_partialSum (γ : ℝ) (x : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range (N + 1), geometricTrialsPMF (1 - γ) n * partialSum x n =
      ∑ t ∈ range N, γ ^ t * x t - γ ^ N * partialSum x N := by
  induction N with
  | zero => simp [weight_zero, walk]
  | succ N ih =>
    rw [sum_range_succ, ih, weight_succ, partialSum_succ, sum_range_succ, pow_succ]
    ring

/-! ### A fixed reward sequence -/

/-- **For a fixed reward sequence, the undiscounted sum until a geometric end has the discounted
sum as its mean, and its variance is 0 for a positive discount only if the rewards stop after the
first step.** Let $0 \le \gamma < 1$ and let $T \ge 1$ be a random end with
$P(T = n + 1) = (1 - \gamma)\gamma^n$ for every $n \ge 0$, so that $P(T > t) = \gamma^t$. Let
$x_0, x_1, \dots$ be real rewards with $|x_t| \le B$ for every $t$, let $S_n = \sum_{t < n} x_t$,
$D = \sum_t \gamma^t x_t$ and $G = \sum_n P(T = n) (S_n - D)^2$.

1. $\sum_n P(T = n)\, S_n = D$: the undiscounted sum until $T$ has mean $D$.
2. $\sum_n P(T = n)\, S_n^2 = D^2 + G$.
3. $G \ge 0$.
4. If $\gamma > 0$, then $G = 0$ if and only if $x_t = 0$ for every $t \ge 1$.

Source: derived here. Background: M. L. Puterman, *Markov Decision Processes: Discrete Stochastic
Dynamic Programming*, Wiley, 1994 (not read; unverified). -/
theorem hasSum_geometric_partialSum {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {x : ℕ → ℝ} {B : ℝ}
    (hx : ∀ t, |x t| ≤ B) :
    HasSum (fun n ↦ geometricTrialsPMF (1 - γ) n * partialSum x n) (discountedSum γ x) ∧
    HasSum (fun n ↦ geometricTrialsPMF (1 - γ) n * partialSum x n ^ 2)
      (discountedSum γ x ^ 2 + endVariance γ x) ∧
    0 ≤ endVariance γ x ∧
    (0 < γ → (endVariance γ x = 0 ↔ ∀ t, 1 ≤ t → x t = 0)) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hx 0)
  obtain ⟨hs1, hs2⟩ := summable_weighted hγ0 hγ1 hx
  have hw : HasSum (geometricTrialsPMF (1 - γ)) 1 :=
    hasSum_geometricTrialsPMF (by linarith) (by linarith)
  set D := discountedSum γ x
  -- The discounted sum converges absolutely.
  have hdisc : Summable fun t ↦ γ ^ t * x t := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ0 hγ1).mul_right B)
      fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
    exact mul_le_mul_of_nonneg_left (hx t) (pow_nonneg hγ0 t)
  -- The mean.
  have hmean : HasSum (fun n ↦ geometricTrialsPMF (1 - γ) n * partialSum x n) D := by
    rw [hs1.hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 1]
    simp only [sum_weight_partialSum]
    have h1 : Tendsto (fun N ↦ ∑ t ∈ range N, γ ^ t * x t) atTop (𝓝 D) :=
      hdisc.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ ↦ γ ^ N * partialSum x N) atTop (𝓝 0) := by
      have hlim := (tendsto_self_mul_const_pow_of_lt_one hγ0 hγ1).mul_const B
      rw [zero_mul] at hlim
      refine squeeze_zero_norm (fun N ↦ ?_) hlim
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 N)]
      have := mul_le_mul_of_nonneg_left (abs_partialSum_le hx N) (pow_nonneg hγ0 N)
      nlinarith
    simpa using h1.sub h2
  -- The variance given the rewards.
  have hG : Summable fun n ↦ geometricTrialsPMF (1 - γ) n * (partialSum x n - D) ^ 2 := by
    have := (hs2.sub (hs1.mul_left (2 * D))).add (hw.summable.mul_left (D ^ 2))
    refine this.congr fun n ↦ ?_
    ring
  have hterm : ∀ n, 0 ≤ geometricTrialsPMF (1 - γ) n * (partialSum x n - D) ^ 2 :=
    fun n ↦ mul_nonneg (weight_nonneg hγ0 hγ1 n) (sq_nonneg _)
  refine ⟨hmean, ?_, tsum_nonneg hterm, fun hγ ↦ ⟨fun h0 ↦ ?_, fun hzero ↦ ?_⟩⟩
  · have := (hG.hasSum.add (hmean.mul_left (2 * D))).sub (hw.mul_left (D ^ 2))
    convert this using 1
    · funext n; ring
    · simp only [endVariance, D]; ring
  · -- Every term vanishes, and the weights at `n ≥ 1` are positive.
    have hz0 := hG.hasSum
    rw [show ∑' n, geometricTrialsPMF (1 - γ) n * (partialSum x n - D) ^ 2 = 0 from h0] at hz0
    have hz := congrFun ((hasSum_zero_iff_of_nonneg hterm).1 hz0)
    have hS : ∀ n, 1 ≤ n → partialSum x n = D := by
      intro n hn
      have hpos : 0 < geometricTrialsPMF (1 - γ) n :=
        geometricTrialsPMF_pos (by linarith) (by linarith) hn
      have := hz n
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hpos.ne'
      · nlinarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h]
    intro t ht
    have e := partialSum_succ x t
    rw [hS (t + 1) (by omega), hS t ht] at e
    linarith
  · -- The undiscounted sums after the first step and the discounted sum all equal `x 0`.
    have hS : ∀ n, 1 ≤ n → partialSum x n = x 0 := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; simp [walk]
        · rw [partialSum_succ, ih h, hzero n h, add_zero]
    have hD : D = x 0 := by
      simp only [D, discountedSum]
      rw [tsum_eq_single 0 fun t ht ↦ by rw [hzero t (Nat.pos_of_ne_zero ht), mul_zero]]
      simp
    simp only [endVariance]
    refine (tsum_congr fun n ↦ ?_).trans tsum_zero
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, weight_zero, zero_mul]
    · rw [hS n h, ← hD, sub_self]; ring

/-! ### Random rewards with a finite law -/

/-- **For random rewards independent of the end, the undiscounted sum until a geometric end has the
mean of the discounted sum and a larger or equal variance, with the exact difference.** Let
$0 \le \gamma < 1$ and let $T \ge 1$ be a random end with $P(T = n + 1) = (1 - \gamma)\gamma^n$ for
every $n \ge 0$, so that $P(T > t) = \gamma^t$. Let the reward sequence
$x(\omega) = (x_0(\omega), x_1(\omega), \dots)$ be drawn from a finite law: weights
$q(\omega) \ge 0$ on a finite set with $\sum_\omega q(\omega) = 1$, independently of $T$, so that
the pair is drawn from the product of the two laws. Assume that the rewards of each outcome of
positive weight are bounded: for every $\omega$ with $q(\omega) > 0$ there is $B$ with
$|x_t(\omega)| \le B$ for every $t$. With $S_n$, $D$ and $G$ as functions of the rewards
($S_n = \sum_{t < n} x_t$, $D = \sum_t \gamma^t x_t$, $G = \sum_n P(T = n)(S_n - D)^2$), let $E$ be
the expectation under the product law, so that
$E f(T, x) = \sum_\omega q(\omega) \sum_n P(T = n) f(n, x(\omega))$, and let $\mathrm{Var}$ be the
variance under $q$.

1. $E S_T = E D$.
2. $E S_T^2 - (E S_T)^2 = \mathrm{Var}\, D + E G$.
3. $E G \ge 0$, so the variance of $S_T$ is at least that of $D$.
4. If $\gamma > 0$, then $E G = 0$ if and only if $x_t(\omega) = 0$ for every $t \ge 1$ and every
   $\omega$ with $q(\omega) > 0$.

Source: derived here. Background: M. L. Puterman, *Markov Decision Processes: Discrete Stochastic
Dynamic Programming*, Wiley, 1994 (not read; unverified). -/
theorem expectation_endSum {Ω : Type*} [Fintype Ω] {q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω)
    (hq1 : ∑ ω, q ω = 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {x : Ω → ℕ → ℝ}
    (hx : ∀ ω, 0 < q ω → ∃ B, ∀ t, |x ω t| ≤ B) :
    expectation q (fun ω ↦ ∑' n, geometricTrialsPMF (1 - γ) n * partialSum (x ω) n) =
      expectation q (fun ω ↦ discountedSum γ (x ω)) ∧
    expectation q (fun ω ↦ ∑' n, geometricTrialsPMF (1 - γ) n * partialSum (x ω) n ^ 2) -
        expectation q (fun ω ↦ ∑' n, geometricTrialsPMF (1 - γ) n * partialSum (x ω) n) ^ 2 =
      variance q (fun ω ↦ discountedSum γ (x ω)) +
        expectation q (fun ω ↦ endVariance γ (x ω)) ∧
    0 ≤ expectation q (fun ω ↦ endVariance γ (x ω)) ∧
    (0 < γ → (expectation q (fun ω ↦ endVariance γ (x ω)) = 0 ↔
      ∀ ω, 0 < q ω → ∀ t, 1 ≤ t → x ω t = 0)) := by
  -- Outcomes of weight `0` do not count.
  have hcongr : ∀ f g : Ω → ℝ, (∀ ω, 0 < q ω → f ω = g ω) →
      expectation q f = expectation q g := by
    intro f g h
    refine sum_congr rfl fun ω _ ↦ ?_
    rcases (hq ω).lt_or_eq with hpos | hzero
    · rw [h ω hpos]
    · rw [← hzero, zero_mul, zero_mul]
  have hfix : ∀ ω, 0 < q ω → _ := fun ω hω ↦
    hasSum_geometric_partialSum hγ0 hγ1 (hx ω hω).choose_spec
  have hmean := hcongr _ _ fun ω hω ↦ (hfix ω hω).1.tsum_eq
  have hsq := hcongr _ (fun ω ↦ discountedSum γ (x ω) ^ 2 + endVariance γ (x ω))
    fun ω hω ↦ (hfix ω hω).2.1.tsum_eq
  have hGnonneg : ∀ ω, 0 ≤ endVariance γ (x ω) := fun ω ↦
    tsum_nonneg fun n ↦ mul_nonneg (weight_nonneg hγ0 hγ1 n) (sq_nonneg _)
  have hEG : 0 ≤ expectation q (fun ω ↦ endVariance γ (x ω)) :=
    sum_nonneg fun ω _ ↦ mul_nonneg (hq ω) (hGnonneg ω)
  refine ⟨hmean, ?_, hEG, fun hγ ↦ ⟨fun h0 ↦ ?_, fun hzero ↦ ?_⟩⟩
  · rw [hsq, hmean, expectation_add, variance_eq_sub hq1]
    ring
  · intro ω hω
    have hterm := (sum_eq_zero_iff_of_nonneg fun ω _ ↦ mul_nonneg (hq ω) (hGnonneg ω)).1 h0 ω
      (mem_univ ω)
    have hG : endVariance γ (x ω) = 0 :=
      (mul_eq_zero.1 hterm).resolve_left hω.ne'
    exact ((hfix ω hω).2.2.2 hγ).1 hG
  · rw [hcongr _ (fun _ ↦ 0) fun ω hω ↦ ((hfix ω hω).2.2.2 hγ).2 (hzero ω hω)]
    simp [expectation]

/-! ### Constant rewards -/

/-- **For constant rewards the undiscounted sum until a geometric end has the variance
$\gamma/(1 - \gamma)^2$.** Let $0 \le \gamma < 1$ and let $T \ge 1$ be a random end with
$P(T = n + 1) = (1 - \gamma)\gamma^n$ for every $n \ge 0$, so that $P(T > t) = \gamma^t$. For the
rewards $x_t = 1$ for every $t$, let $S_n = n$, $D = \sum_t \gamma^t$ and
$G = \sum_n P(T = n)(S_n - D)^2$.

1. $D = 1/(1 - \gamma)$.
2. $G = \gamma/(1 - \gamma)^2$.

Source: derived here. Background: M. L. Puterman, *Markov Decision Processes: Discrete Stochastic
Dynamic Programming*, Wiley, 1994 (not read; unverified). -/
theorem constant_rewards {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    discountedSum γ (fun _ ↦ 1) = 1 / (1 - γ) ∧
    endVariance γ (fun _ ↦ 1) = γ / (1 - γ) ^ 2 := by
  have hγ : 0 < 1 - γ := by linarith
  have hD : discountedSum γ (fun _ ↦ 1) = 1 / (1 - γ) := by
    simp only [discountedSum, mul_one]
    rw [tsum_geometric_of_lt_one hγ0 hγ1, one_div]
  have hS : ∀ n, partialSum (fun _ ↦ (1 : ℝ)) n = n := fun n ↦ by simp [walk]
  -- The second moment of the end: `∑_n P(T = n) n² = (1 + γ) / (1 - γ)²`.
  have hr : ‖γ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hγ0]; exact hγ1
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 hr
  have h1 := hasSum_choose_mul_geometric_of_norm_lt_one 1 hr
  have hsecond : HasSum (fun n ↦ geometricTrialsPMF (1 - γ) n *
      partialSum (fun _ ↦ (1 : ℝ)) n ^ 2) ((1 + γ) / (1 - γ) ^ 2) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, weight_zero, zero_mul, sub_zero, hS]
    have := ((h2.mul_left 2).sub h1).mul_left (1 - γ)
    convert this using 1
    · funext d
      rw [weight_succ, Nat.cast_choose_two, Nat.choose_one_right]
      push_cast
      ring
    · field_simp
      ring
  have hsum := (hasSum_geometric_partialSum hγ0 hγ1 (x := fun _ ↦ 1) (B := 1)
    (fun _ ↦ by norm_num)).2.1
  have e := hsum.unique hsecond
  refine ⟨hD, ?_⟩
  rw [hD] at e
  field_simp at e ⊢
  linarith

end Cslib.Algorithms.Lean.MarkovDecision.RandomTermination
