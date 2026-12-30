/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.KLRegularizedSensitivity
public import CSLibExt.MachineLearning.VerifiableRewards.BinaryRewardTilt
import MathlibExt.Probability.FiniteProbability
import Mathlib.Tactic

/-!
# The penalty that gives the most right answers against a checker with false positives

A policy is trained with a checker's acceptance as reward and a Kullback–Leibler penalty $\beta$
from a reference policy. The checker accepts every right answer with the same rate $c$, but may
accept some wrong answers more often. Which penalty gives the most right answers? Take one right
answer of reference probability $1/2$ accepted with rate $1/2$, a wrong answer of probability
$1/100$ that the checker always accepts and a wrong answer of probability $49/100$ that it never
accepts. The probability of a right answer is $1/2$ at the reference, rises to $25/32$ at
$\beta = 1/\log 49$ and tends to $0$ as $\beta \to 0$.

Write $S(\beta)$ for the probability of a right answer and $A(\beta)$ for the mean acceptance.
Assume that the rates are nonnegative, that some right answer has positive reference probability,
that the reference mean acceptance is below $c$, and that some wrong answer of positive reference
probability is accepted with a rate above $c$. Then the mean acceptance equals $c$ at exactly one
penalty $\beta^*$ and is below $c$ exactly above it, and lowering the penalty raises $S$ above
$\beta^*$ and lowers it below $\beta^*$: stop lowering the penalty when the mean acceptance on the
training answers reaches the acceptance rate of right answers. This penalty is the only maximizer of
$S$, and there the share of right answers among the accepted answers equals $S$.

* `antitoneOn_success`: $S$ is nonincreasing on $(0, \infty)$ when every right answer is accepted
  with rate $c$ and no wrong answer of positive reference probability is accepted with a rate above
  $c$.
* `monotoneOn_success`: $S$ is nondecreasing on $(0, \infty)$ when every right answer is accepted
  with rate $c$ and the reference mean acceptance is at least $c$.
* `exists_penalty_mean_acceptance_eq`: for nonnegative rates, right answers accepted with rate $c$
  and one of them of positive reference probability, a reference mean acceptance below $c$ and a
  wrong answer of positive reference probability accepted with a rate above $c$, the unique
  $\beta^* > 0$ with $A(\beta^*) = c$ is the unique maximizer of $S$, which increases before it and
  decreases after it, $A(\beta) < c$ exactly for $\beta > \beta^*$, and at $\beta^*$ the share of
  right answers among the accepted answers equals $S(\beta^*)$.

## References

L. Gao, J. Schulman and J. Hilton, *Scaling Laws for Reward Model Overoptimization*, ICML 2023.
-/

@[expose] public section

namespace Cslib.MachineLearning.KLRegularizedReward

open Filter Topology Finset

variable {X Y : Type*} [Fintype Y]

-- The success under the tilt is `q(R) e^{c/b} / Z(b)`.
private lemma success_eq (a : X × Y → ℝ) (πref : X → PMF Y) (x : X) (R : Finset Y) {c : ℝ}
    (hc : ∀ y ∈ R, a (x, y) = c) (b : ℝ) :
    ∑ y ∈ R, (optimalPolicy a πref b x y).toReal =
      (∑ y ∈ R, (πref x y).toReal) * Real.exp (c / b) / partitionFunction a πref b x := by
  simp only [optimalPolicy_toReal, ← sum_div, sum_mul]
  congr 1
  exact sum_congr rfl fun y hy => by rw [hc y hy]

-- The mean acceptance under the tilt, as a ratio of two sums.
private lemma meanAcceptance_eq (a : X × Y → ℝ) (πref : X → PMF Y) (x : X) (b : ℝ) :
    ∑ y, (optimalPolicy a πref b x y).toReal * a (x, y) =
      (∑ y, (πref x y).toReal * Real.exp (a (x, y) / b) * a (x, y)) /
        partitionFunction a πref b x := by
  simp only [optimalPolicy_toReal, sum_div]
  exact sum_congr rfl fun y _ => by ring

-- The derivative of `a / b` in `b`.
private lemma hasDerivAt_div_self (k : ℝ) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (fun b => k / b) (-k / β ^ 2) β := by
  have h := (hasDerivAt_inv hβ.ne').const_mul k
  convert h using 1
  · funext b
    rw [div_eq_mul_inv]
  · ring

-- The derivative of the partition function in the penalty.
private lemma hasDerivAt_partitionFunction (a : X × Y → ℝ) (πref : X → PMF Y) (x : X) {β : ℝ}
    (hβ : 0 < β) :
    HasDerivAt (fun b => partitionFunction a πref b x)
      (-(∑ y, (πref x y).toReal * Real.exp (a (x, y) / β) * a (x, y)) / β ^ 2) β := by
  have h : ∀ y ∈ (univ : Finset Y),
      HasDerivAt (fun b => (πref x y).toReal * Real.exp (a (x, y) / b))
        ((πref x y).toReal * (Real.exp (a (x, y) / β) * (-a (x, y) / β ^ 2))) β :=
    fun y _ => ((hasDerivAt_div_self (a (x, y)) hβ).exp).const_mul _
  convert HasDerivAt.sum h using 1
  · funext b
    simp [partitionFunction]
  · rw [neg_div, sum_div, ← sum_neg_distrib]
    exact sum_congr rfl fun y _ => by ring

-- The derivative of the probability `S` of a right answer in the penalty is `S (A - c) / β ^ 2`,
-- with `A` the mean acceptance: minus the covariance, under the tilt, of the indicator of the right
-- answers and the acceptance, divided by `β ^ 2`.
private theorem hasDerivAt_success (a : X × Y → ℝ) (πref : X → PMF Y) (x : X) (R : Finset Y) {c : ℝ}
    (hc : ∀ y ∈ R, a (x, y) = c) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (fun b => ∑ y ∈ R, (optimalPolicy a πref b x y).toReal)
      ((∑ y ∈ R, (optimalPolicy a πref β x y).toReal) *
        (∑ y, (optimalPolicy a πref β x y).toReal * a (x, y) - c) / β ^ 2) β := by
  set K := ∑ y ∈ R, (πref x y).toReal
  have hZ := hasDerivAt_partitionFunction a πref x hβ
  have he : HasDerivAt (fun b => K * Real.exp (c / b)) (K * (Real.exp (c / β) * (-c / β ^ 2))) β :=
    ((hasDerivAt_div_self c hβ).exp).const_mul K
  have hq := he.div hZ (partitionFunction_pos a πref β x).ne'
  have hfun : (fun b => ∑ y ∈ R, (optimalPolicy a πref b x y).toReal) =
      fun b => K * Real.exp (c / b) / partitionFunction a πref b x :=
    funext (success_eq a πref x R hc)
  rw [hfun]
  convert hq using 1
  rw [success_eq a πref x R hc, meanAcceptance_eq]
  have hZ0 := (partitionFunction_pos a πref β x).ne'
  field_simp
  ring

-- The success is continuous and differentiable on the positive penalties.
private lemma success_diff (a : X × Y → ℝ) (πref : X → PMF Y) (x : X) (R : Finset Y) {c : ℝ}
    (hc : ∀ y ∈ R, a (x, y) = c) :
    ContinuousOn (fun b => ∑ y ∈ R, (optimalPolicy a πref b x y).toReal) (Set.Ioi 0) ∧
      DifferentiableOn ℝ (fun b => ∑ y ∈ R, (optimalPolicy a πref b x y).toReal) (Set.Ioi 0) :=
  ⟨fun _ hb => (hasDerivAt_success a πref x R hc hb).continuousAt.continuousWithinAt,
    fun _ hb => (hasDerivAt_success a πref x R hc hb).differentiableAt.differentiableWithinAt⟩

-- The mean acceptance minus `c` is the mean of `a - c`.
private lemma meanAcceptance_sub (a : X × Y → ℝ) (πref : X → PMF Y) (x : X) (b c : ℝ) :
    ∑ y, (optimalPolicy a πref b x y).toReal * a (x, y) - c =
      ∑ y, (optimalPolicy a πref b x y).toReal * (a (x, y) - c) := by
  have h1 := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one (optimalPolicy a πref b x)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]

/-- **When no possible wrong answer is accepted more often than the right ones, a smaller penalty
never lowers the probability of a right answer.** A policy is trained against a checker: its reward
for an answer is the checker's acceptance, and its penalty is $\beta$ times its Kullback–Leibler
divergence from a reference policy. Let $X$ be a set of prompts, $Y$ a finite set of answers,
$\pi_{\mathrm{ref}}$ a reference policy, $a(x, y)$ the probability that the checker accepts the
answer $y$ at the prompt $x$, and $R$ the set of right answers at a prompt $x$, all accepted with
the same rate $c$. For $\beta > 0$ let
$\pi_\beta(y \mid x) \propto \pi_{\mathrm{ref}}(y \mid x)\, e^{a(x, y)/\beta}$ be the optimal
policy, $S(\beta) = \sum_{y \in R} \pi_\beta(y \mid x)$ the probability of a right answer and
$A(\beta) = \sum_y \pi_\beta(y \mid x)\, a(x, y)$ the mean acceptance. If $a(x, y) \le c$ for every
wrong answer $y$ with $\pi_{\mathrm{ref}}(y \mid x) > 0$, then $S$ is nonincreasing on
$(0, \infty)$.

Source: derived here. Related: L. Gao, J. Schulman and J. Hilton, *Scaling Laws for Reward Model
Overoptimization*, ICML 2023, on the true reward of a policy optimized against an imperfect reward,
which first rises and then falls as the policy moves away from the reference. -/
theorem antitoneOn_success (a : X × Y → ℝ) (πref : X → PMF Y) (x : X) (R : Finset Y) {c : ℝ}
    (hc : ∀ y ∈ R, a (x, y) = c) (hle : ∀ y ∉ R, πref x y ≠ 0 → a (x, y) ≤ c) :
    AntitoneOn (fun b => ∑ y ∈ R, (optimalPolicy a πref b x y).toReal) (Set.Ioi 0) := by
  obtain ⟨hcont, hdiff⟩ := success_diff a πref x R hc
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcont (by rwa [interior_Ioi]) fun b hb => ?_
  rw [interior_Ioi] at hb
  rw [(hasDerivAt_success a πref x R hc hb).deriv]
  refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (sum_nonneg fun _ _ => ENNReal.toReal_nonneg) ?_) (sq_nonneg _)
  rw [meanAcceptance_sub]
  refine sum_nonpos fun y _ => ?_
  by_cases hy : y ∈ R
  · rw [hc y hy, sub_self, mul_zero]
  by_cases h0 : πref x y = 0
  · rw [(optimalPolicy_eq_zero_iff a πref b x y).2 h0, ENNReal.toReal_zero, zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (sub_nonpos.2 (hle y hy h0))

-- The mean acceptance tends to the reference mean as the penalty grows.
private lemma tendsto_meanAcceptance_atTop (a : X × Y → ℝ) (πref : X → PMF Y) (x : X) :
    Tendsto (fun b => ∑ y, (optimalPolicy a πref b x y).toReal * a (x, y)) atTop
      (𝓝 (∑ y, (πref x y).toReal * a (x, y))) :=
  tendsto_finsetSum _ fun y _ =>
    (VerifiableRewards.tendsto_optimalPolicy_atTop a πref x y).mul_const _

/-- **When the reference is accepted on average at least as often as a right answer, a smaller
penalty never raises the probability of a right answer.** A policy is trained against a checker: its
reward for an answer is the checker's acceptance, and its penalty is $\beta$ times its
Kullback–Leibler divergence from a reference policy. Let $X$ be a set of prompts, $Y$ a finite set
of answers, $\pi_{\mathrm{ref}}$ a reference policy, $a(x, y)$ the probability that the checker
accepts the answer $y$ at the prompt $x$, and $R$ the set of right answers at a prompt $x$, all
accepted with the same rate $c$. For $\beta > 0$ let
$\pi_\beta(y \mid x) \propto \pi_{\mathrm{ref}}(y \mid x)\, e^{a(x, y)/\beta}$ be the optimal
policy, $S(\beta) = \sum_{y \in R} \pi_\beta(y \mid x)$ the probability of a right answer and
$A(\beta) = \sum_y \pi_\beta(y \mid x)\, a(x, y)$ the mean acceptance. If
$c \le \sum_y \pi_{\mathrm{ref}}(y \mid x)\, a(x, y)$, then $S$ is nondecreasing on $(0, \infty)$.

Source: derived here. Related: L. Gao, J. Schulman and J. Hilton, *Scaling Laws for Reward Model
Overoptimization*, ICML 2023, on the true reward of a policy optimized against an imperfect reward,
which first rises and then falls as the policy moves away from the reference. -/
theorem monotoneOn_success (a : X × Y → ℝ) (πref : X → PMF Y) (x : X) (R : Finset Y) {c : ℝ}
    (hc : ∀ y ∈ R, a (x, y) = c) (hle : c ≤ ∑ y, (πref x y).toReal * a (x, y)) :
    MonotoneOn (fun b => ∑ y ∈ R, (optimalPolicy a πref b x y).toReal) (Set.Ioi 0) := by
  let _ : MeasurableSpace Y := ⊤
  have : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  have hanti := (antitoneOn_expectedReward_klDiv_optimalPolicy a πref x).1.1
  obtain ⟨hcont, hdiff⟩ := success_diff a πref x R hc
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) hcont (by rwa [interior_Ioi]) fun b hb => ?_
  rw [interior_Ioi] at hb
  rw [(hasDerivAt_success a πref x R hc hb).deriv]
  refine div_nonneg (mul_nonneg (sum_nonneg fun _ _ => ENNReal.toReal_nonneg) ?_) (sq_nonneg _)
  have hge : ∑ y, (πref x y).toReal * a (x, y) ≤
      ∑ y, (optimalPolicy a πref b x y).toReal * a (x, y) :=
    le_of_tendsto (tendsto_meanAcceptance_atTop a πref x) (eventually_atTop.2 ⟨b, fun b' hb' =>
      hanti (Set.mem_Ioi.2 hb) (Set.mem_Ioi.2 (lt_of_lt_of_le hb hb')) hb'⟩)
  linarith

-- The mean acceptance is continuous on the positive penalties.
private lemma continuousOn_meanAcceptance (a : X × Y → ℝ) (πref : X → PMF Y) (x : X) :
    ContinuousOn (fun b => ∑ y, (optimalPolicy a πref b x y).toReal * a (x, y)) (Set.Ioi 0) := by
  let _ : MeasurableSpace Y := ⊤
  have : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  exact fun b hb =>
    (hasDerivAt_expectedReward_klDiv_optimalPolicy a πref x hb).1.continuousAt.continuousWithinAt

-- The mean acceptance strictly decreases when a right answer and a better-accepted answer are
-- both possible under the reference.
private lemma strictAntiOn_meanAcceptance (a : X × Y → ℝ) (πref : X → PMF Y) (x : X)
    (R : Finset Y) {c : ℝ} (hc : ∀ y ∈ R, a (x, y) = c) (hR : ∃ y ∈ R, πref x y ≠ 0)
    (h1 : ∃ y ∉ R, πref x y ≠ 0 ∧ c < a (x, y)) :
    StrictAntiOn (fun b => ∑ y, (optimalPolicy a πref b x y).toReal * a (x, y)) (Set.Ioi 0) := by
  let _ : MeasurableSpace Y := ⊤
  have : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  obtain ⟨y₁, hy₁, h₁⟩ := hR
  obtain ⟨y₂, -, h₂, hlt⟩ := h1
  exact ((antitoneOn_expectedReward_klDiv_optimalPolicy a πref x).2
    ⟨y₁, y₂, h₁, h₂, by rw [hc y₁ hy₁]; exact hlt.ne⟩).1

-- For a small enough penalty the mean acceptance exceeds `c`, when an answer accepted with a
-- rate above `c` is possible under the reference.
private lemma exists_meanAcceptance_gt (a : X × Y → ℝ) (πref : X → PMF Y) (x : X) {c : ℝ}
    (h1 : ∃ y, πref x y ≠ 0 ∧ c < a (x, y)) :
    ∃ b, 0 < b ∧ c < ∑ y, (optimalPolicy a πref b x y).toReal * a (x, y) := by
  classical
  obtain ⟨y₂, hy₂, hc₂⟩ := h1
  set T := univ.filter fun y => πref x y ≠ 0
  have hT : T.Nonempty := ⟨y₂, by simp [T, hy₂]⟩
  obtain ⟨yM, hyM, hmax⟩ := T.exists_max_image (fun y => a (x, y)) hT
  set M := a (x, yM)
  have hcM : c < M := hc₂.trans_le (hmax y₂ (by simp [T, hy₂]))
  set q : Y → ℝ := fun y => (πref x y).toReal
  set N : ℝ → ℝ := fun b => ∑ y, q y * Real.exp ((a (x, y) - M) / b) * (a (x, y) - c)
  set L : ℝ := ∑ y, q y * (if a (x, y) = M then 1 else 0) * (a (x, y) - c)
  have hlim : Tendsto N (𝓝[>] 0) (𝓝 L) := by
    refine tendsto_finsetSum _ fun y _ => ?_
    by_cases hq : πref x y = 0
    · simp [q, hq]
    have hle : a (x, y) ≤ M := hmax y (by simp [T, hq])
    by_cases heq : a (x, y) = M
    · simp only [heq, sub_self, zero_div, Real.exp_zero, ↓reduceIte]
      exact tendsto_const_nhds
    · have hneg : a (x, y) - M < 0 := sub_neg.2 (lt_of_le_of_ne hle heq)
      have h0 : Tendsto (fun b : ℝ => Real.exp ((a (x, y) - M) / b)) (𝓝[>] 0) (𝓝 0) := by
        have h := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop_of_neg hneg
        exact Real.tendsto_exp_atBot.comp (h.congr fun b => (div_eq_mul_inv _ _).symm)
      have h2 := ((tendsto_const_nhds (x := q y)).mul h0).mul_const (a (x, y) - c)
      simpa [heq] using h2
  have hL : 0 < L := by
    have hnn : ∀ y ∈ (univ : Finset Y),
        0 ≤ q y * (if a (x, y) = M then 1 else 0) * (a (x, y) - c) := by
      intro y _
      split_ifs with h
      · rw [h]
        exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg zero_le_one) (sub_pos.2 hcM).le
      · simp
    have hyMpos : 0 < q yM := ENNReal.toReal_pos (by simpa [T] using hyM) (PMF.apply_ne_top _ _)
    refine lt_of_lt_of_le ?_ (single_le_sum hnn (mem_univ yM))
    simp only [M, ↓reduceIte, mul_one]
    exact mul_pos hyMpos (sub_pos.2 hcM)
  obtain ⟨b, hNb, hb⟩ := ((hlim.eventually (lt_mem_nhds hL)).and self_mem_nhdsWithin).exists
  refine ⟨b, hb, ?_⟩
  rw [← sub_pos, meanAcceptance_sub]
  have hZ := partitionFunction_pos a πref b x
  have hsplit : ∑ y, (optimalPolicy a πref b x y).toReal * (a (x, y) - c) =
      Real.exp (M / b) * N b / partitionFunction a πref b x := by
    simp only [optimalPolicy_toReal, N, mul_sum, sum_div]
    refine sum_congr rfl fun y _ => ?_
    rw [show a (x, y) / b = M / b + (a (x, y) - M) / b by ring, Real.exp_add]
    ring
  rw [hsplit]
  exact div_pos (mul_pos (Real.exp_pos _) hNb) hZ

/-- **The best penalty is the one at which the mean acceptance equals the rate of right answers.** A
policy is trained against a checker: its reward for an answer is the checker's acceptance, and its
penalty is $\beta$ times its Kullback–Leibler divergence from a reference policy. Let $X$ be a set
of prompts, $Y$ a finite set of answers, $\pi_{\mathrm{ref}}$ a reference policy, $a(x, y)$ the
probability that the checker accepts the answer $y$ at the prompt $x$, and $R$ the set of right
answers at a prompt $x$, all accepted with the same rate $c$. For $\beta > 0$ let
$\pi_\beta(y \mid x) \propto \pi_{\mathrm{ref}}(y \mid x)\, e^{a(x, y)/\beta}$ be the optimal
policy, $S(\beta) = \sum_{y \in R} \pi_\beta(y \mid x)$ the probability of a right answer and
$A(\beta) = \sum_y \pi_\beta(y \mid x)\, a(x, y)$ the mean acceptance. Assume that the acceptance
rates at $x$ are nonnegative, that some right answer has positive reference probability, that the
reference mean acceptance $\sum_y \pi_{\mathrm{ref}}(y \mid x)\, a(x, y)$ is below $c$, and that
some wrong answer with positive reference probability is accepted with a rate above $c$. Then there
is a penalty $\beta^* > 0$ such that

1. $A(\beta^*) = c$, $\beta^*$ is the only $\beta > 0$ with $A(\beta) = c$, and for every $\beta >
   0$, $A(\beta) < c$ if and only if $\beta > \beta^*$;
2. $S$ is strictly increasing on $(0, \beta^*]$ and strictly decreasing on $[\beta^*, \infty)$, so
   $S(\beta) < S(\beta^*)$ for every other $\beta > 0$;
3. at $\beta^*$ the share of right answers among the accepted answers,
   $\sum_{y \in R} \pi_{\beta^*}(y \mid x)\, a(x, y) / A(\beta^*)$, equals $S(\beta^*)$.

Source: derived here. Related: L. Gao, J. Schulman and J. Hilton, *Scaling Laws for Reward Model
Overoptimization*, ICML 2023, on the true reward of a policy optimized against an imperfect reward,
which first rises and then falls as the policy moves away from the reference. -/
theorem exists_penalty_mean_acceptance_eq (a : X × Y → ℝ) (πref : X → PMF Y) (x : X)
    (R : Finset Y) {c : ℝ} (ha : ∀ y, 0 ≤ a (x, y)) (hc : ∀ y ∈ R, a (x, y) = c)
    (hR : ∃ y ∈ R, πref x y ≠ 0) (h0 : ∑ y, (πref x y).toReal * a (x, y) < c)
    (h1 : ∃ y ∉ R, πref x y ≠ 0 ∧ c < a (x, y)) :
    ∃ βs, 0 < βs ∧ ∑ y, (optimalPolicy a πref βs x y).toReal * a (x, y) = c ∧
      (∀ b, 0 < b → ∑ y, (optimalPolicy a πref b x y).toReal * a (x, y) = c → b = βs) ∧
      (∀ b, 0 < b → (∑ y, (optimalPolicy a πref b x y).toReal * a (x, y) < c ↔ βs < b)) ∧
      StrictMonoOn (fun b => ∑ y ∈ R, (optimalPolicy a πref b x y).toReal) (Set.Ioc 0 βs) ∧
      StrictAntiOn (fun b => ∑ y ∈ R, (optimalPolicy a πref b x y).toReal) (Set.Ici βs) ∧
      (∀ b, 0 < b → b ≠ βs → ∑ y ∈ R, (optimalPolicy a πref b x y).toReal <
        ∑ y ∈ R, (optimalPolicy a πref βs x y).toReal) ∧
      (∑ y ∈ R, (optimalPolicy a πref βs x y).toReal * a (x, y)) /
          ∑ y, (optimalPolicy a πref βs x y).toReal * a (x, y) =
        ∑ y ∈ R, (optimalPolicy a πref βs x y).toReal := by
  set A : ℝ → ℝ := fun b => ∑ y, (optimalPolicy a πref b x y).toReal * a (x, y) with hA
  set S : ℝ → ℝ := fun b => ∑ y ∈ R, (optimalPolicy a πref b x y).toReal with hS
  have hstrict := strictAntiOn_meanAcceptance a πref x R hc hR h1
  obtain ⟨b₀, hb₀, hAb₀⟩ := exists_meanAcceptance_gt a πref x
    (by obtain ⟨y, -, hy, h⟩ := h1; exact ⟨y, hy, h⟩)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_meanAcceptance_atTop a πref x).eventually (gt_mem_nhds h0))
  set b₁ := max N (b₀ + 1)
  have hb₁ : c > A b₁ := hN b₁ (le_max_left _ _)
  have hb₀₁ : b₀ ≤ b₁ := (by linarith : b₀ ≤ b₀ + 1).trans (le_max_right _ _)
  have hIcc : Set.Icc b₀ b₁ ⊆ Set.Ioi 0 := fun b hb => lt_of_lt_of_le hb₀ hb.1
  obtain ⟨βs, hβs, hAβs⟩ := intermediate_value_Icc' hb₀₁
    ((continuousOn_meanAcceptance a πref x).mono hIcc) ⟨hb₁.le, hAb₀.le⟩
  have hβs0 : 0 < βs := hIcc hβs
  -- the success is positive
  obtain ⟨y₁, hy₁, h₁⟩ := hR
  have hSpos : ∀ b, 0 < S b := fun b => by
    have hp : 0 < (optimalPolicy a πref b x y₁).toReal :=
      ENNReal.toReal_pos (by rwa [Ne, optimalPolicy_eq_zero_iff]) (PMF.apply_ne_top _ _)
    exact lt_of_lt_of_le hp (single_le_sum (fun _ _ => ENNReal.toReal_nonneg) hy₁)
  obtain ⟨hcont, -⟩ := success_diff a πref x R hc
  have hmono : StrictMonoOn S (Set.Ioc 0 βs) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 βs) (hcont.mono Set.Ioc_subset_Ioi_self)
      fun b hb => ?_
    rw [interior_Ioc] at hb
    rw [(hasDerivAt_success a πref x R hc hb.1).deriv]
    have hgt : c < A b := hAβs ▸ hstrict hb.1 hβs0 hb.2
    exact div_pos (mul_pos (hSpos b) (sub_pos.2 hgt)) (pow_pos hb.1 2)
  have hanti : StrictAntiOn S (Set.Ici βs) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici βs)
      (hcont.mono fun b hb => lt_of_lt_of_le hβs0 hb) fun b hb => ?_
    rw [interior_Ici] at hb
    have hb0 : 0 < b := hβs0.trans hb
    rw [(hasDerivAt_success a πref x R hc hb0).deriv]
    have hlt : A b < c := hAβs ▸ hstrict hβs0 hb0 hb
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hSpos b) (sub_neg.2 hlt))
      (pow_pos hb0 2)
  refine ⟨βs, hβs0, hAβs, fun b hb h => hstrict.injOn hb hβs0 (h.trans hAβs.symm),
    fun b hb => ?_, hmono, hanti, fun b hb hne => ?_, ?_⟩
  · have h := hstrict.lt_iff_gt hb hβs0
    rw [show (∑ y, (optimalPolicy a πref βs x y).toReal * a (x, y)) = c from hAβs] at h
    exact h
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono ⟨hb, hlt.le⟩ ⟨hβs0, le_rfl⟩ hlt
    · exact hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hgt.le) hgt
  · have hc0 : 0 < c := lt_of_le_of_lt
      (sum_nonneg fun y _ => mul_nonneg ENNReal.toReal_nonneg (ha y)) h0
    have hAβs' : A βs = c := hAβs
    change (∑ y ∈ R, (optimalPolicy a πref βs x y).toReal * a (x, y)) / A βs = S βs
    rw [hAβs', sum_congr rfl fun y hy => by rw [hc y hy], ← sum_mul]
    exact mul_div_cancel_right₀ _ hc0.ne'

end Cslib.MachineLearning.KLRegularizedReward
