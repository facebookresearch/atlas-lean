/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Martingale.Convergence
import MathlibExt.Probability.Statistics.Sequential.Ville
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Two answers and an imperfect checker

A model answers a question with one of two answers, through a softmax policy on two logits, and a
checker accepts the first answer with probability $\alpha$ and the second with probability
$\beta < \alpha$. The reward of a sampled answer is $1$ if it is accepted and $0$ otherwise, and the
policy is trained by sampled policy gradient without a baseline, with a constant step $\eta > 0$, as
large as one wants: after the answer $a$ is sampled and accepted, the logits move by
$\eta (e_a - \pi)$. In terms of the difference $\ell_t$ of the two logits and of
$p_t = \sigma(\ell_t) = 1 / (1 + e^{-\ell_t})$, the probability of the first answer, one step moves
$\ell_t$ up by $2 \eta (1 - p_t)$ with probability $\alpha p_t$, down by $2 \eta p_t$ with
probability $\beta (1 - p_t)$, and leaves it unchanged otherwise. A large step can push the policy
far towards the worse answer. Still, for every step, the policy almost surely converges to the
better answer.

## Results

* `exp_step_le`: an algebraic inequality for $0 \le \beta < \alpha$ and $\eta > 0$, with
  $\lambda = (\alpha - \beta) / (4 \alpha \eta)$ and $c = (\alpha - \beta)^2 / (4 \alpha)$. When
  $\alpha p_t$, $\beta (1 - p_t)$ and $1 - \alpha p_t - \beta (1 - p_t)$ are probabilities, it says
  that the mean of $e^{-\lambda (\ell_{t+1} - \ell_t)}$ over one step is at most
  $1 - c\, p_t (1 - p_t)$.
* `sampled_policy_gradient`: on a probability space with a filtration, let $A_t$, the event that
  the first answer is sampled and accepted at step $t$, and $B_t$, the event that the second answer
  is sampled and accepted at step $t$, be disjoint and known at time $t + 1$, with conditional
  probabilities $\alpha p_t$ and $\beta (1 - p_t)$ given the past, let $\ell_t$ move as above from a
  constant starting point $\ell_0$, and let $\beta < \alpha$ and $\eta > 0$. Then the exponential
  $e^{-\lambda \ell_t}$ is a supermartingale with this drift; almost surely $\ell_t \to +\infty$, so
  that the probability of the better answer tends to $1$; and $\ell_t$ ever falls below
  $\ell_0 - L$ with probability at most $e^{-\lambda L}$, for every real $L$.

No rate is given. The proof uses that there are exactly two answers; more answers are not treated,
and for $\alpha = \beta$ nothing is claimed.

## Implementation notes

The algorithm is described by events: `A t` is the event that the first answer is sampled and
accepted at step `t`, and `B t` the event that the second answer is sampled and accepted; they are
disjoint and measurable for the filtration at time `t + 1`. The log-ratio `ℓ t` is updated by
indicators of these events, and the conditional probabilities of the events given the past are
conditional expectations of their indicators. The adaptedness of `ℓ` and the integrability of
`exp (-λ ℓ t)` follow, since each step moves `ℓ` by at most `2 η`.

Proof ideas. The one-step bound uses $e^{-x} \le 1 - x + x^2 / 2$ for $x \ge 0$,
$e^{y} \le 1 + y + y^2$ for $0 \le y \le 1$, and $\alpha (1 - p) + 2 \beta p \le 2 \alpha$. Then
$M_t = e^{-\lambda \ell_t}$ is a nonnegative supermartingale, so it converges almost surely, and
$c \sum_t \mathbb{E}[M_t p_t (1 - p_t)] \le M_0$, so that $\sum_t M_t p_t (1 - p_t)$ is finite
almost surely. A positive limit of $M_t$ would make $p_t (1 - p_t)$ converge to a positive number,
which is impossible; so $M_t \to 0$. The last bound is Ville's maximal inequality for nonnegative
supermartingales, `MeasureTheory.Supermartingale.ville_maximal_ineq`.

## References

* J. Mei, B. Dai, A. Agarwal, S. Vaswani, A. Raj, Cs. Szepesvári and D. Schuurmans, *Small Steps No
  More: Global Convergence of Stochastic Gradient Bandits for Arbitrary Learning Rates*, NeurIPS
  2024 (arXiv:2502.07141v1) (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.TwoAnswersImperfectChecker

open Real MeasureTheory ProbabilityTheory Filter Topology

/-! ### The exponential bounds -/

-- `exp (-x) ≤ 1 - x + x² / 2` for `x ≥ 0`.
private lemma exp_neg_le (x : ℝ) (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  set f : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - exp (-x)
  have hd : ∀ x, HasDerivAt f (-1 + x + exp (-x)) x := fun x => by
    have h := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
      ((hasDerivAt_pow 2 x).div_const 2)).sub (hasDerivAt_neg x).exp
    have e : f = (((fun _ => (1 : ℝ)) - id + fun x => x ^ 2 / 2) - fun x => exp (-x)) := by
      funext y
      simp [f]
    rw [e]
    convert h using 1
    norm_num
  have hmono : Monotone f := monotone_of_deriv_nonneg
    (fun x => (hd x).differentiableAt) fun x => by
      rw [(hd x).deriv]
      linarith [add_one_le_exp (-x)]
  have := hmono hx
  simp only [f, neg_zero, exp_zero] at this
  linarith

-- `exp y ≤ 1 + y + y²` for `0 ≤ y ≤ 1`.
private lemma exp_le (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) : exp y ≤ 1 + y + y ^ 2 := by
  have h := Real.exp_bound' h0 h1 (n := 2) (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  nlinarith

/-! ### The theorems -/

/-- **An exponential inequality for one step of sampled policy gradient on two answers.** Let
$0 \le \beta < \alpha$, so that $\alpha > 0$, and $\eta > 0$, and let
$\lambda = (\alpha - \beta) / (4 \alpha \eta)$ and $c = (\alpha - \beta)^2 / (4 \alpha)$. For every
real number $x$, with $p = \sigma(x) = 1 / (1 + e^{-x})$,

$$\alpha p\, e^{-2 \lambda \eta (1 - p)} + \beta (1 - p)\, e^{2 \lambda \eta p}
  {} + 1 - \alpha p - \beta (1 - p) \le 1 - c\, p (1 - p).$$

When $\alpha p$, $\beta (1 - p)$ and $1 - \alpha p - \beta (1 - p)$ are nonnegative, the left side
is the mean of $e^{-\lambda \Delta}$ for a random number $\Delta$ equal to $2 \eta (1 - p)$,
$-2 \eta p$ and $0$ with these probabilities.

Source: derived here. -/
theorem exp_step_le {α β η : ℝ} (hβ : 0 ≤ β) (hβα : β < α) (hη : 0 < η) (x : ℝ) :
    α * sigmoid x * exp (-(2 * ((α - β) / (4 * α * η)) * η * (1 - sigmoid x))) +
        β * (1 - sigmoid x) * exp (2 * ((α - β) / (4 * α * η)) * η * sigmoid x) +
        1 - α * sigmoid x - β * (1 - sigmoid x) ≤
      1 - (α - β) ^ 2 / (4 * α) * sigmoid x * (1 - sigmoid x) := by
  set p := sigmoid x with hp
  have hp0 : 0 < p := sigmoid_pos x
  have hp1 : p < 1 := sigmoid_lt_one x
  have hα : 0 < α := lt_of_le_of_lt hβ hβα
  have e : 2 * ((α - β) / (4 * α * η)) * η = (α - β) / (2 * α) := by
    field_simp
    ring
  rw [e]
  set a := (α - β) / (2 * α) with ha
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by linarith)
  have ha1 : a ≤ 1 / 2 := by
    rw [ha, div_le_iff₀ (by linarith)]
    linarith
  have h1 := exp_neg_le (a * (1 - p)) (mul_nonneg ha0 (by linarith))
  have h2 := exp_le (a * p) (mul_nonneg ha0 hp0.le) (by nlinarith)
  have h1' := mul_le_mul_of_nonneg_left h1 (mul_nonneg hα.le hp0.le)
  have h2' := mul_le_mul_of_nonneg_left h2 (mul_nonneg hβ (by linarith : (0 : ℝ) ≤ 1 - p))
  have key : α * p * (1 - a * (1 - p) + (a * (1 - p)) ^ 2 / 2) +
      β * (1 - p) * (1 + a * p + (a * p) ^ 2) + 1 - α * p - β * (1 - p) -
        (1 - (α - β) ^ 2 / (4 * α) * p * (1 - p)) =
      p * (1 - p) * (α - β) ^ 2 / (8 * α ^ 2) * (α * (1 - p) + 2 * β * p - 2 * α) := by
    rw [ha]
    field_simp
    ring
  have hneg : p * (1 - p) * (α - β) ^ 2 / (8 * α ^ 2) * (α * (1 - p) + 2 * β * p - 2 * α) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by
      apply div_nonneg _ (by positivity)
      exact mul_nonneg (mul_nonneg hp0.le (by linarith)) (sq_nonneg _)) (by nlinarith)
  rw [show -(a * (1 - p)) = -(a * (1 - p)) from rfl] at h1'
  linarith

/-- **Two answers accepted with probabilities $\beta < \alpha$: sampled policy gradient without a
baseline almost surely converges to the better answer, for every constant step $\eta > 0$.** A
policy chooses between two answers with logits $\theta(1)$ and $\theta(2)$, so that it samples the
first answer with probability $p = \sigma(\ell) = 1 / (1 + e^{-\ell})$, where
$\ell = \theta(1) - \theta(2)$. A checker accepts the first answer with probability $\alpha$ and
the second with probability $\beta$, and the reward is $1$ for an accepted answer and $0$
otherwise. After the answer $a$ is sampled and accepted, the logits move by $\eta (e_a - \pi)$,
where $\pi$ is the vector of the probabilities of the two answers, so that $\ell$ moves up by
$2 \eta (1 - p)$ for the first answer and down by $2 \eta p$ for the second; otherwise nothing
moves.

Formally, on a probability space with a filtration $(\mathcal F_t)$, let $A_t$ (the first answer is
sampled and accepted at step $t$) and $B_t$ (the second answer is sampled and accepted) be disjoint
events of $\mathcal F_{t+1}$, so that the reward is $1$ on $A_t \cup B_t$ and $0$ otherwise. Let
$\ell_0 = \ell_0^*$ be a constant, let
$\ell_{t+1} = \ell_t + 2 \eta (1 - p_t) 1_{A_t} - 2 \eta p_t 1_{B_t}$ with $p_t = \sigma(\ell_t)$,
and assume that, given $\mathcal F_t$, the event $A_t$ has probability $\alpha p_t$ and the event
$B_t$ has probability $\beta (1 - p_t)$, almost surely. Assume $\beta < \alpha$ and $\eta > 0$; then
$\beta \ge 0$, since $\beta (1 - p_t)$ is a probability, and $\alpha > 0$, so that
$\lambda = (\alpha - \beta) / (4 \alpha \eta)$ and $c = (\alpha - \beta)^2 / (4 \alpha)$ are well
defined. Then:

1. $M_t = e^{-\lambda \ell_t}$ is a supermartingale with an explicit drift:
   $\mathbb{E}[M_{t+1} \mid \mathcal F_t] \le M_t (1 - c\, p_t (1 - p_t))$ almost surely, for every
   $t$;
2. almost surely $\ell_t \to +\infty$, that is, the probability $p_t$ of the better answer tends to
   $1$;
3. for every real $L$, the probability that $\ell_t \le \ell_0^* - L$ for some $t$ is at most
   $e^{-\lambda L}$. For $L \ge 0$ this bounds the probability that the log-ratio ever falls by
   $L$, and for $L > 0$ the bound is smaller for smaller steps.

Source: for rewards drawn independently given the answer, item 2 is Theorem 1 of J. Mei, B. Dai, A.
Agarwal, S. Vaswani, A. Raj, Cs. Szepesvári and D. Schuurmans, *Small Steps No More: Global
Convergence of Stochastic Gradient Bandits for Arbitrary Learning Rates*, NeurIPS 2024
(arXiv:2502.07141v1), Section 3.3, p. 6, with its proof in the appendix, p. 15 (not read;
unverified): for two actions with mean rewards $r(1) > r(2)$ and bounded rewards, the gradient
bandit algorithm without a baseline, $\theta(a) \leftarrow \theta(a) + \eta (1\{a = a_t\} - \pi(a))
R_t$, with any constant $\eta > 0$ gives $\pi(a^*) \to 1$ almost surely; the verdicts of a checker
that accepts with probabilities $\alpha > \beta$ are such rewards. Derived here: the supermartingale
with its explicit drift (item 1), the bound on the probability of a fall of the log-ratio (item 3),
and item 2 for events whose conditional probabilities given the past are $\alpha p_t$ and $\beta
(1 - p_t)$, with their proofs. -/
theorem sampled_policy_gradient {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {A B : ℕ → Set Ω} {ℓ : ℕ → Ω → ℝ}
    {α β η ℓ₀ : ℝ} (hβα : β < α) (hη : 0 < η)
    (hA : ∀ t, MeasurableSet[ℱ (t + 1)] (A t)) (hB : ∀ t, MeasurableSet[ℱ (t + 1)] (B t))
    (hAB : ∀ t, Disjoint (A t) (B t)) (h0 : ∀ ω, ℓ 0 ω = ℓ₀)
    (hstep : ∀ t ω, ℓ (t + 1) ω =
      ℓ t ω + (A t).indicator (fun ω => 2 * η * (1 - sigmoid (ℓ t ω))) ω -
        (B t).indicator (fun ω => 2 * η * sigmoid (ℓ t ω)) ω)
    (hPA : ∀ t, μ[(A t).indicator (fun _ => (1 : ℝ)) | ℱ t] =ᵐ[μ]
      fun ω => α * sigmoid (ℓ t ω))
    (hPB : ∀ t, μ[(B t).indicator (fun _ => (1 : ℝ)) | ℱ t] =ᵐ[μ]
      fun ω => β * (1 - sigmoid (ℓ t ω))) :
    (Supermartingale (fun t ω => exp (-((α - β) / (4 * α * η) * ℓ t ω))) ℱ μ ∧
      ∀ t, μ[fun ω => exp (-((α - β) / (4 * α * η) * ℓ (t + 1) ω)) | ℱ t] ≤ᵐ[μ]
        fun ω => exp (-((α - β) / (4 * α * η) * ℓ t ω)) *
          (1 - (α - β) ^ 2 / (4 * α) * sigmoid (ℓ t ω) * (1 - sigmoid (ℓ t ω)))) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun t => ℓ t ω) atTop atTop ∧
      Tendsto (fun t => sigmoid (ℓ t ω)) atTop (𝓝 1)) ∧
    ∀ L : ℝ, μ {ω | ∃ t, ℓ t ω ≤ ℓ₀ - L} ≤
      ENNReal.ofReal (exp (-((α - β) / (4 * α * η) * L))) := by
  -- the weight `β` is nonnegative, since it is a conditional probability
  have hβ : 0 ≤ β := by
    have h1 : 0 ≤ᵐ[μ] μ[(B 0).indicator (fun _ => (1 : ℝ)) | ℱ 0] :=
      condExp_nonneg (ae_of_all _ fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
    obtain ⟨ω, hω1, hω2⟩ := (h1.and (hPB 0)).exists
    rw [hω2] at hω1
    have : 0 < 1 - sigmoid (ℓ 0 ω) := sub_pos.2 (sigmoid_lt_one _)
    exact nonneg_of_mul_nonneg_left (by simpa using hω1) this
  have hα : 0 < α := lt_of_le_of_lt hβ hβα
  set l := (α - β) / (4 * α * η) with hldef
  set c := (α - β) ^ 2 / (4 * α) with hcdef
  have hl : 0 < l := div_pos (by linarith) (by positivity)
  have hc : 0 ≤ c := div_nonneg (sq_nonneg _) (by linarith)
  set M : ℕ → Ω → ℝ := fun t ω => exp (-(l * ℓ t ω)) with hMdef
  -- the log-ratio is adapted
  have hmeas : ∀ t, Measurable[ℱ t] (ℓ t) := by
    intro t
    induction t with
    | zero =>
      have e : ℓ 0 = fun _ => ℓ₀ := funext h0
      rw [e]
      exact measurable_const
    | succ t ih =>
      have e : ℓ (t + 1) = fun ω => ℓ t ω +
          (A t).indicator (fun ω => 2 * η * (1 - sigmoid (ℓ t ω))) ω -
            (B t).indicator (fun ω => 2 * η * sigmoid (ℓ t ω)) ω := funext (hstep t)
      rw [e]
      have ih' : Measurable[ℱ (t + 1)] (ℓ t) := ih.mono (ℱ.mono (Nat.le_succ t)) le_rfl
      have hs : Measurable[ℱ (t + 1)] (fun ω => sigmoid (ℓ t ω)) :=
        continuous_sigmoid.measurable.comp ih'
      exact (ih'.add ((measurable_const.mul (measurable_const.sub hs)).indicator (hA t))).sub
        ((measurable_const.mul hs).indicator (hB t))
  -- each step moves the log-ratio by at most `2 η`
  have hlow : ∀ t ω, ℓ₀ - 2 * η * t ≤ ℓ t ω := by
    intro t
    induction t with
    | zero => intro ω; simp [h0]
    | succ t ih =>
      intro ω
      rw [hstep]
      have h1 : 0 ≤ (A t).indicator (fun ω => 2 * η * (1 - sigmoid (ℓ t ω))) ω :=
        Set.indicator_nonneg (fun ω _ => mul_nonneg (by linarith)
          (sub_nonneg.2 (sigmoid_le_one _))) ω
      have h2 : (B t).indicator (fun ω => 2 * η * sigmoid (ℓ t ω)) ω ≤ 2 * η := by
        by_cases hb : ω ∈ B t
        · rw [Set.indicator_of_mem hb]
          nlinarith [sigmoid_le_one (ℓ t ω)]
        · rw [Set.indicator_of_notMem hb]
          linarith
      have := ih ω
      push_cast
      linarith
  have hMpos : ∀ t ω, 0 < M t ω := fun t ω => exp_pos _
  have hMbound : ∀ t ω, M t ω ≤ exp (-(l * (ℓ₀ - 2 * η * t))) := fun t ω =>
    exp_le_exp.2 (by nlinarith [hlow t ω])
  have hMmeas : ∀ t, StronglyMeasurable[ℱ t] (M t) := fun t =>
    (measurable_exp.comp ((hmeas t).const_mul l).neg).stronglyMeasurable
  have hMint : ∀ t, Integrable (M t) μ := fun t =>
    Integrable.of_bound ((hMmeas t).mono (ℱ.le t)).aestronglyMeasurable _
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (hMpos t ω).le]
        exact hMbound t ω)
  -- one step of the conditional expectation
  have hcond : ∀ t, μ[M (t + 1) | ℱ t] ≤ᵐ[μ]
      fun ω => M t ω * (1 - c * sigmoid (ℓ t ω) * (1 - sigmoid (ℓ t ω))) := by
    intro t
    set Cb := exp (-(l * (ℓ₀ - 2 * η * t)))
    set FA : Ω → ℝ := fun ω => M t ω * (exp (-(2 * l * η * (1 - sigmoid (ℓ t ω)))) - 1)
    set FB : Ω → ℝ := fun ω => M t ω * (exp (2 * l * η * sigmoid (ℓ t ω)) - 1)
    set IA := (A t).indicator (fun _ => (1 : ℝ))
    set IB := (B t).indicator (fun _ => (1 : ℝ))
    have hpt : M (t + 1) = (M t + fun ω => FA ω * IA ω) + fun ω => FB ω * IB ω := by
      funext ω
      simp only [hMdef, Pi.add_apply, FA, FB, IA, IB]
      rw [hstep t ω]
      by_cases ha : ω ∈ A t
      · have hb : ω ∉ B t := Set.disjoint_left.1 (hAB t) ha
        simp only [Set.indicator_of_mem ha, Set.indicator_of_notMem hb, sub_zero, mul_zero,
          add_zero, mul_one]
        rw [show -(l * (ℓ t ω + 2 * η * (1 - sigmoid (ℓ t ω)))) =
          -(l * ℓ t ω) + -(2 * l * η * (1 - sigmoid (ℓ t ω))) by ring, exp_add]
        ring
      · by_cases hb : ω ∈ B t
        · simp only [Set.indicator_of_notMem ha, Set.indicator_of_mem hb, add_zero, mul_zero,
            mul_one]
          rw [show -(l * (ℓ t ω - 2 * η * sigmoid (ℓ t ω))) =
            -(l * ℓ t ω) + 2 * l * η * sigmoid (ℓ t ω) by ring, exp_add]
          ring
        · simp [Set.indicator_of_notMem ha, Set.indicator_of_notMem hb]
    have hsm : Measurable[ℱ t] (fun ω => sigmoid (ℓ t ω)) :=
      continuous_sigmoid.measurable.comp (hmeas t)
    have hFAm : StronglyMeasurable[ℱ t] FA :=
      ((hMmeas t).measurable.mul ((measurable_exp.comp
        ((measurable_const.mul (measurable_const.sub hsm)).neg)).sub measurable_const))
        |>.stronglyMeasurable
    have hFBm : StronglyMeasurable[ℱ t] FB :=
      ((hMmeas t).measurable.mul ((measurable_exp.comp (measurable_const.mul hsm)).sub
        measurable_const)).stronglyMeasurable
    have hFAb : ∀ ω, ‖FA ω‖ ≤ Cb := fun ω => by
      have e1 : 0 < exp (-(2 * l * η * (1 - sigmoid (ℓ t ω)))) := exp_pos _
      have e2 : exp (-(2 * l * η * (1 - sigmoid (ℓ t ω)))) ≤ 1 := exp_le_one_iff.2 (by
        have := sigmoid_le_one (ℓ t ω)
        have : 0 ≤ 2 * l * η * (1 - sigmoid (ℓ t ω)) :=
          mul_nonneg (by positivity) (by linarith)
        linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hMpos t ω)]
      have : |exp (-(2 * l * η * (1 - sigmoid (ℓ t ω)))) - 1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith [hMbound t ω, hMpos t ω, abs_nonneg (exp (-(2 * l * η *
        (1 - sigmoid (ℓ t ω)))) - 1)]
    have hFBb : ∀ ω, ‖FB ω‖ ≤ Cb * exp (2 * l * η) := fun ω => by
      have e1 : 1 ≤ exp (2 * l * η * sigmoid (ℓ t ω)) := one_le_exp (by
        have := sigmoid_pos (ℓ t ω); positivity)
      have e2 : exp (2 * l * η * sigmoid (ℓ t ω)) ≤ exp (2 * l * η) := exp_le_exp.2 (by
        have := sigmoid_le_one (ℓ t ω)
        nlinarith [show 0 < 2 * l * η by positivity])
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hMpos t ω), abs_of_nonneg (by linarith)]
      have h0' : 0 ≤ exp (2 * l * η * sigmoid (ℓ t ω)) - 1 := by linarith
      calc M t ω * (exp (2 * l * η * sigmoid (ℓ t ω)) - 1) ≤ Cb * exp (2 * l * η) :=
            mul_le_mul (hMbound t ω) (by linarith [exp_pos (2 * l * η)]) h0' (exp_pos _).le
        _ = Cb * exp (2 * l * η) := rfl
    have hIA : Integrable IA μ := (integrable_const (1 : ℝ)).indicator (ℱ.le _ _ (hA t))
    have hIB : Integrable IB μ := (integrable_const (1 : ℝ)).indicator (ℱ.le _ _ (hB t))
    have hFAIA : Integrable (fun ω => FA ω * IA ω) μ :=
      Integrable.bdd_mul hIA ((hFAm.mono (ℱ.le t)).aestronglyMeasurable)
        (ae_of_all _ fun ω => hFAb ω)
    have hFBIB : Integrable (fun ω => FB ω * IB ω) μ :=
      Integrable.bdd_mul hIB ((hFBm.mono (ℱ.le t)).aestronglyMeasurable)
        (ae_of_all _ fun ω => hFBb ω)
    have e1 := condExp_add ((hMint t).add hFAIA) hFBIB (ℱ t)
    have e2 := condExp_add (hMint t) hFAIA (ℱ t)
    have e3 : μ[M t | ℱ t] = M t := condExp_of_stronglyMeasurable (ℱ.le t) (hMmeas t) (hMint t)
    have e4 : μ[FA * IA | ℱ t] =ᵐ[μ] FA * μ[IA | ℱ t] :=
      condExp_stronglyMeasurable_mul_of_bound (ℱ.le t) hFAm hIA Cb (ae_of_all _ hFAb)
    have e5 : μ[FB * IB | ℱ t] =ᵐ[μ] FB * μ[IB | ℱ t] :=
      condExp_stronglyMeasurable_mul_of_bound (ℱ.le t) hFBm hIB _ (ae_of_all _ hFBb)
    rw [hpt]
    filter_upwards [e1, e2, e4, e5, hPA t, hPB t] with ω h1 h2 h4 h5 h6 h7
    have e6 : (fun ω => FA ω * IA ω) = FA * IA := rfl
    have e7 : (fun ω => FB ω * IB ω) = FB * IB := rfl
    rw [h1, Pi.add_apply, h2, e6, e7, Pi.add_apply, e3, h4, h5, Pi.mul_apply, Pi.mul_apply, h6, h7]
    have key := exp_step_le hβ hβα hη (ℓ t ω)
    rw [← hldef, ← hcdef] at key
    have hM := hMpos t ω
    simp only [FA, FB]
    nlinarith [mul_le_mul_of_nonneg_left key hM.le]
  -- `M` is a nonnegative supermartingale
  have hsup : Supermartingale M ℱ μ := supermartingale_nat (fun t => hMmeas t) hMint fun t =>
    (hcond t).trans (ae_of_all _ fun ω => by
      have hq : 0 ≤ c * sigmoid (ℓ t ω) * (1 - sigmoid (ℓ t ω)) :=
        mul_nonneg (mul_nonneg hc (sigmoid_pos _).le) (sub_nonneg.2 (sigmoid_le_one _))
      nlinarith [hMpos t ω])
  have hc0 : 0 < c := div_pos (by nlinarith) (by linarith)
  set M₀ := exp (-(l * ℓ₀)) with hM₀
  have hM0 : M 0 = fun _ => M₀ := funext fun ω => by
    change exp (-(l * ℓ 0 ω)) = M₀
    rw [h0]
  -- the mean of `M` does not increase
  have hint_le : ∀ n, ∫ ω, M n ω ∂μ ≤ M₀ := fun n => by
    have h := hsup.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
    simp only [Measure.restrict_univ] at h
    rw [hM0] at h
    simpa using h
  set q : ℕ → Ω → ℝ := fun t ω => sigmoid (ℓ t ω) * (1 - sigmoid (ℓ t ω)) with hqdef
  have hq0 : ∀ t ω, 0 ≤ q t ω := fun t ω =>
    mul_nonneg (sigmoid_pos _).le (sub_nonneg.2 (sigmoid_le_one _))
  have hq1 : ∀ t ω, q t ω ≤ 1 := fun t ω => by
    have := sigmoid_pos (ℓ t ω); have := sigmoid_lt_one (ℓ t ω)
    simp only [hqdef]; nlinarith
  have hqm : ∀ t, Measurable (q t) := fun t =>
    (continuous_sigmoid.measurable.comp ((hmeas t).mono (ℱ.le t) le_rfl)).mul
      (measurable_const.sub (continuous_sigmoid.measurable.comp ((hmeas t).mono (ℱ.le t) le_rfl)))
  have hgint : ∀ t, Integrable (fun ω => M t ω * q t ω) μ := fun t =>
    (hMint t).mul_bdd (hqm t).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hq0 t ω)]; exact hq1 t ω)
  -- the drift: `c E[M_t q_t] ≤ E[M_t] - E[M_{t+1}]`
  have hdrift : ∀ t, c * ∫ ω, M t ω * q t ω ∂μ ≤ ∫ ω, M t ω ∂μ - ∫ ω, M (t + 1) ω ∂μ := by
    intro t
    have h1 : ∫ ω, M (t + 1) ω ∂μ ≤ ∫ ω, M t ω * (1 - c * q t ω) ∂μ := by
      rw [← integral_condExp (ℱ.le t)]
      refine integral_mono_ae integrable_condExp ?_ ?_
      · have : (fun ω => M t ω * (1 - c * q t ω)) = fun ω => M t ω - c * (M t ω * q t ω) := by
          funext ω; ring
        rw [this]
        exact (hMint t).sub ((hgint t).const_mul c)
      · filter_upwards [hcond t] with ω hω
        simpa [hqdef, mul_assoc] using hω
    have h2 : ∫ ω, M t ω * (1 - c * q t ω) ∂μ = ∫ ω, M t ω ∂μ - c * ∫ ω, M t ω * q t ω ∂μ := by
      rw [← integral_const_mul, ← integral_sub (hMint t) ((hgint t).const_mul c)]
      congr 1; funext ω; ring
    linarith
  have hpartial : ∀ n, ∑ t ∈ Finset.range n, ∫ ω, M t ω * q t ω ∂μ ≤ M₀ / c := by
    intro n
    rw [le_div_iff₀ hc0, Finset.sum_mul]
    have htel : ∑ t ∈ Finset.range n, (∫ ω, M t ω ∂μ - ∫ ω, M (t + 1) ω ∂μ) =
        ∫ ω, M 0 ω ∂μ - ∫ ω, M n ω ∂μ := Finset.sum_range_sub' _ n
    have hMn : 0 ≤ ∫ ω, M n ω ∂μ := integral_nonneg fun ω => (hMpos n ω).le
    have h0' : ∫ ω, M 0 ω ∂μ ≤ M₀ := hint_le 0
    calc ∑ t ∈ Finset.range n, (∫ ω, M t ω * q t ω ∂μ) * c
        ≤ ∑ t ∈ Finset.range n, (∫ ω, M t ω ∂μ - ∫ ω, M (t + 1) ω ∂μ) :=
          Finset.sum_le_sum fun t _ => by linarith [hdrift t]
      _ ≤ M₀ := by rw [htel]; linarith
  -- almost surely, the series of `M_t q_t` converges
  have hfin : ∀ᵐ ω ∂μ, ∑' t, ENNReal.ofReal (M t ω * q t ω) < ⊤ := by
    have hmeasg : ∀ t, Measurable fun ω => M t ω * q t ω := fun t =>
      ((hMmeas t).measurable.mono (ℱ.le t) le_rfl).mul (hqm t)
    refine ae_lt_top (Measurable.tsum fun t => ENNReal.measurable_ofReal.comp (hmeasg t))
      (ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M₀ / c)) ?_)
    rw [lintegral_tsum (f := fun t ω => ENNReal.ofReal (M t ω * q t ω))
      fun t => (ENNReal.measurable_ofReal.comp (hmeasg t)).aemeasurable]
    refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hgint _)
      (ae_of_all _ fun ω => mul_nonneg (hMpos _ ω).le (hq0 _ ω))]
    rw [← ENNReal.ofReal_sum_of_nonneg fun t _ =>
      integral_nonneg fun ω => mul_nonneg (hMpos _ ω).le (hq0 _ ω)]
    exact ENNReal.ofReal_le_ofReal (hpartial n)
  -- almost surely, `M` converges
  have hbdd : ⨆ n, eLpNorm ((-M) n) 1 μ < ⊤ := by
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := M₀))
    have e : (-M) n = -(M n) := rfl
    rw [e, eLpNorm_neg, eLpNorm_one_eq_lintegral_eNorm (hMint n).aestronglyMeasurable]
    have : (fun ω => ‖M n ω‖ₑ) = fun ω => ENNReal.ofReal (M n ω) := funext fun ω =>
      Real.eNorm_eq_ofReal (hMpos n ω).le
    rw [this, ← ofReal_integral_eq_lintegral_ofReal (hMint n)
      (ae_of_all _ fun ω => (hMpos n ω).le)]
    exact ENNReal.ofReal_le_ofReal (hint_le n)
  have hconv := hsup.neg.exists_ae_tendsto_of_bdd hbdd
  refine ⟨⟨hsup, hcond⟩, ?_, ?_⟩
  · filter_upwards [hconv, hfin] with ω ⟨L', hL'⟩ hG
    have hMt : Tendsto (fun n => M n ω) atTop (𝓝 (-L')) := by
      have := hL'.neg
      simpa using this
    have hg0 : Tendsto (fun t => M t ω * q t ω) atTop (𝓝 0) := by
      have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hG.ne
      have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
      simp only [ENNReal.toReal_zero] at h2
      refine h2.congr fun t => ?_
      simp only [Function.comp_apply]
      exact ENNReal.toReal_ofReal (mul_nonneg (hMpos t ω).le (hq0 t ω))
    have hℓ : ∀ t, ℓ t ω = -log (M t ω) / l := fun t => by
      simp only [hMdef, log_exp]; field_simp
    have hlim0 : -L' = 0 := by
      by_contra hne
      have hpos : 0 < -L' := lt_of_le_of_ne (ge_of_tendsto' hMt fun n => (hMpos n ω).le)
        (Ne.symm hne)
      have hℓt : Tendsto (fun t => ℓ t ω) atTop (𝓝 (-log (-L') / l)) := by
        simp_rw [hℓ]
        exact ((hMt.log hne).neg).div_const l
      have hqt : Tendsto (fun t => q t ω) atTop
          (𝓝 (sigmoid (-log (-L') / l) * (1 - sigmoid (-log (-L') / l)))) :=
        ((continuous_sigmoid.tendsto _).comp hℓt).mul
          (tendsto_const_nhds.sub ((continuous_sigmoid.tendsto _).comp hℓt))
      have h := tendsto_nhds_unique (hMt.mul hqt) hg0
      have : 0 < -L' * (sigmoid (-log (-L') / l) * (1 - sigmoid (-log (-L') / l))) :=
        mul_pos hpos (mul_pos (sigmoid_pos _) (sub_pos.2 (sigmoid_lt_one _)))
      linarith
    rw [hlim0] at hMt
    have hMt' : Tendsto (fun n => M n ω) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hMt, Eventually.of_forall fun n => hMpos n ω⟩
    have hlog := (tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp hMt')).atTop_div_const
      hl
    have hℓt : Tendsto (fun t => ℓ t ω) atTop atTop := by
      refine hlog.congr fun t => ?_
      simp only [Function.comp_apply]
      exact (hℓ t).symm
    exact ⟨hℓt, tendsto_sigmoid_atTop.comp hℓt⟩
  · -- Ville's inequality for the nonnegative supermartingale `M`
    intro L
    set K := exp (-(l * (ℓ₀ - L))) with hK
    have hKpos : 0 < K := exp_pos _
    have hset : {ω | ∃ t, ℓ t ω ≤ ℓ₀ - L} = {ω | ∃ t, K ≤ M t ω} := by
      ext ω
      refine exists_congr fun t => ?_
      rw [hK, hMdef, exp_le_exp, neg_le_neg_iff]
      exact (mul_le_mul_iff_of_pos_left hl).symm
    have h := hsup.ville_maximal_ineq (fun t ω => (hMpos t ω).le) hKpos
    have h0' : ∫ ω, M 0 ω ∂μ ≤ M₀ := hint_le 0
    have hval : M₀ / K = exp (-(l * L)) := by
      rw [hM₀, hK, ← exp_sub]; congr 1; ring
    rw [hset, ← ofReal_measureReal (measure_ne_top μ _), ← hval]
    exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ hKpos]; linarith)

end Cslib.MachineLearning.VerifiableRewards.TwoAnswersImperfectChecker
