/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import Mathlib.Probability.Martingale.BorelCantelli

/-!
# Noise on a solved problem: sampled policy gradient with a baseline other than the reward

A problem has a finite set $Y$ of answers, all right (reward $1$): the problem is solved, and the
exact gradient of the probability of a right answer is $0$. A softmax policy with logits
$\theta$ answers $y$ with probability $\pi_\theta(y) = e^{\theta(y)} / \sum_z e^{\theta(z)}$.
Sampled policy gradient with a constant baseline $b$ and a constant step $\eta$ draws an answer
$A_t$ from $\pi_t = \pi_{\theta_t}$ and sets
$\theta_{t+1} = \theta_t + \eta (1 - b) (e_{A_t} - \pi_t)$, the usual estimate
$(r - b) \nabla \log \pi_\theta(A_t)$ of the gradient, where $e_y$ is the indicator of $y$.

* `logits_eq_of_step_mul_eq_zero`: if $\eta (1 - b) = 0$, that is, $\eta = 0$ or $b = 1$ (the
  reward), the logits never move.
* `solved_noise_never_settles`: assume that there are at least two answers, that
  $\eta (1 - b) \ne 0$, that each $A_t$ is measurable with respect to the information at time
  $t + 1$, and that given the information at time $t$ the answer $A_t$ has the law $\pi_t$. Then
  almost surely some log-ratio $\theta_t(a) - \theta_t(c)$ is unbounded above and below, and for
  every $\delta > 0$, infinitely often some answer has probability less than $\delta$, and the
  policy $\pi_t$ has no limit.
* `two_answers_never_settle`: under the same assumptions with exactly two answers $a \ne c$,
  almost surely, for every $\delta > 0$, $\pi_t(a) > 1 - \delta$ for infinitely many $t$ and
  $\pi_t(a) < \delta$ for infinitely many $t$: the policy comes arbitrarily close to each of the
  two answers, again and again, and has no limit.

On a solved problem the exact gradient is $0$, and so is the mean of the sampled update, for every
baseline (`SoftmaxBandit.gradientBandit_update`). So, with at least two answers and a constant step
$\eta \ne 0$, the noise of the sampled update alone moves the policy for ever, without a baseline
($b = 0$) and with every constant baseline other than the reward; the baseline $b = 1$ removes it.
No statement is made on the time that this takes: when the policy is close to one answer most steps
are small, and only the rare draws of another answer move the logits by an amount of the order of
$|\eta (1 - b)|$. These statements concern one problem, a tabular softmax policy, and a constant
step and baseline.

## Implementation notes

Every log-ratio $\ell_t = \theta_t(a) - \theta_t(c)$ is a martingale: its increment is $\eta (1 -
b) \bigl((\mathbf{1}\{A_t = a\} - \pi_t(a)) - (\mathbf{1}\{A_t = c\} - \pi_t(c))\bigr)$, of
conditional mean $0$ and absolute value at most $2 |\eta (1 - b)|$. A martingale with bounded
increments almost surely either converges or is unbounded above and below. If all the log-ratios
converged, every probability $\pi_t(a)$ would converge, to a limit less than $1$; some answer $a$
is drawn infinitely often, and at those steps the increment of $\theta(a) - \theta(c)$ is
$\eta (1 - b)(1 - \pi_t(a) + \pi_t(c))$, which does not tend to $0$, a contradiction. If the policy
had a limit positive everywhere, all the log-ratios would converge; if the limit were $0$ at $c$
and positive at $a$, the log-ratio $\theta_t(a) - \theta_t(c)$ would be bounded below and not
above. Finally $\pi_t(a) \le e^{\theta_t(a) - \theta_t(c)}$. The logits are a function of the
answers drawn so far, so their measurability follows from that of the answers.

## References

* W. Chung, V. Thomas, M. C. Machado and N. Le Roux, *Beyond Variance Reduction: Understanding the
  True Impact of Baselines on Policy Optimization*, ICML 2021 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.SolvedProblemNoise

open Real Finset Filter Topology MeasureTheory

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

-- The logits along a sequence of sampled answers `A`: one step of sampled policy gradient with
-- reward `1`, baseline `b` and step `η` adds `η (1 - b) (e_{A_t} - π_t)`.
@[nolint docBlame]
noncomputable def logits (η b : ℝ) (θ₀ : Y → ℝ) (A : ℕ → Y) : ℕ → Y → ℝ
  | 0 => θ₀
  | t + 1 => fun y => logits η b θ₀ A t y +
      η * (1 - b) * ((if A t = y then 1 else 0) - softmax (logits η b θ₀ A t) y)

/-- **On a solved problem, the policy never moves when the step is zero or the baseline is the
reward.** Let $Y$ be a finite set of answers, all with reward $1$, and let $\eta, b \in \mathbb{R}$
and $\theta_0 \in \mathbb{R}^Y$. For a sequence of answers $A_0, A_1, \dots$ define the logits by
$\theta_{t+1}(y) = \theta_t(y) + \eta (1 - b) (\mathbf{1}\{A_t = y\} - \pi_t(y))$, where
$\pi_t(y) = e^{\theta_t(y)} / \sum_z e^{\theta_t(z)}$. If $\eta (1 - b) = 0$, that is, $\eta = 0$
or $b = 1$, then $\theta_t = \theta_0$ for every sequence of answers and every $t$.

Source: derived here. Background: W. Chung, V. Thomas, M. C. Machado and N. Le Roux, *Beyond
Variance Reduction: Understanding the True Impact of Baselines on Policy Optimization*, ICML 2021
(not read; unverified). -/
theorem logits_eq_of_step_mul_eq_zero {η b : ℝ} (h : η * (1 - b) = 0) (θ₀ : Y → ℝ) (A : ℕ → Y)
    (t : ℕ) : logits η b θ₀ A t = θ₀ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext y
    simp [logits, ih, h]

/-! ### Facts about the softmax and about sequences -/

section Facts

omit [DecidableEq Y]

-- A softmax probability is at most `1`.
private lemma softmax_le_one (θ : Y → ℝ) (y : Y) : softmax θ y ≤ 1 := by
  have : Nonempty Y := ⟨y⟩
  have h := single_le_sum (f := fun z => softmax θ z) (fun z _ => (softmax_pos θ z).le)
    (mem_univ y)
  rwa [sum_softmax] at h

-- A softmax probability is at most `e^{θ(y) - θ(z)}` for every `z`.
private lemma softmax_le_exp (θ : Y → ℝ) (y z : Y) : softmax θ y ≤ exp (θ y - θ z) := by
  have : Nonempty Y := ⟨y⟩
  have hS := sum_exp_pos θ
  rw [softmax, exp_sub, div_le_div_iff₀ hS (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun w => exp (θ w))
    (fun w _ => (exp_pos _).le) (mem_univ z)) (exp_pos _).le

-- The softmax probability of `a` is the inverse of `∑ z, e^{θ(z) - θ(a)}`.
private lemma softmax_eq_inv (θ : Y → ℝ) (a : Y) :
    softmax θ a = (∑ z, exp (θ z - θ a))⁻¹ := by
  simp only [softmax, exp_sub, ← sum_div]
  rw [inv_div]

-- An unbounded-below sequence goes below every level infinitely often.
private lemma frequently_lt_of_not_bddBelow {u : ℕ → ℝ} (h : ¬BddBelow (Set.range u)) (K : ℝ) :
    ∃ᶠ t in atTop, u t < K := by
  rw [frequently_atTop]
  intro N
  by_contra hc
  simp only [not_exists, not_and, not_lt] at hc
  refine h ((((Set.finite_lt_nat N).image u).bddBelow.union (bddBelow_Ici (a := K))).mono ?_)
  rintro _ ⟨t, rfl⟩
  by_cases ht : t < N
  · exact Or.inl ⟨t, ht, rfl⟩
  · exact Or.inr (hc t (not_lt.1 ht))

-- An unbounded-above sequence goes above every level infinitely often.
private lemma frequently_gt_of_not_bddAbove {u : ℕ → ℝ} (h : ¬BddAbove (Set.range u)) (K : ℝ) :
    ∃ᶠ t in atTop, K < u t := by
  rw [frequently_atTop]
  intro N
  by_contra hc
  simp only [not_exists, not_and, not_lt] at hc
  refine h ((((Set.finite_lt_nat N).image u).bddAbove.union (bddAbove_Iic (a := K))).mono ?_)
  rintro _ ⟨t, rfl⟩
  by_cases ht : t < N
  · exact Or.inl ⟨t, ht, rfl⟩
  · exact Or.inr (hc t (not_lt.1 ht))

end Facts

/-! ### The deterministic part -/

-- One step of a log-ratio.
private lemma logits_ratio_succ (η b : ℝ) (θ₀ : Y → ℝ) (α : ℕ → Y) (t : ℕ) (a c : Y) :
    logits η b θ₀ α (t + 1) a - logits η b θ₀ α (t + 1) c =
      logits η b θ₀ α t a - logits η b θ₀ α t c + η * (1 - b) *
        (((if α t = a then 1 else 0) - softmax (logits η b θ₀ α t) a) -
          ((if α t = c then 1 else 0) - softmax (logits η b θ₀ α t) c)) := by
  simp only [logits]
  ring

-- Along a sequence of answers, if `η (1 - b) ≠ 0` and there are two answers, the log-ratios
-- cannot all converge.
private lemma not_all_converge [Nontrivial Y] {η b : ℝ} (hηb : η * (1 - b) ≠ 0) (θ₀ : Y → ℝ)
    (α : ℕ → Y) (h : ∀ a c, ∃ L, Tendsto (fun t => logits η b θ₀ α t a -
      logits η b θ₀ α t c) atTop (𝓝 L)) : False := by
  set θ := logits η b θ₀ α with hθ
  -- Some answer `a` is sampled infinitely often.
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber α
  have hfreq : ∃ᶠ t in atTop, α t = a := by
    rw [Nat.frequently_atTop_iff_infinite]
    exact Set.infinite_coe_iff.1 ha
  obtain ⟨c, hca⟩ := exists_ne a
  -- The probability of `a` converges to `p < 1`.
  choose L hL using fun z => h z a
  have hLa : L a = 0 := tendsto_nhds_unique (hL a) (by simp)
  set S := ∑ z, exp (L z) with hS
  have hS1 : 1 < S := by
    have h1 := add_le_sum (f := fun z => exp (L z)) (fun z _ => (exp_pos _).le) (mem_univ a)
      (mem_univ c) hca.symm
    simp only [hLa, exp_zero] at h1
    linarith [exp_pos (L c)]
  have hπ : Tendsto (fun t => softmax (θ t) a) atTop (𝓝 S⁻¹) := by
    have hsum := tendsto_finsetSum (univ : Finset Y) fun z _ =>
      (Real.continuous_exp.tendsto (L z)).comp (hL z)
    refine (hsum.inv₀ (by rw [← hS]; linarith)).congr fun t => ?_
    rw [softmax_eq_inv]
    rfl
  set p := S⁻¹ with hp
  have hp1 : p < 1 := inv_lt_one_of_one_lt₀ hS1
  -- The increments of the log-ratio of `a` and `c` tend to `0`.
  obtain ⟨M, hM⟩ := h a c
  have hinc : Tendsto (fun t => (θ (t + 1) a - θ (t + 1) c) - (θ t a - θ t c)) atTop (𝓝 0) := by
    have := ((hM.comp (tendsto_add_atTop_nat 1)).sub hM)
    rwa [sub_self] at this
  set κ := |η * (1 - b)| * (1 - p) / 2 with hκ
  have hκ0 : 0 < κ := by
    have : 0 < |η * (1 - b)| := abs_pos.2 hηb
    have : 0 < 1 - p := by linarith
    positivity
  have hev1 : ∀ᶠ t in atTop, |(θ (t + 1) a - θ (t + 1) c) - (θ t a - θ t c)| < κ := by
    have := (Metric.tendsto_nhds.1 hinc) κ hκ0
    simpa [Real.dist_eq] using this
  have hev2 : ∀ᶠ t in atTop, softmax (θ t) a < (1 + p) / 2 :=
    hπ.eventually (gt_mem_nhds (by linarith))
  obtain ⟨t, ⟨h1, h2⟩, h3⟩ := ((hev1.and hev2).and_frequently hfreq).exists
  -- At a step where `a` is sampled, the increment is `η (1 - b) (1 - π(a) + π(c))`.
  rw [hθ, logits_ratio_succ, ← hθ, h3] at h1
  simp only [↓reduceIte, Ne.symm hca, add_sub_cancel_left] at h1
  have hpc := (softmax_pos (θ t) c).le
  have hge : |η * (1 - b)| * (1 - softmax (θ t) a) ≤
      |η * (1 - b) * (1 - softmax (θ t) a - (0 - softmax (θ t) c))| := by
    rw [abs_mul (η * (1 - b))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by linarith [softmax_le_one (θ t) a])]
    linarith
  have : κ < |η * (1 - b)| * (1 - softmax (θ t) a) := by
    rw [hκ]
    have : 0 < |η * (1 - b)| := abs_pos.2 hηb
    nlinarith
  linarith

/-! ### The sampled process -/

section Process

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ m} [MeasurableSpace Y] [MeasurableSingletonClass Y]
  {η b : ℝ} {θ₀ : Y → ℝ} {A : ℕ → Ω → Y}

omit [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
-- The softmax probability is measurable in the logits.
private lemma measurable_softmax {mΩ : MeasurableSpace Ω} {f : Ω → Y → ℝ}
    (hf : ∀ y, Measurable fun ω => f ω y) (y : Y) : Measurable fun ω => softmax (f ω) y := by
  simp only [softmax]
  exact (hf y).exp.div (Finset.measurable_sum _ fun z _ => (hf z).exp)

-- The logits at time `t` are `ℱ t`-measurable.
private lemma measurable_logits (hA : ∀ t, Measurable[ℱ (t + 1)] (A t)) (t : ℕ) (y : Y) :
    Measurable[ℱ t] fun ω => logits η b θ₀ (fun s => A s ω) t y := by
  induction t generalizing y with
  | zero => exact measurable_const
  | succ t ih =>
    have hmono : ℱ t ≤ ℱ (t + 1) := ℱ.mono (Nat.le_succ t)
    have h1 : Measurable[ℱ (t + 1)] fun ω => logits η b θ₀ (fun s => A s ω) t y :=
      (ih y).mono hmono le_rfl
    have h2 : Measurable[ℱ (t + 1)] fun ω => softmax (logits η b θ₀ (fun s => A s ω) t) y :=
      measurable_softmax (fun z => (ih z).mono hmono le_rfl) y
    have h3 : Measurable[ℱ (t + 1)] fun ω => (if A t ω = y then (1 : ℝ) else 0) :=
      Measurable.ite ((hA t) (measurableSet_singleton y)) measurable_const measurable_const
    simp only [logits]
    exact h1.add (measurable_const.mul (h3.sub h2))

-- The log-ratio of two answers is a martingale, with increments at most `2 |η (1 - b)|`.
private lemma martingale_ratio (hA : ∀ t, Measurable[ℱ (t + 1)] (A t))
    (hlaw : ∀ t y, P[(A t ⁻¹' {y}).indicator 1 | ℱ t] =ᵐ[P]
      fun ω => softmax (logits η b θ₀ (fun s => A s ω) t) y) (a c : Y) :
    Martingale (fun t ω => logits η b θ₀ (fun s => A s ω) t a -
      logits η b θ₀ (fun s => A s ω) t c) ℱ P ∧
    ∀ ω t, |(logits η b θ₀ (fun s => A s ω) (t + 1) a -
      logits η b θ₀ (fun s => A s ω) (t + 1) c) - (logits η b θ₀ (fun s => A s ω) t a -
        logits η b θ₀ (fun s => A s ω) t c)| ≤ 2 * |η * (1 - b)| := by
  have : Nonempty Y := ⟨a⟩
  set f : ℕ → Ω → ℝ := fun t ω => logits η b θ₀ (fun s => A s ω) t a -
    logits η b θ₀ (fun s => A s ω) t c with hf
  set pr : ℕ → Y → Ω → ℝ := fun t y ω => softmax (logits η b θ₀ (fun s => A s ω) t) y with hpr
  have hind : ∀ t y ω, (A t ⁻¹' {y}).indicator (1 : Ω → ℝ) ω = if A t ω = y then 1 else 0 :=
    fun t y ω => by
      by_cases h : A t ω = y
      · rw [Set.indicator_of_mem (by simpa using h)]
        simp [h]
      · rw [Set.indicator_of_notMem (by simpa using h)]
        simp [h]
  -- The increments.
  have hinc : ∀ t, f (t + 1) - f t = (η * (1 - b)) • (((A t ⁻¹' {a}).indicator 1 -
      (A t ⁻¹' {c}).indicator 1) - (pr t a - pr t c)) := fun t => by
    funext ω
    simp only [hf, hpr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hind, logits_ratio_succ]
    ring
  have hbound : ∀ ω t, |f (t + 1) ω - f t ω| ≤ 2 * |η * (1 - b)| := by
    intro ω t
    have e := congrFun (hinc t) ω
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hind] at e
    rw [e, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h0a := (softmax_pos (logits η b θ₀ (fun s => A s ω) t) a).le
    have h0c := (softmax_pos (logits η b θ₀ (fun s => A s ω) t) c).le
    have h1a := softmax_le_one (logits η b θ₀ (fun s => A s ω) t) a
    have h1c := softmax_le_one (logits η b θ₀ (fun s => A s ω) t) c
    simp only [hpr]
    rw [abs_le]
    constructor <;> split_ifs <;> linarith
  -- Measurability and integrability.
  have hmeas : ∀ t, Measurable[ℱ t] (f t) := fun t =>
    (measurable_logits hA t a).sub (measurable_logits hA t c)
  have hprmeas : ∀ t y, Measurable[ℱ t] (pr t y) := fun t y =>
    measurable_softmax (fun z => measurable_logits hA t z) y
  have hfbd : ∀ t ω, |f t ω| ≤ |f 0 ω| + t * (2 * |η * (1 - b)|) := by
    intro t ω
    induction t with
    | zero => simp
    | succ t ih =>
      have := hbound ω t
      have := abs_sub_abs_le_abs_sub (f (t + 1) ω) (f t ω)
      push_cast
      linarith
  have hint : ∀ t, Integrable (f t) P := fun t =>
    Integrable.of_bound ((hmeas t).mono (ℱ.le t) le_rfl).aestronglyMeasurable
      (|θ₀ a - θ₀ c| + t * (2 * |η * (1 - b)|)) (ae_of_all _ fun ω => by
        simpa [hf, logits] using hfbd t ω)
  have hprint : ∀ t y, Integrable (pr t y) P := fun t y =>
    Integrable.of_bound ((hprmeas t y).mono (ℱ.le t) le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (softmax_pos _ _)]
        exact softmax_le_one _ _)
  have hindint : ∀ t y, Integrable ((A t ⁻¹' {y}).indicator (1 : Ω → ℝ)) P := fun t y =>
    (integrable_const 1).indicator ((ℱ.le (t + 1)) _ ((hA t) (measurableSet_singleton y)))
  refine ⟨martingale_of_condExp_sub_eq_zero_nat
    (fun t => (hmeas t).stronglyMeasurable) hint fun t => ?_, hbound⟩
  -- The conditional mean of an increment is `0`.
  rw [hinc t]
  have hprsm : StronglyMeasurable[ℱ t] (pr t a - pr t c) :=
    ((hprmeas t a).sub (hprmeas t c)).stronglyMeasurable
  have hc1 := condExp_smul (μ := P) (η * (1 - b)) (((A t ⁻¹' {a}).indicator 1 -
    (A t ⁻¹' {c}).indicator 1) - (pr t a - pr t c)) (ℱ t)
  have hc2 := condExp_sub (m := ℱ t) ((hindint t a).sub (hindint t c))
    ((hprint t a).sub (hprint t c))
  have hc3 := condExp_sub (m := ℱ t) (hindint t a) (hindint t c)
  have hc4 := condExp_of_stronglyMeasurable (ℱ.le t) hprsm ((hprint t a).sub (hprint t c))
  filter_upwards [hc1, hc2, hc3, hlaw t a, hlaw t c] with ω e1 e2 e3 e4 e5
  rw [e1, Pi.smul_apply, e2, Pi.sub_apply, e3, hc4, Pi.sub_apply, Pi.sub_apply, e4, e5]
  simp [hpr]

/-- **When there are several answers, all right, sampled policy gradient with a nonzero constant
step and a constant baseline other than the reward almost surely never settles.** Let $Y$ be a
finite set of answers, all with reward $1$, let $(\Omega, P)$ be a probability space with a
filtration $(\mathcal{F}_t)_{t \ge 0}$, let $\eta, b \in \mathbb{R}$ and
$\theta_0 \in \mathbb{R}^Y$, and let $A_0, A_1, \dots$ be random answers. Define the logits by
$\theta_{t+1}(y) = \theta_t(y) + \eta (1 - b) (\mathbf{1}\{A_t = y\} - \pi_t(y))$, where
$\pi_t(y) = e^{\theta_t(y)} / \sum_z e^{\theta_t(z)}$. Assume that $A_t$ is
$\mathcal{F}_{t+1}$-measurable and that $P(A_t = y \mid \mathcal{F}_t) = \pi_t(y)$ almost surely,
for every $t$ and every answer $y$, and that $\eta (1 - b) \ne 0$. Assume also that $Y$ has at
least two elements. Then almost surely:

1. there are answers $a, c$ such that $\theta_t(a) - \theta_t(c)$ is unbounded above and
   unbounded below as $t$ varies;
2. for every $\delta > 0$, there are infinitely many $t$ at which some answer $y$ has
   $\pi_t(y) < \delta$;
3. the policy $\pi_t$ has no limit as $t \to \infty$.

Source: derived here. Background: W. Chung, V. Thomas, M. C. Machado and N. Le Roux, *Beyond
Variance Reduction: Understanding the True Impact of Baselines on Policy Optimization*, ICML 2021
(not read; unverified). -/
theorem solved_noise_never_settles [Nontrivial Y] (hηb : η * (1 - b) ≠ 0)
    (hA : ∀ t, Measurable[ℱ (t + 1)] (A t))
    (hlaw : ∀ t y, P[(A t ⁻¹' {y}).indicator 1 | ℱ t] =ᵐ[P]
      fun ω => softmax (logits η b θ₀ (fun s => A s ω) t) y) :
    ∀ᵐ ω ∂P,
      (∃ a c, ¬BddAbove (Set.range fun t => logits η b θ₀ (fun s => A s ω) t a -
          logits η b θ₀ (fun s => A s ω) t c) ∧
        ¬BddBelow (Set.range fun t => logits η b θ₀ (fun s => A s ω) t a -
          logits η b θ₀ (fun s => A s ω) t c)) ∧
      (∀ δ > 0, ∃ᶠ t in atTop, ∃ y, softmax (logits η b θ₀ (fun s => A s ω) t) y < δ) ∧
      ∀ p : Y → ℝ, ¬∀ y, Tendsto (fun t => softmax (logits η b θ₀ (fun s => A s ω) t) y) atTop
        (𝓝 (p y)) := by
  -- Almost surely, for every pair: bounded above iff bounded below iff convergent.
  have hpair : ∀ᵐ ω ∂P, ∀ q : Y × Y,
      (BddAbove (Set.range fun t => logits η b θ₀ (fun s => A s ω) t q.1 -
          logits η b θ₀ (fun s => A s ω) t q.2) ↔
        BddBelow (Set.range fun t => logits η b θ₀ (fun s => A s ω) t q.1 -
          logits η b θ₀ (fun s => A s ω) t q.2)) ∧
      (BddAbove (Set.range fun t => logits η b θ₀ (fun s => A s ω) t q.1 -
          logits η b θ₀ (fun s => A s ω) t q.2) ↔
        ∃ L, Tendsto (fun t => logits η b θ₀ (fun s => A s ω) t q.1 -
          logits η b θ₀ (fun s => A s ω) t q.2) atTop (𝓝 L)) := by
    rw [ae_all_iff]
    intro q
    obtain ⟨hmart, hbd⟩ := martingale_ratio hA hlaw q.1 q.2
    have hbdd : ∀ᵐ ω ∂P, ∀ t, |(logits η b θ₀ (fun s => A s ω) (t + 1) q.1 -
        logits η b θ₀ (fun s => A s ω) (t + 1) q.2) - (logits η b θ₀ (fun s => A s ω) t q.1 -
          logits η b θ₀ (fun s => A s ω) t q.2)| ≤ ((2 * |η * (1 - b)|).toNNReal : ℝ) :=
      ae_of_all P fun ω t => by
        rw [Real.coe_toNNReal _ (by positivity)]
        exact hbd ω t
    filter_upwards [hmart.bddAbove_range_iff_bddBelow_range hbdd,
      hmart.submartingale.bddAbove_iff_exists_tendsto hbdd] with ω h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hpair] with ω hω
  have hex : ∃ a c, ¬BddAbove (Set.range fun t => logits η b θ₀ (fun s => A s ω) t a -
        logits η b θ₀ (fun s => A s ω) t c) ∧
      ¬BddBelow (Set.range fun t => logits η b θ₀ (fun s => A s ω) t a -
        logits η b θ₀ (fun s => A s ω) t c) := by
    by_contra hno
    refine not_all_converge hηb θ₀ (fun s => A s ω) fun a c => ?_
    obtain ⟨h1, h2⟩ := hω (a, c)
    by_cases hb : BddAbove (Set.range fun t => logits η b θ₀ (fun s => A s ω) t a -
        logits η b θ₀ (fun s => A s ω) t c)
    · exact h2.1 hb
    · exact absurd ⟨a, c, hb, fun hbb => hb (h1.2 hbb)⟩ hno
  -- The policy has no limit: a limit positive everywhere would make every log-ratio converge, and a
  -- limit that vanishes at some answer would make a log-ratio bounded below and not above.
  have hlim : ∀ p : Y → ℝ, ¬∀ y, Tendsto (fun t => softmax (logits η b θ₀ (fun s => A s ω) t) y)
      atTop (𝓝 (p y)) := by
    intro p hp
    have hratio : ∀ t y z, logits η b θ₀ (fun s => A s ω) t y - logits η b θ₀ (fun s => A s ω) t z =
        Real.log (softmax (logits η b θ₀ (fun s => A s ω) t) y) -
          Real.log (softmax (logits η b θ₀ (fun s => A s ω) t) z) := fun t y z => by
      rw [log_softmax, log_softmax]; ring
    have hsum : ∑ y, p y = 1 := by
      refine tendsto_nhds_unique (tendsto_finsetSum univ fun y _ => hp y) ?_
      simp only [sum_softmax]
      exact tendsto_const_nhds
    have h0 : ∀ y, 0 ≤ p y := fun y => ge_of_tendsto' (hp y) fun t => (softmax_pos _ y).le
    obtain ⟨a, ha⟩ : ∃ a, 0 < p a := by
      by_contra h
      push Not at h
      have := sum_nonpos fun y (_ : y ∈ univ) => h y
      linarith
    have hpos : ∀ c, 0 < p c := by
      intro c
      by_contra hc
      have hc0 : p c = 0 := le_antisymm (not_lt.1 hc) (h0 c)
      have h1 : Tendsto (fun t => Real.log (softmax (logits η b θ₀ (fun s => A s ω) t) c)) atTop
          atBot := Real.tendsto_log_nhdsGT_zero.comp
        (tendsto_nhdsWithin_iff.2 ⟨hc0 ▸ hp c, Eventually.of_forall fun t => softmax_pos _ c⟩)
      have h2 := (hp a).log ha.ne'
      have h3 : Tendsto (fun t => logits η b θ₀ (fun s => A s ω) t a -
          logits η b θ₀ (fun s => A s ω) t c) atTop atTop := by
        simp only [hratio, sub_eq_add_neg]
        exact h2.add_atTop (tendsto_neg_atBot_atTop.comp h1)
      exact not_bddAbove_of_tendsto_atTop h3
        ((hω (a, c)).1.2 (bddBelow_range_of_tendsto_atTop_atTop h3))
    refine not_all_converge hηb θ₀ (fun s => A s ω) fun y z =>
      ⟨Real.log (p y) - Real.log (p z), ?_⟩
    simp only [hratio]
    exact ((hp y).log (hpos y).ne').sub ((hp z).log (hpos z).ne')
  refine ⟨hex, fun δ hδ => ?_, hlim⟩
  obtain ⟨a, c, -, hbelow⟩ := hex
  refine (frequently_lt_of_not_bddBelow hbelow (Real.log δ)).mono fun t ht => ⟨a, ?_⟩
  calc softmax (logits η b θ₀ (fun s => A s ω) t) a
      ≤ exp (logits η b θ₀ (fun s => A s ω) t a - logits η b θ₀ (fun s => A s ω) t c) :=
        softmax_le_exp _ a c
    _ < exp (Real.log δ) := exp_lt_exp.2 ht
    _ = δ := exp_log hδ

/-- **With two answers, both right, the policy almost surely comes close to each of them again and
again.** Let $Y$ be a finite set of answers, all with reward $1$, let $(\Omega, P)$ be a
probability space with a filtration $(\mathcal{F}_t)_{t \ge 0}$, let $\eta, b \in \mathbb{R}$ and
$\theta_0 \in \mathbb{R}^Y$, and let $A_0, A_1, \dots$ be random answers. Define the logits by
$\theta_{t+1}(y) = \theta_t(y) + \eta (1 - b) (\mathbf{1}\{A_t = y\} - \pi_t(y))$, where
$\pi_t(y) = e^{\theta_t(y)} / \sum_z e^{\theta_t(z)}$. Assume that $A_t$ is
$\mathcal{F}_{t+1}$-measurable and that $P(A_t = y \mid \mathcal{F}_t) = \pi_t(y)$ almost surely,
for every $t$ and every answer $y$, and that $\eta (1 - b) \ne 0$. Assume also that $Y = \{a, c\}$
with $a \ne c$. Then almost surely, for every $\delta > 0$:

1. $\pi_t(a) > 1 - \delta$ for infinitely many $t$;
2. $\pi_t(a) < \delta$ for infinitely many $t$.

Source: derived here. Background: W. Chung, V. Thomas, M. C. Machado and N. Le Roux, *Beyond
Variance Reduction: Understanding the True Impact of Baselines on Policy Optimization*, ICML 2021
(not read; unverified). -/
theorem two_answers_never_settle {a c : Y} (hac : a ≠ c) (hY : ∀ y, y = a ∨ y = c)
    (hηb : η * (1 - b) ≠ 0) (hA : ∀ t, Measurable[ℱ (t + 1)] (A t))
    (hlaw : ∀ t y, P[(A t ⁻¹' {y}).indicator 1 | ℱ t] =ᵐ[P]
      fun ω => softmax (logits η b θ₀ (fun s => A s ω) t) y) :
    ∀ᵐ ω ∂P, ∀ δ > 0,
      (∃ᶠ t in atTop, 1 - δ < softmax (logits η b θ₀ (fun s => A s ω) t) a) ∧
      (∃ᶠ t in atTop, softmax (logits η b θ₀ (fun s => A s ω) t) a < δ) := by
  have : Nontrivial Y := ⟨⟨a, c, hac⟩⟩
  filter_upwards [solved_noise_never_settles hηb hA hlaw] with ω hω
  obtain ⟨⟨x, z, habove, hbelow⟩, -⟩ := hω
  set θ := fun t => logits η b θ₀ (fun s => A s ω) t with hθ
  -- The log-ratio of `a` and `c` goes above and below every level infinitely often.
  have hboth : ∀ K, (∃ᶠ t in atTop, K < θ t a - θ t c) ∧ (∃ᶠ t in atTop, θ t a - θ t c < K) := by
    intro K
    have hxz : x ≠ z := by
      rintro rfl
      exact habove ⟨0, by rintro _ ⟨t, rfl⟩; simp⟩
    rcases hY x with rfl | rfl <;> rcases hY z with rfl | rfl
    · exact absurd rfl hxz
    · exact ⟨frequently_gt_of_not_bddAbove habove K, frequently_lt_of_not_bddBelow hbelow K⟩
    · refine ⟨(frequently_lt_of_not_bddBelow hbelow (-K)).mono fun t ht => ?_,
        (frequently_gt_of_not_bddAbove habove (-K)).mono fun t ht => ?_⟩ <;>
      · simp only [hθ] at ht ⊢
        linarith
    · exact absurd rfl hxz
  -- With two answers, `π(c) = 1 - π(a)`.
  have hsum : ∀ t, softmax (θ t) a + softmax (θ t) c = 1 := fun t => by
    have : Nonempty Y := ⟨a⟩
    have huniv : (univ : Finset Y) = {a, c} := by
      ext y
      simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      exact hY y
    have := sum_softmax (θ t)
    rwa [huniv, sum_pair hac] at this
  intro δ hδ
  refine ⟨((hboth (-Real.log δ)).1).mono fun t ht => ?_,
    ((hboth (Real.log δ)).2).mono fun t ht => ?_⟩
  · have h1 : softmax (θ t) c < δ := by
      calc softmax (θ t) c ≤ exp (θ t c - θ t a) := softmax_le_exp _ c a
        _ < exp (Real.log δ) := exp_lt_exp.2 (by linarith)
        _ = δ := exp_log hδ
    linarith [hsum t]
  · calc softmax (θ t) a ≤ exp (θ t a - θ t c) := softmax_le_exp _ a c
      _ < exp (Real.log δ) := exp_lt_exp.2 ht
      _ = δ := exp_log hδ

end Process

end Cslib.MachineLearning.VerifiableRewards.SolvedProblemNoise
