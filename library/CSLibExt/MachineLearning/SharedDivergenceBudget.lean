/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
import CSLibExt.MachineLearning.KLRegularizedSensitivity
import MathlibExt.InformationTheory.FiniteEntropy
import Mathlib.Topology.Order.IntermediateValue

/-! # One penalty coefficient for all prompts

A policy is tuned on many prompts and may move away from a reference policy by a given average
Kullback–Leibler divergence. How should the divergence be shared between the prompts: the same
divergence for every prompt, or the same penalty coefficient $\beta$?

Let $X$ and $Y$ be finite sets of prompts and answers, $\rho$ a law of the prompts (some prompts may
have weight $0$), $r(x, y)$ a real reward and $\mu(\cdot \mid x)$ a reference distribution of the
answers to each prompt $x$. For a policy $\pi$, which gives each prompt a distribution
$\pi(\cdot \mid x)$ of the answers, the average reward and the average divergence are
$$V(\pi) = \sum_x \rho(x) \sum_y \pi(y \mid x)\, r(x, y), \qquad
D(\pi) = \sum_x \rho(x)\, \mathrm{KL}(\pi(\cdot \mid x) \,\|\, \mu(\cdot \mid x)).$$
For $\beta > 0$ the tuned policy is
$$\pi^\beta(y \mid x) = \frac{\mu(y \mid x)\, e^{r(x, y)/\beta}}
  {\sum_{y'} \mu(y' \mid x)\, e^{r(x, y')/\beta}}.$$

* `averageReward_sub_le_mul_averageDivergence_sub`: for every policy that gives probability only to
  answers the reference can give, on the prompts of positive weight,
  $V(\pi) - V(\pi^\beta) = \beta (D(\pi) - D(\pi^\beta)) - \beta \sum_x \rho(x)\,
  \mathrm{KL}(\pi(\cdot \mid x) \,\|\, \pi^\beta(\cdot \mid x))$. So $\pi^\beta$ has the greatest
  average reward among the policies of at most its average divergence, and it is the only one on
  the prompts of positive weight.
* `exists_coefficient_averageDivergence_eq`: if each prompt $x$ is tuned with its own coefficient
  $b(x) > 0$, one coefficient $\beta$ for all prompts gives the same average divergence and at least
  the same average reward, and strictly more as soon as two prompts of positive weight whose
  rewards are not constant on the supports of their references have different coefficients.

**Reading.** $\beta$ is the price of a unit of divergence, the same for every prompt: $\pi^\beta$
maximizes the average reward minus $\beta$ times the average divergence, so under a budget on the
average divergence it spends the divergence where it buys the most reward. Tuning every prompt to
move by the same divergence needs one coefficient for each prompt; when two of them differ, on
prompts of positive weight whose rewards are nonconstant on their respective reference supports, it
loses reward. For example, take two prompts of weight $1/2$, two answers and the reward $1$ for the
right answer and $0$ for the other, with reference probabilities $1/2$ and $1/100$ of the right
answer, and the average budget $0.05$. The best policy with the divergence $0.05$ on each prompt has
the average reward $0.356$; one coefficient, $\beta \approx 1.106$, gives $0.368$, with the
divergences $0.093$ and $0.007$ (computed numerically, not formalized). Nothing is claimed on which
budgets one coefficient can reach, on how to find the coefficient, or on training.

The divergences are those of the laws of the distributions on $Y$, taken as real numbers. They are
finite for the policies considered on the prompts of positive weight, and a prompt of weight $0$
contributes nothing to the averages.

## References

* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023 (not read;
  unverified)
* M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A
  General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024 (not
  read; unverified)
-/

@[expose] public section

open MeasureTheory InformationTheory Finset
open scoped ENNReal

namespace Cslib.MachineLearning.SharedDivergenceBudget

open Cslib.MachineLearning.KLRegularizedReward

variable {X Y : Type*} [Fintype X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

omit [Fintype X] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
-- A response distribution charges only responses of positive reference probability exactly when
-- it charges only responses of positive tilted probability.
private theorem charges_optimalPolicy_iff (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X)
    (δ : PMF Y) :
    (∀ y, optimalPolicy r πref β x y = 0 → δ y = 0) ↔ (∀ y, πref x y = 0 → δ y = 0) := by
  simp only [optimalPolicy_eq_zero_iff]

omit [Fintype X] [Fintype Y] in
-- Absolute continuity of the laws of two distributions, pointwise.
private theorem charges_of_absolutelyContinuous {p q : PMF Y} (h : p.toMeasure ≪ q.toMeasure) :
    ∀ y, q y = 0 → p y = 0 := fun y hy ↦ by
  have := h (show q.toMeasure {y} = 0 by
    rw [q.toMeasure_apply_singleton y (measurableSet_singleton y), hy])
  rwa [p.toMeasure_apply_singleton y (measurableSet_singleton y)] at this

omit [Fintype X] in
-- At one prompt: expected reward minus `β` times divergence, for a distribution `δ` that charges
-- only responses of positive reference probability, is the same quantity at the tilted policy minus
-- `β` times the divergence of `δ` from the tilted policy.
private theorem prompt_identity (r : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ} (hβ : 0 < β) (x : X)
    {δ : PMF Y} (hδ : ∀ y, πref x y = 0 → δ y = 0) :
    ∑ y, (δ y).toReal * r (x, y) - β * (klDiv δ.toMeasure (πref x).toMeasure).toReal =
      ∑ y, (optimalPolicy r πref β x y).toReal * r (x, y) -
        β * (klDiv (optimalPolicy r πref β x).toMeasure (πref x).toMeasure).toReal -
        β * (klDiv δ.toMeasure (optimalPolicy r πref β x).toMeasure).toReal := by
  have hopt : ∀ y, πref x y = 0 → optimalPolicy r πref β x y = 0 := fun y hy ↦
    (optimalPolicy_eq_zero_iff r πref β x y).2 hy
  rw [toReal_klDiv_toMeasure hδ, toReal_klDiv_toMeasure hopt,
    sub_eq_log_partitionFunction_sub_klDiv r πref hβ.ne' x hδ,
    sub_eq_log_partitionFunction_sub_klDiv r πref hβ.ne' x hopt, klDiv_self]
  simp

/-- **For $\beta > 0$ and a policy that gives probability only to answers that the reference can
give, the average reward of the policy minus that of the tuned policy $\pi^\beta$ is $\beta$ times
the difference of their average divergences, minus $\beta$ times the average divergence of the
policy from $\pi^\beta$: so on the prompts of positive weight $\pi^\beta$ is the only policy of
greatest average reward among those of at most its average divergence.**
Let $X$ and $Y$ be finite sets of prompts and answers, $Y$ with a σ-algebra in which every
singleton is measurable, $\rho$ a probability mass function on $X$, which may give some prompts
weight $0$, $r : X \times Y \to \mathbb{R}$ a reward and $\mu$ a reference policy, giving each
prompt $x$ a probability mass function $\mu(\cdot \mid x)$ on $Y$. For a policy $\sigma$ let
$$V(\sigma) = \sum_x \rho(x) \sum_y \sigma(y \mid x)\, r(x, y), \qquad
D(\sigma) = \sum_x \rho(x)\, \mathrm{KL}(\sigma(\cdot \mid x) \,\|\, \mu(\cdot \mid x))$$
be its average reward and its average divergence, where $\mathrm{KL}$ is the Kullback–Leibler
divergence of the laws on $Y$, taken as a real number. For $c > 0$ let $\pi^c$ be the tuned policy
$$\pi^c(y \mid x) = \frac{\mu(y \mid x)\, e^{r(x, y)/c}}
  {\sum_{y'} \mu(y' \mid x)\, e^{r(x, y')/c}},$$
which gives positive probability exactly to the answers of positive reference probability.
Let $\beta > 0$, and let $\pi$ be a policy that, on every prompt of positive weight, gives
positive probability only to answers of positive reference probability, so that its divergences
from $\mu$ and from $\pi^\beta$ are finite there. Then:

1. $V(\pi) - V(\pi^\beta) = \beta\,(D(\pi) - D(\pi^\beta)) - \beta \sum_x \rho(x)\,
  \mathrm{KL}(\pi(\cdot \mid x) \,\|\, \pi^\beta(\cdot \mid x))$;
2. $V(\pi) - V(\pi^\beta) \le \beta\,(D(\pi) - D(\pi^\beta))$;
3. equality holds in item 2 if and only if $\pi(\cdot \mid x) = \pi^\beta(\cdot \mid x)$ for every
  prompt $x$ with $\rho(x) > 0$;
4. if $D(\pi) \le D(\pi^\beta)$, then $V(\pi) \le V(\pi^\beta)$, with equality if and only if
  $\pi(\cdot \mid x) = \pi^\beta(\cdot \mid x)$ for every prompt $x$ with $\rho(x) > 0$.

A prompt of weight $0$ contributes nothing to the averages.

Source: derived here, except that item 2 and its equality case, item 3, are the maximizer property
of R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 4,
equation (4), with its derivation in Appendix A.1 of the supplementary material;
M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General
Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, Appendix A.1
(not read; unverified). -/
theorem averageReward_sub_le_mul_averageDivergence_sub (ρ : PMF X) (r : X × Y → ℝ)
    (πref : X → PMF Y) {β : ℝ} (hβ : 0 < β) (π : X → PMF Y)
    (hπ : ∀ x, 0 < ρ x → (π x).toMeasure ≪ (πref x).toMeasure) :
    let V : (X → PMF Y) → ℝ := fun σ ↦ ∑ x, (ρ x).toReal * ∑ y, (σ x y).toReal * r (x, y)
    let D : (X → PMF Y) → ℝ := fun σ ↦
      ∑ x, (ρ x).toReal * (klDiv (σ x).toMeasure (πref x).toMeasure).toReal
    let πβ : X → PMF Y := optimalPolicy r πref β
    V π - V πβ = β * (D π - D πβ) -
      β * ∑ x, (ρ x).toReal * (klDiv (π x).toMeasure (πβ x).toMeasure).toReal ∧
    V π - V πβ ≤ β * (D π - D πβ) ∧
    (V π - V πβ = β * (D π - D πβ) ↔ ∀ x, 0 < ρ x → π x = πβ x) ∧
    (D π ≤ D πβ → V π ≤ V πβ ∧ (V π = V πβ ↔ ∀ x, 0 < ρ x → π x = πβ x)) := by
  intro V D πβ
  set G : X → ℝ := fun x ↦ (klDiv (π x).toMeasure (πβ x).toMeasure).toReal with hG
  have hG0 : ∀ x, 0 ≤ G x := fun x ↦ ENNReal.toReal_nonneg
  -- The exact identity, prompt by prompt.
  have hid : V π - V πβ = β * (D π - D πβ) - β * ∑ x, (ρ x).toReal * G x := by
    have hterm : ∀ x, (ρ x).toReal * (∑ y, (π x y).toReal * r (x, y) -
        β * (klDiv (π x).toMeasure (πref x).toMeasure).toReal) =
        (ρ x).toReal * (∑ y, (πβ x y).toReal * r (x, y) -
          β * (klDiv (πβ x).toMeasure (πref x).toMeasure).toReal - β * G x) := by
      intro x
      rcases eq_or_ne (ρ x) 0 with h0 | h0
      · simp [h0]
      · rw [prompt_identity r πref hβ x
          (charges_of_absolutelyContinuous (hπ x (pos_iff_ne_zero.2 h0)))]
    have hsum := Finset.sum_congr rfl fun x (_ : x ∈ univ) ↦ hterm x
    simp only [mul_sub, sum_sub_distrib] at hsum
    simp only [V, D]
    simp only [mul_left_comm _ β, ← mul_sum] at hsum
    linarith
  have hsum0 : 0 ≤ ∑ x, (ρ x).toReal * G x :=
    sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hG0 x)
  -- The divergences from the tilted policy vanish exactly where `π` agrees with it.
  have hzero : ∑ x, (ρ x).toReal * G x = 0 ↔ ∀ x, 0 < ρ x → π x = πβ x := by
    rw [sum_eq_zero_iff_of_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hG0 x)]
    constructor
    · intro h x hx
      have hρ : (ρ x).toReal ≠ 0 := (ENNReal.toReal_pos hx.ne' (ρ.apply_ne_top x)).ne'
      have hGx : G x = 0 := (mul_eq_zero.1 (h x (mem_univ x))).resolve_left hρ
      have hac : ∀ y, πβ x y = 0 → π x y = 0 :=
        (charges_optimalPolicy_iff r πref β x (π x)).2 (charges_of_absolutelyContinuous (hπ x hx))
      have htop : klDiv (π x).toMeasure (πβ x).toMeasure ≠ ⊤ :=
        klDiv_ne_top (InformationTheory.toMeasure_absolutelyContinuous hac) Integrable.of_finite
      rcases (ENNReal.toReal_eq_zero_iff _).1 hGx with h0 | h0
      · exact PMF.toMeasure_inj.1 (klDiv_eq_zero_iff.1 h0)
      · exact absurd h0 htop
    · intro h x _
      rcases eq_or_ne (ρ x) 0 with h0 | h0
      · simp [h0]
      · rw [hG]
        simp only
        rw [h x (pos_iff_ne_zero.2 h0), klDiv_self, ENNReal.toReal_zero, mul_zero]
  have hle : V π - V πβ ≤ β * (D π - D πβ) := by
    rw [hid]
    linarith [mul_nonneg hβ.le hsum0]
  have heq : V π - V πβ = β * (D π - D πβ) ↔ ∀ x, 0 < ρ x → π x = πβ x := by
    rw [hid, ← hzero]
    constructor
    · intro h
      have : β * ∑ x, (ρ x).toReal * G x = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hβ.ne'
    · intro h
      rw [h, mul_zero, sub_zero]
  refine ⟨hid, hle, heq, fun hD ↦ ⟨?_, ?_⟩⟩
  · nlinarith
  · constructor
    · intro hV
      refine heq.1 ?_
      have h1 : 0 ≤ β * (D π - D πβ) := by linarith
      have h2 : β * (D π - D πβ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le (by linarith)
      linarith
    · intro h
      have hV : V π = V πβ := by
        simp only [V]
        refine sum_congr rfl fun x _ ↦ ?_
        rcases eq_or_ne (ρ x) 0 with h0 | h0
        · simp [h0]
        · rw [h x (pos_iff_ne_zero.2 h0)]
      exact hV

/-- **For every choice of one positive coefficient per prompt there is one coefficient for all
prompts with the same average divergence and at least the same average reward, and strictly more
when two prompts of positive weight, with rewards that are not constant on the supports of their
references, have different coefficients.**
Let $X$ and $Y$ be finite sets of prompts and answers, $Y$ with a σ-algebra in which every
singleton is measurable, $\rho$ a probability mass function on $X$, which may give some prompts
weight $0$, $r : X \times Y \to \mathbb{R}$ a reward and $\mu$ a reference policy, giving each
prompt $x$ a probability mass function $\mu(\cdot \mid x)$ on $Y$. For a policy $\sigma$ let
$$V(\sigma) = \sum_x \rho(x) \sum_y \sigma(y \mid x)\, r(x, y), \qquad
D(\sigma) = \sum_x \rho(x)\, \mathrm{KL}(\sigma(\cdot \mid x) \,\|\, \mu(\cdot \mid x))$$
be its average reward and its average divergence, where $\mathrm{KL}$ is the Kullback–Leibler
divergence of the laws on $Y$, taken as a real number. For $c > 0$ let $\pi^c$ be the tuned policy
$$\pi^c(y \mid x) = \frac{\mu(y \mid x)\, e^{r(x, y)/c}}
  {\sum_{y'} \mu(y' \mid x)\, e^{r(x, y')/c}},$$
which gives positive probability exactly to the answers of positive reference probability.
Let $b(x) > 0$ be a coefficient for each prompt $x$, and let $\pi$ be the policy tuned prompt by
prompt, $\pi(\cdot \mid x) = \pi^{b(x)}(\cdot \mid x)$. Then there is a $\beta > 0$, between the
smallest and the largest coefficient of the prompts of positive weight, such that:

1. $D(\pi^\beta) = D(\pi)$;
2. $V(\pi) \le V(\pi^\beta)$;
3. $V(\pi) < V(\pi^\beta)$ if there are prompts $x_1$ and $x_2$ of positive weight with
  $b(x_1) \ne b(x_2)$, such that for each of them the reward takes two different values on answers
  of positive reference probability.

Source: derived here. Background: the objective of R. Rafailov, A. Sharma, E. Mitchell,
C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is
Secretly a Reward Model*, NeurIPS 2023, Section 3, equation (3), and of M. Gheshlaghi Azar,
M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical
Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, Section 3.1.2, equation (3)
(not read; unverified). -/
theorem exists_coefficient_averageDivergence_eq (ρ : PMF X) (r : X × Y → ℝ)
    (πref : X → PMF Y) (b : X → ℝ) (hb : ∀ x, 0 < b x) :
    let V : (X → PMF Y) → ℝ := fun σ ↦ ∑ x, (ρ x).toReal * ∑ y, (σ x y).toReal * r (x, y)
    let D : (X → PMF Y) → ℝ := fun σ ↦
      ∑ x, (ρ x).toReal * (klDiv (σ x).toMeasure (πref x).toMeasure).toReal
    let π : X → PMF Y := fun x ↦ optimalPolicy r πref (b x) x
    ∃ β, 0 < β ∧ (∃ x₁ x₂, 0 < ρ x₁ ∧ 0 < ρ x₂ ∧ b x₁ ≤ β ∧ β ≤ b x₂) ∧
      D (optimalPolicy r πref β) = D π ∧ V π ≤ V (optimalPolicy r πref β) ∧
      ((∃ x₁ x₂, 0 < ρ x₁ ∧ 0 < ρ x₂ ∧ b x₁ ≠ b x₂ ∧
          (∃ y y', πref x₁ y ≠ 0 ∧ πref x₁ y' ≠ 0 ∧ r (x₁, y) ≠ r (x₁, y')) ∧
          (∃ y y', πref x₂ y ≠ 0 ∧ πref x₂ y' ≠ 0 ∧ r (x₂, y) ≠ r (x₂, y'))) →
        V π < V (optimalPolicy r πref β)) := by
  intro V D π
  -- The divergence at prompt `x` of the tilted policy with coefficient `c`.
  set k : X → ℝ → ℝ := fun x c ↦
    (klDiv (optimalPolicy r πref c x).toMeasure (πref x).toMeasure).toReal with hk
  have hcont : ∀ x, ContinuousOn (k x) (Set.Ioi 0) := fun x c hc ↦
    (hasDerivAt_expectedReward_klDiv_optimalPolicy r πref x hc).2.1.continuousAt.continuousWithinAt
  have hanti : ∀ x, AntitoneOn (k x) (Set.Ioi 0) := fun x ↦
    (antitoneOn_expectedReward_klDiv_optimalPolicy r πref x).1.2
  -- The prompts of positive weight, and the extreme coefficients among them.
  set S : Finset X := univ.filter fun x ↦ 0 < ρ x with hS
  have hSne : S.Nonempty := by
    obtain ⟨x, hx⟩ : ∃ x, ρ x ≠ 0 := by
      by_contra h
      push Not at h
      have := ρ.tsum_coe
      simp [h] at this
    exact ⟨x, by simp [hS, pos_iff_ne_zero.2 hx]⟩
  obtain ⟨x₁, hx₁S, hx₁⟩ := S.exists_min_image b hSne
  obtain ⟨x₂, hx₂S, hx₂⟩ := S.exists_max_image b hSne
  have hρ₁ : 0 < ρ x₁ := (mem_filter.1 hx₁S).2
  have hρ₂ : 0 < ρ x₂ := (mem_filter.1 hx₂S).2
  have hle12 : b x₁ ≤ b x₂ := hx₁ x₂ hx₂S
  have hsub : Set.Icc (b x₁) (b x₂) ⊆ Set.Ioi 0 := fun c hc ↦ lt_of_lt_of_le (hb x₁) hc.1
  set f : ℝ → ℝ := fun c ↦ ∑ x, (ρ x).toReal * k x c with hf
  have hfD : ∀ c, f c = D (optimalPolicy r πref c) := fun c ↦ rfl
  have hDπ : D π = ∑ x, (ρ x).toReal * k x (b x) := rfl
  have hfcont : ContinuousOn f (Set.Icc (b x₁) (b x₂)) :=
    continuousOn_finsetSum _ fun x _ ↦ continuousOn_const.mul ((hcont x).mono hsub)
  -- The average divergence of `π` lies between those of the extreme coefficients.
  have hbounds : f (b x₂) ≤ D π ∧ D π ≤ f (b x₁) := by
    rw [hDπ]
    constructor <;> refine sum_le_sum fun x _ ↦ ?_ <;>
      rcases eq_or_ne (ρ x) 0 with h0 | h0
    · simp [h0]
    · have hxS : x ∈ S := by simp [hS, pos_iff_ne_zero.2 h0]
      exact mul_le_mul_of_nonneg_left (hanti x (hb x) (hb x₂) (hx₂ x hxS))
        ENNReal.toReal_nonneg
    · simp [h0]
    · have hxS : x ∈ S := by simp [hS, pos_iff_ne_zero.2 h0]
      exact mul_le_mul_of_nonneg_left (hanti x (hb x₁) (hb x) (hx₁ x hxS))
        ENNReal.toReal_nonneg
  obtain ⟨β, hβI, hfβ⟩ := intermediate_value_Icc' hle12 hfcont ⟨hbounds.1, hbounds.2⟩
  have hβ : 0 < β := hsub hβI
  -- Theorem 1 for `π` and the coefficient `β`.
  have hπac : ∀ x, 0 < ρ x → (π x).toMeasure ≪ (πref x).toMeasure := fun x _ ↦
    InformationTheory.toMeasure_absolutelyContinuous fun y hy ↦
      (optimalPolicy_eq_zero_iff r πref (b x) x y).2 hy
  have h1 := averageReward_sub_le_mul_averageDivergence_sub ρ r πref hβ π hπac
  simp only at h1
  have hDeq : D (optimalPolicy r πref β) = D π := by rw [← hfD]; exact hfβ
  obtain ⟨hVle, hVeq⟩ := h1.2.2.2 hDeq.symm.le
  refine ⟨β, hβ, ⟨x₁, x₂, hρ₁, hρ₂, hβI.1, hβI.2⟩, hDeq, hVle, fun hstrict ↦ ?_⟩
  obtain ⟨z₁, z₂, hz₁, hz₂, hne, hr₁, hr₂⟩ := hstrict
  refine lt_of_le_of_ne hVle fun hV ↦ hne ?_
  have hagree := hVeq.1 hV
  -- At a prompt of positive weight with a reward that is not constant on the support, the
  -- tilted policy determines its coefficient.
  have hcoef : ∀ z, 0 < ρ z → (∃ y y', πref z y ≠ 0 ∧ πref z y' ≠ 0 ∧ r (z, y) ≠ r (z, y')) →
      b z = β := by
    intro z hz hr
    have hinj := ((antitoneOn_expectedReward_klDiv_optimalPolicy r πref z).2 hr).2.injOn
    refine hinj (hb z) hβ ?_
    change k z (b z) = k z β
    simp only [hk]
    rw [show optimalPolicy r πref (b z) z = optimalPolicy r πref β z from hagree z hz]
  rw [hcoef z₁ hz₁ hr₁, hcoef z₂ hz₂ hr₂]

end Cslib.MachineLearning.SharedDivergenceBudget
