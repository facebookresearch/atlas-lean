/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.FiniteEntropy
public import MathlibExt.InformationTheory.Pinsker
public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.Statistics.MisspecifiedMLE
public import CSLibExt.MachineLearning.Variational.MeanField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Likelihood and decisions

A model of the world is fitted by maximum likelihood and then used to choose an action. If no model
of the class is right, is the most likely model the right one to use? The setting is one decision:
finitely many actions and outcomes, the truth $P(x \mid a)$, values $V(x)$ of the outcomes, and
models $M(x \mid a)$; the action chosen with a model maximizes its value under the model, and its
loss is the largest value under the truth minus its value under the truth. The criterion of maximum
likelihood is the population criterion $\sum_a \mu(a) D_a$, with weights $\mu$ on the actions and
the Kullback–Leibler divergences $D_a$ of the model from the truth; no sample is drawn.

* With any real numbers, the loss of the action chosen with a model is at most twice its largest
  error $\max_a |\sum_x (M - P)(x \mid a) V(x)|$ on the values: only the error on the values counts.
* For probability laws, with $M(x \mid a) = 0$ only where $P(x \mid a) = 0$, which makes the
  divergences finite, and for values in $[0, 1]$, the error on the value of each action is at most
  $\sqrt{D_a/2}$, so the loss is at most $2 \max_a \sqrt{D_a/2}$: the likelihood controls the
  decision only up to a square root.
* In an example with two actions, an outcome made of a detail and a success, and
  $0 < \delta \le 1/4$, the most likely of two models, which is also their Kullback–Leibler
  projection, gets the detail right but exchanges the success probabilities, and chooses the worst
  action, with the loss $2\delta$; the other model gets the detail wrong but has exact values and
  chooses the best action. This holds for all weights $\mu \ge 0$ summing to $1$.

The criterion of the most likely model in the example is at most $8\delta^2/(1 - 2\delta)$, so the
bound of the second result for it is at most $4\delta/\sqrt{1 - 2\delta}$, while its loss is
$2\delta$: as $\delta \to 0$ the two have the same order, so the order of the square root in the
second result cannot be improved (not formalized). The class of models does not contain the truth:
in a class that contains it, the criterion is smallest at the truth, where every divergence is $0$,
and only there when every action has a positive weight; then the problem disappears (not
formalized). Only one decision is treated, with the population criterion and no sampling.

## Main results

* `decision_loss_le_value_error`: the loss and the error on the values.
* `decision_loss_le_sqrt_kl`: the loss and the divergences.
* `likely_model_worst_action`: the example.

## Implementation notes

Laws are real functions `A → X → ℝ`; the value of an action is the finite expectation `expectation`
of `MathlibExt.Probability.FiniteProbability`, the divergence is `kl` of
`CSLibExt.MachineLearning.Variational.MeanField`, `valueError` is the largest error on the values,
`criterion` the criterion of maximum likelihood and `expectedLogLik` the expected log-likelihood.
For the Kullback–Leibler projection, `jointLaw` is the joint law of an action and its outcome as a
measure, and the projection is `IsKLProjectionOn` of
`MathlibExt.Probability.Statistics.MisspecifiedMLE`. The example is `truth`, `swappedModel` and
`coinModel`, with `successProb`, `bern` and `success`.

* The loss of the chosen action $b$ against $a$ is the error at $a$, plus the difference of the
  values of $a$ and $b$ under the model, which is not positive, plus the error at $b$.
* For values in $[0, 1]$, the error on the value is $\sum_x (M - P)(V - 1/2)$, at most half the
  $L^1$ distance of the laws, and Pinsker's inequality bounds that distance by $\sqrt{2 D_a}$.
* In the example the divergences are computed directly; the divergence of the joint laws, finite, is
  the criterion, and $2\delta \log((1 + 2\delta)/(1 - 2\delta)) \le (\log 3)/2 < \log 2$.

## References

* A.-m. Farahmand, A. Barreto and D. Nikovski, *Value-Aware Loss Function for Model-based
  Reinforcement Learning*, International Conference on Artificial Intelligence and Statistics
  (AISTATS) 2017 (not read; unverified)
* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Section 2.3 (not read;
  unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.LikelihoodAndDecisions

open Finset Real MathlibExt.Probability.FiniteProbability Cslib.MachineLearning.Variational

variable {A X : Type*} [Fintype A] [Fintype X]

/-! ### Laws, values and divergences -/

-- The error of the model `M` on the values: the largest `|∑ x, (M - P)(x | a) V(x)|`.
@[nolint docBlame]
noncomputable def valueError [Nonempty A] (P M : A → X → ℝ) (V : X → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun a => |expectation (M a) V - expectation (P a) V|

-- The population criterion of maximum likelihood with the weights `μ` on the actions.
@[nolint docBlame]
noncomputable def criterion (μ : A → ℝ) (P M : A → X → ℝ) : ℝ :=
  ∑ a, μ a * kl (P a) (M a)

-- The expected log-likelihood of the model `M` when the actions have the weights `μ` and the
-- outcomes the laws `P`.
@[nolint docBlame]
noncomputable def expectedLogLik (μ : A → ℝ) (P M : A → X → ℝ) : ℝ :=
  ∑ a, μ a * ∑ x, P a x * log (M a x)

/-! ### What the decision needs -/

/-- **Choosing with a model costs at most twice its largest error on the values of the actions.**
Let $A$ be a finite nonempty set of actions and $X$ a finite set of outcomes. For each action $a$,
let $P(x \mid a)$ and $M(x \mid a)$ be real numbers, the laws of the outcomes under the truth and
under a model, and let $V(x)$ be real values of the outcomes. The value of the action $a$ under the
truth is $\sum_x P(x \mid a) V(x)$, and under the model $\sum_x M(x \mid a) V(x)$; an action $b$
chosen with the model maximizes the value under the model, with ties broken in any way. Let
$\varepsilon = \max_a |\sum_x (M(x \mid a) - P(x \mid a)) V(x)|$ be the largest error of the model
on the values. Then, for every action $a$, the value of $a$ under the truth exceeds that of $b$ by
at most $2\varepsilon$: the loss of the chosen action is at most $2\varepsilon$. No condition on the
numbers is needed.

Source: derived here. Background: A.-m. Farahmand, A. Barreto and D. Nikovski, *Value-Aware Loss
Function for Model-based Reinforcement Learning*, International Conference on Artificial
Intelligence and Statistics (AISTATS) 2017 (not read; unverified). -/
theorem decision_loss_le_value_error [Nonempty A] (P M : A → X → ℝ) (V : X → ℝ) {b : A}
    (hb : ∀ a, expectation (M a) V ≤ expectation (M b) V) (a : A) :
    expectation (P a) V - expectation (P b) V ≤ 2 * valueError P M V := by
  have ha : |expectation (M a) V - expectation (P a) V| ≤ valueError P M V :=
    le_sup' (fun c => |expectation (M c) V - expectation (P c) V|) (mem_univ a)
  have hb' : |expectation (M b) V - expectation (P b) V| ≤ valueError P M V :=
    le_sup' (fun c => |expectation (M c) V - expectation (P c) V|) (mem_univ b)
  rw [abs_le] at ha hb'
  linarith [hb a]

/-! ### What the likelihood controls -/

-- For values in `[0, 1]`, the difference of the means under two laws is at most half their
-- `L¹` distance.
omit [Fintype A] in
private theorem abs_sum_sub_mul_le {p q V : X → ℝ} (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1)
    (hV : ∀ x, 0 ≤ V x ∧ V x ≤ 1) :
    |∑ x, q x * V x - ∑ x, p x * V x| ≤ (∑ x, |p x - q x|) / 2 := by
  have h : ∑ x, q x * V x - ∑ x, p x * V x = ∑ x, (q x - p x) * (V x - 1 / 2) := by
    have e : ∀ x, (q x - p x) * (V x - 1 / 2) = q x * V x - p x * V x - (q x / 2 - p x / 2) :=
      fun x => by ring
    simp only [e, sum_sub_distrib, ← sum_div, hp1, hq1]
    ring
  rw [h, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul, abs_sub_comm (q x)]
  have hV' : |V x - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith [(hV x).1, (hV x).2]
  calc |p x - q x| * |V x - 1 / 2| ≤ |p x - q x| * (1 / 2) :=
        mul_le_mul_of_nonneg_left hV' (abs_nonneg _)
    _ = |p x - q x| / 2 := by ring

omit [Fintype A] in
-- Under the support condition, the divergence is the sum of `p log (p / q)` of Pinsker's
-- inequality.
private theorem kl_eq_sum_mul_log_div {p q : X → ℝ} (hsupp : ∀ x, q x = 0 → p x = 0) :
    kl p q = ∑ x, p x * log (p x / q x) := by
  refine sum_congr rfl fun x _ => ?_
  by_cases hp : p x = 0
  · rw [hp, zero_mul, zero_mul]
  · have hq : q x ≠ 0 := fun h => hp (hsupp x h)
    rw [log_div hp hq]

/-- **For values in $[0, 1]$, the cost of choosing with a model is at most twice the largest square
root of half the divergence of the model from the truth.** Let $A$ be a finite nonempty set of
actions and $X$ a finite set of outcomes. For each action $a$, let $P(x \mid a)$ and $M(x \mid a)$
be real numbers, the laws of the outcomes under the truth and under a model, and let $V(x)$ be real
values of the outcomes. The value of the action $a$ under the truth is $\sum_x P(x \mid a) V(x)$,
and under the model $\sum_x M(x \mid a) V(x)$; an action $b$ chosen with the model maximizes the
value under the model, with ties broken in any way. Suppose that $P(\cdot \mid a)$ and
$M(\cdot \mid a)$ are probability laws for every action $a$, that $M(x \mid a) = 0$ implies
$P(x \mid a) = 0$, which makes the divergences finite, and that $0 \le V \le 1$. Let
$D_a = \sum_x P(x \mid a) (\log P(x \mid a) - \log M(x \mid a))$ be the Kullback–Leibler divergence
of the model from the truth after the action $a$. Then:

1. for every action $a$, $|\sum_x (M(x \mid a) - P(x \mid a)) V(x)| \le \sqrt{D_a / 2}$;
2. for every action $b$ chosen with the model and every action $a$, the value of $a$ under the truth
   exceeds that of $b$ by at most $2 \max_c \sqrt{D_c / 2}$.

Source: derived here, except item 1, which is Pinsker's inequality applied to a function with values
in $[0, 1]$: Tsybakov, Introduction to Nonparametric Estimation (2009), Section 2.3 (not read;
unverified). Background: A.-m. Farahmand, A. Barreto and D. Nikovski, *Value-Aware Loss Function for
Model-based Reinforcement Learning*, International Conference on Artificial Intelligence and
Statistics (AISTATS) 2017 (not read; unverified). -/
theorem decision_loss_le_sqrt_kl [Nonempty A] {P M : A → X → ℝ} {V : X → ℝ}
    (hP : ∀ a x, 0 ≤ P a x) (hP1 : ∀ a, ∑ x, P a x = 1) (hM : ∀ a x, 0 ≤ M a x)
    (hM1 : ∀ a, ∑ x, M a x = 1) (hsupp : ∀ a x, M a x = 0 → P a x = 0)
    (hV : ∀ x, 0 ≤ V x ∧ V x ≤ 1) :
    (∀ a, |expectation (M a) V - expectation (P a) V| ≤ √(kl (P a) (M a) / 2)) ∧
    ∀ b, (∀ a, expectation (M a) V ≤ expectation (M b) V) → ∀ a,
      expectation (P a) V - expectation (P b) V ≤
        2 * univ.sup' univ_nonempty fun c => √(kl (P c) (M c) / 2) := by
  have hone : ∀ a, |expectation (M a) V - expectation (P a) V| ≤ √(kl (P a) (M a) / 2) := by
    intro a
    have hpin := MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_support
      (P a) (M a) (hP a) (hM a) (hP1 a) (hM1 a) (hsupp a)
    have hL : 0 ≤ ∑ x, |P a x - M a x| := sum_nonneg fun x _ => abs_nonneg _
    have hsq : ∑ x, |P a x - M a x| ≤ √(2 * kl (P a) (M a)) := by
      rw [kl_eq_sum_mul_log_div (hsupp a)]
      exact Real.le_sqrt_of_sq_le hpin
    have h2 : √(2 * kl (P a) (M a)) / 2 = √(kl (P a) (M a) / 2) := by
      rw [show 2 * kl (P a) (M a) = 4 * (kl (P a) (M a) / 2) by ring, Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      ring
    calc |expectation (M a) V - expectation (P a) V| ≤ (∑ x, |P a x - M a x|) / 2 :=
          abs_sum_sub_mul_le (hP1 a) (hM1 a) hV
      _ ≤ √(2 * kl (P a) (M a)) / 2 := by linarith
      _ = √(kl (P a) (M a) / 2) := h2
  refine ⟨hone, fun b hb a => ?_⟩
  refine (decision_loss_le_value_error P M V hb a).trans ?_
  refine mul_le_mul_of_nonneg_left (sup'_le _ _ fun c _ => ?_) (by norm_num)
  exact (hone c).trans (le_sup' (fun c => √(kl (P c) (M c) / 2)) (mem_univ c))

/-! ### The joint law of an action and an outcome -/

section Joint

open MeasureTheory InformationTheory
open scoped ENNReal

variable [MeasurableSpace A] [MeasurableSpace X]

-- The joint law of an action drawn with the weights `μ` and an outcome drawn from `p(· | a)`, as a
-- measure on the pairs: the mass `μ(a) p(x | a)` at each pair `(a, x)`.
@[nolint docBlame]
noncomputable def jointLaw (μ : A → ℝ) (p : A → X → ℝ) : Measure (A × X) :=
  Measure.sum fun z => ENNReal.ofReal (μ z.1 * p z.1 z.2) • Measure.dirac z

private theorem jointLaw_apply (μ : A → ℝ) (p : A → X → ℝ) {s : Set (A × X)}
    (hs : MeasurableSet s) :
    jointLaw μ p s = ∑ z, ENNReal.ofReal (μ z.1 * p z.1 z.2) * s.indicator 1 z := by
  rw [jointLaw, Measure.sum_apply _ hs, tsum_fintype]
  refine sum_congr rfl fun z _ => ?_
  rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]

private theorem jointLaw_univ (μ : A → ℝ) (p : A → X → ℝ) :
    jointLaw μ p Set.univ = ∑ z : A × X, ENNReal.ofReal (μ z.1 * p z.1 z.2) := by
  rw [jointLaw_apply _ _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]

omit [Fintype A] [Fintype X] in
private instance [Finite A] [Finite X] (μ : A → ℝ) (p : A → X → ℝ) :
    IsFiniteMeasure (jointLaw μ p) := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite X
  exact ⟨by rw [jointLaw_univ]; exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top⟩

variable [MeasurableSingletonClass (A × X)]

omit [Fintype A] [Fintype X] in
private theorem jointLaw_singleton (μ : A → ℝ) (p : A → X → ℝ) (z : A × X) :
    jointLaw μ p {z} = ENNReal.ofReal (μ z.1 * p z.1 z.2) := by
  rw [jointLaw, Measure.sum_apply _ (measurableSet_singleton z), tsum_eq_single z]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton z)]
  · intro w hw
    simp [Measure.dirac_apply' _ (measurableSet_singleton z), hw]

omit [MeasurableSingletonClass (A × X)] in
-- With laws on the outcomes and weights summing to `1`, the joint law has the mass `1`.
private theorem jointLaw_univ_eq_one {μ : A → ℝ} {p : A → X → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    (hμ1 : ∑ a, μ a = 1) (hp : ∀ a x, 0 ≤ p a x) (hp1 : ∀ a, ∑ x, p a x = 1) :
    jointLaw μ p Set.univ = 1 := by
  rw [jointLaw_univ, ← ENNReal.ofReal_sum_of_nonneg fun z _ => mul_nonneg (hμ _) (hp _ _),
    Fintype.sum_prod_type]
  simp_rw [← mul_sum, hp1, mul_one, hμ1, ENNReal.ofReal_one]

-- The divergence of the joint laws, which is finite, is the criterion of maximum likelihood.
private theorem klDiv_jointLaw {μ : A → ℝ} {P M : A → X → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    (hμ1 : ∑ a, μ a = 1) (hP : ∀ a x, 0 ≤ P a x) (hP1 : ∀ a, ∑ x, P a x = 1)
    (hM : ∀ a x, 0 ≤ M a x) (hM1 : ∀ a, ∑ x, M a x = 1)
    (hsupp : ∀ a x, M a x = 0 → P a x = 0) :
    klDiv (jointLaw μ P) (jointLaw μ M) ≠ ∞ ∧
      (klDiv (jointLaw μ P) (jointLaw μ M)).toReal = criterion μ P M := by
  -- absolute continuity, from the singletons
  have hac : jointLaw μ P ≪ jointLaw μ M := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [jointLaw_apply _ _ hs] at h0 ⊢
    rw [sum_eq_zero_iff] at h0 ⊢
    intro z _
    have hz := h0 z (mem_univ z)
    by_cases hzs : z ∈ s
    · simp only [Set.indicator_of_mem hzs, Pi.one_apply, mul_one, ENNReal.ofReal_eq_zero] at hz ⊢
      have hM0 : μ z.1 * M z.1 z.2 = 0 := le_antisymm hz (mul_nonneg (hμ _) (hM _ _))
      rcases mul_eq_zero.mp hM0 with h | h
      · rw [h, zero_mul]
      · rw [hsupp _ _ h, mul_zero]
    · simp [Set.indicator_of_notMem hzs]
  have hne : klDiv (jointLaw μ P) (jointLaw μ M) ≠ ∞ := klDiv_ne_top hac Integrable.of_finite
  refine ⟨hne, ?_⟩
  rw [toReal_klDiv_eq_sum hac (by rw [jointLaw_univ_eq_one hμ hμ1 hP hP1,
    jointLaw_univ_eq_one hμ hμ1 hM hM1]), Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  simp only [measureReal_def, jointLaw_singleton,
    ENNReal.toReal_ofReal (mul_nonneg (hμ _) (hP _ _)),
    ENNReal.toReal_ofReal (mul_nonneg (hμ _) (hM _ _))]
  rw [kl_eq_sum_mul_log_div (hsupp a), mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rcases (hμ a).lt_or_eq with hpos | h0
  · rw [mul_div_mul_left _ _ hpos.ne']
    ring
  · rw [← h0]
    simp

end Joint

/-! ### The most likely model can choose the worst action -/

-- The probability of the outcome `b` of a coin that gives `true` with probability `q`.
@[nolint docBlame]
def bern (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q

-- The success probability of the action `a`: `1/2 + δ` for `true` and `1/2 - δ` for `false`.
@[nolint docBlame]
noncomputable def successProb (δ : ℝ) (a : Bool) : ℝ := if a then 1 / 2 + δ else 1 / 2 - δ

-- The truth: the outcome is a pair (detail, success); the detail is always `true` and the success
-- has the probability of the action.
@[nolint docBlame]
noncomputable def truth (δ : ℝ) (a : Bool) (x : Bool × Bool) : ℝ :=
  (if x.1 then 1 else 0) * bern (successProb δ a) x.2

-- The first model: right on the detail, with the success probabilities of the two actions
-- exchanged.
@[nolint docBlame]
noncomputable def swappedModel (δ : ℝ) (a : Bool) (x : Bool × Bool) : ℝ :=
  (if x.1 then 1 else 0) * bern (successProb δ (!a)) x.2

-- The second model: the success probabilities are right, and the detail is a fair coin.
@[nolint docBlame]
noncomputable def coinModel (δ : ℝ) (a : Bool) (x : Bool × Bool) : ℝ :=
  1 / 2 * bern (successProb δ a) x.2

-- The value of an outcome: `1` for a success, `0` otherwise.
@[nolint docBlame]
def success (x : Bool × Bool) : ℝ := if x.2 then 1 else 0

section Example

variable {δ : ℝ}

private theorem kl_swapped (a : Bool) :
    kl (truth δ a) (swappedModel δ a) = 2 * δ * (log (1 / 2 + δ) - log (1 / 2 - δ)) := by
  cases a <;> simp [kl, truth, swappedModel, bern, successProb, Fintype.sum_prod_type] <;> ring_nf

private theorem kl_coin (hδ : δ < 1 / 2) (hδ' : -(1 / 2) < δ) (a : Bool) :
    kl (truth δ a) (coinModel δ a) = log 2 := by
  have hterm : ∀ x : Bool × Bool, truth δ a x * (log (truth δ a x) - log (coinModel δ a x)) =
      (if x.1 then bern (successProb δ a) x.2 else 0) * log 2 := by
    rintro ⟨d, b⟩
    cases d
    · simp [truth]
    · have hb : 0 < bern (successProb δ a) b := by
        cases a <;> cases b <;> simp [bern, successProb] <;> linarith
      simp only [truth, coinModel, ite_true, one_mul]
      rw [show (1 / 2 : ℝ) * bern (successProb δ a) b = bern (successProb δ a) b / 2 by ring,
        log_div hb.ne' (by norm_num)]
      ring
  rw [kl, sum_congr rfl fun x _ => hterm x, ← sum_mul, Fintype.sum_prod_type]
  simp [bern]

private theorem value_truth (a : Bool) : expectation (truth δ a) success = successProb δ a := by
  simp [expectation, truth, success, bern, Fintype.sum_prod_type]

private theorem value_swapped (a : Bool) :
    expectation (swappedModel δ a) success = successProb δ (!a) := by
  simp [expectation, swappedModel, success, bern, Fintype.sum_prod_type]

private theorem value_coin (a : Bool) : expectation (coinModel δ a) success = successProb δ a := by
  simp [expectation, coinModel, success, bern, Fintype.sum_prod_type]

end Example

open MeasureTheory InformationTheory MathlibExt.Probability.Statistics.MisspecifiedMLE in
/-- **The most likely of two models can choose the worst action, while the other model has exact
values.** There are two actions, $1$ and $0$, and an outcome is a pair (detail, success) of two
bits; the value of an outcome is $1$ for a success and $0$ otherwise. Let $0 < \delta \le 1/4$.
Under the truth, the detail is always $1$, and the success has the probability $1/2 + \delta$ after
the action $1$ and $1/2 - \delta$ after the action $0$, independently of the detail. The first model
is right on the detail and exchanges the two success probabilities. The second model has the right
success probabilities and makes the detail a fair coin, independent of the success. Let $\mu \ge 0$
be weights on the actions with $\mu(1) + \mu(0) = 1$. The criterion of maximum likelihood of a model
is $\sum_a \mu(a) D_a$, where $D_a = \sum_x P(x \mid a)(\log P(x \mid a) - \log M(x \mid a))$ is the
Kullback–Leibler divergence of the model from the truth after the action $a$, and its expected
log-likelihood is $\sum_a \mu(a) \sum_x P(x \mid a) \log M(x \mid a)$. Then:

1. the criterion of the first model is $2\delta \log((1 + 2\delta)/(1 - 2\delta))$;
2. the criterion of the second model is $\log 2$;
3. the expected log-likelihood of the first model is larger than that of the second: the first model
   is the most likely;
4. the joint law of an action drawn with the weights $\mu$ and its outcome under the truth is
   strictly closer, in Kullback–Leibler divergence, to the joint law of the first model than to that
   of the second: the first model is the Kullback–Leibler projection of the truth onto the two
   models;
5. every action that maximizes the success probability under the first model is the action $0$;
6. under the truth, the action $1$ has a success probability larger by $2\delta$ than the action
   $0$, so the action $0$ is the worst one and its loss is $2\delta$;
7. the second model has exact values: its largest error on the values of the actions is $0$;
8. every action that maximizes the success probability under the second model is the action $1$, the
   best one;
9. the criterion of the first model is at most $8\delta^2/(1 - 2\delta)$.

Source: derived here. Background: A.-m. Farahmand, A. Barreto and D. Nikovski, *Value-Aware Loss
Function for Model-based Reinforcement Learning*, International Conference on Artificial
Intelligence and Statistics (AISTATS) 2017 (not read; unverified). -/
theorem likely_model_worst_action {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) {μ : Bool → ℝ}
    (hμ : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a, μ a = 1) :
    criterion μ (truth δ) (swappedModel δ) = 2 * δ * log ((1 + 2 * δ) / (1 - 2 * δ)) ∧
    criterion μ (truth δ) (coinModel δ) = log 2 ∧
    expectedLogLik μ (truth δ) (coinModel δ) < expectedLogLik μ (truth δ) (swappedModel δ) ∧
    IsKLProjectionOn Set.univ (jointLaw μ (truth δ))
      (fun θ => jointLaw μ (if θ then swappedModel δ else coinModel δ)) true ∧
    (∀ b, (∀ a, expectation (swappedModel δ a) success ≤ expectation (swappedModel δ b) success) →
      b = false) ∧
    expectation (truth δ true) success - expectation (truth δ false) success = 2 * δ ∧
    valueError (truth δ) (coinModel δ) success = 0 ∧
    (∀ b, (∀ a, expectation (coinModel δ a) success ≤ expectation (coinModel δ b) success) →
      b = true) ∧
    criterion μ (truth δ) (swappedModel δ) ≤ 8 * δ ^ 2 / (1 - 2 * δ) := by
  have h1 : (0 : ℝ) < 1 / 2 + δ := by linarith
  have h2 : (0 : ℝ) < 1 / 2 - δ := by linarith
  set L := log (1 / 2 + δ) - log (1 / 2 - δ) with hL
  have hLdiv : L = log ((1 + 2 * δ) / (1 - 2 * δ)) := by
    rw [hL, ← log_div h1.ne' h2.ne']
    congr 1
    field_simp
  -- the two criteria
  have hc1 : criterion μ (truth δ) (swappedModel δ) = 2 * δ * L := by
    simp only [criterion, kl_swapped, ← sum_mul, hμ1, one_mul, hL]
  have hc2 : criterion μ (truth δ) (coinModel δ) = log 2 := by
    simp only [criterion, kl_coin (δ := δ) (by linarith) (by linarith), ← sum_mul, hμ1, one_mul]
  -- the first criterion is smaller
  have hratio : (1 + 2 * δ) / (1 - 2 * δ) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hratio1 : 1 ≤ (1 + 2 * δ) / (1 - 2 * δ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hL0 : 0 ≤ L := by rw [hLdiv]; exact log_nonneg hratio1
  have hL3 : L ≤ log 3 := by rw [hLdiv]; exact log_le_log (by linarith) hratio
  have hlog : log 3 < 2 * log 2 := by
    rw [← log_rpow (by norm_num)]
    exact log_lt_log (by norm_num) (by norm_num)
  have hlt : 2 * δ * L < log 2 := by nlinarith
  -- the expected log-likelihood is the entropy term minus the criterion
  have hlik : ∀ M : Bool → Bool × Bool → ℝ, expectedLogLik μ (truth δ) M =
      ∑ a, μ a * ∑ x, truth δ a x * log (truth δ a x) - criterion μ (truth δ) M := by
    intro M
    simp only [expectedLogLik, criterion, kl, ← sum_sub_distrib, ← mul_sub]
    refine sum_congr rfl fun a _ => ?_
    congr 1
    refine sum_congr rfl fun x _ => ?_
    ring
  -- the laws
  have hT : ∀ a x, 0 ≤ truth δ a x := by
    intro a x
    cases a <;> rcases x with ⟨_ | _, _ | _⟩ <;>
      simp [truth, bern, successProb] <;> linarith
  have hS : ∀ a x, 0 ≤ swappedModel δ a x := by
    intro a x
    cases a <;> rcases x with ⟨_ | _, _ | _⟩ <;>
      simp [swappedModel, bern, successProb] <;> linarith
  have hC : ∀ a x, 0 ≤ coinModel δ a x := by
    intro a x
    cases a <;> rcases x with ⟨_ | _, _ | _⟩ <;>
      simp [coinModel, bern, successProb] <;> linarith
  have hT1 : ∀ a, ∑ x, truth δ a x = 1 := by
    intro a
    cases a <;> simp [truth, bern, Fintype.sum_prod_type]
  have hS1 : ∀ a, ∑ x, swappedModel δ a x = 1 := by
    intro a
    cases a <;> simp [swappedModel, bern, Fintype.sum_prod_type]
  have hC1 : ∀ a, ∑ x, coinModel δ a x = 1 := by
    intro a
    cases a <;> simp [coinModel, bern, Fintype.sum_prod_type]
  have hSsupp : ∀ a x, swappedModel δ a x = 0 → truth δ a x = 0 := by
    intro a x hx
    cases a <;> rcases x with ⟨_ | _, _ | _⟩ <;>
      simp [swappedModel, truth, bern, successProb] at hx ⊢ <;> linarith
  have hCsupp : ∀ a x, coinModel δ a x = 0 → truth δ a x = 0 := by
    intro a x hx
    cases a <;> rcases x with ⟨_ | _, _ | _⟩ <;>
      simp [coinModel, bern, successProb] at hx <;> linarith
  refine ⟨by rw [hc1, hLdiv], hc2, ?_, ⟨Set.mem_univ _, fun θ _ hθ => ?_⟩, fun b hb => ?_, ?_, ?_,
    fun b hb => ?_, ?_⟩
  · rw [hlik, hlik, hc1, hc2]
    linarith
  · -- the Kullback–Leibler projection
    have hθ' : θ = false := by simpa using hθ
    subst hθ'
    obtain ⟨hne1, he1⟩ := klDiv_jointLaw hμ hμ1 hT hT1 hS hS1 hSsupp
    obtain ⟨hne2, he2⟩ := klDiv_jointLaw hμ hμ1 hT hT1 hC hC1 hCsupp
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.toReal_lt_toReal hne1 hne2, he1, he2, hc1, hc2]
    exact hlt
  · -- the first model chooses the worst action
    have h := hb false
    rw [value_swapped, value_swapped] at h
    cases b
    · rfl
    · simp [successProb] at h
      linarith
  · rw [value_truth, value_truth]
    simp [successProb]
    ring
  · -- the second model has exact values
    refine le_antisymm (sup'_le _ _ fun a _ => ?_) ?_
    · rw [value_coin, value_truth, sub_self, abs_zero]
    · exact (abs_nonneg _).trans (le_sup' (fun a => |expectation (coinModel δ a) success -
        expectation (truth δ a) success|) (mem_univ true))
  · have h := hb true
    rw [value_coin, value_coin] at h
    cases b
    · simp [successProb] at h
      linarith
    · rfl
  · -- the criterion of the first model is of the order of `δ²`
    rw [hc1]
    have hlog1 : L ≤ (1 + 2 * δ) / (1 - 2 * δ) - 1 := by
      rw [hLdiv]
      exact log_le_sub_one_of_pos (by linarith)
    have he : (1 + 2 * δ) / (1 - 2 * δ) - 1 = 4 * δ / (1 - 2 * δ) := by
      rw [div_sub_one (by linarith)]
      congr 1
      ring
    rw [he] at hlog1
    calc 2 * δ * L ≤ 2 * δ * (4 * δ / (1 - 2 * δ)) :=
          mul_le_mul_of_nonneg_left hlog1 (by linarith)
      _ = 8 * δ ^ 2 / (1 - 2 * δ) := by ring

end Cslib.MachineLearning.LikelihoodAndDecisions
