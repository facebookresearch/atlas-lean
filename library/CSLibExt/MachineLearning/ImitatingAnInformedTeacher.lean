/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.MarkovMixing
import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
import MathlibExt.Probability.FiniteStatisticalDistance
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Imitating a teacher who sees more

A student model learns by imitation from a teacher that sees more than the student: the solution,
the hidden cards, the full state. If the imitation is perfect, how good is the student?

An observation $o$ is seen by both, a hidden value $z$ only by the teacher, and the pair has a joint
law $p$. The teacher takes the action $a$ with probability $T(a \mid o, z)$, the reward is
$r(o, z, a)$, and the student has a policy $\pi(a \mid o)$. Imitation minimizes the mean log-loss
$-\mathbb E \log \pi(a \mid o)$, with $a$ drawn from the teacher.

* `meanTeacher`, `value`, `imitationLoss`: the averaged teacher
  $\bar T(a \mid o) = \mathbb E[T(a \mid o, z) \mid o]$, the mean reward of a policy, and the mean
  log-loss of a student.
* `imitationLoss_meanTeacher_le`: the log-loss is the log-loss of $\bar T$ plus the mean divergence
  of $\bar T$ from the student, so the student that imitates perfectly is $\bar T$: it averages the
  teacher over what it cannot see.
* `value_sub_value_meanTeacher`: the teacher's value minus that of $\bar T$ is the mean over the
  observations of $\sum_a \mathrm{Cov}(T(a \mid o, z), r(o, z, a) \mid o)$, what the teacher gains
  by adapting its action to $z$; it is $0$ when the teacher does not use $z$, and at most the mean
  total variation distance between $T$ and $\bar T$ for rewards in $[0, 1]$.
* `imitation_of_doors_teacher`: an example where the perfect imitator is worse than doing nothing,
  while looking for the answer is the best choice of the student.

**The doors.** One of $k \ge 2$ doors, uniform and hidden from the student, is the right one.
Opening the right door pays $1$, a wrong one $-1$, opening none $0$, and looking costs $c$, with
$0 < c < 1$, and shows the right door, which is then opened: looking is one action with the mean
reward $1 - c$. The teacher knows the door and opens it, with value $1$. The perfect imitator opens
a uniform door, with value $2/k - 1$, negative for $k \ge 3$ and tending to $-1$ as $k$ grows, and
it never looks, since the teacher never does. The best student looks, with value $1 - c$.

**Reading.** Perfect imitation loses exactly what the teacher gains by using what the student
cannot see, and nothing when the teacher does not use it. In the example the teacher knows the
answer and never shows how to look for it, so its imitator never looks, although looking would be
best. Nothing is claimed on sampling errors, on several steps, where the student may learn the
hidden value from the past, or on teachers that explain.

## References

* L. Weihs, U. Jain, I.-J. Liu, J. Salvador, S. Lazebnik, A. Kembhavi and A. Schwing, *Bridging the
  Imitation Gap by Adaptive Insubordination*, NeurIPS 2021 (not read; unverified)
-/

@[expose] public section

open Finset Filter Topology
open MathlibExt.Probability.FiniteProbability (covariance covariance_eq_sub)
open MathlibExt.Probability.MarkovMixing (tvDist)

namespace Cslib.MachineLearning.ImitatingAnInformedTeacher

variable {O Z A : Type*} [Fintype O] [Fintype Z] [Fintype A]

/-- **The averaged teacher.** Let $O$, $Z$ and $A$ be finite sets of observations, hidden values and
actions, and $p(o, z) \ge 0$ weights of the pairs of an observation and a hidden value; the weights
need not have total mass $1$, and $P(o) = \sum_z p(o, z)$ is the weight of the observation $o$. A
teacher sees both and takes the action $a$ with probability $T(a \mid o, z)$; a student sees only
$o$ and takes $a$ with probability $\pi(a \mid o)$. The averaged teacher is
$\bar T(a \mid o) = \sum_z p(o, z)\, T(a \mid o, z) / P(o)$, the mean of the teacher's choice given
the observation, with $u/0 = 0$, so that $\bar T(\cdot \mid o) = 0$ at an observation of weight $0$.

Source: introduced here. Background: L. Weihs, U. Jain, I.-J. Liu, J. Salvador, S. Lazebnik, A.
Kembhavi and A. Schwing, *Bridging the Imitation Gap by Adaptive Insubordination*, NeurIPS 2021 (not
read; unverified). -/
noncomputable def meanTeacher (p : O → Z → ℝ) (T : O → Z → A → ℝ) (o : O) (a : A) : ℝ :=
  (∑ z, p o z * T o z a) / ∑ z, p o z

/-- **The mean reward of a policy.** Let $O$, $Z$ and $A$ be finite sets of observations, hidden
values and actions, $p(o, z) \ge 0$ weights of the pairs of an observation and a hidden value,
$r(o, z, a)$ a real reward and $T(a \mid o, z)$ a policy that may use the hidden value. Its value is
$$V(T) = \sum_{o, z} p(o, z) \sum_a T(a \mid o, z)\, r(o, z, a).$$
A student $\pi(a \mid o)$, which does not see the hidden value, has the value of the policy
$T(a \mid o, z) = \pi(a \mid o)$.

Source: introduced here. Background: L. Weihs, U. Jain, I.-J. Liu, J. Salvador, S. Lazebnik, A.
Kembhavi and A. Schwing, *Bridging the Imitation Gap by Adaptive Insubordination*, NeurIPS 2021 (not
read; unverified). -/
noncomputable def value (p : O → Z → ℝ) (r : O → Z → A → ℝ) (T : O → Z → A → ℝ) : ℝ :=
  ∑ o, ∑ z, p o z * ∑ a, T o z a * r o z a

/-- **The log-loss of imitation.** Let $O$, $Z$ and $A$ be finite sets of observations, hidden
values and actions, $p(o, z) \ge 0$ weights of the pairs of an observation and a hidden value,
$T(a \mid o, z)$ a teacher that sees both and $\pi(a \mid o)$ a student that sees only the
observation. The mean log-loss of the student on the teacher's actions is
$$L(\pi) = -\sum_{o, z} p(o, z) \sum_a T(a \mid o, z) \log \pi(a \mid o),$$
with the natural logarithm. It is used for students that give a positive probability to every action
the teacher takes at an observation of positive weight; for the others the log-loss is infinite.

Source: introduced here. Background: L. Weihs, U. Jain, I.-J. Liu, J. Salvador, S. Lazebnik, A.
Kembhavi and A. Schwing, *Bridging the Imitation Gap by Adaptive Insubordination*, NeurIPS 2021 (not
read; unverified). -/
noncomputable def imitationLoss (p : O → Z → ℝ) (T : O → Z → A → ℝ) (π : O → A → ℝ) : ℝ :=
  ∑ o, ∑ z, p o z * ∑ a, T o z a * -Real.log (π o a)

/-! ### The averaged teacher -/

omit [Fintype O] [Fintype A] in
-- At an observation of probability `0`, every weight vanishes.
private theorem weights_eq_zero {p : O → Z → ℝ} (hp : ∀ o z, 0 ≤ p o z) {o : O}
    (ho : ∑ z, p o z = 0) (z : Z) : p o z = 0 :=
  (sum_eq_zero_iff_of_nonneg fun z _ ↦ hp o z).1 ho z (mem_univ z)

omit [Fintype O] [Fintype A] in
-- The probability of an observation times the averaged teacher is the joint weight of the
-- observation and the action.
private theorem sum_mul_meanTeacher {p : O → Z → ℝ} (hp : ∀ o z, 0 ≤ p o z)
    (T : O → Z → A → ℝ) (o : O) (a : A) :
    (∑ z, p o z) * meanTeacher p T o a = ∑ z, p o z * T o z a := by
  by_cases ho : ∑ z, p o z = 0
  · rw [ho, zero_mul]
    exact (sum_eq_zero fun z _ ↦ by rw [weights_eq_zero hp ho z, zero_mul]).symm
  · rw [meanTeacher, mul_div_cancel₀ _ ho]

omit [Fintype O] in
-- The mean of a function of the action under the joint weights of an observation is the
-- probability of the observation times its mean under the averaged teacher.
private theorem sum_mul_sum_eq {p : O → Z → ℝ} (hp : ∀ o z, 0 ≤ p o z)
    (T : O → Z → A → ℝ) (o : O) (X : A → ℝ) :
    ∑ z, p o z * ∑ a, T o z a * X a = (∑ z, p o z) * ∑ a, meanTeacher p T o a * X a := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_mul, sum_mul_meanTeacher hp T o a]

/-- **Among the students that give a positive probability to every action the teacher takes at an
observation of positive probability, the mean log-loss is least exactly at the averaged teacher
$\bar T(a \mid o) = \mathbb E[T(a \mid o, z) \mid o]$, at every observation of positive probability:
the excess is the mean divergence of $\bar T$ from the student.** Let $O$, $Z$ and $A$ be finite
sets of observations, hidden values and actions, and $p(o, z) \ge 0$ weights of the pairs of an
observation and a hidden value; the weights need not have total mass $1$, and
$P(o) = \sum_z p(o, z)$ is the weight of the observation $o$. A teacher sees both and takes the
action $a$ with probability $T(a \mid o, z)$; a student sees only $o$ and takes $a$ with probability
$\pi(a \mid o)$. The averaged teacher is
$\bar T(a \mid o) = \sum_z p(o, z)\, T(a \mid o, z) / P(o)$, the mean of the teacher's choice given
the observation, with $u/0 = 0$, so that $\bar T(\cdot \mid o) = 0$ at an observation of weight $0$.
Let $T(\cdot \mid o, z)$ be a probability law for every $o$ and $z$, and let
$L(\pi) = -\sum_{o, z} p(o, z) \sum_a T(a \mid o, z) \log \pi(a \mid o)$ be the mean log-loss of a
student, with the natural logarithm. Then:

1. $\bar T(a \mid o) \ge 0$, and $\sum_a \bar T(a \mid o) = 1$ when $P(o) > 0$;
2. let $\pi$ be a student, with a probability law $\pi(\cdot \mid o)$ for every $o$, and with
   $\pi(a \mid o) > 0$ whenever $\sum_z p(o, z)\, T(a \mid o, z) > 0$; then
   $$L(\pi) = L(\bar T) + \sum_o P(o) \sum_a \bar T(a \mid o)
   \log \frac{\bar T(a \mid o)}{\pi(a \mid o)},$$
   with $0 \log 0 = 0$;
3. for such a student, $L(\bar T) \le L(\pi)$;
4. for such a student, $L(\pi) = L(\bar T)$ if and only if
   $\pi(\cdot \mid o) = \bar T(\cdot \mid o)$ for every observation $o$ with $P(o) > 0$.

A student that gives probability $0$ to an action the teacher takes at an observation of positive
probability has an infinite log-loss.

Source: derived here. Background: L. Weihs, U. Jain, I.-J. Liu, J. Salvador, S. Lazebnik, A.
Kembhavi and A. Schwing, *Bridging the Imitation Gap by Adaptive Insubordination*, NeurIPS 2021 (not
read; unverified). -/
theorem imitationLoss_meanTeacher_le {p : O → Z → ℝ} (hp : ∀ o z, 0 ≤ p o z)
    {T : O → Z → A → ℝ} (hT : ∀ o z a, 0 ≤ T o z a) (hT1 : ∀ o z, ∑ a, T o z a = 1) :
    (∀ o a, 0 ≤ meanTeacher p T o a) ∧ (∀ o, 0 < ∑ z, p o z → ∑ a, meanTeacher p T o a = 1) ∧
    ∀ π : O → A → ℝ, (∀ o a, 0 ≤ π o a) → (∀ o, ∑ a, π o a = 1) →
      (∀ o a, 0 < ∑ z, p o z * T o z a → 0 < π o a) →
      imitationLoss p T π = imitationLoss p T (meanTeacher p T) +
        ∑ o, (∑ z, p o z) *
          ∑ a, meanTeacher p T o a * Real.log (meanTeacher p T o a / π o a) ∧
      imitationLoss p T (meanTeacher p T) ≤ imitationLoss p T π ∧
      (imitationLoss p T π = imitationLoss p T (meanTeacher p T) ↔
        ∀ o, 0 < ∑ z, p o z → π o = meanTeacher p T o) := by
  set q : O → ℝ := fun o ↦ ∑ z, p o z with hq
  have hq0 : ∀ o, 0 ≤ q o := fun o ↦ sum_nonneg fun z _ ↦ hp o z
  have hnn : ∀ o a, 0 ≤ meanTeacher p T o a := fun o a ↦
    div_nonneg (sum_nonneg fun z _ ↦ mul_nonneg (hp o z) (hT o z a)) (hq0 o)
  have hsum : ∀ o, 0 < q o → ∑ a, meanTeacher p T o a = 1 := by
    intro o ho
    simp only [meanTeacher, ← sum_div]
    rw [sum_comm]
    simp only [← mul_sum, hT1, mul_one]
    exact div_self ho.ne'
  refine ⟨hnn, hsum, fun π hπ0 hπ1 hπ ↦ ?_⟩
  -- The loss of a student, through the averaged teacher.
  have hloss : ∀ σ : O → A → ℝ, imitationLoss p T σ =
      ∑ o, q o * ∑ a, meanTeacher p T o a * -Real.log (σ o a) := fun σ ↦
    sum_congr rfl fun o _ ↦ sum_mul_sum_eq hp T o _
  -- The divergence at an observation.
  set D : O → ℝ := fun o ↦
    ∑ a, meanTeacher p T o a * Real.log (meanTeacher p T o a / π o a) with hD
  -- Where the averaged teacher is positive, so is the student.
  have hposπ : ∀ o, 0 < q o → ∀ a, 0 < meanTeacher p T o a → 0 < π o a := by
    intro o ho a ha
    refine hπ o a ?_
    rw [← sum_mul_meanTeacher hp T o a]
    exact mul_pos ho ha
  have hgibbs : ∀ o, 0 < q o → 0 ≤ D o ∧ (D o = 0 ↔ ∀ a, meanTeacher p T o a = π o a) := by
    intro o ho
    refine Real.sum_mul_log_div_nonneg_eq_zero_iff _ _ (hnn o) (hπ0 o) (fun a ha ↦ ?_) ?_
    · by_contra hne
      exact (hposπ o ho a (lt_of_le_of_ne (hnn o a) (Ne.symm hne))).ne' ha
    · rw [hsum o ho, hπ1 o]
  have hident : imitationLoss p T π = imitationLoss p T (meanTeacher p T) + ∑ o, q o * D o := by
    rw [hloss, hloss, ← sum_add_distrib]
    refine sum_congr rfl fun o _ ↦ ?_
    rcases (hq0 o).eq_or_lt with ho | ho
    · rw [← ho]
      ring
    · rw [← mul_add, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun a _ ↦ ?_
      rcases (hnn o a).eq_or_lt with ha | ha
      · rw [← ha]
        ring
      · rw [Real.log_div ha.ne' (hposπ o ho a ha).ne']
        ring
  have hterm : ∀ o, 0 ≤ q o * D o := by
    intro o
    rcases (hq0 o).eq_or_lt with ho | ho
    · rw [← ho, zero_mul]
    · exact mul_nonneg ho.le (hgibbs o ho).1
  refine ⟨hident, ?_, ?_⟩
  · rw [hident]
    linarith [sum_nonneg fun o (_ : o ∈ univ) ↦ hterm o]
  · rw [hident, add_eq_left, sum_eq_zero_iff_of_nonneg fun o _ ↦ hterm o]
    constructor
    · intro h o ho
      have h0 : D o = 0 := (mul_eq_zero.1 (h o (mem_univ o))).resolve_left ho.ne'
      funext a
      exact ((hgibbs o ho).2.1 h0 a).symm
    · intro h o _
      rcases (hq0 o).eq_or_lt with ho | ho
      · rw [← ho, zero_mul]
      · rw [(hgibbs o ho).2.2 fun a ↦ by rw [h o ho], mul_zero]

/-- **The value of the teacher minus that of the averaged teacher is the mean over the observations
of $\sum_a \mathrm{Cov}(T(a \mid o, z), r(o, z, a) \mid o)$; it is $0$ when the teacher does not use
$z$, and when the teacher's choices are probability laws and the rewards lie in $[0, 1]$ it is at
most the mean total variation distance between $T(\cdot \mid o, z)$ and $\bar T(\cdot \mid o)$.**
Let $O$, $Z$ and $A$ be finite sets of observations, hidden values and actions, and $p(o, z) \ge 0$
weights of the pairs, of any total mass; let $P(o) = \sum_z p(o, z)$. Let $T(a \mid o, z)$ and
$r(o, z, a)$ be real numbers, the teacher's choices and the rewards, and let
$\bar T(a \mid o) = \sum_z p(o, z)\, T(a \mid o, z) / P(o)$, with $u/0 = 0$. For a policy
$S(a \mid o, z)$ let $V(S) = \sum_{o, z} p(o, z) \sum_a S(a \mid o, z)\, r(o, z, a)$. For an
observation $o$ let $\mathrm{Cov}(X, Y \mid o)$ be the covariance of two functions of $z$ under the
weights $p(o, z)/P(o)$. Then:

1. $V(T) - V(\bar T) = \sum_o P(o) \sum_a \mathrm{Cov}(T(a \mid o, z), r(o, z, a) \mid o)$;
2. if $T(a \mid o, z)$ does not depend on $z$, then $V(\bar T) = V(T)$;
3. if $T(\cdot \mid o, z)$ is a probability law for every $o$ and $z$ and $0 \le r \le 1$, then
   $V(T) - V(\bar T) \le \sum_{o,z} p(o,z)\, \mathrm{TV}(T(\cdot \mid o,z), \bar T(\cdot \mid o))$,
   where $\mathrm{TV}(\mu, \nu) = \frac12 \sum_a |\mu(a) - \nu(a)|$.

At an observation of weight $0$ the weights $p(o, z)/P(o)$ are $0$, and the observation contributes
$0$ to both sides of item 1.

Source: derived here. Background: L. Weihs, U. Jain, I.-J. Liu, J. Salvador, S. Lazebnik, A.
Kembhavi and A. Schwing, *Bridging the Imitation Gap by Adaptive Insubordination*, NeurIPS 2021 (not
read; unverified). -/
theorem value_sub_value_meanTeacher {p : O → Z → ℝ} (hp : ∀ o z, 0 ≤ p o z)
    (T : O → Z → A → ℝ) (r : O → Z → A → ℝ) :
    value p r T - value p r (fun o _ ↦ meanTeacher p T o) =
      ∑ o, (∑ z, p o z) * ∑ a,
        covariance (fun z ↦ p o z / ∑ z', p o z') (fun z ↦ T o z a) (fun z ↦ r o z a) ∧
    ((∀ o z z' a, T o z a = T o z' a) → value p r (fun o _ ↦ meanTeacher p T o) = value p r T) ∧
    ((∀ o z a, 0 ≤ T o z a) → (∀ o z, ∑ a, T o z a = 1) → (∀ o z a, 0 ≤ r o z a ∧ r o z a ≤ 1) →
      value p r T - value p r (fun o _ ↦ meanTeacher p T o) ≤
        ∑ o, ∑ z, p o z * tvDist (T o z) (meanTeacher p T o)) := by
  set q : O → ℝ := fun o ↦ ∑ z, p o z with hq
  have hq0 : ∀ o, 0 ≤ q o := fun o ↦ sum_nonneg fun z _ ↦ hp o z
  -- The gap at an observation, as a sum over the hidden values.
  have hgap : value p r T - value p r (fun o _ ↦ meanTeacher p T o) =
      ∑ o, ∑ z, p o z * ∑ a, (T o z a - meanTeacher p T o a) * r o z a := by
    rw [value, value, ← sum_sub_distrib]
    refine sum_congr rfl fun o _ ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [← mul_sub, ← sum_sub_distrib]
    simp only [sub_mul]
  -- The identity with the conditional covariances.
  have hcov : value p r T - value p r (fun o _ ↦ meanTeacher p T o) =
      ∑ o, q o * ∑ a,
        covariance (fun z ↦ p o z / ∑ z', p o z') (fun z ↦ T o z a) (fun z ↦ r o z a) := by
    rw [hgap]
    refine sum_congr rfl fun o _ ↦ ?_
    rcases (hq0 o).eq_or_lt with ho | ho
    · rw [← ho, zero_mul]
      exact sum_eq_zero fun z _ ↦ by rw [weights_eq_zero hp ho.symm z, zero_mul]
    · have hw : ∑ z, p o z / ∑ z', p o z' = 1 := by rw [← sum_div]; exact div_self ho.ne'
      have hE : ∀ X : Z → ℝ, MathlibExt.Probability.FiniteProbability.expectation
          (fun z ↦ p o z / ∑ z', p o z') X = (∑ z, p o z * X z) / q o := by
        intro X
        simp only [MathlibExt.Probability.FiniteProbability.expectation, div_mul_eq_mul_div,
          ← sum_div, hq]
      rw [mul_sum]
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [covariance_eq_sub hw, hE, hE, hE]
      have hTbar : meanTeacher p T o a = (∑ z, p o z * T o z a) / q o := rfl
      simp only [mul_sub, sub_mul, sum_sub_distrib, hTbar]
      have h2 : ∑ x, p o x * ((∑ z, p o z * T o z a) / q o * r o x a) =
          (∑ z, p o z * T o z a) / q o * ∑ z, p o z * r o z a := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ ↦ by ring
      rw [h2]
      field_simp
  refine ⟨hcov, fun hT ↦ ?_, fun hT0 hT1 hr ↦ ?_⟩
  · -- A teacher that does not use the hidden value: every covariance vanishes.
    have h : value p r T - value p r (fun o _ ↦ meanTeacher p T o) = 0 := by
      rw [hcov]
      refine sum_eq_zero fun o _ ↦ ?_
      rcases (hq0 o).eq_or_lt with ho | ho
      · rw [← ho, zero_mul]
      · have hw : ∑ z, p o z / ∑ z', p o z' = 1 := by rw [← sum_div]; exact div_self ho.ne'
        refine mul_eq_zero_of_right _ (sum_eq_zero fun a _ ↦ ?_)
        obtain ⟨z₀⟩ : Nonempty Z := by
          by_contra hZ
          rw [not_nonempty_iff] at hZ
          have : q o = 0 := by simp only [hq, Finset.univ_eq_empty, sum_empty]
          linarith
        have hconst : (fun z ↦ T o z a) = fun _ ↦ T o z₀ a := funext fun z ↦ hT o z z₀ a
        rw [hconst, covariance_eq_sub hw]
        simp only [MathlibExt.Probability.FiniteProbability.expectation]
        rw [← sum_mul, hw, one_mul, mul_sum, sub_eq_zero]
        exact sum_congr rfl fun z _ ↦ by ring
    linarith
  · -- Rewards in `[0, 1]`: the gap at each hidden value is at most the total variation.
    rw [hgap]
    refine sum_le_sum fun o _ ↦ sum_le_sum fun z _ ↦ ?_
    rcases (hp o z).eq_or_lt with hpz | hpz
    · rw [← hpz, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hp o z)
    have ho : 0 < q o :=
      lt_of_lt_of_le hpz (single_le_sum (fun z _ ↦ hp o z) (mem_univ z))
    have hsumT : ∑ a, meanTeacher p T o a = 1 := by
      simp only [meanTeacher, ← sum_div]
      rw [sum_comm]
      simp only [← mul_sum, hT1, mul_one]
      exact div_self ho.ne'
    have hshift : ∑ a, (T o z a - meanTeacher p T o a) * r o z a =
        (∑ a, T o z a * (r o z a - 1 / 2)) - ∑ a, meanTeacher p T o a * (r o z a - 1 / 2) := by
      rw [← sum_sub_distrib]
      have : ∑ a, (T o z a - meanTeacher p T o a) * (1 / 2 : ℝ) = 0 := by
        rw [← sum_mul, sum_sub_distrib, hT1, hsumT, sub_self, zero_mul]
      rw [← sub_zero (∑ a, (T o z a - meanTeacher p T o a) * r o z a), ← this, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ ↦ ?_
      ring
    have hbound := MathlibExt.Probability.FiniteStatisticalDistance.abs_score_difference_le
      (T o z) (meanTeacher p T o) (fun a ↦ r o z a - 1 / 2) (B := 1 / 2) fun a ↦ by
        rw [abs_le]
        constructor <;> linarith [(hr o z a).1, (hr o z a).2]
    rw [hshift]
    calc _ ≤ |(∑ a, T o z a * (r o z a - 1 / 2)) -
          ∑ a, meanTeacher p T o a * (r o z a - 1 / 2)| := le_abs_self _
      _ ≤ 2 * (1 / 2) * tvDist (T o z) (meanTeacher p T o) := hbound
      _ = tvDist (T o z) (meanTeacher p T o) := by ring

/-- **One of $k \ge 2$ doors, uniform and hidden from the student, is right; a teacher that knows it
has value $1$, its perfect imitator opens a uniform door with value $2/k - 1$, which is negative,
below opening no door, exactly when $k \ge 3$, and tends to $-1$, while looking, with the mean
reward $1 - c$ for $0 < c < 1$, is the only best choice of the student.** There is one observation,
so a student's policy is one probability law on the actions. The hidden value is the right door $z$,
uniform among $k$ doors. The actions are to open one of the doors, to open none, and to look.
Opening door $i$ pays $1$ if $i = z$ and $-1$ otherwise, opening none pays $0$, and looking costs
$c$ and shows the right door, which is then opened: looking is one action with the mean reward
$1 - c$. The teacher opens the right door. Let $\bar T$ be the averaged teacher, the mean of the
teacher's choice over the right door, and for a student $\pi$ let $V(\pi)$ be its mean reward. Then:

1. for every $k \ge 2$, $\bar T$ opens each door with probability $1/k$, and gives probability $0$
   to opening none and to looking;
2. for every $k \ge 2$, the teacher has the value $1$;
3. for every $k \ge 2$, $V(\bar T) = 2/k - 1$;
4. for every $k \ge 2$, $V(\bar T) < 0$ if and only if $k \ge 3$;
5. $V(\bar T)$ tends to $-1$ as $k$ tends to infinity;
6. for every $k \ge 2$, opening none has the value $0$, looking has the value $1 - c$, and every
   student has $V(\pi) \le 1 - c$, with equality if and only if $\pi$ looks with probability $1$.

Source: derived here. Background: L. Weihs, U. Jain, I.-J. Liu, J. Salvador, S. Lazebnik, A.
Kembhavi and A. Schwing, *Bridging the Imitation Gap by Adaptive Insubordination*, NeurIPS 2021 (not
read; unverified). -/
theorem imitation_of_doors_teacher {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    let p : (k : ℕ) → Unit → Fin k → ℝ := fun k _ _ ↦ 1 / k
    let T : (k : ℕ) → Unit → Fin k → Fin k ⊕ Bool → ℝ := fun _ _ z a ↦ if a = .inl z then 1 else 0
    let r : (k : ℕ) → Unit → Fin k → Fin k ⊕ Bool → ℝ := fun _ _ z a ↦
      match a with
      | .inl i => if i = z then 1 else -1
      | .inr false => 0
      | .inr true => 1 - c
    let V : (k : ℕ) → (Unit → Fin k ⊕ Bool → ℝ) → ℝ := fun k π ↦ value (p k) (r k) fun o _ ↦ π o
    (∀ k, 2 ≤ k → (∀ i, meanTeacher (p k) (T k) () (.inl i) = 1 / k) ∧
      ∀ b, meanTeacher (p k) (T k) () (.inr b) = 0) ∧
    (∀ k, 2 ≤ k → value (p k) (r k) (T k) = 1) ∧
    (∀ k, 2 ≤ k → V k (meanTeacher (p k) (T k)) = 2 / k - 1) ∧
    (∀ k, 2 ≤ k → (V k (meanTeacher (p k) (T k)) < 0 ↔ 3 ≤ k)) ∧
    Tendsto (fun k ↦ V k (meanTeacher (p k) (T k))) atTop (𝓝 (-1)) ∧
    (∀ k, 2 ≤ k → V k (fun _ a ↦ if a = .inr false then 1 else 0) = 0 ∧
      V k (fun _ a ↦ if a = .inr true then 1 else 0) = 1 - c ∧
      ∀ π : Unit → Fin k ⊕ Bool → ℝ, (∀ a, 0 ≤ π () a) → ∑ a, π () a = 1 →
        V k π ≤ 1 - c ∧ (V k π = 1 - c ↔ π () (.inr true) = 1)) := by
  intro p T r V
  -- The prior sums to `1`.
  have hp1 : ∀ k, 1 ≤ k → ∑ _z : Fin k, (1 / k : ℝ) = 1 := by
    intro k hk
    have : (k : ℝ) ≠ 0 := by positivity
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  -- The mean reward of opening a door, when the right door is uniform.
  have hdoor : ∀ k, 1 ≤ k → ∀ i : Fin k,
      ∑ z : Fin k, (1 / k : ℝ) * (if i = z then 1 else -1) = 2 / k - 1 := by
    intro k hk i
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have h : ∀ z : Fin k, (if i = z then (1 : ℝ) else -1) = 2 * (if i = z then 1 else 0) - 1 := by
      intro z
      split_ifs <;> ring
    simp only [h, mul_sub, mul_one, sum_sub_distrib]
    rw [← mul_sum, hp1 k hk]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    field_simp
  -- The value of a student.
  have hV : ∀ k, 1 ≤ k → ∀ π : Unit → Fin k ⊕ Bool → ℝ,
      V k π = (2 / k - 1) * ∑ i, π () (.inl i) + (1 - c) * π () (.inr true) := by
    intro k hk π
    simp only [V, value, Fintype.sum_unique, PUnit.default_eq_unit]
    simp only [mul_sum]
    rw [sum_comm]
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, r]
    have h1 : ∀ i : Fin k, ∑ z : Fin k, p k () z * (π () (.inl i) * (if i = z then 1 else -1)) =
        π () (.inl i) * (2 / k - 1) := by
      intro i
      rw [← hdoor k hk i, mul_sum]
      exact sum_congr rfl fun z _ ↦ by simp only [p]; ring
    have h2 : ∑ z : Fin k, p k () z * (π () (.inr true) * (1 - c)) =
        π () (.inr true) * (1 - c) := by
      rw [← sum_mul, show ∑ z : Fin k, p k () z = 1 from hp1 k hk, one_mul]
    simp only [h1, h2, mul_zero, sum_const_zero, add_zero]
    rw [sum_congr rfl fun i _ ↦ mul_comm (2 / (k : ℝ) - 1) (π () (.inl i))]
    ring
  -- The averaged teacher.
  have hmean : ∀ k, 1 ≤ k → (∀ i, meanTeacher (p k) (T k) () (.inl i) = 1 / k) ∧
      ∀ b, meanTeacher (p k) (T k) () (.inr b) = 0 := by
    intro k hk
    refine ⟨fun i ↦ ?_, fun b ↦ ?_⟩
    · simp only [meanTeacher, p, T, Sum.inl.injEq, mul_ite, mul_one, mul_zero, sum_ite_eq,
        mem_univ, ↓reduceIte]
      rw [show ∑ z : Fin k, (1 / k : ℝ) = 1 from hp1 k hk, div_one]
    · simp [meanTeacher, p, T]
  have hVmean : ∀ k, 1 ≤ k → V k (meanTeacher (p k) (T k)) = 2 / k - 1 := by
    intro k hk
    rw [hV k hk, (hmean k hk).2 true]
    simp only [(hmean k hk).1, mul_zero, add_zero]
    rw [show ∑ i : Fin k, (1 / k : ℝ) = 1 from hp1 k hk, mul_one]
  refine ⟨fun k hk ↦ hmean k (by omega), fun k hk ↦ ?_, fun k hk ↦ hVmean k (by omega),
    fun k hk ↦ ?_, ?_, fun k hk ↦ ?_⟩
  · simp only [value, Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_bool, T, r, p,
      Sum.inl.injEq, reduceCtorEq, ↓reduceIte, ite_mul, one_mul, zero_mul, add_zero]
    have h : ∀ z : Fin k, (∑ i : Fin k, if i = z then (if i = z then (1 : ℝ) else -1) else 0) = 1 :=
      fun z ↦ by simp
    simp only [h, mul_one]
    exact hp1 k (by omega)
  · rw [hVmean k (by omega)]
    have hk0 : (0 : ℝ) < k := by positivity
    rw [sub_neg, div_lt_one hk0]
    constructor
    · intro h
      exact_mod_cast (show (2 : ℝ) < k from h)
    · intro h
      exact_mod_cast (show 2 < k by omega)
  · have h := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).sub_const 1
    rw [zero_sub] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact (hVmean k hk).symm
  · have hk1 : 1 ≤ k := by omega
    refine ⟨?_, ?_, fun π hπ0 hπ1 ↦ ?_⟩
    · rw [hV k hk1]
      simp
    · rw [hV k hk1]
      simp
    · rw [hV k hk1]
      have hk0 : (0 : ℝ) < k := by positivity
      have hneg : 2 / k - 1 ≤ (0 : ℝ) := by
        rw [sub_nonpos, div_le_one hk0]
        exact_mod_cast hk
      set S := ∑ i, π () (.inl i) with hS
      have hS0 : 0 ≤ S := sum_nonneg fun i _ ↦ hπ0 _
      have htot : S + (π () (.inr true) + π () (.inr false)) = 1 := by
        rw [← hπ1, Fintype.sum_sum_type, Fintype.sum_bool]
      have hl1 : π () (.inr true) ≤ 1 := by linarith [hπ0 (.inr false)]
      have hc : 0 < 1 - c := by linarith
      refine ⟨by nlinarith [hπ0 (.inr true)], ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
      · have : 1 ≤ π () (.inr true) := by nlinarith [hπ0 (.inr true)]
        linarith
      · have hS' : S = 0 := by linarith [hπ0 (.inr false)]
        rw [hS', h]
        ring

end Cslib.MachineLearning.ImitatingAnInformedTeacher
