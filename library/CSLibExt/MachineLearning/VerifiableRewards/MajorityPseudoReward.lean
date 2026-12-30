/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.SoftmaxBanditGradients
public import MathlibExt.Probability.Concentration.PluralityVote
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rewards from a majority vote of the policy: agreement with the true reward and the gradient

A softmax policy $\pi = \mathrm{softmax}(z)$ on a finite set of answers is trained without a
checker. One answer $a$ is right, and the true reward of an answer $y$ is $1[y = a]$; instead, $y$
gets the pseudo-reward $1[y = m]$ for a label $m$ drawn from a law $\ell$ independently of the
scored answer, for instance the strict plurality winner of other answers of the policy. The expected
pseudo-reward is $\sum_m \ell(m) \pi(m)$, the softmax bandit objective with the label law as reward,
whose exact gradient in the logits, with the label law $\ell$ held fixed, is the softmax bandit
gradient $\pi(y)(\ell(y) - \sum_m \ell(m) \pi(m))$. This is the gradient of the statements below:
when the label is computed from other answers of the same policy, the dependence of its law on $z$
is not differentiated.

* `pseudoRewardAgreement`, `pseudoRewardAgreement_eq`: for weights $p$ of the scored answer with
  $\sum_y p(y) = 1$ and weights $\ell$ of the label, the weighted sum
  $\sum_y \sum_m p(y) \ell(m) 1[(y = m) \Leftrightarrow (y = a)]$, for laws $p$ and $\ell$ the
  probability that the pseudo-reward equals the true reward, is
  $\ell(a) + \sum_{b \ne a} \ell(b)(1 - p(a) - p(b))$.
* `gradient_pseudoReward`: for the softmax policy and weights $\ell$ of the label, the softmax
  bandit objective with reward $\ell$ is $\sum_m \ell(m) \pi(m)$, for a law $\ell$ the expected
  pseudo-reward, and its gradient on the logit of the right answer is
  $\pi(a)(\ell(a)(1 - \pi(a)) - \sum_{b \ne a} \ell(b) \pi(b))$, negative if and only if
  $\ell(a)(1 - \pi(a)) < \sum_{b \ne a} \ell(b) \pi(b)$.
* `tendsto_plurality_pseudoReward`: for a wrong answer $b$ strictly more likely than every other
  answer under $\pi$, independent answers of the policy, and labels equal to $b$ whenever $b$ is the
  strict plurality winner of the first $n$ of them (any rule otherwise), as $n \to \infty$ the label
  is $b$ with probability tending to $1$ and $a$ with probability tending to $0$, the gradient on
  the logit of the right answer tends to $-\pi(a) \pi(b)$, and the probability that the
  pseudo-reward equals the true reward tends to $1 - \pi(a) - \pi(b)$.

**Reading.** When a wrong answer $b$ is strictly the most likely answer of the policy and the label
is $b$ whenever $b$ is the strict plurality winner of $n$ independent answers of the policy, as
$n \to \infty$ the pseudo-reward agrees with the true reward with probability tending to
$1 - \pi(a) - \pi(b)$, while the gradient on the logit of the right answer, with the label law held
fixed, tends to $-\pi(a) \pi(b)$. For $\pi = 1/10$ on the right answer, $3/20$ on one wrong answer
and $1/20$ on each of fifteen others, the limits are $3/4$ and $-3/200$, while with the true reward
the gradient is $9/100$ (tests).

## References

* Y. Zuo et al., *TTRL: Test-Time Reinforcement Learning*, preprint, 2025.
* X. Wang et al., *Self-Consistency Improves Chain of Thought Reasoning in Language Models*,
  International Conference on Learning Representations (ICLR), 2023.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology Real
open Cslib.MachineLearning.SoftmaxBandit (gradient objective)
open MathlibExt.Probability.PluralityVote (IsPluralityWinner)

namespace Cslib.MachineLearning.VerifiableRewards

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The agreement of the pseudo-reward with the true reward.** For weights $p$ of the scored
answer, weights $\ell$ of the label and the right answer $a$, the sum
$\sum_y \sum_m p(y) \ell(m) 1[(y = m) \Leftrightarrow (y = a)]$: for laws $p$ and $\ell$, the
probability that the pseudo-reward $1[y = m]$ equals the true reward $1[y = a]$ when the scored
answer $y$ and the label $m$ are drawn independently.

Source: introduced here, as notation. -/
noncomputable def pseudoRewardAgreement (p ℓ : Y → ℝ) (a : Y) : ℝ :=
  ∑ y, ∑ m, p y * ℓ m * if (y = m ↔ y = a) then 1 else 0

/-- **For a law of the scored answer and a label drawn independently, the pseudo-reward equals the
true reward with probability $\ell(a) + \sum_{b \ne a} \ell(b)(1 - p(a) - p(b))$.** For a finite set
of answers, weights $p$ with $\sum_y p(y) = 1$, any weights $\ell$ and an answer $a$, the agreement
$\sum_y \sum_m p(y) \ell(m) 1[(y = m) \Leftrightarrow (y = a)]$ is
$\ell(a) + \sum_{b \ne a} \ell(b)(1 - p(a) - p(b))$.

Source: in substance, that a wrong label still gives the right reward to the answers that are
neither the label nor the right answer is observed by Y. Zuo et al., *TTRL: Test-Time Reinforcement
Learning*, preprint, 2025. Derived here: the formula. -/
theorem pseudoRewardAgreement_eq (p ℓ : Y → ℝ) (hp : ∑ y, p y = 1) (a : Y) :
    pseudoRewardAgreement p ℓ a =
      ℓ a + ∑ b ∈ univ.erase a, ℓ b * (1 - p a - p b) := by
  unfold pseudoRewardAgreement
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (mem_univ a)]
  congr 1
  · simp only [iff_self, ite_true, mul_one]
    rw [← Finset.sum_mul, hp, one_mul]
  · refine Finset.sum_congr rfl fun c hc => ?_
    have hca : c ≠ a := ne_of_mem_erase hc
    have hind : ∀ y, (if (y = c ↔ y = a) then (1 : ℝ) else 0) =
        1 - (if y = a then 1 else 0) - (if y = c then 1 else 0) := by
      intro y
      by_cases h1 : y = a
      · subst h1; simp [Ne.symm hca]
      · by_cases h2 : y = c
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp only [hind, mul_sub, mul_one, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', mem_univ, ite_true]
    rw [← Finset.sum_mul, hp]
    ring

/-- **For a softmax policy and a label drawn independently of the scored answer, the gradient of the
expected pseudo-reward on the logit of the right answer, with the label law held fixed, is negative
if and only if $\ell(a)(1 - \pi(a)) < \sum_{b \ne a} \ell(b) \pi(b)$.** For a nonempty finite set of
answers, logits $z$ with softmax policy $\pi$, weights $\ell$ of the label and an answer $a$: the
softmax bandit objective with reward $\ell$ and no entropy term is $\sum_m \ell(m) \pi(m)$, for a
law $\ell$ the expected pseudo-reward; its gradient on the logit of $a$ is
$\pi(a)(\ell(a)(1 - \pi(a)) - \sum_{b \ne a} \ell(b) \pi(b))$; and this gradient is negative if and
only if $\ell(a)(1 - \pi(a)) < \sum_{b \ne a} \ell(b) \pi(b)$.

Source: derived here, with its proof. Rewards from the majority vote of the answers of the policy
are those of Y. Zuo et al., *TTRL: Test-Time Reinforcement Learning*, preprint, 2025. -/
theorem gradient_pseudoReward [Nonempty Y] (ℓ z : Y → ℝ) (a : Y) :
    objective 0 ℓ z = ∑ m, ℓ m * softmax z m ∧
    gradient 0 ℓ z a =
        softmax z a * (ℓ a * (1 - softmax z a) - ∑ b ∈ univ.erase a, ℓ b * softmax z b) ∧
      (gradient 0 ℓ z a < 0 ↔ ℓ a * (1 - softmax z a) < ∑ b ∈ univ.erase a, ℓ b * softmax z b) := by
  have hobj : objective 0 ℓ z = softmax z a * ℓ a + ∑ b ∈ univ.erase a, ℓ b * softmax z b := by
    simp only [objective, Cslib.MachineLearning.SoftmaxBandit.regularizedValue, zero_mul, sub_zero]
    rw [← Finset.add_sum_erase _ _ (mem_univ a)]
    congr 1
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hg : gradient 0 ℓ z a =
      softmax z a * (ℓ a * (1 - softmax z a) - ∑ b ∈ univ.erase a, ℓ b * softmax z b) := by
    simp only [Cslib.MachineLearning.SoftmaxBandit.gradient, zero_mul, sub_zero, hobj]
    ring
  refine ⟨?_, hg, ?_⟩
  · simp only [objective, Cslib.MachineLearning.SoftmaxBandit.regularizedValue, zero_mul, sub_zero]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [hg]
  have hpos := softmax_pos z a
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : 0 ≤ softmax z a * (ℓ a * (1 - softmax z a) - ∑ b ∈ univ.erase a, ℓ b * softmax z b) :=
      mul_nonneg hpos.le (by linarith)
    linarith
  · intro h
    exact mul_neg_of_pos_of_neg hpos (by linarith)

/-- **When a wrong answer $b$ is strictly the most likely answer of a softmax policy and the label
is $b$ whenever $b$ is the strict plurality winner of $n$ independent answers of the policy, as
$n \to \infty$ the gradient on the logit of the right answer with the label law held fixed tends to
$-\pi(a) \pi(b)$ and the agreement to $1 - \pi(a) - \pi(b)$.** For a finite set of answers, logits
$z$ with softmax policy $\pi$, answers $a \ne b$ with $\pi(y) < \pi(b)$ for every $y \ne b$,
independent answers $X_0, X_1, \dots$ of law $\pi$ on a probability space, and labels $L_n$ of the
first $n$ answers equal to $b$ whenever $b$ is their strict plurality winner (with any rule
otherwise), let $\ell_n$ be the law of $L_n$. Then, as $n \to \infty$, $\ell_n(b) \to 1$,
$\ell_n(a) \to 0$, the gradient of the expected pseudo-reward on the logit of $a$ with $\ell_n$ held
fixed tends to $-\pi(a) \pi(b)$, and the agreement of the pseudo-reward with the true reward tends
to $1 - \pi(a) - \pi(b)$.

Source: derived here, with its proof. The strict plurality of the answers of the policy is the label
of Y. Zuo et al., *TTRL: Test-Time Reinforcement Learning*, preprint, 2025, after the majority vote
of X. Wang et al., *Self-Consistency Improves Chain of Thought Reasoning in Language Models*,
International Conference on Learning Representations (ICLR), 2023. -/
theorem tendsto_plurality_pseudoReward [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z : Y → ℝ} {a b : Y} (hab : a ≠ b) (hb : ∀ y, y ≠ b → softmax z y < softmax z b)
    {ν : Measure Y} (hν : ∀ y, ν.real {y} = softmax z y) {X : ℕ → Ω → Y}
    (hX : ∀ k, HasLaw (X k) ν μ) (hind : iIndepFun X μ) {L : (n : ℕ) → (Fin n → Y) → Y}
    (hL : ∀ n x, IsPluralityWinner x b → L n x = b) :
    Tendsto (fun n => μ.real {ω | L n (fun k => X k ω) = b}) atTop (𝓝 1) ∧
    Tendsto (fun n => μ.real {ω | L n (fun k => X k ω) = a}) atTop (𝓝 0) ∧
    Tendsto (fun n => gradient 0 (fun y => μ.real {ω | L n (fun k => X k ω) = y}) z a) atTop
      (𝓝 (-(softmax z a * softmax z b))) ∧
    Tendsto (fun n => pseudoRewardAgreement (softmax z)
      (fun y => μ.real {ω | L n (fun k => X k ω) = y}) a) atTop
      (𝓝 (1 - softmax z a - softmax z b)) := by
  have : Nonempty Y := ⟨a⟩
  -- the probability that `b` is not the strict plurality winner of `n` votes
  set e : ℕ → ℝ := fun n => μ.real {ω | ¬ IsPluralityWinner (fun k : Fin n => X k ω) b} with he
  have hbound : ∀ n, e n ≤ ∑ y ∈ univ.erase b, exp (-(n * (ν.real {b} - ν.real {y}) ^ 2 / 2)) :=
    fun n => MathlibExt.Probability.PluralityVote.measureReal_not_isPluralityWinner_le
      (X := fun k : Fin n => X k) (fun k => hX k) (hind.precomp Fin.val_injective)
      fun y hy => by rw [hν, hν]; exact (hb y hy).le
  have hlim0 : Tendsto (fun n : ℕ =>
      ∑ y ∈ univ.erase b, exp (-(n * (ν.real {b} - ν.real {y}) ^ 2 / 2))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ y ∈ univ.erase b, (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun y hy => ?_
    have hc : 0 < (ν.real {b} - ν.real {y}) ^ 2 / 2 := by
      rw [hν, hν]
      have := hb y (ne_of_mem_erase hy)
      positivity
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * ((ν.real {b} - ν.real {y}) ^ 2 / 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hc
    have h2 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply]
    ring_nf
  have he0 : Tendsto e atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
      (fun n => measureReal_nonneg) hbound
  -- the label law
  set ℓ : ℕ → Y → ℝ := fun n y => μ.real {ω | L n (fun k => X k ω) = y} with hℓ
  have hlb : ∀ n, 1 - e n ≤ ℓ n b := by
    intro n
    have hsub : {ω | IsPluralityWinner (fun k : Fin n => X k ω) b} ⊆
        {ω | L n (fun k => X k ω) = b} := fun ω hω => hL n _ hω
    have hun : (Set.univ : Set Ω) = {ω | IsPluralityWinner (fun k : Fin n => X k ω) b} ∪
        {ω | ¬ IsPluralityWinner (fun k : Fin n => X k ω) b} := by
      ext ω; simp [em]
    have h1 : (1 : ℝ) ≤ μ.real {ω | IsPluralityWinner (fun k : Fin n => X k ω) b} + e n := by
      rw [← probReal_univ (μ := μ), hun]
      exact measureReal_union_le _ _
    have h2 := measureReal_mono (μ := μ) hsub (measure_ne_top _ _)
    simp only [hℓ]
    linarith
  have hub : ∀ n y, y ≠ b → ℓ n y ≤ e n := by
    intro n y hy
    refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
    intro hw
    exact hy ((hω : L n _ = y).symm.trans (hL n _ hw))
  have hℓb : Tendsto (fun n => ℓ n b) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => 1 - e n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub he0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds hlb
      fun n => measureReal_le_one
  have hℓy : ∀ y, y ≠ b → Tendsto (fun n => ℓ n y) atTop (𝓝 0) := fun y hy =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he0
      (fun n => measureReal_nonneg) fun n => hub n y hy
  have hℓall : ∀ y, Tendsto (fun n => ℓ n y) atTop (𝓝 (if y = b then 1 else 0)) := by
    intro y
    by_cases hy : y = b
    · subst hy; simpa using hℓb
    · simpa [hy] using hℓy y hy
  have hbmem : b ∈ univ.erase a := mem_erase.2 ⟨Ne.symm hab, mem_univ b⟩
  refine ⟨hℓb, hℓy a hab, ?_, ?_⟩
  · change Tendsto (fun n => gradient 0 (ℓ n) z a) _ _
    have hg : ∀ n, gradient 0 (ℓ n) z a = softmax z a *
        (ℓ n a * (1 - softmax z a) - ∑ c ∈ univ.erase a, ℓ n c * softmax z c) :=
      fun n => (gradient_pseudoReward (ℓ n) z a).2.1
    simp only [hg]
    have hsum : Tendsto (fun n => ∑ c ∈ univ.erase a, ℓ n c * softmax z c) atTop
        (𝓝 (∑ c ∈ univ.erase a, (if c = b then 1 else 0) * softmax z c)) :=
      tendsto_finsetSum _ fun c _ => (hℓall c).mul_const _
    rw [show ∑ c ∈ univ.erase a, (if c = b then (1 : ℝ) else 0) * softmax z c = softmax z b by
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' _ _ _, ite_eq_left hbmem]] at hsum
    have h := (((hℓy a hab).mul_const (1 - softmax z a)).sub hsum).const_mul (softmax z a)
    convert h using 2
    ring
  · change Tendsto (fun n => pseudoRewardAgreement (softmax z) (ℓ n) a) _ _
    have hg : ∀ n, pseudoRewardAgreement (softmax z) (ℓ n) a =
        ℓ n a + ∑ c ∈ univ.erase a, ℓ n c * (1 - softmax z a - softmax z c) :=
      fun n => pseudoRewardAgreement_eq (softmax z) (ℓ n) (sum_softmax z) a
    simp only [hg]
    have hsum : Tendsto (fun n => ∑ c ∈ univ.erase a, ℓ n c * (1 - softmax z a - softmax z c))
        atTop (𝓝 (∑ c ∈ univ.erase a, (if c = b then 1 else 0) *
          (1 - softmax z a - softmax z c))) :=
      tendsto_finsetSum _ fun c _ => (hℓall c).mul_const _
    rw [show ∑ c ∈ univ.erase a, (if c = b then (1 : ℝ) else 0) *
        (1 - softmax z a - softmax z c) = 1 - softmax z a - softmax z b by
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' _ _ _, ite_eq_left hbmem]] at hsum
    convert (hℓy a hab).add hsum using 2
    ring

end Cslib.MachineLearning.VerifiableRewards
