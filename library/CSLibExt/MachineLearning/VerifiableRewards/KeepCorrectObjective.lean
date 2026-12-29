/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.PassAtKGradient
public import CSLibExt.MachineLearning.VerifiableRewards.RejectionSamplingAndBaseline
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Basic
import MathlibExt.Combinatorics.SetFamily.KahnKalai.Numerics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-!
# Fine-tuning on one's own correct answers: the objective

A model draws $K$ answers to a question, a checker keeps the correct ones, and one gradient step
raises the average log-probability of the kept answers, with no step if none is correct. What does
this update optimize on average?

With $p$ the probability of a correct answer, the mean update is the gradient of $F_K(p) =
\sum_{j=1}^{K} \mathrm{pass@}j(p)/j$, where $\mathrm{pass@}j(p) = 1 - (1 - p)^j$. For $K = 1$ this
is $p$, whose gradient is the mean of the policy gradient with the $0/1$ reward and no baseline. As
$K$ grows, $F_K(p) - H_K$ tends to $\log p$, with $H_K$ the harmonic number. The gradient is $w_K(p)
\nabla p$, with a weight $w_K(p) = \sum_{j<K} (1 - p)^j$ between $(1 - 1/e)\min(K, 1/p)$ and
$\min(K, 1/p)$.

The module `RejectionSamplingAndBaseline` has the probability $1 - (1 - p)^K$ that at least one of
the $K$ answers is correct, and the mean $\nabla p / p$ of the update given that event. Here: one
objective $F_K$ for every $K$, its two ends, the bounds on the weights, and the mean over several
questions.

**Setting.** Answers form a finite set $Y$; a policy is a family $\theta \mapsto \pi_\theta(\cdot
\mid x)$ of probability mass functions on $Y$ for every question $x$, indexed by a real Hilbert
space, positive and differentiable at the parameter $\theta$; the checker $r(x, \cdot)$ takes the
values $0$ and $1$. The $K$ answers are independent, the expectation is the finite sum over $Y^K$,
and the update is the average score $\nabla_\theta \log \pi_\theta(y_i \mid x)$ of the correct
answers, $0$ if there is none.

* The objective $F_K$.
* The mean update is $\nabla F_K(p) = w_K(p) \nabla p$, for one question and for a weighted sum over
  finitely many questions.
* $F_1(p) = p$, $F_K(p) - H_K = -\sum_{j=1}^{K} (1 - p)^j/j \to \log p$ and $w_K(p) \to 1/p$ for $0
  < p \le 1$.
* $(1 - 1/e)\min(K, 1/p) \le w_K(p) \le \min(K, 1/p)$ for $0 < p \le 1$, and the same bounds for
  $1 - (1 - p)^K$ with $\min(1, Kp)$ for $0 \le p \le 1$.

**Example.** Two questions with $p = 1/2$ and $p = 1/100$ both have weight $1$ for $K = 1$. For $K =
64$ the first has weight at most $2$ and the second at least $40$ (see the tests).

## References

* E. Zelikman, Y. Wu, J. Mu and N. D. Goodman, *STaR: Bootstrapping reasoning with reasoning*,
  NeurIPS 2022.
* H. Dong et al., *RAFT: Reward ranked finetuning for generative foundation model alignment*,
  Transactions on Machine Learning Research 2023.
* M. Chen et al., *Evaluating large language models trained on code*, arXiv:2107.03374, 2021.
* D. Davis and B. Recht, *What is the objective of reasoning with reinforcement learning?*, arXiv
  preprint, 2025.
-/

@[expose] public section

open Finset Filter Topology InnerProductSpace

open scoped Gradient

namespace Cslib.MachineLearning.VerifiableRewards.KeepCorrect

open Cslib.MachineLearning.VerifiableRewards
open Cslib.MachineLearning.RejectionSamplingAndBaseline

/-- **The objective of fine-tuning on one's own correct answers.** For an integer $K \ge 0$ and a
real number $q$, let

$$F_K(q) = \sum_{j=1}^{K} \frac{\mathrm{pass@}j(q)}{j} = \sum_{j=1}^{K} \frac{1 - (1 - q)^j}{j},$$

with $F_0 = 0$. For $q \in [0, 1]$, the probability of a correct answer, $\mathrm{pass@}j(q)$ is the
probability that at least one of $j$ independent answers is correct; for other reals $F_K(q)$ is
only the number above.

Source: introduced here as notation; pass@$j$ is that of M. Chen et al., *Evaluating large language
models trained on code*, arXiv:2107.03374, 2021. -/
noncomputable def keepCorrectObjective (K : ℕ) (q : ℝ) : ℝ :=
  ∑ j ∈ range K, passAtK (j + 1) q / (j + 1)

/-! ### The objective as a function of the success probability -/

/-- **The objective is the success probability for one answer, and the logarithm of the success
probability up to the harmonic number for many answers.** Let $H_K = \sum_{j=1}^{K} 1/j$ be the
harmonic number ($H_0 = 0$). Then

1. $F_1(q) = q$ for every real $q$;
2. $F_K(q) - H_K = -\sum_{j=1}^{K} (1 - q)^j / j$ for every $K \ge 0$ and every real $q$;
3. for $0 < q \le 1$, $F_K(q) - H_K \to \log q$ as $K \to \infty$;
4. for $0 < q \le 1$, $\sum_{j=0}^{K-1} (1 - q)^j \to 1/q$ as $K \to \infty$.

So $\log q$ is a limit after subtracting $H_K$, a constant that does not depend on $q$ and does not
change the gradient. Item 4 is the limit of the weight $w_K(q) = \sum_{j=0}^{K-1} (1 - q)^j$ of the
gradient of the success probability. At $q = 1$, item 2 gives $F_K(1) = H_K$ and the limit is $\log
1 = 0$; at $q = 0$, item 2 gives $F_K(0) = 0$, and items 3 and 4 do not apply.

Source: derived here, with its proof, from the series $-\log(1 - t) = \sum_{j \ge 1} t^j / j$ for
$|t| < 1$ and the geometric series. -/
theorem keepCorrectObjective_limits :
    (∀ q, keepCorrectObjective 1 q = q) ∧
    (∀ K q, keepCorrectObjective K q - harmonic K =
      -∑ j ∈ range K, (1 - q) ^ (j + 1) / (j + 1)) ∧
    (∀ q : ℝ, 0 < q → q ≤ 1 →
      Tendsto (fun K ↦ keepCorrectObjective K q - harmonic K) atTop (𝓝 (Real.log q))) ∧
    (∀ q : ℝ, 0 < q → q ≤ 1 →
      Tendsto (fun K ↦ ∑ j ∈ range K, (1 - q) ^ j) atTop (𝓝 q⁻¹)) := by
  have hdiff : ∀ K q, keepCorrectObjective K q - harmonic K =
      -∑ j ∈ range K, (1 - q) ^ (j + 1) / (j + 1) := by
    intro K q
    have hH : ((harmonic K : ℚ) : ℝ) = ∑ j ∈ range K, (1 : ℝ) / (j + 1) := by
      rw [harmonic, Rat.cast_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      push_cast
      ring
    rw [hH, keepCorrectObjective, ← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    unfold passAtK
    ring
  refine ⟨fun q ↦ by simp [keepCorrectObjective, passAtK], hdiff, fun q hq0 hq1 ↦ ?_,
    fun q hq0 hq1 ↦ ?_⟩
  · have habs : |1 - q| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have h := (Real.hasSum_pow_div_log_of_abs_lt_one habs).tendsto_sum_nat
    rw [show 1 - (1 - q) = q by ring] at h
    have h2 := h.neg
    rw [neg_neg] at h2
    refine h2.congr fun K ↦ ?_
    rw [hdiff]
  · have h := (hasSum_geometric_of_lt_one (r := 1 - q) (by linarith)
      (by linarith)).tendsto_sum_nat
    rwa [show 1 - (1 - q) = q by ring] at h

/-- **The weight of a question lies between $(1 - 1/e)\min(K, 1/q)$ and $\min(K, 1/q)$.** Let $K \ge
0$ and $0 \le q \le 1$. Then

1. $(1 - 1/e) \min(1, Kq) \le 1 - (1 - q)^K \le \min(1, Kq)$;
2. if $q > 0$, the weight $w_K(q) = \sum_{j=0}^{K-1} (1 - q)^j$ satisfies $(1 - 1/e) \min(K, 1/q)
   \le w_K(q) \le \min(K, 1/q)$.

For $K = 0$ all these numbers are $0$, and for $q = 1$ and $K \ge 1$ the bounds on the weight are
$1 - 1/e$ and $1$. The weight is $\min(K, 1/q)$ up to a factor between $1 - 1/e$ and $1$.

Source: derived here, with its proof, from Bernoulli's inequality, $(1 - q)^K \le e^{-Kq}$ and the
convexity of the exponential. -/
theorem weight_bounds (K : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (1 - Real.exp (-1)) * min 1 (K * q) ≤ passAtK K q ∧ passAtK K q ≤ min 1 (K * q) ∧
    (0 < q → (1 - Real.exp (-1)) * min (K : ℝ) q⁻¹ ≤ ∑ j ∈ range K, (1 - q) ^ j ∧
      ∑ j ∈ range K, (1 - q) ^ j ≤ min (K : ℝ) q⁻¹) := by
  have hgeom : passAtK K q = q * ∑ j ∈ range K, (1 - q) ^ j := by
    rw [passAtK, ← mul_neg_geom_sum, sub_sub_cancel]
  have hpow0 : 0 ≤ (1 - q) ^ K := pow_nonneg (by linarith) K
  -- the upper bound
  have hup : passAtK K q ≤ min 1 (K * q) := by
    refine le_min (by unfold passAtK; linarith) ?_
    exact KahnKalai.one_sub_one_sub_pow_le (by linarith) K
  -- the lower bound
  have hexp : (1 - q) ^ K ≤ Real.exp (-(K * q)) := by
    calc (1 - q) ^ K ≤ Real.exp (-q) ^ K :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg q) K
      _ = Real.exp (-(K * q)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hlow : (1 - Real.exp (-1)) * min 1 (K * q) ≤ passAtK K q := by
    have ht : 0 ≤ (K : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq0
    have hkey : (1 - Real.exp (-1)) * min 1 (K * q) ≤ 1 - Real.exp (-(K * q)) := by
      rcases le_total 1 ((K : ℝ) * q) with h | h
      · rw [min_eq_left h]
        have := Real.exp_le_exp.mpr (show -((K : ℝ) * q) ≤ -1 by linarith)
        linarith
      · rw [min_eq_right h]
        have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
          (show 0 ≤ 1 - (K : ℝ) * q by linarith) ht (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_neg] at hc
        linarith
    unfold passAtK
    linarith
  refine ⟨hlow, hup, fun hq ↦ ?_⟩
  have hdiv : ∑ j ∈ range K, (1 - q) ^ j = passAtK K q / q := by
    rw [hgeom]
    field_simp
  have hmin : min 1 ((K : ℝ) * q) / q = min (K : ℝ) q⁻¹ := by
    rw [← min_div_div_right hq.le, min_comm, mul_div_assoc, div_self hq.ne', mul_one, one_div]
  rw [hdiv]
  constructor
  · rw [← hmin, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlow hq.le
  · rw [← hmin]
    exact div_le_div_of_nonneg_right hup hq.le

/-! ### The mean update is the gradient of the objective -/

section Gradient

variable {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- The gradient of a finite linear combination of functions differentiable at a point.
private theorem gradient_sum_mul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → E → ℝ) {θ : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) θ) :
    ∇ (fun θ' ↦ ∑ i ∈ s, c i * f i θ') θ = ∑ i ∈ s, c i • ∇ (f i) θ := by
  have h : HasGradientAt (fun θ' ↦ ∑ i ∈ s, c i * f i θ') (∑ i ∈ s, c i • ∇ (f i) θ) θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hterm : ∀ i ∈ s, HasFDerivAt (fun θ' ↦ c i * f i θ') (c i • fderiv ℝ (f i) θ) θ :=
      fun i hi ↦ (hf i hi).hasFDerivAt.const_mul (c i)
    refine (HasFDerivAt.fun_sum hterm).congr_fderiv ?_
    rw [map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [map_smulₛₗ, starRingEnd_apply, star_trivial, gradient,
      LinearIsometryEquiv.apply_symm_apply]
  exact h.gradient

-- The objective of a differentiable function is differentiable.
omit [CompleteSpace E] in
private theorem differentiableAt_objective (K : ℕ) {P : E → ℝ} {θ : E}
    (hP : DifferentiableAt ℝ P θ) :
    DifferentiableAt ℝ (fun θ' ↦ keepCorrectObjective K (P θ')) θ := by
  unfold keepCorrectObjective passAtK
  exact DifferentiableAt.fun_sum fun j _ ↦ by fun_prop

variable [Fintype Y]

-- The gradient of the objective of the success probability.
private theorem gradient_objective (p : E → X → PMF Y) (r : X → Y → ℝ) (x : X) {θ : E}
    (K : ℕ) (hr : ∀ y, r x y = 0 ∨ r x y = 1) (hpos : ∀ y, 0 < p θ x y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' x y).toReal) θ) :
    ∇ (fun θ' => keepCorrectObjective K (∑ y, (p θ' x y).toReal * r x y)) θ =
      (∑ j ∈ range K, (1 - ∑ y, (p θ x y).toReal * r x y) ^ j) •
        ∇ (fun θ' => ∑ y, (p θ' x y).toReal * r x y) θ := by
  classical
  have hPC : (fun θ' => ∑ y, (p θ' x y).toReal * r x y) =
      successProb (fun θ => p θ x) (univ.filter fun y ↦ r x y = 1) := by
    funext θ'
    refine sum_congr rfl fun y _ ↦ ?_
    rcases hr y with h | h <;> simp [h]
  have hPd : DifferentiableAt ℝ (successProb (fun θ => p θ x) (univ.filter fun y ↦ r x y = 1))
      θ := by
    rw [← hPC]
    exact (PMF.hasGradientAt_sum_toReal_mul (fun θ => p θ x) (r x) hpos hdiff).differentiableAt
  have hform : (fun θ' => keepCorrectObjective K (∑ y, (p θ' x y).toReal * r x y)) =
      fun θ' ↦ ∑ j ∈ range K, (1 / ((j : ℝ) + 1)) * passAtK (j + 1)
        (successProb (fun θ => p θ x) (univ.filter fun y ↦ r x y = 1) θ') := by
    funext θ'
    rw [← hPC, keepCorrectObjective]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hform, gradient_sum_mul, hPC, sum_smul]
  · refine sum_congr rfl fun j _ ↦ ?_
    rw [(gradient_passAtK_successProb (fun θ => p θ x) _ (j + 1) hpos hdiff).1, smul_smul,
      ← hPC]
    congr 1
    simp only [add_tsub_cancel_right, Nat.cast_add, Nat.cast_one]
    field_simp
  · intro j _
    unfold passAtK
    exact (differentiableAt_const _).sub (((differentiableAt_const _).sub hPd).pow _)

/-- **The mean update of fine-tuning on one's own correct answers is the gradient of $F_K$ of the
success probability.** Let $Y$ be a finite set of answers to a question $x$, $E$ a real Hilbert
space, $\theta \mapsto \pi_\theta(\cdot \mid x)$ a family of probability mass functions on $Y$
indexed by $E$, and $r(x, \cdot) : Y \to \{0, 1\}$ a checker, $1$ for a correct answer. Let $K \ge
0$ and let $\theta$ be a parameter at which $\pi_\theta(y \mid x) > 0$ and $\theta' \mapsto
\pi_{\theta'}(y \mid x)$ is differentiable for every $y \in Y$, and let $p(\theta) = \sum_y
\pi_\theta(y \mid x)\, r(x, y)$ be the probability of a correct answer. Draw $y_1, \dots, y_K$
independently from $\pi_\theta(\cdot \mid x)$, and let $u$ be the average of the scores
$\nabla_\theta \log \pi_\theta(y_i \mid x)$ of the answers with $r(x, y_i) = 1$, or $u = 0$ if there
is none: one gradient step on the average log-probability of the kept answers. Then

1. $\mathbb{E}[u] = \nabla_\theta F_K(p(\theta))$, with $F_K(q) = \sum_{j=1}^{K} (1 - (1 - q)^j)/j$;
2. $\nabla_\theta F_K(p(\theta)) = \big(\sum_{j=0}^{K-1} (1 - p(\theta))^j\big)\, \nabla_\theta
   p(\theta)$.

The expectation is the sum over $(y_1, \dots, y_K) \in Y^K$ weighted by $\prod_i \pi_\theta(y_i \mid
x)$, and the gradient is Mathlib's. For $K = 0$ both sides are $0$. For $K = 1$ the factor is $1$
and the mean update is $\nabla_\theta p(\theta)$, which is also the mean of $r(x, y)\, \nabla_\theta
\log \pi_\theta(y \mid x)$ for one answer $y$, the policy gradient with no baseline. If $p(\theta) =
0$, then, all probabilities being positive, no answer is correct, and both sides are $0$.

Source: in substance, the update is the training on one's own correct answers of E. Zelikman, Y. Wu,
J. Mu and N. D. Goodman, *STaR: Bootstrapping reasoning with reasoning*, NeurIPS 2022, and of H.
Dong et al., *RAFT: Reward ranked finetuning for generative foundation model alignment*,
Transactions on Machine Learning Research 2023. In substance, that rejection sampling ascends a
monotone transform of the success probability, the logarithm, is in D. Davis and B. Recht, *What is
the objective of reasoning with reinforcement learning?*, arXiv preprint, 2025. Derived here: the
identification with the gradient of $F_K$, with its proof. -/
theorem mean_update_eq_gradient (p : E → X → PMF Y) (r : X → Y → ℝ) (x : X) {θ : E} (K : ℕ)
    (hr : ∀ y, r x y = 0 ∨ r x y = 1) (hpos : ∀ y, 0 < p θ x y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' x y).toReal) θ) :
    ∑ y : Fin K → Y, (∏ i, (p θ x (y i)).toReal) •
        rejectionSamplingUpdate (fun θ x y => (p θ x y).toReal) r x y θ =
      ∇ (fun θ' => keepCorrectObjective K (∑ y, (p θ' x y).toReal * r x y)) θ ∧
    ∇ (fun θ' => keepCorrectObjective K (∑ y, (p θ' x y).toReal * r x y)) θ =
      (∑ j ∈ range K, (1 - ∑ y, (p θ x y).toReal * r x y) ^ j) •
        ∇ (fun θ' => ∑ y, (p θ' x y).toReal * r x y) θ := by
  have hB := gradient_objective p r x K hr hpos hdiff
  refine ⟨?_, hB⟩
  rw [hB]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [rejectionSamplingUpdate]
  obtain ⟨hA, h2, -⟩ := rejectionSamplingUpdate_conditionalExpectation p r x hK hr hpos hdiff
  have hnn : ∀ y, 0 ≤ (p θ x y).toReal * r x y := fun y ↦
    mul_nonneg ENNReal.toReal_nonneg (by rcases hr y with h | h <;> simp [h])
  by_cases hP : ∑ y, (p θ x y).toReal * r x y = 0
  · -- no correct answer: both sides are 0
    have hr0 : ∀ y, r x y = 0 := by
      intro y
      have h := (sum_eq_zero_iff_of_nonneg fun y _ ↦ hnn y).mp hP y (mem_univ y)
      have hp : (p θ x y).toReal ≠ 0 :=
        (ENNReal.toReal_pos (hpos y).ne' ((p θ x).apply_ne_top y)).ne'
      exact (mul_eq_zero.mp h).resolve_left hp
    simp [rejectionSamplingUpdate, hr0]
  · have hP1 : ∑ y, (p θ x y).toReal * r x y ≤ 1 := by
      calc ∑ y, (p θ x y).toReal * r x y ≤ ∑ y, (p θ x y).toReal :=
            sum_le_sum fun y _ ↦ by
              rcases hr y with h | h <;> simp [h, ENNReal.toReal_nonneg]
        _ = 1 := by
          have h := (p θ x).tsum_coe
          rw [tsum_fintype] at h
          rw [← ENNReal.toReal_sum fun y _ ↦ (p θ x).apply_ne_top y, h, ENNReal.toReal_one]
    have hgeom : passAtK K (∑ y, (p θ x y).toReal * r x y) = (∑ y, (p θ x y).toReal * r x y) *
        ∑ j ∈ range K, (1 - ∑ y, (p θ x y).toReal * r x y) ^ j := by
      rw [passAtK, ← mul_neg_geom_sum, sub_sub_cancel]
    have hgeom0 : 0 < ∑ j ∈ range K, (1 - ∑ y, (p θ x y).toReal * r x y) ^ j := by
      obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
      rw [sum_range_succ']
      have : 0 ≤ ∑ j ∈ range n, (1 - ∑ y, (p θ x y).toReal * r x y) ^ (j + 1) :=
        sum_nonneg fun j _ ↦ pow_nonneg (by linarith) _
      simp only [pow_zero]
      linarith
    have hA0 : (∑ y : Fin K → Y, (∏ i, (p θ x (y i)).toReal) *
        (if ∑ i, r x (y i) = 0 then 0 else 1)) ≠ 0 := by
      rw [hA, ← passAtK, hgeom]
      exact mul_ne_zero hP hgeom0.ne'
    have h3 := congrArg (fun v ↦ (∑ y : Fin K → Y, (∏ i, (p θ x (y i)).toReal) *
        (if ∑ i, r x (y i) = 0 then 0 else 1)) • v) h2
    simp only [smul_smul, mul_inv_cancel₀ hA0, one_smul] at h3
    rw [h3, hA, ← passAtK, hgeom]
    congr 1
    field_simp

/-- **Over several questions, the mean update is the gradient of the weighted sum of $F_K$ of the
success probabilities.** Let $X$ be a finite set of questions with real weights $\mu(x)$, $Y$ a
finite set of answers, $E$ a real Hilbert space, $\theta \mapsto \pi_\theta(\cdot \mid x)$ a family
of probability mass functions on $Y$ indexed by $E$ for every question, $r : X \times Y \to \{0,
1\}$ a checker, $K \ge 0$, and $\theta$ a parameter at which $\pi_\theta(y \mid x) > 0$ and $\theta'
\mapsto \pi_{\theta'}(y \mid x)$ is differentiable for every $x$ and $y$. Let $p_x(\theta) = \sum_y
\pi_\theta(y \mid x)\, r(x, y)$ and let $u_x$ be the update of $K$ independent answers to $x$: the
average score of the correct ones, $0$ if there is none. Then

$$\sum_{x} \mu(x)\, \mathbb{E}[u_x] = \nabla_\theta \sum_{x} \mu(x)\, F_K(p_x(\theta)).$$

For $K = 0$ both sides are $0$. For weights $\mu \ge 0$ of sum $1$ the left side is the mean update
for a question drawn with law $\mu$.

Source: derived here, with its proof. -/
theorem mean_update_eq_gradient_sum [Fintype X] (p : E → X → PMF Y) (r : X → Y → ℝ)
    (μ : X → ℝ) {θ : E} (K : ℕ) (hr : ∀ x y, r x y = 0 ∨ r x y = 1)
    (hpos : ∀ x y, 0 < p θ x y)
    (hdiff : ∀ x y, DifferentiableAt ℝ (fun θ' => (p θ' x y).toReal) θ) :
    ∑ x, μ x • ∑ y : Fin K → Y, (∏ i, (p θ x (y i)).toReal) •
        rejectionSamplingUpdate (fun θ x y => (p θ x y).toReal) r x y θ =
      ∇ (fun θ' => ∑ x, μ x * keepCorrectObjective K (∑ y, (p θ' x y).toReal * r x y)) θ := by
  rw [gradient_sum_mul univ μ (fun x θ' ↦ keepCorrectObjective K (∑ y, (p θ' x y).toReal * r x y))]
  · exact sum_congr rfl fun x _ ↦ by
      rw [(mean_update_eq_gradient p r x K (hr x) (hpos x) (hdiff x)).1]
  · intro x _
    exact differentiableAt_objective K
      (PMF.hasGradientAt_sum_toReal_mul (fun θ => p θ x) (r x) (hpos x) (hdiff x)).differentiableAt

end Gradient

end Cslib.MachineLearning.VerifiableRewards.KeepCorrect
