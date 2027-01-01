/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.LeaveOneOutBaseline
import MathlibExt.Probability.FiniteProbability

/-!
# Dynamic sampling

Dynamic sampling drops every group of $K$ responses to a prompt whose $K$ rewards are all equal.
On such a group the group-relative REINFORCE direction is zero for every $K$, and the leave-one-out
direction is zero when $K \ge 2$. So dropping these groups leaves the expectation of the
group-relative direction unchanged for every $K$, and that of the leave-one-out direction for
$K \ge 2$, under any law of the group on $Y^K$ for a finite set $Y$ of responses. At $K = 1$ every
group is dropped while the leave-one-out direction $r_1 \nabla_\theta \log \pi_\theta(y_1 \mid x)$
need not vanish. For $K \ge 2$ independent draws with rewards in $\{0, 1\}$ and success probability
$p$, a group is dropped with probability $p^K + (1 - p)^K$, and conditioning on keeping it divides
the expectations by $1 - p^K - (1 - p)^K$: the leave-one-out direction has conditional expectation
$\nabla_\theta J / (1 - p^K - (1 - p)^K)$ and the group-relative direction $\frac{K-1}{K}$ times
that. The formula for the dropping probability fails at $K = 0$, where the empty group is dropped
with probability $1$, not $2$. These statements are derived here; the reference below is a
background credit for dynamic sampling itself.

## Main definitions

* The dynamic-sampling filter of a group: $1$ if its rewards are not all equal, $0$ otherwise.

## Main statements

* On a group of equal rewards the group-relative direction vanishes for every $K$ and the
  leave-one-out direction for $K \ge 2$; filtering leaves the weighted sum of the group-relative
  direction unchanged for every $K$, and that of the leave-one-out direction for $K \ge 2$, under
  any weights on $Y^K$ for a finite set $Y$.
* For $K \ge 2$ independent draws and binary rewards, the probability of dropping a group and the
  conditional expectations of both directions given that the group is kept.

## Conventions

The expectation over $K$ independent draws is the sum over $Y^K$ weighted by the product of the
probabilities of the draws; a conditional expectation is $\mathbb{E}[X \mathbf{1}_A] / P(A)$, with
a quotient by $0$ taken to be $0$. Responses are indexed from $0$.

## References

* Q. Yu et al., *DAPO: An Open-Source LLM Reinforcement Learning System at Scale*, preprint, 2025
  (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.DynamicSampling

open Finset InnerProductSpace GroupRelativeReinforce LeaveOneOutBaseline
open scoped Gradient

variable {E X Y : Type*} {K : ℕ}

open scoped Classical in
/-- **Dynamic-sampling filter.** Let $x$ be a prompt and $y_1, \dots, y_K$ responses with rewards
$r_i = r(x, y_i)$. The dynamic-sampling filter of the group is $1$ if the rewards $r_1, \dots, r_K$
are not all equal and $0$ if they are: dynamic sampling keeps the groups of filter $1$ and drops
the others. In the formal statement the responses are indexed from $0$.

Source: Background for dynamic sampling: Q. Yu et al., *DAPO: An Open-Source LLM Reinforcement
Learning System at Scale*, preprint, 2025 (not read; unverified). -/
noncomputable def dynamicSamplingFilter (r : X → Y → ℝ) (x : X) (y : Fin K → Y) : ℝ :=
  if ∀ i j, r x (y i) = r x (y j) then 0 else 1

section Directions

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- On a group of equal rewards the group-relative direction vanishes.
theorem direction_eq_zero_of_forall_eq (π : E → X → Y → ℝ) (r : X → Y → ℝ) (x : X)
    (y : Fin K → Y) (θₜ : E) (h : ∀ i j, r x (y i) = r x (y j)) :
    direction π r x y θₜ = 0 := by
  unfold direction
  refine (smul_eq_zero.2 (Or.inr (sum_eq_zero fun i _ => ?_)))
  have : ∑ j, r x (y j) = K * r x (y i) := by
    rw [sum_congr rfl fun j _ => h j i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hK : (K : ℝ) ≠ 0 := by
    have := i.pos
    exact_mod_cast this.ne'
  rw [this, ← mul_assoc, one_div_mul_cancel hK, one_mul, sub_self, zero_smul]

-- On a group of `K ≥ 2` equal rewards the leave-one-out direction vanishes.
theorem leaveOneOutDirection_eq_zero_of_forall_eq (π : E → X → Y → ℝ) (r : X → Y → ℝ) (x : X)
    (y : Fin K → Y) (θₜ : E) (hK : 2 ≤ K) (h : ∀ i j, r x (y i) = r x (y j)) :
    leaveOneOutDirection π r x y θₜ = 0 := by
  unfold leaveOneOutDirection
  refine (smul_eq_zero.2 (Or.inr (sum_eq_zero fun i _ => ?_)))
  have hK1 : (K : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have : ∑ j ∈ univ.erase i, r x (y j) = ((K : ℝ) - 1) * r x (y i) := by
    rw [sum_congr rfl fun j _ => h j i, sum_const, card_erase_of_mem (mem_univ i), card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  rw [this, ← mul_assoc, one_div_mul_cancel hK1, one_mul, sub_self, zero_smul]

/-- **Dynamic sampling changes neither direction.** Let $x$ be a prompt, $Y$ a finite type of
responses, $y_1, \dots, y_K \in Y$ responses with rewards $r_i = r(x, y_i)$, and
$\pi_\theta(y \mid x)$ a real function of a parameter $\theta$ in a real Hilbert space $E$, standing
for a policy. Let
$g = \frac{1}{K} \sum_i (r_i - \frac{1}{K} \sum_j r_j) \nabla_\theta \log \pi_\theta(y_i \mid x)$ be
the group-relative REINFORCE direction and
$g_{\mathrm{LOO}} = \frac{1}{K} \sum_i (r_i - \frac{1}{K-1} \sum_{j \ne i} r_j) \nabla_\theta \log
\pi_\theta(y_i \mid x)$
the leave-one-out direction, at a parameter $\theta_t$, and let $f$ be the dynamic-sampling filter:
$f = 1$ if $r_1, \dots, r_K$ are not all equal and $f = 0$ otherwise. Then:

1. if $r_1, \dots, r_K$ are all equal, $g = 0$, and $g_{\mathrm{LOO}} = 0$ when $K \ge 2$;
2. for every weight function $w$ on $Y^K$, $\sum_{\mathbf{y} \in Y^K} w(\mathbf{y})\,
   f(\mathbf{y})\, g(\mathbf{y}) = \sum_{\mathbf{y}} w(\mathbf{y})\, g(\mathbf{y})$, and the same
   holds for $g_{\mathrm{LOO}}$ when $K \ge 2$.

With $w(\mathbf{y})$ the probability of $\mathbf{y}$ under any joint law of $(y_1, \dots, y_K)$ on
$Y^K$, independent or not, the second statement says that the expectations of
$g \mathbf{1}_{\{f = 1\}}$ and of $g$ agree. Here $\nabla$ is the gradient,
taken to be $0$ at a point where the function is not differentiable, $\log$ is the natural
logarithm, with $\log 0 = 0$, and a quotient by $0$ is $0$. In the formal statement the responses
are indexed from $0$.

Source: derived here. Background for dynamic sampling: Q. Yu et al., *DAPO: An Open-Source LLM
Reinforcement Learning System at Scale*, preprint, 2025 (not read; unverified). -/
theorem dynamicSamplingFilter_smul_direction [Fintype Y] (π : E → X → Y → ℝ) (r : X → Y → ℝ)
    (x : X) (θₜ : E) :
    (∀ y : Fin K → Y, (∀ i j, r x (y i) = r x (y j)) →
      direction π r x y θₜ = 0 ∧ (2 ≤ K → leaveOneOutDirection π r x y θₜ = 0)) ∧
    ∀ w : (Fin K → Y) → ℝ,
      ∑ y, w y • (dynamicSamplingFilter r x y • direction π r x y θₜ) =
        ∑ y, w y • direction π r x y θₜ ∧
      (2 ≤ K → ∑ y, w y • (dynamicSamplingFilter r x y • leaveOneOutDirection π r x y θₜ) =
        ∑ y, w y • leaveOneOutDirection π r x y θₜ) := by
  classical
  refine ⟨fun y h => ⟨direction_eq_zero_of_forall_eq π r x y θₜ h,
    fun hK => leaveOneOutDirection_eq_zero_of_forall_eq π r x y θₜ hK h⟩, fun w => ⟨?_, ?_⟩⟩
  · refine sum_congr rfl fun y _ => ?_
    unfold dynamicSamplingFilter
    split_ifs with h
    · rw [direction_eq_zero_of_forall_eq π r x y θₜ h, smul_zero]
    · rw [one_smul]
  · intro hK
    refine sum_congr rfl fun y _ => ?_
    unfold dynamicSamplingFilter
    split_ifs with h
    · rw [leaveOneOutDirection_eq_zero_of_forall_eq π r x y θₜ hK h, smul_zero]
    · rw [one_smul]

end Directions

/-! ### Binary rewards -/

section Binary

-- For binary rewards and `K ≥ 1`, the rewards of a group are all equal exactly when they are all
-- `1` or all `0`, and the indicator of that event is `∏ r(y_i) + ∏ (1 - r(y_i))`.
theorem one_sub_dynamicSamplingFilter_of_binary (r : X → Y → ℝ) (x : X)
    (hr : ∀ y, r x y = 0 ∨ r x y = 1) (hK : 1 ≤ K) (y : Fin K → Y) :
    1 - dynamicSamplingFilter r x y = ∏ i, r x (y i) + ∏ i, (1 - r x (y i)) := by
  classical
  have i₀ : Fin K := ⟨0, hK⟩
  unfold dynamicSamplingFilter
  split_ifs with h
  · rw [sub_zero]
    rcases hr (y i₀) with h0 | h1
    · have hall : ∀ i, r x (y i) = 0 := fun i => (h i i₀).trans h0
      rw [prod_eq_zero (f := fun i => r x (y i)) (mem_univ i₀) h0]
      simp [hall]
    · have hall : ∀ i, r x (y i) = 1 := fun i => (h i i₀).trans h1
      rw [prod_eq_zero (f := fun i => 1 - r x (y i)) (mem_univ i₀) (by simp [h1])]
      simp [hall]
  · rw [sub_self]
    push Not at h
    obtain ⟨i, j, hij⟩ := h
    -- One of the two rewards is `0` and the other `1`.
    rcases hr (y i) with hi | hi <;> rcases hr (y j) with hj | hj
    · exact absurd (hi.trans hj.symm) hij
    · rw [prod_eq_zero (f := fun k => r x (y k)) (mem_univ i) hi,
        prod_eq_zero (f := fun k => 1 - r x (y k)) (mem_univ j) (by simp [hj]), add_zero]
    · rw [prod_eq_zero (f := fun k => r x (y k)) (mem_univ j) hj,
        prod_eq_zero (f := fun k => 1 - r x (y k)) (mem_univ i) (by simp [hi]), add_zero]
    · exact absurd (hi.trans hj.symm) hij

variable [Fintype Y]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Dynamic sampling with binary rewards.** Let $x$ be a prompt, $Y$ a finite type of responses,
$E$ a real Hilbert space and $\theta \mapsto \pi_\theta(\cdot \mid x)$ a family of probability mass
functions on $Y$ indexed by $E$, let $r(x, \cdot) : Y \to \{0, 1\}$ be a binary reward, $K \ge 2$,
and $\theta_t$ a parameter at which $\pi_{\theta_t}(y \mid x) > 0$ and
$\theta \mapsto \pi_\theta(y \mid x)$ is differentiable for every $y \in Y$. Let
$p = \sum_y \pi_{\theta_t}(y \mid x)\, r(x, y)$ be the success probability and
$J(\theta) = \sum_y \pi_\theta(y \mid x)\, r(x, y)$ the expected reward. Draw $y_1, \dots, y_K$
independently from $\pi_{\theta_t}(\cdot \mid x)$, let $A$ be the event that the rewards
$r(x, y_1), \dots, r(x, y_K)$ are not all equal, and let $g$ and $g_{\mathrm{LOO}}$ be the
group-relative REINFORCE direction
$\frac{1}{K} \sum_i (r_i - \frac{1}{K} \sum_j r_j) \nabla_\theta \log \pi_\theta(y_i \mid x)$
and the leave-one-out direction
$\frac{1}{K} \sum_i (r_i - \frac{1}{K-1} \sum_{j \ne i} r_j) \nabla_\theta \log
\pi_\theta(y_i \mid x)$, with $r_i = r(x, y_i)$ and the gradients taken at $\theta_t$. Then:

1. the rewards are all equal with probability $p^K + (1 - p)^K$, and $P(A) = 1 - p^K - (1 - p)^K$;
2. the conditional expectation of $g$ given $A$, written $\mathbb{E}[g \mathbf{1}_A] / P(A)$, is
   $\frac{K-1}{K}\, \nabla_\theta J(\theta_t) / (1 - p^K - (1 - p)^K)$;
3. the conditional expectation of $g_{\mathrm{LOO}}$ given $A$, written
   $\mathbb{E}[g_{\mathrm{LOO}} \mathbf{1}_A] / P(A)$, is
   $\nabla_\theta J(\theta_t) / (1 - p^K - (1 - p)^K)$.

The expectations are sums over all $(y_1, \dots, y_K) \in Y^K$ weighted by
$\prod_i \pi_{\theta_t}(y_i \mid x)$, $\log$ is the natural logarithm, and a quotient by $0$ is $0$,
so the last two statements hold with both sides $0$ when $P(A) = 0$. In the formal statement the
responses are indexed from $0$.

Source: derived here. Background for dynamic sampling: Q. Yu et al., *DAPO: An Open-Source LLM
Reinforcement Learning System at Scale*, preprint, 2025 (not read; unverified). -/
theorem conditionalExpectation_dynamicSampling (p : E → X → PMF Y) (r : X → Y → ℝ) (x : X)
    (θₜ : E) (hK : 2 ≤ K) (hr : ∀ y, r x y = 0 ∨ r x y = 1) (hpos : ∀ y, 0 < p θₜ x y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ => (p θ x y).toReal) θₜ) :
    ∑ y : Fin K → Y, (∏ i, (p θₜ x (y i)).toReal) * (1 - dynamicSamplingFilter r x y) =
      (∑ y, (p θₜ x y).toReal * r x y) ^ K + (1 - ∑ y, (p θₜ x y).toReal * r x y) ^ K ∧
    ∑ y : Fin K → Y, (∏ i, (p θₜ x (y i)).toReal) * dynamicSamplingFilter r x y =
      1 - (∑ y, (p θₜ x y).toReal * r x y) ^ K - (1 - ∑ y, (p θₜ x y).toReal * r x y) ^ K ∧
    (∑ y : Fin K → Y, (∏ i, (p θₜ x (y i)).toReal) * dynamicSamplingFilter r x y)⁻¹ •
        ∑ y : Fin K → Y, (∏ i, (p θₜ x (y i)).toReal) •
          (dynamicSamplingFilter r x y • direction (fun θ x y => (p θ x y).toReal) r x y θₜ) =
      ((((K : ℝ) - 1) / K) / (1 - (∑ y, (p θₜ x y).toReal * r x y) ^ K -
        (1 - ∑ y, (p θₜ x y).toReal * r x y) ^ K)) •
        ∇ (fun θ => ∑ y, (p θ x y).toReal * r x y) θₜ ∧
    (∑ y : Fin K → Y, (∏ i, (p θₜ x (y i)).toReal) * dynamicSamplingFilter r x y)⁻¹ •
        ∑ y : Fin K → Y, (∏ i, (p θₜ x (y i)).toReal) •
          (dynamicSamplingFilter r x y •
            leaveOneOutDirection (fun θ x y => (p θ x y).toReal) r x y θₜ) =
      (1 - (∑ y, (p θₜ x y).toReal * r x y) ^ K -
        (1 - ∑ y, (p θₜ x y).toReal * r x y) ^ K)⁻¹ •
        ∇ (fun θ => ∑ y, (p θ x y).toReal * r x y) θₜ := by
  set J := ∑ y, (p θₜ x y).toReal * r x y
  have hπ := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one (p θₜ x)
  -- Under independent draws, a product over the draws has the product of the means as mean.
  have sum_prod_mul_prod : ∀ (q g : Y → ℝ),
      ∑ y : Fin K → Y, (∏ k, q (y k)) * ∏ k, g (y k) = (∑ u, q u * g u) ^ K := fun q g => by
    rw [← Fin.prod_const, Fintype.prod_sum]
    exact sum_congr rfl fun y _ => (prod_mul_distrib).symm
  have h1 : ∑ y : Fin K → Y, (∏ i, (p θₜ x (y i)).toReal) = 1 := by
    have := sum_prod_mul_prod (fun z => (p θₜ x z).toReal) (fun _ => 1)
    simp only [prod_const_one, mul_one] at this
    rw [this, hπ, one_pow]
  -- The probability of keeping the group.
  have hkeep : ∑ y : Fin K → Y, (∏ i, (p θₜ x (y i)).toReal) * dynamicSamplingFilter r x y =
      1 - J ^ K - (1 - J) ^ K := by
    have hJ1 : ∑ u, (p θₜ x u).toReal * (1 - r x u) = 1 - J := by
      simp only [mul_sub, mul_one, sum_sub_distrib, hπ, J]
    have hall := sum_prod_mul_prod (fun z => (p θₜ x z).toReal) (fun z => r x z)
    have hnone := sum_prod_mul_prod (fun z => (p θₜ x z).toReal) (fun z => 1 - r x z)
    rw [hJ1] at hnone
    have hsplit : ∀ y : Fin K → Y,
        (∏ i, (p θₜ x (y i)).toReal) * dynamicSamplingFilter r x y =
        (∏ i, (p θₜ x (y i)).toReal) - ((∏ i, (p θₜ x (y i)).toReal) * ∏ i, r x (y i) +
          (∏ i, (p θₜ x (y i)).toReal) * ∏ i, (1 - r x (y i))) := fun y => by
      have := one_sub_dynamicSamplingFilter_of_binary r x hr (by omega) y
      linear_combination (-(∏ i, (p θₜ x (y i)).toReal)) * this
    rw [sum_congr rfl fun y _ => hsplit y, sum_sub_distrib, sum_add_distrib, h1, hall, hnone]
    ring
  obtain ⟨-, hfilt⟩ := dynamicSamplingFilter_smul_direction (K := K)
    (fun θ x y => (p θ x y).toReal) r x θₜ
  obtain ⟨hloo, hdir⟩ := expectation_leaveOneOutDirection p r x θₜ hK hpos hdiff
  obtain ⟨hfd, hfl⟩ := hfilt fun y => ∏ i, (p θₜ x (y i)).toReal
  have hdrop : ∑ y : Fin K → Y, (∏ i, (p θₜ x (y i)).toReal) * (1 - dynamicSamplingFilter r x y) =
      J ^ K + (1 - J) ^ K := by
    simp only [mul_sub, mul_one, sum_sub_distrib, h1, hkeep]
    ring
  refine ⟨hdrop, hkeep, ?_, ?_⟩
  · rw [hkeep, hfd, hdir, smul_smul]
    congr 1
    ring
  · rw [hkeep, hfl hK, hloo]

end Binary

end Cslib.MachineLearning.DynamicSampling
