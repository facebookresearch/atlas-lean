/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.SoftmaxEntropy

/-!
# Entropy change of a softmax policy under policy-gradient updates

A softmax policy over a nonempty finite set $Y$ of responses has logits $z \in \mathbb{R}^Y$ and
puts probability $\pi(y) = e^{z_y} / \sum_{y'} e^{z_{y'}}$ on $y$. For a reward $r$ on $Y$, its
expected reward is $J(z) = \sum_y \pi(y)\, r(y)$. Moving the logits along a direction $g$ changes
the Shannon entropy $H(\pi) = -\sum_y \pi(y) \log \pi(y)$ at the rate
$-\mathrm{Cov}_\pi(\log \pi, g)$.

## Main results

* Along the exact policy gradient $g = \nabla J(z)$, whose coordinates are
  $\pi(y)(r(y) - J(z))$, the entropy changes at the rate
  $-\mathrm{Cov}_\pi(\log \pi, \pi \odot (r - J(z)))$.
* Along the natural-policy-gradient direction $g = r - c$, for any constant $c$ (with $c = J(z)$,
  the advantage), the entropy changes at the rate $-\mathrm{Cov}_\pi(\log \pi, r)$, and
  $g$ solves $F g = \nabla J(z)$ for the matrix $F = \mathrm{diag}(\pi) - \pi \pi^{\mathsf T}$.

## References

* G. Cui et al., *The Entropy Mechanism of Reinforcement Learning for Reasoning Language
  Models*, preprint, 2025 (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards

open Finset Real

variable {Y : Type*} [Fintype Y] [Nonempty Y]

/-- **Entropy change along the exact policy gradient of a softmax policy.** Let $Y$ be a nonempty
finite set of responses, $z \in \mathbb{R}^Y$ the logits of the softmax policy
$\pi(y) = e^{z_y} / \sum_{y'} e^{z_{y'}}$, $r \in \mathbb{R}^Y$ a reward, and
$J(w) = \sum_y \mathrm{softmax}(w)(y)\, r(y)$ the expected reward of the softmax policy with logits
$w$. Let $g(y) = \pi(y)\,(r(y) - J(z))$, and write $H(q) = -\sum_y q(y) \log q(y)$ for the Shannon
entropy in nats, $\log$ the natural logarithm. Then $J$ is differentiable at $z$ with gradient $g$:
its derivative at $z$ is $v \mapsto \sum_y v(y)\, g(y)$. Moreover
$t \mapsto H(\mathrm{softmax}(z + t g))$ has derivative at $t = 0$

$$-\Bigl(\sum_y \pi(y) \log \pi(y)\, g(y)
  - \Bigl(\sum_y \pi(y) \log \pi(y)\Bigr)\Bigl(\sum_y \pi(y)\, g(y)\Bigr)\Bigr),$$

which is minus the covariance of $\log \pi$ and $g$ under $\pi$.

Source: G. Cui et al., *The Entropy Mechanism of Reinforcement Learning for Reasoning Language
Models*, preprint, 2025 (not read; unverified), for a softmax policy updated by one small
policy-gradient step, to first order in the step; both statements, for every real reward, are
derived here. -/
theorem entropy_softmax_policyGradient (z r : Y → ℝ) :
    HasFDerivAt (fun w => r ⬝ᵥ softmax w)
      (dotL fun y => softmax z y * (r y - r ⬝ᵥ softmax z)) z ∧
    HasDerivAt (fun t : ℝ => ∑ y, negMulLog
        (softmax (z + t • fun y => softmax z y * (r y - r ⬝ᵥ softmax z)) y))
      (-(∑ y, softmax z y * log (softmax z y) * (softmax z y * (r y - r ⬝ᵥ softmax z)) -
        (∑ y, softmax z y * log (softmax z y)) *
          ∑ y, softmax z y * (softmax z y * (r y - r ⬝ᵥ softmax z)))) 0 :=
  ⟨hasFDerivAt_dotProduct_softmax r z, hasDerivAt_sum_negMulLog_softmax_line z _⟩

/-- **Entropy change along the natural policy gradient of a softmax policy.** Let $Y$ be a
nonempty finite set of responses, $z \in \mathbb{R}^Y$ the logits of the softmax policy
$\pi(y) = e^{z_y} / \sum_{y'} e^{z_{y'}}$, $r \in \mathbb{R}^Y$ a reward with expected reward
$J = \sum_y \pi(y)\, r(y)$, and $c$ a real number. Let $g = r - c$ (for $c = J$, the advantage
$r - J$), and write $H(q) = -\sum_y q(y) \log q(y)$ for the Shannon entropy in nats, $\log$ the
natural logarithm. Then, with $F = \mathrm{diag}(\pi) - \pi \pi^{\mathsf T}$, the vector $F g$ has
coordinates $\pi(y)(r(y) - J)$. Moreover, whatever $c$ is,
$t \mapsto H(\mathrm{softmax}(z + t g))$ has derivative at $t = 0$

$$-\Bigl(\sum_y \pi(y) \log \pi(y)\, r(y)
  - \Bigl(\sum_y \pi(y) \log \pi(y)\Bigr)\Bigl(\sum_y \pi(y)\, r(y)\Bigr)\Bigr),$$

which is minus the covariance of $\log \pi$ and $r$ under $\pi$.

Source: G. Cui et al., *The Entropy Mechanism of Reinforcement Learning for Reasoning Language
Models*, preprint, 2025 (not read; unverified), for a softmax policy updated by one small
natural-policy-gradient step, to first order in the step; both statements, for every real reward
and every constant $c$, are derived here. -/
theorem entropy_softmax_naturalPolicyGradient [DecidableEq Y] (z r : Y → ℝ) (c : ℝ) :
    (∀ y, ∑ y', ((if y = y' then softmax z y else 0) - softmax z y * softmax z y') *
        (r y' - c) = softmax z y * (r y - r ⬝ᵥ softmax z)) ∧
    HasDerivAt (fun t : ℝ => ∑ y, negMulLog (softmax (z + t • fun y => r y - c) y))
      (-(∑ y, softmax z y * log (softmax z y) * r y -
        (∑ y, softmax z y * log (softmax z y)) * ∑ y, softmax z y * r y)) 0 := by
  have h1 := sum_softmax z
  refine ⟨fun y => ?_, ?_⟩
  · have hJ : r ⬝ᵥ softmax z = ∑ y', softmax z y' * r y' :=
      sum_congr rfl fun y' _ => mul_comm _ _
    simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    have e : ∑ y', softmax z y' * (r y' - c) = ∑ y', softmax z y' * r y' - c := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
    rw [hJ, show ∑ i, softmax z y * softmax z i * (r i - c) =
        softmax z y * ∑ i, softmax z i * (r i - c) by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring, e]
    ring
  · convert hasDerivAt_sum_negMulLog_softmax_line z (fun y => r y - c) using 1
    have e1 : ∑ y, softmax z y * log (softmax z y) * (r y - c) =
        ∑ y, softmax z y * log (softmax z y) * r y -
          c * ∑ y, softmax z y * log (softmax z y) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by ring
    have e2 : ∑ y, softmax z y * (r y - c) = ∑ y, softmax z y * r y - c := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
    rw [e1, e2]
    ring

end Cslib.MachineLearning.VerifiableRewards
