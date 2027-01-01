/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.Exp4
public import CSLibExt.MachineLearning.Bandit.Exp3Feedback

/-!
# Second moment of an Exp4 arm estimate

In a round of a $K$-armed bandit, an arm $a$ is drawn with probability $p_a$ and only its reward
$x_a$ is seen. The importance-weighted estimate of arm $j$ is $\hat x_j(a) = x_j / p_j$ if $a = j$
and $0$ otherwise. Its second moment over the draw is $x_j^2 / p_j$, at most $x_j / p_j$ for
$x_j \in [0, 1]$. For Exp4 with $\gamma \in (0, 1]$, the probabilities at every history are at least
$\gamma / K > 0$, so the bound holds for every arm.

* `sum_mul_importanceEstimate_sq`, `sum_mul_importanceEstimate_sq_le`: the second moment for any
  probabilities.
* `sum_mul_importanceEstimate_sq_le_exp4`: the bound at a history of Exp4.

## References

* P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, *The Nonstochastic Multiarmed Bandit
  Problem*, SIAM Journal on Computing 32(1) (2002), 48–77, Section 7, Theorem 7.1.
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.Bandit.Adversarial

variable {K N : ℕ}

/-- **For probabilities $p_1, \dots, p_K$ on the arms with $p_j > 0$ and rewards $x_1, \dots, x_K$,
the importance-weighted estimate $\hat x_j(a)$ of arm $j$ ($x_j / p_j$ when arm $a = j$ is drawn,
$0$ otherwise) has second moment $\sum_a p_a \hat x_j(a)^2 = x_j^2 / p_j$.**

Source: derived here, from the unbiasedness of the importance-weighted estimate
(sum_mul_importanceEstimate) for the rewards $x_a^2 / p_a$. -/
theorem sum_mul_importanceEstimate_sq {p x : Fin K → ℝ} (j : Fin K) (hp : 0 < p j) :
    ∑ a, p a * importanceEstimate j x p a ^ 2 = x j ^ 2 / p j := by
  rw [← sum_mul_importanceEstimate (x := fun a ↦ x a ^ 2 / p a) j hp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [importanceEstimate]
  split_ifs <;> ring

/-- **For probabilities $p_1, \dots, p_K$ on the arms with $p_j > 0$ and a reward $x_j \in [0, 1]$,
the importance-weighted estimate of arm $j$ has second moment
$\sum_a p_a \hat x_j(a)^2 \le x_j / p_j$.**

Source: derived here. -/
theorem sum_mul_importanceEstimate_sq_le {p x : Fin K → ℝ} (j : Fin K) (hp : 0 < p j)
    (hx0 : 0 ≤ x j) (hx1 : x j ≤ 1) :
    ∑ a, p a * importanceEstimate j x p a ^ 2 ≤ x j / p j := by
  rw [sum_mul_importanceEstimate_sq j hp]
  exact div_le_div_of_nonneg_right (by nlinarith) hp.le

/-- **Second moment of an Exp4 arm estimate. For $K \ge 1$ arms, $N \ge 1$ experts,
$\gamma \in (0, 1]$, any advice, a history of $t$ rounds and rewards $x_1, \dots, x_K \in [0, 1]$ of
the next round: with $p_a$ the probability that Exp4 plays arm $a$ at this history, which is at
least $\gamma / K > 0$, the importance-weighted estimate of each arm $j$ satisfies
$\sum_a p_a \hat x_j(a)^2 \le x_j / p_j$:**
$$
\sum_{a=1}^K p_a \, \hat x_j(a)^2 \le \frac{x_j}{p_j}.
$$

Source: P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, *The Nonstochastic Multiarmed Bandit
Problem*, SIAM Journal on Computing 32(1) (2002), 48–77, Section 7, Theorem 7.1 and its proof, in
substance. -/
theorem sum_mul_importanceEstimate_sq_le_exp4 [NeZero K] [NeZero N] (γ : Set.Ioc (0 : ℝ) 1)
    (ξ : ℕ → Fin N → PMF (Fin K)) (t : ℕ) (h : Fin t → Fin K × ℝ) {x : Fin K → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (j : Fin K) :
    ∑ a, (exp4 γ ξ t h a).toReal *
        importanceEstimate j x (fun b ↦ (exp4 γ ξ t h b).toReal) a ^ 2 ≤
      x j / (exp4 γ ξ t h j).toReal := by
  refine sum_mul_importanceEstimate_sq_le (p := fun b ↦ (exp4 γ ξ t h b).toReal) j ?_
    (hx j).1 (hx j).2
  rw [exp4_apply_toReal]
  exact exp4Prob_pos γ.2.1 γ.2.2 _ _ j

end Cslib.MachineLearning.Bandit.Adversarial
