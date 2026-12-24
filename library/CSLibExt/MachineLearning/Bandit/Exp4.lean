/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.ObliviousAdversarial
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The Exp4 algorithm

Exp4 is a policy for a $K$-armed oblivious adversarial bandit that takes the advice of $N$
experts. Each expert recommends, in each round, a probability vector on the arms, and the experts
are fixed before play. Exp4 keeps an exponential weight for each expert, plays a mixture of the
experts' recommendations with the uniform distribution, and updates the weights with
importance-weighted estimates of the experts' rewards.

## Main definitions

* The Exp4 policy with parameter $\gamma \in (0, 1]$ and given experts.
* Undocumented helpers: the probabilities with which Exp4 plays the arms, given the advice of the
  round and the estimated cumulative rewards of the experts, and these estimates after a history.

## Main statements

* The probabilities form a probability distribution on the arms, and each is at least
  $\gamma / K$.

## Conventions

Rounds, arms and experts are counted from $0$, as rounds and arms are for every policy of the
oblivious adversarial bandit model: the source's round $t$ is stored as $t - 1$, its arm $j$ as
$j - 1$ and its expert $i$ as $i - 1$. The source's rewards lie in $[0, 1]$; the rewards of a
history may be any real numbers, as for every policy of the model. An expert's advice in a round
is a probability mass function on the arms. The weights are kept in the closed form
$w_i(t) = \exp\big(\frac{\gamma}{K} \sum_{s < t} \hat y_i(s)\big)$, which is the source's update.

## References

* [Auer, Cesa-Bianchi, Freund and Schapire, *The Nonstochastic Multiarmed Bandit Problem*
  (Section 2, pp. 51–52; Section 7, p. 65; Figure 5, p. 66)][auer2002nonstochastic].
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.Bandit.Adversarial

variable {K N : ℕ}

/- The probabilities with which Exp4 with parameter `γ` plays the arms, given the advice `ζ` of
the experts in the round and their estimated cumulative rewards `S`: with the weights
`w i = exp (γ / K * S i)`, the arm `j` gets `(1 - γ) * ∑ i, w i / ∑ l, w l * ζ i j + γ / K`. -/
@[nolint docBlame]
noncomputable def exp4Prob (γ : ℝ) (ζ : Fin N → PMF (Fin K)) (S : Fin N → ℝ) (j : Fin K) : ℝ :=
  (1 - γ) * ∑ i, Real.exp (γ / K * S i) / (∑ l, Real.exp (γ / K * S l)) * (ζ i j).toReal +
    γ / K

/- The estimated cumulative rewards of the experts after a history of `t` rounds, for Exp4 with
parameter `γ` and the experts `ξ`: in each round, expert `i` gains its advice for the arm played
times the importance-weighted reward of that arm, the observed reward divided by the probability
of the arm. -/
@[nolint docBlame]
noncomputable def exp4Est (γ : ℝ) (ξ : ℕ → Fin N → PMF (Fin K)) :
    (t : ℕ) → (Fin t → Fin K × ℝ) → Fin N → ℝ
  | 0, _ => 0
  | t + 1, h => fun i ↦ exp4Est γ ξ t (Fin.init h) i +
      (ξ t i (h (Fin.last t)).1).toReal *
        ((h (Fin.last t)).2 / exp4Prob γ (ξ t) (exp4Est γ ξ t (Fin.init h)) (h (Fin.last t)).1)

/- Each probability is at least `γ / K` when `γ ≤ 1`. -/
theorem exp4Prob_ge {γ : ℝ} (hγ1 : γ ≤ 1) (ζ : Fin N → PMF (Fin K)) (S : Fin N → ℝ)
    (j : Fin K) : γ / K ≤ exp4Prob γ ζ S j := by
  have hs : 0 ≤ ∑ i, Real.exp (γ / K * S i) / (∑ l, Real.exp (γ / K * S l)) * (ζ i j).toReal :=
    sum_nonneg fun i _ ↦ mul_nonneg
      (div_nonneg (Real.exp_pos _).le (sum_nonneg fun l _ ↦ (Real.exp_pos _).le))
      ENNReal.toReal_nonneg
  have := mul_nonneg (sub_nonneg.2 hγ1) hs
  unfold exp4Prob
  linarith

theorem exp4Prob_pos [NeZero K] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (ζ : Fin N → PMF (Fin K))
    (S : Fin N → ℝ) (j : Fin K) : 0 < exp4Prob γ ζ S j := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
  exact (div_pos hγ0 hK).trans_le (exp4Prob_ge hγ1 ζ S j)

/- The probabilities sum to `1`, with at least one arm and one expert. -/
theorem sum_exp4Prob [NeZero K] [NeZero N] (γ : ℝ) (ζ : Fin N → PMF (Fin K)) (S : Fin N → ℝ) :
    ∑ j, exp4Prob γ ζ S j = 1 := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  have hW : (∑ l, Real.exp (γ / K * S l)) ≠ 0 :=
    (sum_pos (fun l _ ↦ Real.exp_pos _) univ_nonempty).ne'
  have hζ : ∀ i, ∑ j, (ζ i j).toReal = 1 := fun i ↦ by
    simpa [PMF.expect_eq_sum] using PMF.expect_const (ζ i) 1
  have hw : ∑ i, Real.exp (γ / K * S i) / (∑ l, Real.exp (γ / K * S l)) = 1 := by
    rw [← sum_div, div_self hW]
  simp only [exp4Prob, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum, hζ, mul_one, hw]
  field_simp
  ring

/-- **The Exp4 algorithm.** Let $K \ge 1$ be a number of arms, $N \ge 1$ a number of experts and
$\gamma \in (0, 1]$ a real parameter. Each expert $i \in \{1, \dots, N\}$ is an infinite sequence
$\xi^i(1), \xi^i(2), \dots$ of probability vectors
$\xi^i(t) = (\xi^i_1(t), \dots, \xi^i_K(t)) \in [0, 1]^K$ with $\sum_{j=1}^K \xi^i_j(t) = 1$,
where $\xi^i_j(t)$ is the probability it recommends for playing arm $j$ in round $t$; the experts
are given before play. Exp4 is the policy for the $K$-armed oblivious adversarial bandit that
keeps a weight $w_i(t) > 0$ for each expert, starting from $w_i(1) = 1$, and in each round
$t = 1, 2, \dots$:

1. takes the advice vectors $\xi^1(t), \dots, \xi^N(t)$;
2. sets $W_t = \sum_{i=1}^N w_i(t)$ and, for each arm $j$,
   $p_j(t) = (1 - \gamma) \sum_{i=1}^N w_i(t)\,\xi^i_j(t) / W_t + \gamma / K$;
3. chooses the arm $i_t$ at random according to the probabilities $p_1(t), \dots, p_K(t)$;
4. receives the reward $r_t$ of that arm only;
5. sets, for each arm $j$, $\hat x_j(t) = r_t / p_j(t)$ if $j = i_t$ and $\hat x_j(t) = 0$
   otherwise;
6. sets, for each expert $i$, $\hat y_i(t) = \sum_{j=1}^K \xi^i_j(t)\,\hat x_j(t)$ and
   $w_i(t + 1) = w_i(t) \exp\big(\gamma\,\hat y_i(t) / K\big)$.

The weights and the probabilities $p_j(t)$ are functions of the advice of rounds $1, \dots, t$
and of the history $(i_1, r_1, \dots, i_{t-1}, r_{t-1})$ of the arms chosen and the rewards
observed before round $t$, and $p_j(t) \ge \gamma / K > 0$, so $\hat x_j(t)$ is well defined.
Exp4 is the policy that, in round $t$ and at that history, chooses arm $j$ with probability
$p_j(t)$. The source's rewards lie in $[0, 1]$; here, as for every policy of the model, the
rewards of a history may be any real numbers, and on a reward table with rewards in $[0, 1]$ the
reward $r_t$ is the entry of the table for the arm $i_t$ in round $t$. In the formal statement,
rounds, arms and experts are counted from $0$, the round $t$, the arm $j$ and the expert $i$ being
stored as $t - 1$, $j - 1$ and $i - 1$.

Source: [Auer, Cesa-Bianchi, Freund and Schapire, *The Nonstochastic Multiarmed Bandit Problem*
(Section 2, pp. 51–52; Section 7, p. 65; Figure 5, p. 66)][auer2002nonstochastic]. -/
noncomputable def exp4 [NeZero K] [NeZero N] (γ : Set.Ioc (0 : ℝ) 1)
    (ξ : ℕ → Fin N → PMF (Fin K)) : Policy K := fun t h ↦
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (exp4Prob γ (ξ t) (exp4Est γ ξ t h) j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (exp4Prob_pos γ.2.1 γ.2.2 _ _ j).le,
      sum_exp4Prob, ENNReal.ofReal_one])

theorem exp4_apply_toReal [NeZero K] [NeZero N] (γ : Set.Ioc (0 : ℝ) 1)
    (ξ : ℕ → Fin N → PMF (Fin K)) (t : ℕ) (h : Fin t → Fin K × ℝ) (j : Fin K) :
    (exp4 γ ξ t h j).toReal = exp4Prob γ (ξ t) (exp4Est γ ξ t h) j := by
  rw [exp4, PMF.ofFintype_apply, ENNReal.toReal_ofReal (exp4Prob_pos γ.2.1 γ.2.2 _ _ j).le]

theorem exp4Est_zero (γ : ℝ) (ξ : ℕ → Fin N → PMF (Fin K)) (h : Fin 0 → Fin K × ℝ) :
    exp4Est γ ξ 0 h = 0 :=
  rfl

theorem exp4Est_snoc (γ : ℝ) (ξ : ℕ → Fin N → PMF (Fin K)) {t : ℕ} (h : Fin t → Fin K × ℝ)
    (q : Fin K × ℝ) :
    exp4Est γ ξ (t + 1) (Fin.snoc h q) = fun i ↦ exp4Est γ ξ t h i +
      (ξ t i q.1).toReal * (q.2 / exp4Prob γ (ξ t) (exp4Est γ ξ t h) q.1) := by
  simp only [exp4Est, Fin.init_snoc, Fin.snoc_last]

end Cslib.MachineLearning.Bandit.Adversarial
