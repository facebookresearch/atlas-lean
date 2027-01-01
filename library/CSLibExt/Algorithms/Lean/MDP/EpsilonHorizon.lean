/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The ε-horizon time of a discounted Markov decision process

For a finite stochastic Markov decision process `M`, a history-dependent randomized policy `π`
(`HistoryPolicy`) and an initial state `s₀`, the `T`-step discounted return
`HistoryPolicy.truncatedDiscountedValue M hM π s₀ γ T` is the expectation, under the trajectory
law `HistoryPolicy.law` of the histories with `T` transitions, of the discounted return
`∑ k < T, γ ^ k * r(s_k, a_k)` of their first `T` steps (`History.discountedReturn`). It is the
`T`-th partial sum of the series that defines the discounted value `HistoryPolicy.discountedValue`
(`HistoryPolicy.truncatedDiscountedValue_eq_sum`), so for `0 ≤ γ < 1` the `T`-step returns
converge to the discounted value (`HistoryPolicy.tendsto_truncatedDiscountedValue`).

## Main definitions

* `epsilonHorizonTime Rmax γ ε`: the ε-horizon time `(1 - γ)⁻¹ * log (Rmax / (ε * (1 - γ)))`.
* `HistoryPolicy.truncatedDiscountedValue`: the `T`-step discounted return of a policy.

## Main results

* `HistoryPolicy.epsilon_horizon_truncation` (Kearns and Singh, Lemma 2): let the reward at each
  state `i` be `R i` whatever the action, with `0 ≤ R i ≤ Rmax`, and let `0 ≤ γ < 1`, `ε > 0`.
  Then for every history-dependent randomized policy and every initial state the `T`-step returns
  converge to the discounted value; and for every `T` with `Rmax ≤ ε * (1 - γ)` or `T` at least
  the ε-horizon time, the `T`-step return from every state is at most the discounted value, which
  is at most the `T`-step return plus `ε`.

It rests on two bounds for rewards `r(s, a)` that may depend on the action,
`HistoryPolicy.truncatedDiscountedValue_le_discountedValue` (for `r ≥ 0`) and
`HistoryPolicy.discountedValue_le_truncatedDiscountedValue_add` (for `r ≤ C`, the discounted tail
after `T` steps is at most `C * γ ^ T / (1 - γ)`), and on
`mul_pow_div_le_of_epsilonHorizonTime_le`: `Rmax * γ ^ T / (1 - γ) ≤ ε` once `T` reaches the
ε-horizon time, as `γ ^ T ≤ exp (-(1 - γ) * T)`.

## References

* M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time", *Machine
  Learning* 49 (2002), 209–232: Definitions 3 and 4, Lemma 2 and equations (9)–(14).
* A. L. Strehl, L. Li and M. L. Littman, "Reinforcement Learning in Finite MDPs: PAC Analysis",
  *Journal of Machine Learning Research* 10 (2009), 2413–2444: the proof of Theorem 10 applies
  Lemma 2 of Kearns and Singh with rewards in the unit interval.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

/-- **Epsilon-horizon time of a discounted Markov decision process.** For real numbers
$R_{\max}$, $\gamma$ and $\varepsilon$, the $\varepsilon$-horizon time is
$$\frac{1}{1-\gamma}\,\log\frac{R_{\max}}{\varepsilon(1-\gamma)},$$
where $\log$ is the natural logarithm, a quotient by $0$ is $0$, $\log 0 = 0$, and
$\log(-x) = \log x$.

Source: M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time",
*Machine Learning* 49 (2002), 209–232, Section 4: the lower bound on $T$ in Lemma 2, which they
call the $\varepsilon$-horizon time of a discounted MDP whose payoff means lie between $0$ and
$R_{\max}$. -/
noncomputable def epsilonHorizonTime (Rmax γ ε : ℝ) : ℝ :=
  (1 - γ)⁻¹ * Real.log (Rmax / (ε * (1 - γ)))

-- `γ ^ T ≤ exp (-(1 - γ) * T)` for `γ ≥ 0`, from `γ ≤ exp (γ - 1)`.
private theorem pow_le_exp_neg {γ : ℝ} (hγ0 : 0 ≤ γ) (T : ℕ) :
    γ ^ T ≤ Real.exp (-((1 - γ) * T)) := by
  calc γ ^ T ≤ Real.exp (γ - 1) ^ T :=
        pow_le_pow_left₀ hγ0 (by linarith [Real.add_one_le_exp (γ - 1)]) T
    _ = Real.exp (-((1 - γ) * T)) := by
        rw [← Real.exp_nat_mul]
        ring_nf

-- Once `Rmax ≤ ε * (1 - γ)` or `T` is at least the ε-horizon time, `Rmax * γ ^ T / (1 - γ) ≤ ε`.
theorem mul_pow_div_le_of_epsilonHorizonTime_le {Rmax γ ε : ℝ} (hR : 0 ≤ Rmax) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hε : 0 < ε) {T : ℕ}
    (hT : Rmax ≤ ε * (1 - γ) ∨ epsilonHorizonTime Rmax γ ε ≤ T) :
    Rmax * γ ^ T / (1 - γ) ≤ ε := by
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  rw [div_le_iff₀ h1γ]
  by_cases hsmall : Rmax ≤ ε * (1 - γ)
  · calc Rmax * γ ^ T ≤ Rmax * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hγ0 hγ1.le) hR
      _ ≤ ε * (1 - γ) := by rw [mul_one]; exact hsmall
  · have hT' : epsilonHorizonTime Rmax γ ε ≤ T := hT.resolve_left hsmall
    have hεγ : 0 < ε * (1 - γ) := mul_pos hε h1γ
    have hx : 0 < Rmax / (ε * (1 - γ)) := div_pos (hεγ.trans (not_le.1 hsmall)) hεγ
    have hlog : Real.log (Rmax / (ε * (1 - γ))) ≤ (1 - γ) * T := by
      rw [epsilonHorizonTime, inv_mul_le_iff₀ h1γ] at hT'
      exact hT'
    have hexp : Rmax ≤ Real.exp ((1 - γ) * T) * (ε * (1 - γ)) :=
      (div_le_iff₀ hεγ).1 ((Real.log_le_iff_le_exp hx).1 hlog)
    calc Rmax * γ ^ T ≤ Rmax * Real.exp (-((1 - γ) * T)) :=
          mul_le_mul_of_nonneg_left (pow_le_exp_neg hγ0 T) hR
      _ ≤ ε * (1 - γ) := by
          rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
          linarith

namespace History

variable {S A : Type u}

-- The discounted return `∑ k < t, γ ^ k * r(s_k, a_k)` of the first `t` steps of a history
-- `(s₀, a₀, s₁, …, a_{t-1}, s_t)` with `t` transitions; the last state earns nothing.
noncomputable def discountedReturn (M : MDP S A ℝ) (γ : ℝ) : (t : ℕ) → History S A t → ℝ
  | 0, _ => 0
  | t + 1, h => discountedReturn M γ t h.1 + γ ^ t * M.reward (last t h.1) h.2.1

end History

namespace HistoryPolicy

variable {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {available : S → Set A}

/-- **T-step discounted return of a policy in a Markov decision process.** Let $M$ be a
stochastic Markov decision process with finitely many states and actions, rewards $r(s, a)$ and
transition probabilities $P(s, a, s')$, let $\pi$ be a history-dependent randomized policy, $s_0$
a state, $\gamma$ a real number and $T$ a natural number. The $T$-step discounted return of $\pi$
from $s_0$ is the expectation, over the histories $(s_0, a_0, s_1, \dots, a_{T-1}, s_T)$ of $T$
transitions drawn from the trajectory law of $\pi$ started at $s_0$, which gives a history from
$s_0$ the product of the policy's action probabilities and the transition probabilities along it,
of the discounted return $\sum_{k=0}^{T-1} \gamma^k r(s_k, a_k)$ of their first $T$ steps, the
empty sum $0$ when $T = 0$.

Source: M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time",
*Machine Learning* 49 (2002), 209–232, Definitions 3 and 4, equations (4) and (6), where payoffs
are attached to states and policies are stationary and deterministic. -/
noncomputable def truncatedDiscountedValue (M : MDP S A ℝ) (hM : M.Stochastic)
    (π : HistoryPolicy available) (s₀ : S) (γ : ℝ) (T : ℕ) : ℝ :=
  ∑ h : History S A T, (law M hM π s₀ T h).toReal * History.discountedReturn M γ T h

variable (M : MDP S A ℝ) (hM : M.Stochastic) (π : HistoryPolicy available) (s₀ : S)

-- The real masses of the trajectory law at each time sum to `1`.
private theorem sum_law_toReal (t : ℕ) :
    ∑ h : History S A t, (law M hM π s₀ t h).toReal = 1 :=
  (isRowStochastic_ofPMF (fun _ : Unit => law M hM π s₀ t)).2 ()

-- The `T`-step discounted return is the `T`-th partial sum of the series of discounted expected
-- stage rewards that defines `discountedValue`.
theorem truncatedDiscountedValue_eq_sum (γ : ℝ) (T : ℕ) :
    truncatedDiscountedValue M hM π s₀ γ T =
      ∑ t ∈ Finset.range T, γ ^ t * expectedReward M hM π s₀ t := by
  induction T with
  | zero => simp [truncatedDiscountedValue, History.discountedReturn]
  | succ T ih =>
    rw [Finset.sum_range_succ, ← ih]
    change (∑ p : History S A T × (A × S), (law M hM π s₀ (T + 1) p).toReal *
        (History.discountedReturn M γ T p.1 + γ ^ T * M.reward (History.last T p.1) p.2.1)) = _
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [truncatedDiscountedValue, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← sum_law_succ_toReal M hM π s₀ T x, Finset.sum_mul]
    · rw [expectedReward, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring

omit [DecidableEq S] in
/-- **Every reward of a Markov decision process with finitely many states and actions is at most,
in absolute value, the sum of the absolute values of all its rewards.** Let a Markov decision
process have finitely many states and actions and real rewards $r(s, a)$. Then
$|r(s, a)| \le \sum_{s'} \sum_{a'} |r(s', a')|$ for every state $s$ and every action $a$.

Source: derived here. -/
theorem abs_reward_le_sum (s : S) (a : A) :
    |M.reward s a| ≤ ∑ s', ∑ a', |M.reward s' a'| :=
  (Finset.single_le_sum (f := fun a' => |M.reward s a'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ a)).trans
    (Finset.single_le_sum (f := fun s' => ∑ a', |M.reward s' a'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s))

private theorem summable_discountedReward {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Summable fun t : ℕ => γ ^ t * expectedReward M hM π s₀ t :=
  (summable_abs_discountedReward M hM π s₀ hγ0 hγ1 (abs_reward_le_sum M)).of_abs

private theorem expectedReward_nonneg (hr : ∀ s a, 0 ≤ M.reward s a) (t : ℕ) :
    0 ≤ expectedReward M hM π s₀ t :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (hr _ _)

private theorem expectedReward_le {C : ℝ} (hC : ∀ s a, M.reward s a ≤ C) (t : ℕ) :
    expectedReward M hM π s₀ t ≤ C := by
  calc expectedReward M hM π s₀ t
      ≤ ∑ p : History S A t × (A × S), (law M hM π s₀ (t + 1) p).toReal * C :=
        Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (hC _ _) ENNReal.toReal_nonneg
    _ = C := by
        rw [← Finset.sum_mul]
        change (∑ h : History S A (t + 1), (law M hM π s₀ (t + 1) h).toReal) * C = C
        rw [sum_law_toReal, one_mul]

-- For `0 ≤ γ < 1` the `T`-step discounted returns converge to the discounted value.
theorem tendsto_truncatedDiscountedValue {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Tendsto (fun T : ℕ => truncatedDiscountedValue M hM π s₀ γ T) atTop
      (𝓝 (discountedValue M hM π s₀ γ)) := by
  simp_rw [truncatedDiscountedValue_eq_sum]
  exact (summable_discountedReward M hM π s₀ hγ0 hγ1).hasSum.tendsto_sum_nat

-- The discounted value splits into the `T`-step return and the discounted tail after `T` steps.
private theorem discountedValue_eq_add_tail {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (T : ℕ) :
    discountedValue M hM π s₀ γ = truncatedDiscountedValue M hM π s₀ γ T +
      ∑' k : ℕ, γ ^ (k + T) * expectedReward M hM π s₀ (k + T) := by
  rw [truncatedDiscountedValue_eq_sum]
  exact ((summable_discountedReward M hM π s₀ hγ0 hγ1).sum_add_tsum_nat_add T).symm

-- With nonnegative rewards, the `T`-step return is at most the discounted value.
theorem truncatedDiscountedValue_le_discountedValue {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr : ∀ s a, 0 ≤ M.reward s a) (T : ℕ) :
    truncatedDiscountedValue M hM π s₀ γ T ≤ discountedValue M hM π s₀ γ := by
  rw [discountedValue_eq_add_tail M hM π s₀ hγ0 hγ1 T]
  exact le_add_of_nonneg_right (tsum_nonneg fun k =>
    mul_nonneg (pow_nonneg hγ0 _) (expectedReward_nonneg M hM π s₀ hr _))

-- With rewards at most `C`, the discounted tail after `T` steps is at most `C * γ ^ T / (1 - γ)`.
theorem discountedValue_le_truncatedDiscountedValue_add {γ C : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hC : ∀ s a, M.reward s a ≤ C) (T : ℕ) :
    discountedValue M hM π s₀ γ ≤
      truncatedDiscountedValue M hM π s₀ γ T + C * γ ^ T / (1 - γ) := by
  rw [discountedValue_eq_add_tail M hM π s₀ hγ0 hγ1 T]
  refine add_le_add le_rfl ?_
  have htail : Summable fun k : ℕ => γ ^ (k + T) * expectedReward M hM π s₀ (k + T) :=
    (summable_nat_add_iff T).2 (summable_discountedReward M hM π s₀ hγ0 hγ1)
  have hgeom : Summable fun k : ℕ => γ ^ T * C * γ ^ k :=
    (summable_geometric_of_lt_one hγ0 hγ1).mul_left _
  calc ∑' k : ℕ, γ ^ (k + T) * expectedReward M hM π s₀ (k + T)
      ≤ ∑' k : ℕ, γ ^ T * C * γ ^ k := by
        refine htail.tsum_le_tsum (fun k => ?_) hgeom
        calc γ ^ (k + T) * expectedReward M hM π s₀ (k + T) ≤ γ ^ (k + T) * C :=
              mul_le_mul_of_nonneg_left (expectedReward_le M hM π s₀ hC _) (pow_nonneg hγ0 _)
          _ = γ ^ T * C * γ ^ k := by ring
    _ = C * γ ^ T / (1 - γ) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hγ0 hγ1, div_eq_mul_inv]
        ring

/-- **Epsilon-horizon time truncation.** Let $M$ be a stochastic Markov decision process with
finitely many states and actions whose reward at each state $i$ is $R(i)$ whatever the action, with
$0 \le R(i) \le R_{\max}$; let $0 \le \gamma < 1$ and $\varepsilon > 0$, and let $\pi$ be any
history-dependent randomized policy, which may be restricted to given sets of available actions at
each state. For a state $i$ and $T \in \mathbb{N}$ let $V^\pi(i, T)$ be the $T$-step discounted
return of $\pi$ from $i$: the expectation of $R(i_1) + \gamma R(i_2) + \dots + \gamma^{T-1} R(i_T)$
over the paths $i_1 = i, i_2, i_3, \dots$ of $\pi$ started at $i$, which is $0$ for $T = 0$. Then,
with no condition on $T$, for every state $i$ the limit $V^\pi(i) = \lim_{T \to \infty} V^\pi(i, T)$
exists and is the discounted value $\sum_{t \ge 0} \gamma^t \, \mathbb{E}[R(i_{t+1})]$ of $\pi$ from
$i$. Moreover, for every $T \in \mathbb{N}$ such that $R_{\max} \le \varepsilon(1-\gamma)$ or
$$T \ge \frac{1}{1-\gamma}\,\log\frac{R_{\max}}{\varepsilon(1-\gamma)},$$
the $\varepsilon$-horizon time with $\log$ the natural logarithm, every state $i$ satisfies
$$V^\pi(i, T) \le V^\pi(i) \le V^\pi(i, T) + \varepsilon.$$
With no states, both conclusions hold vacuously.

Source: [M. Kearns and S. Singh, *Near-Optimal Reinforcement Learning in Polynomial Time*
(Section 4, Lemma 2 and its proof, equations (9)–(14), pp. 215–216)][kearns2002nearoptimal], for
any policy of their model, whose policies map states to actions (Definition 2, p. 212) and whose
payoffs are random, attached to states, with means $R(i)$ between $0$ and $R_{\max}$ through which
the returns are defined (Definitions 1 and 4, pp. 211–212); the rewards here are those means. The
source defines $V^\pi(i)$ as the limit of the $T$-step returns (p. 213); that this limit exists is
derived here. For $R_{\max} = 0$ the source's logarithm is undefined; that case, and the statement
for history-dependent randomized policies, restricted to available actions or not, are derived
here. -/
theorem epsilon_horizon_truncation {R : S → ℝ} {Rmax γ ε : ℝ}
    (hR : ∀ s a, M.reward s a = R s) (hR0 : ∀ s, 0 ≤ R s) (hRmax : ∀ s, R s ≤ Rmax)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hε : 0 < ε) :
    (∀ i : S, Tendsto (fun T : ℕ => truncatedDiscountedValue M hM π i γ T) atTop
        (𝓝 (discountedValue M hM π i γ))) ∧
      ∀ T : ℕ, (Rmax ≤ ε * (1 - γ) ∨ epsilonHorizonTime Rmax γ ε ≤ T) → ∀ i : S,
        truncatedDiscountedValue M hM π i γ T ≤ discountedValue M hM π i γ ∧
          discountedValue M hM π i γ ≤ truncatedDiscountedValue M hM π i γ T + ε := by
  have hr0 : ∀ s a, 0 ≤ M.reward s a := fun s a => (hR s a).symm ▸ hR0 s
  have hrmax : ∀ s a, M.reward s a ≤ Rmax := fun s a => (hR s a).symm ▸ hRmax s
  refine ⟨fun i => tendsto_truncatedDiscountedValue M hM π i hγ0 hγ1, fun T hT i =>
    ⟨truncatedDiscountedValue_le_discountedValue M hM π i hγ0 hγ1 hr0 T, ?_⟩⟩
  calc discountedValue M hM π i γ
      ≤ truncatedDiscountedValue M hM π i γ T + Rmax * γ ^ T / (1 - γ) :=
        discountedValue_le_truncatedDiscountedValue_add M hM π i hγ0 hγ1 hrmax T
    _ ≤ truncatedDiscountedValue M hM π i γ T + ε :=
        add_le_add le_rfl (mul_pow_div_le_of_epsilonHorizonTime_le ((hR0 i).trans (hRmax i)) hγ0
          hγ1 hε hT)

end HistoryPolicy

end Cslib.Algorithms.Lean.MarkovDecision
