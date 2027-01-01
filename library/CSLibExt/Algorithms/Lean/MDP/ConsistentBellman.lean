/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.QBellman

/-!
# The consistent Bellman operator and action gaps

For a finite Markov decision process with stochastic transitions and discount $0 \le \gamma < 1$,
the consistent Bellman operator acts on action values $Q$ by

$$(T_C Q)(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s')\, q_{s'},$$

where $q_{s'} = \max_b Q(s', b)$ for $s' \ne s$ and $q_s = Q(s, a)$: a transition back to the same
state keeps the action that was taken instead of maximizing. This file proves that $T_C$ is a
$\gamma$-contraction in the sup metric, and that its fixed point $Q_C$ satisfies

$$Q_C(s, a) - V^*(s) = \frac{Q^*(s, a) - V^*(s)}{1 - \gamma P(s, a, s)},$$

where $Q^*$ and $V^*$ are the optimal action values and values. So the state maxima of $Q_C$ are
the optimal values, the optimal actions are those of $Q^*$, and every action gap
$V^*(s) - Q^*(s, a)$ is multiplied by $1 / (1 - \gamma P(s, a, s)) \ge 1$.

## Implementation notes

The formula is proved by checking that its right side, added to $V^*(s)$, is a fixed point of
$T_C$: its state maxima are $V^*$, since $Q^* \le V^*$ with equality at an optimal action, and
$Q^*(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') V^*(s')$. Uniqueness of the fixed point then
gives the formula.

## References

* M. G. Bellemare, G. Ostrovski, A. Guez, P. S. Thomas and R. Munos, *Increasing the Action Gap:
  New Operators for Reinforcement Learning*, AAAI 2016 (not read; unverified), as background on
  the consistent Bellman operator.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-- **Consistent Bellman operator.** Let $M$ be a Markov decision process with finitely many
states $S$, a nonempty finite set of actions $A$, real rewards $r(s, a)$ and real transition
probabilities $P(s, a, s')$, and let $\gamma$ be a real number. The consistent Bellman operator
sends an action-value function $Q : S \times A \to \mathbb{R}$ to

$$(T_C Q)(s, a) = r(s, a) + \gamma\, P(s, a, s)\, Q(s, a) +
  \gamma \sum_{s' \ne s} P(s, a, s') \max_{b} Q(s', b),$$

which differs from the Bellman optimality operator on action values only in the transition from
$s$ back to itself, where the action $a$ is kept instead of maximized over.

Source: derived here. Background: M. G. Bellemare, G. Ostrovski, A. Guez, P. S. Thomas and
R. Munos, *Increasing the Action Gap: New Operators for Reinforcement Learning*, AAAI 2016
(not read; unverified). -/
noncomputable def consistentBellman (M : MDP S A ℝ) (γ : ℝ) (Q : S × A → ℝ) : S × A → ℝ :=
  fun p => M.reward p.1 p.2 + γ * ∑ s', M.prob p.1 p.2 s' * (if s' = p.1 then Q p else qMax Q s')

variable {M : MDP S A ℝ} {γ : ℝ}

-- The consistent operator contracts by `γ` in the sup metric.
theorem consistentBellman_contracting (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ContractingWith γ.toNNReal (consistentBellman M γ) := by
  refine ⟨Real.toNNReal_lt_one.2 hγ1, LipschitzWith.of_dist_le_mul fun Q Q' => ?_⟩
  rw [Real.coe_toNNReal γ hγ0, dist_pi_le_iff (by positivity)]
  rintro ⟨s, a⟩
  rw [Real.dist_eq]
  have h : ∀ p, |Q p - Q' p| ≤ dist Q Q' := fun p => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist Q Q' p
  have hterm : ∀ s', |(if s' = s then Q (s, a) else qMax Q s') -
      (if s' = s then Q' (s, a) else qMax Q' s')| ≤ dist Q Q' := fun s' => by
    split_ifs
    · exact h (s, a)
    · exact abs_qMax_sub_le h s'
  have e : consistentBellman M γ Q (s, a) - consistentBellman M γ Q' (s, a) =
      γ * ∑ s', M.prob s a s' * ((if s' = s then Q (s, a) else qMax Q s') -
        (if s' = s then Q' (s, a) else qMax Q' s')) := by
    simp only [consistentBellman, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e, abs_mul, abs_of_nonneg hγ0]
  refine mul_le_mul_of_nonneg_left ?_ hγ0
  calc |∑ s', M.prob s a s' * ((if s' = s then Q (s, a) else qMax Q s') -
        (if s' = s then Q' (s, a) else qMax Q' s'))|
      ≤ ∑ s', M.prob s a s' * dist Q Q' := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ => ?_)
        rw [abs_mul, abs_of_nonneg (hM.1 s a s')]
        exact mul_le_mul_of_nonneg_left (hterm s') (hM.1 s a s')
    _ = dist Q Q' := by rw [← Finset.sum_mul, hM.2 s a, one_mul]

-- The fixed point `Q_C` of the consistent operator.
@[nolint docBlame]
noncomputable def consistentQ (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) : S × A → ℝ :=
  ContractingWith.fixedPoint _ (consistentBellman_contracting hM hγ0 hγ1)

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
include hM hγ0 hγ1

omit [DecidableEq S] [Fintype A] [Nonempty A] in
private theorem one_sub_mul_prob_pos (s : S) (a : A) : 0 < 1 - γ * M.prob s a s := by
  have hp : M.prob s a s ≤ 1 := by
    rw [← hM.2 s a]
    exact Finset.single_le_sum (fun s' _ => hM.1 s a s') (Finset.mem_univ s)
  have : γ * M.prob s a s ≤ γ := mul_le_of_le_one_right hγ0 hp
  linarith

omit [DecidableEq S] in
private theorem optimalQ_le_optimalValue (s : S) (a : A) :
    optimalQ M γ hM hγ0 hγ1 (s, a) ≤ optimalValue M γ hM hγ0 hγ1 s := by
  rw [← qMax_optimalQ hM hγ0 hγ1]
  exact Finset.le_sup' (fun b => optimalQ M γ hM hγ0 hγ1 (s, b)) (Finset.mem_univ a)

-- The candidate `V*(s) + (Q*(s, a) - V*(s)) / (1 - γ P(s, a, s))`.
private noncomputable def candidate : S × A → ℝ := fun p =>
  optimalValue M γ hM hγ0 hγ1 p.1 +
    (optimalQ M γ hM hγ0 hγ1 p - optimalValue M γ hM hγ0 hγ1 p.1) / (1 - γ * M.prob p.1 p.2 p.1)

omit [DecidableEq S] in
private theorem candidate_le (s : S) (a : A) :
    candidate hM hγ0 hγ1 (s, a) ≤ optimalValue M γ hM hγ0 hγ1 s := by
  have hc := one_sub_mul_prob_pos hM hγ0 hγ1 s a
  have hq := optimalQ_le_optimalValue hM hγ0 hγ1 s a
  have : (optimalQ M γ hM hγ0 hγ1 (s, a) - optimalValue M γ hM hγ0 hγ1 s) /
      (1 - γ * M.prob s a s) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
  simp only [candidate]
  linarith

omit [DecidableEq S] in
private theorem qMax_candidate : qMax (candidate hM hγ0 hγ1) = optimalValue M γ hM hγ0 hγ1 := by
  funext s
  refine le_antisymm (Finset.sup'_le _ _ fun a _ => candidate_le hM hγ0 hγ1 s a) ?_
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun b => optimalQ M γ hM hγ0 hγ1 (s, b))
  have hQa : optimalQ M γ hM hγ0 hγ1 (s, a) = optimalValue M γ hM hγ0 hγ1 s := by
    rw [← qMax_optimalQ hM hγ0 hγ1]
    exact ha.symm
  have hval : candidate hM hγ0 hγ1 (s, a) = optimalValue M γ hM hγ0 hγ1 s := by
    simp only [candidate, hQa, sub_self, zero_div, add_zero]
  rw [← hval]
  exact Finset.le_sup' (fun b => candidate hM hγ0 hγ1 (s, b)) (Finset.mem_univ a)

private theorem consistentBellman_candidate :
    consistentBellman M γ (candidate hM hγ0 hγ1) = candidate hM hγ0 hγ1 := by
  funext p
  obtain ⟨s, a⟩ := p
  set V := optimalValue M γ hM hγ0 hγ1
  set Q := optimalQ M γ hM hγ0 hγ1
  set c := 1 - γ * M.prob s a s
  have hc := one_sub_mul_prob_pos hM hγ0 hγ1 s a
  have hQ : Q (s, a) = M.reward s a + γ * ∑ s', M.prob s a s' * V s' :=
    optimalQ_eq_qValue hM hγ0 hγ1 s a
  have hmax := qMax_candidate hM hγ0 hγ1
  -- the sum splits into the term `s' = s` and the others, all against `V` but for the first
  have hsum : ∑ s', M.prob s a s' *
      (if s' = s then candidate hM hγ0 hγ1 (s, a) else qMax (candidate hM hγ0 hγ1) s') =
      ∑ s', M.prob s a s' * V s' + M.prob s a s * (candidate hM hγ0 hγ1 (s, a) - V s) := by
    rw [hmax]
    have : ∀ s', M.prob s a s' * (if s' = s then candidate hM hγ0 hγ1 (s, a) else V s') =
        M.prob s a s' * V s' +
          (if s' = s then M.prob s a s * (candidate hM hγ0 hγ1 (s, a) - V s) else 0) := by
      intro s'
      split_ifs with h
      · subst h; ring
      · ring
    rw [Finset.sum_congr rfl fun s' _ => this s', Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  simp only [consistentBellman]
  rw [hsum]
  have hcand : candidate hM hγ0 hγ1 (s, a) = V s + (Q (s, a) - V s) / c := rfl
  rw [hcand, mul_add, ← add_assoc, ← hQ, add_sub_cancel_left]
  have hc' : c ≠ 0 := hc.ne'
  field_simp
  simp only [c]
  ring

/-- **The consistent Bellman operator increases action gaps.** Let $M$ be a Markov decision process
with finitely many states $S$, a nonempty finite set of actions $A$, real rewards $r(s, a)$ and
transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and let
$0 \le \gamma < 1$. Let $Q^*$ be the optimal action values, the fixed point of the Bellman
optimality operator on action values, and $V^*$ the optimal values, the fixed point of the Bellman
optimality operator, so that $\max_a Q^*(s, a) = V^*(s)$. Let $T_C$ be the consistent Bellman
operator,
$(T_C Q)(s, a) = r(s, a) + \gamma\, P(s, a, s)\, Q(s, a) +
\gamma \sum_{s' \ne s} P(s, a, s') \max_{b} Q(s', b)$. Then:

1. $T_C$ is a contraction with constant $\gamma$ in the sup metric:
   $\|T_C Q - T_C Q'\|_\infty \le \gamma\, \|Q - Q'\|_\infty$ for all action-value functions
   $Q$ and $Q'$; so it has a unique fixed point $Q_C$;
2. for every state $s$ and action $a$, $0 < 1 - \gamma P(s, a, s) \le 1$ and
   $Q_C(s, a) - V^*(s) = \bigl(Q^*(s, a) - V^*(s)\bigr) / \bigl(1 - \gamma P(s, a, s)\bigr)$;
3. $\max_a Q_C(s, a) = V^*(s)$ for every state $s$;
4. the optimal actions are the same: $Q_C(s, a) = V^*(s)$ if and only if $Q^*(s, a) = V^*(s)$;
5. every action gap increases: $V^*(s) - Q^*(s, a) \le V^*(s) - Q_C(s, a)$, the right side being
   the left one multiplied by $1 / (1 - \gamma P(s, a, s)) \ge 1$.

Source: derived here. Background: M. G. Bellemare, G. Ostrovski, A. Guez, P. S. Thomas and
R. Munos, *Increasing the Action Gap: New Operators for Reinforcement Learning*, AAAI 2016
(not read; unverified). -/
theorem consistentBellman_spec :
    ContractingWith γ.toNNReal (consistentBellman M γ) ∧
    consistentBellman M γ (consistentQ M γ hM hγ0 hγ1) = consistentQ M γ hM hγ0 hγ1 ∧
    (∀ Q, consistentBellman M γ Q = Q → Q = consistentQ M γ hM hγ0 hγ1) ∧
    (∀ s a, 0 < 1 - γ * M.prob s a s ∧ 1 - γ * M.prob s a s ≤ 1 ∧
      consistentQ M γ hM hγ0 hγ1 (s, a) - optimalValue M γ hM hγ0 hγ1 s =
        (optimalQ M γ hM hγ0 hγ1 (s, a) - optimalValue M γ hM hγ0 hγ1 s) /
          (1 - γ * M.prob s a s)) ∧
    qMax (consistentQ M γ hM hγ0 hγ1) = optimalValue M γ hM hγ0 hγ1 ∧
    (∀ s a, consistentQ M γ hM hγ0 hγ1 (s, a) = optimalValue M γ hM hγ0 hγ1 s ↔
      optimalQ M γ hM hγ0 hγ1 (s, a) = optimalValue M γ hM hγ0 hγ1 s) ∧
    (∀ s a, optimalValue M γ hM hγ0 hγ1 s - optimalQ M γ hM hγ0 hγ1 (s, a) ≤
      optimalValue M γ hM hγ0 hγ1 s - consistentQ M γ hM hγ0 hγ1 (s, a)) := by
  have hc := consistentBellman_contracting hM hγ0 hγ1
  have heq : candidate hM hγ0 hγ1 = consistentQ M γ hM hγ0 hγ1 :=
    ContractingWith.fixedPoint_unique hc (consistentBellman_candidate hM hγ0 hγ1)
  have hformula : ∀ s a, consistentQ M γ hM hγ0 hγ1 (s, a) - optimalValue M γ hM hγ0 hγ1 s =
      (optimalQ M γ hM hγ0 hγ1 (s, a) - optimalValue M γ hM hγ0 hγ1 s) /
        (1 - γ * M.prob s a s) := fun s a => by
    rw [← heq]
    simp only [candidate]
    ring
  refine ⟨hc, ContractingWith.fixedPoint_isFixedPt hc,
    fun Q h => ContractingWith.fixedPoint_unique hc h,
    fun s a => ⟨one_sub_mul_prob_pos hM hγ0 hγ1 s a,
      by linarith [mul_nonneg hγ0 (hM.1 s a s)], hformula s a⟩,
    heq ▸ qMax_candidate hM hγ0 hγ1, fun s a => ?_, fun s a => ?_⟩
  · have hpos := one_sub_mul_prob_pos hM hγ0 hγ1 s a
    rw [← sub_eq_zero, hformula s a, div_eq_zero_iff, or_iff_left hpos.ne', sub_eq_zero]
  · have hpos := one_sub_mul_prob_pos hM hγ0 hγ1 s a
    have hq := optimalQ_le_optimalValue hM hγ0 hγ1 s a
    have hf := hformula s a
    have hle : 1 - γ * M.prob s a s ≤ 1 := by
      have := mul_nonneg hγ0 (hM.1 s a s)
      linarith
    -- `(Q* - V*) / c ≤ Q* - V*` since `Q* - V* ≤ 0` and `0 < c ≤ 1`
    have hdiv : (optimalQ M γ hM hγ0 hγ1 (s, a) - optimalValue M γ hM hγ0 hγ1 s) /
        (1 - γ * M.prob s a s) ≤
          optimalQ M γ hM hγ0 hγ1 (s, a) - optimalValue M γ hM hγ0 hγ1 s := by
      rw [div_le_iff₀ hpos]
      nlinarith
    linarith

end Cslib.Algorithms.Lean.MarkovDecision
