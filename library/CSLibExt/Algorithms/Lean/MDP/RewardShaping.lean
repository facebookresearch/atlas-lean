/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Potential-based reward shaping and affine changes of rewards

For a finite discounted Markov decision process `M` with discount `0 ≤ γ < 1` and a potential
`Φ : S → ℝ` on the states, the shaped process `shaped M γ Φ` has the same transition probabilities
and the reward `r(s, a) + γ ∑ s', p(s, a, s') Φ(s') - Φ(s)`. Shaping subtracts `Φ` from every
policy value and from the optimal value, subtracts `Φ(s)` from every action value at `s`, and so
keeps the optimal actions and the optimal policies (`shaped_spec`). A positive affine change of the
rewards, `c r + d` with `c > 0` (`affine M c d`), maps every value `V` to `c V + d / (1 - γ)` and
also keeps the optimal actions and policies (`affine_spec`).

## Main results

* `shaped_spec`: potential-based shaping, for every deterministic stationary policy.
* `affine_spec`: positive affine changes of the rewards. The value identity holds for every real
  `c` (`policyValue_affine`), and the optimal-value identity for every `c ≥ 0`
  (`optimalValue_affine`).

## Implementation notes

* The values are main's `policyValue` and `optimalValue` of
  `CSLibExt.Algorithms.Lean.MDP.ValueIteration`, the fixed points of the Bellman operators. Each
  identity is proved by checking a Bellman equation and using its uniqueness
  (`eq_policyValue_of_policyBellman_eq`, `eq_optimalValue_of_bellman_eq`).
* The shaped and affine processes only change the rewards, so they are stochastic when `M` is.
* A finite-horizon, terminal-potential version of the shaping identity is used privately in
  `CSLibExt.Algorithms.Lean.MDP.FiniteHorizonTerminal`.

## References

* A. Y. Ng, D. Harada and S. Russell, *Policy invariance under reward transformations: theory and
  application to reward shaping*, ICML 1999 (not read; unverified).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.RewardShaping

open Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S]

/-! ### The shaped and affine processes -/

-- The process with the shaped reward `r(s, a) + γ ∑ s', p(s, a, s') Φ(s') - Φ(s)`.
@[nolint docBlame]
def shaped (M : MDP S A ℝ) (γ : ℝ) (Φ : S → ℝ) : MDP S A ℝ where
  reward s a := M.reward s a + γ * ∑ s', M.prob s a s' * Φ s' - Φ s
  prob := M.prob

-- The process with the reward `c r(s, a) + d`.
@[nolint docBlame]
def affine (M : MDP S A ℝ) (c d : ℝ) : MDP S A ℝ where
  reward s a := c * M.reward s a + d
  prob := M.prob

-- The shaped process is stochastic when `M` is.
theorem stochastic_shaped {M : MDP S A ℝ} (hM : M.Stochastic) (γ : ℝ) (Φ : S → ℝ) :
    (shaped M γ Φ).Stochastic :=
  hM

-- The affine process is stochastic when `M` is.
theorem stochastic_affine {M : MDP S A ℝ} (hM : M.Stochastic) (c d : ℝ) :
    (affine M c d).Stochastic :=
  hM

/-- A positive scaling and a shift commute with a finite maximum. -/
private theorem sup'_mul_add {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (k : ℝ) : s.sup' hs (fun i => c * f i + k) = c * s.sup' hs f + k := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i hi => ?_
    have := Finset.le_sup' f hi
    nlinarith
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' hs f
    rw [hmax]
    exact Finset.le_sup' (fun i => c * f i + k) hi

/-! ### Action values and Bellman operators -/

-- The action values of the shaped process: `Q'_W(s, a) = Q_{W + Φ}(s, a) - Φ(s)`.
theorem qValue_shaped (M : MDP S A ℝ) (γ : ℝ) (Φ W : S → ℝ) (s : S) (a : A) :
    qValue (shaped M γ Φ) γ W s a = qValue M γ (W + Φ) s a - Φ s := by
  simp only [qValue, shaped, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

-- The Bellman optimality operator of the shaped process.
theorem bellman_shaped [Fintype A] [Nonempty A] (M : MDP S A ℝ) (γ : ℝ) (Φ W : S → ℝ) (s : S) :
    bellman (shaped M γ Φ) γ W s = bellman M γ (W + Φ) s - Φ s := by
  have h := sup'_mul_add Finset.univ Finset.univ_nonempty (qValue M γ (W + Φ) s) zero_le_one
    (-Φ s)
  simp only [one_mul, ← sub_eq_add_neg] at h
  simp only [bellman, qValue_shaped]
  exact h

-- The action values of the affine process at `c W + k`.
theorem qValue_affine {M : MDP S A ℝ} (hM : M.Stochastic) (γ c d k : ℝ) (W : S → ℝ) (s : S)
    (a : A) :
    qValue (affine M c d) γ (fun s' => c * W s' + k) s a = c * qValue M γ W s a + (d + γ * k) := by
  have hsum : ∑ s', M.prob s a s' * (c * W s' + k) = c * ∑ s', M.prob s a s' * W s' + k := by
    calc ∑ s', M.prob s a s' * (c * W s' + k)
        = c * ∑ s', M.prob s a s' * W s' + k * ∑ s', M.prob s a s' := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s' _ => by ring
      _ = c * ∑ s', M.prob s a s' * W s' + k := by rw [hM.2 s a, mul_one]
  simp only [qValue, affine]
  rw [hsum]
  ring

-- The Bellman optimality operator of the affine process at `c W + k`, for `c ≥ 0`.
theorem bellman_affine [Fintype A] [Nonempty A] {M : MDP S A ℝ} (hM : M.Stochastic) (γ : ℝ)
    {c : ℝ} (hc : 0 ≤ c) (d k : ℝ) (W : S → ℝ) (s : S) :
    bellman (affine M c d) γ (fun s' => c * W s' + k) s =
      c * bellman M γ W s + (d + γ * k) := by
  simp only [bellman, qValue_affine hM]
  exact sup'_mul_add Finset.univ Finset.univ_nonempty (qValue M γ W s) hc (d + γ * k)

/-! ### Values -/

section Values

variable {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

include hM hγ0 hγ1

-- Shaping subtracts `Φ` from the value of every policy.
theorem policyValue_shaped (Φ : S → ℝ) (π : S → A) :
    policyValue (shaped M γ Φ) γ (stochastic_shaped hM γ Φ) hγ0 hγ1 π =
      policyValue M γ hM hγ0 hγ1 π - Φ := by
  refine (eq_policyValue_of_policyBellman_eq (stochastic_shaped hM γ Φ) hγ0 hγ1 π ?_).symm
  funext s
  have h := congrFun (policyBellman_policyValue hM hγ0 hγ1 π) s
  simp only [policyBellman] at h ⊢
  rw [qValue_shaped, sub_add_cancel, h, Pi.sub_apply]

-- Shaping subtracts `Φ` from the optimal value.
theorem optimalValue_shaped [Fintype A] [Nonempty A] (Φ : S → ℝ) :
    optimalValue (shaped M γ Φ) γ (stochastic_shaped hM γ Φ) hγ0 hγ1 =
      optimalValue M γ hM hγ0 hγ1 - Φ := by
  refine (eq_optimalValue_of_bellman_eq (stochastic_shaped hM γ Φ) hγ0 hγ1 ?_).symm
  funext s
  rw [bellman_shaped, sub_add_cancel, bellman_optimalValue hM hγ0 hγ1, Pi.sub_apply]

-- A positive affine change maps the value of every policy `V` to `c V + d / (1 - γ)`.
theorem policyValue_affine (c d : ℝ) (π : S → A) :
    policyValue (affine M c d) γ (stochastic_affine hM c d) hγ0 hγ1 π =
      fun s => c * policyValue M γ hM hγ0 hγ1 π s + d / (1 - γ) := by
  have hk : d + γ * (d / (1 - γ)) = d / (1 - γ) := by
    field_simp [(sub_pos.2 hγ1).ne']
    ring
  refine (eq_policyValue_of_policyBellman_eq (stochastic_affine hM c d) hγ0 hγ1 π ?_).symm
  funext s
  have h := congrFun (policyBellman_policyValue hM hγ0 hγ1 π) s
  simp only [policyBellman] at h ⊢
  rw [qValue_affine hM, hk, h]

-- A nonnegative affine change maps the optimal value `V*` to `c V* + d / (1 - γ)`.
theorem optimalValue_affine [Fintype A] [Nonempty A] {c : ℝ} (hc : 0 ≤ c) (d : ℝ) :
    optimalValue (affine M c d) γ (stochastic_affine hM c d) hγ0 hγ1 =
      fun s => c * optimalValue M γ hM hγ0 hγ1 s + d / (1 - γ) := by
  have hk : d + γ * (d / (1 - γ)) = d / (1 - γ) := by
    field_simp [(sub_pos.2 hγ1).ne']
    ring
  refine (eq_optimalValue_of_bellman_eq (stochastic_affine hM c d) hγ0 hγ1 ?_).symm
  funext s
  rw [bellman_affine hM γ hc, hk, bellman_optimalValue hM hγ0 hγ1]

/-! ### The main statements -/

/-- **Potential-based reward shaping keeps the optimal policies.** Let $M$ be a Markov decision
process with a finite set $S$ of states, a finite nonempty set $A$ of actions, real rewards
$r(s, a)$ and transition probabilities $p(s, a, s') \ge 0$ with $\sum_{s'} p(s, a, s') = 1$, and let
$0 \le \gamma < 1$. For a deterministic stationary policy $\pi : S \to A$, let $V^\pi$ be its value,
the unique solution of $V^\pi(s) = r(s, \pi(s)) + \gamma \sum_{s'} p(s, \pi(s), s') V^\pi(s')$,
let $V^\star$ be the optimal value, the unique solution of
$V^\star(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} p(s, a, s') V^\star(s')\bigr)$, and write
$Q_V(s, a) = r(s, a) + \gamma \sum_{s'} p(s, a, s') V(s')$ for the action values against
$V : S \to \mathbb{R}$. For a potential $\Phi : S \to \mathbb{R}$, let $M'$ be the process with the
same transition probabilities and the shaped reward

$$r'(s, a) = r(s, a) + \gamma \sum_{s'} p(s, a, s') \Phi(s') - \Phi(s),$$

and write ${V'}^\pi$, ${V'}^\star$ and $Q'$ for its values and action values. Then:

1. ${V'}^\pi = V^\pi - \Phi$ for every policy $\pi$;
2. $Q'_{{V'}^\pi}(s, a) = Q_{V^\pi}(s, a) - \Phi(s)$ for every policy $\pi$, state $s$ and action
   $a$;
3. ${V'}^\star = V^\star - \Phi$;
4. in every state $s$, an action $a$ maximizes $Q'_{{V'}^\star}(s, \cdot)$ if and only if it
   maximizes $Q_{V^\star}(s, \cdot)$;
5. a policy $\pi$ is optimal for $M'$, ${V'}^\pi = {V'}^\star$, if and only if it is optimal for
   $M$, $V^\pi = V^\star$.

Source: derived here. Background: A. Y. Ng, D. Harada and S. Russell, *Policy invariance under
reward transformations: theory and application to reward shaping*, ICML 1999 (not read;
unverified). -/
theorem shaped_spec [Fintype A] [Nonempty A] (Φ : S → ℝ) :
    (∀ π : S → A, policyValue (shaped M γ Φ) γ (stochastic_shaped hM γ Φ) hγ0 hγ1 π =
      policyValue M γ hM hγ0 hγ1 π - Φ) ∧
    (∀ (π : S → A) (s : S) (a : A),
      qValue (shaped M γ Φ) γ
          (policyValue (shaped M γ Φ) γ (stochastic_shaped hM γ Φ) hγ0 hγ1 π) s a =
        qValue M γ (policyValue M γ hM hγ0 hγ1 π) s a - Φ s) ∧
    optimalValue (shaped M γ Φ) γ (stochastic_shaped hM γ Φ) hγ0 hγ1 =
      optimalValue M γ hM hγ0 hγ1 - Φ ∧
    (∀ (s : S) (a : A),
      (∀ b, qValue (shaped M γ Φ) γ (optimalValue (shaped M γ Φ) γ (stochastic_shaped hM γ Φ)
          hγ0 hγ1) s b ≤ qValue (shaped M γ Φ) γ (optimalValue (shaped M γ Φ) γ
          (stochastic_shaped hM γ Φ) hγ0 hγ1) s a) ↔
        ∀ b, qValue M γ (optimalValue M γ hM hγ0 hγ1) s b ≤
          qValue M γ (optimalValue M γ hM hγ0 hγ1) s a) ∧
    ∀ π : S → A, policyValue (shaped M γ Φ) γ (stochastic_shaped hM γ Φ) hγ0 hγ1 π =
        optimalValue (shaped M γ Φ) γ (stochastic_shaped hM γ Φ) hγ0 hγ1 ↔
      policyValue M γ hM hγ0 hγ1 π = optimalValue M γ hM hγ0 hγ1 := by
  refine ⟨policyValue_shaped hM hγ0 hγ1 Φ, fun π s a => ?_, optimalValue_shaped hM hγ0 hγ1 Φ,
    fun s a => ?_, fun π => ?_⟩
  · rw [policyValue_shaped hM hγ0 hγ1, qValue_shaped, sub_add_cancel]
  · simp only [optimalValue_shaped hM hγ0 hγ1, qValue_shaped, sub_add_cancel,
      sub_le_sub_iff_right]
  · rw [policyValue_shaped hM hγ0 hγ1, optimalValue_shaped hM hγ0 hγ1, sub_left_inj]

/-- **Positive affine changes of the rewards keep the optimal policies.** Let $M$ be a Markov
decision process with a finite set $S$ of states, a finite nonempty set $A$ of actions, real
rewards $r(s, a)$ and transition probabilities $p(s, a, s') \ge 0$ with
$\sum_{s'} p(s, a, s') = 1$, and let $0 \le \gamma < 1$. For a deterministic stationary policy
$\pi : S \to A$, let $V^\pi$ be its value, the unique solution of
$V^\pi(s) = r(s, \pi(s)) + \gamma \sum_{s'} p(s, \pi(s), s') V^\pi(s')$, let $V^\star$ be the
optimal value, the unique solution of
$V^\star(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} p(s, a, s') V^\star(s')\bigr)$, and write
$Q_V(s, a) = r(s, a) + \gamma \sum_{s'} p(s, a, s') V(s')$ for the action values against
$V : S \to \mathbb{R}$. For real numbers $c > 0$ and $d$, let $M''$ be the process with the same
transition probabilities and the reward $c\, r(s, a) + d$, and write ${V''}^\pi$, ${V''}^\star$ and
$Q''$ for its values and action values. Then:

1. ${V''}^\pi(s) = c\, V^\pi(s) + d / (1 - \gamma)$ for every policy $\pi$ and state $s$;
2. $Q''_{{V''}^\pi}(s, a) = c\, Q_{V^\pi}(s, a) + d / (1 - \gamma)$ for every policy $\pi$,
   state $s$ and action $a$;
3. ${V''}^\star(s) = c\, V^\star(s) + d / (1 - \gamma)$ for every state $s$;
4. in every state $s$, an action $a$ maximizes $Q''_{{V''}^\star}(s, \cdot)$ if and only if it
   maximizes $Q_{V^\star}(s, \cdot)$;
5. a policy $\pi$ is optimal for $M''$, ${V''}^\pi = {V''}^\star$, if and only if it is optimal for
   $M$, $V^\pi = V^\star$.

Source: derived here. -/
theorem affine_spec [Fintype A] [Nonempty A] {c : ℝ} (hc : 0 < c) (d : ℝ) :
    (∀ π : S → A, policyValue (affine M c d) γ (stochastic_affine hM c d) hγ0 hγ1 π =
      fun s => c * policyValue M γ hM hγ0 hγ1 π s + d / (1 - γ)) ∧
    (∀ (π : S → A) (s : S) (a : A),
      qValue (affine M c d) γ
          (policyValue (affine M c d) γ (stochastic_affine hM c d) hγ0 hγ1 π) s a =
        c * qValue M γ (policyValue M γ hM hγ0 hγ1 π) s a + d / (1 - γ)) ∧
    optimalValue (affine M c d) γ (stochastic_affine hM c d) hγ0 hγ1 =
      (fun s => c * optimalValue M γ hM hγ0 hγ1 s + d / (1 - γ)) ∧
    (∀ (s : S) (a : A),
      (∀ b, qValue (affine M c d) γ (optimalValue (affine M c d) γ (stochastic_affine hM c d)
          hγ0 hγ1) s b ≤ qValue (affine M c d) γ (optimalValue (affine M c d) γ
          (stochastic_affine hM c d) hγ0 hγ1) s a) ↔
        ∀ b, qValue M γ (optimalValue M γ hM hγ0 hγ1) s b ≤
          qValue M γ (optimalValue M γ hM hγ0 hγ1) s a) ∧
    ∀ π : S → A, policyValue (affine M c d) γ (stochastic_affine hM c d) hγ0 hγ1 π =
        optimalValue (affine M c d) γ (stochastic_affine hM c d) hγ0 hγ1 ↔
      policyValue M γ hM hγ0 hγ1 π = optimalValue M γ hM hγ0 hγ1 := by
  have hk : d + γ * (d / (1 - γ)) = d / (1 - γ) := by
    field_simp [(sub_pos.2 hγ1).ne']
    ring
  refine ⟨policyValue_affine hM hγ0 hγ1 c d, fun π s a => ?_,
    optimalValue_affine hM hγ0 hγ1 hc.le d, fun s a => ?_, fun π => ?_⟩
  · rw [policyValue_affine hM hγ0 hγ1, qValue_affine hM, hk]
  · simp only [optimalValue_affine hM hγ0 hγ1 hc.le, qValue_affine hM, add_le_add_iff_right,
      mul_le_mul_iff_of_pos_left hc]
  · rw [policyValue_affine hM hγ0 hγ1, optimalValue_affine hM hγ0 hγ1 hc.le]
    constructor
    · intro h
      funext s
      have := congrFun h s
      simp only [add_left_inj] at this
      exact mul_left_cancel₀ hc.ne' this
    · intro h
      rw [h]

end Values

end Cslib.Algorithms.Lean.MarkovDecision.RewardShaping
