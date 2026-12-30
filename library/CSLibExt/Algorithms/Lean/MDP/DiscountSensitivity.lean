/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.StochasticPolicy
import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess

/-!
# Sensitivity of values to the discount factor

For a finite Markov decision process with rewards bounded by $R$ in absolute value and two
discount factors $\gamma, \gamma' \in [0, 1)$, the values of every stationary policy, and the
optimal values, at the two discount factors differ by at most
$R\,|\gamma - \gamma'| / ((1 - \gamma)(1 - \gamma'))$ in every state.

## Main statements

* `abs_stochPolicyValue_sub_le`: the bound for every stationary policy, randomized or not.
* `abs_optimalValue_sub_le`: the bound for the optimal values.

## Implementation notes

The two values of a policy satisfy $V = f + \gamma P V$ and $W = f + \gamma' P W$, so
$V - W = (\gamma - \gamma') P V + \gamma' P (V - W)$ and the largest gap $d$ satisfies
$d \le |\gamma - \gamma'|\, R / (1 - \gamma) + \gamma' d$. The optimal values are the values of
greedy policies, and no policy beats them. Discount factors are arguments, with their bounds,
as in `optimalValue` and `policyValue`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset

variable {S A : Type*} [Fintype S] [Fintype A]

/-! ### A sup-norm argument and the values of a chain -/

omit [Fintype S] in
-- If every bound `d` on `|f|` gives the bound `c + γ d`, then `|f| ≤ c / (1 - γ)`.
private theorem abs_le_div_of_forall_le [Finite S] {f : S → ℝ} {c γ : ℝ} (hγ1 : γ < 1)
    (h : ∀ d, (∀ t, |f t| ≤ d) → ∀ t, |f t| ≤ c + γ * d) (s : S) : |f s| ≤ c / (1 - γ) := by
  have : Fintype S := Fintype.ofFinite S
  set d := univ.sup' ⟨s, mem_univ s⟩ fun t => |f t| with hd_def
  have hd : ∀ t, |f t| ≤ d := fun t => le_sup' (fun t => |f t|) (mem_univ t)
  have hd' : d ≤ c + γ * d := sup'_le _ _ fun t _ => h d hd t
  have h1 : 0 < 1 - γ := sub_pos.2 hγ1
  rw [le_div_iff₀ h1]
  calc |f s| * (1 - γ) ≤ d * (1 - γ) := mul_le_mul_of_nonneg_right (hd s) h1.le
    _ ≤ c := by linarith

omit [Fintype S] [Fintype A] in
-- A row-stochastic average of values bounded by `d` is bounded by `d`.
private theorem abs_sum_mul_le {X Y : Type*} [Fintype Y] {P : X → Y → ℝ} (hP : IsRowStochastic P)
    {V : Y → ℝ} {d : ℝ} (hV : ∀ t, |V t| ≤ d) (s : X) : |∑ t, P s t * V t| ≤ d := by
  calc |∑ t, P s t * V t| ≤ ∑ t, |P s t * V t| := abs_sum_le_sum_abs _ _
    _ = ∑ t, P s t * |V t| := sum_congr rfl fun t _ => by rw [abs_mul, abs_of_nonneg (hP.1 s t)]
    _ ≤ ∑ t, P s t * d := sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hV t) (hP.1 s t)
    _ = d := by rw [← sum_mul, hP.2 s, one_mul]

omit [Fintype A] in
-- A chain with rewards bounded by `R` has values bounded by `R / (1 - γ)`: main's value bound for a
-- Markov reward process (`Simplex.abs_mrpValue_le`), since `chain P f` is the same one-action MDP
-- as `mrpMDP P f`.
theorem abs_chainValue_le {P : S → S → ℝ} (hP : IsRowStochastic P) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {f : S → ℝ} {R : ℝ} (hf : ∀ s, |f s| ≤ R) (s : S) :
    |chainValue P hP γ hγ0 hγ1 f s| ≤ R / (1 - γ) := by
  classical
  exact Simplex.abs_mrpValue_le (P := Matrix.of P) (Matrix.mem_rowStochastic_iff_sum.2 hP) hγ0 hγ1
    hf s

omit [Fintype A] in
-- The discount-factor sensitivity of the values of a chain.
theorem abs_chainValue_sub_le {P : S → S → ℝ} (hP : IsRowStochastic P) {γ γ' : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hγ0' : 0 ≤ γ') (hγ1' : γ' < 1) {f : S → ℝ} {R : ℝ}
    (hf : ∀ s, |f s| ≤ R) (s : S) :
    |chainValue P hP γ hγ0 hγ1 f s - chainValue P hP γ' hγ0' hγ1' f s| ≤
      R * |γ - γ'| / ((1 - γ) * (1 - γ')) := by
  set V := chainValue P hP γ hγ0 hγ1 f
  set W := chainValue P hP γ' hγ0' hγ1' f
  have hV := abs_chainValue_le hP hγ0 hγ1 hf
  have key : ∀ d, (∀ t, |V t - W t| ≤ d) →
      ∀ t, |V t - W t| ≤ |γ - γ'| * (R / (1 - γ)) + γ' * d := by
    intro d hd t
    have hVt : V t = f t + γ * ∑ t', P t t' * V t' := chainValue_eq hP hγ0 hγ1 f t
    have hWt : W t = f t + γ' * ∑ t', P t t' * W t' := chainValue_eq hP hγ0' hγ1' f t
    have e : V t - W t = (γ - γ') * ∑ t', P t t' * V t' + γ' * ∑ t', P t t' * (V t' - W t') := by
      have hs : ∑ t', P t t' * (V t' - W t') = ∑ t', P t t' * V t' - ∑ t', P t t' * W t' := by
        simp only [mul_sub, sum_sub_distrib]
      rw [hs]
      nth_rewrite 1 [hVt]
      nth_rewrite 1 [hWt]
      ring
    rw [e]
    calc |(γ - γ') * ∑ t', P t t' * V t' + γ' * ∑ t', P t t' * (V t' - W t')|
        ≤ |(γ - γ') * ∑ t', P t t' * V t'| + |γ' * ∑ t', P t t' * (V t' - W t')| :=
          abs_add_le _ _
      _ ≤ |γ - γ'| * (R / (1 - γ)) + γ' * d := by
          rw [abs_mul, abs_mul, abs_of_nonneg hγ0']
          exact add_le_add (mul_le_mul_of_nonneg_left (abs_sum_mul_le hP hV t) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (abs_sum_mul_le hP hd t) hγ0')
  have h := abs_le_div_of_forall_le hγ1' key s
  have h1 : (1 - γ) ≠ 0 := by linarith
  have h2 : (1 - γ') ≠ 0 := by linarith
  convert h using 1
  field_simp

/-! ### Policies and optimal values -/

omit [Fintype S] in
-- A stochastic policy averages rewards bounded by `R` into a reward bounded by `R`.
private theorem abs_policyReward_le {M : MDP S A ℝ} {π : S → A → ℝ} (hπ : IsRowStochastic π)
    {R : ℝ} (hR : ∀ s a, |M.reward s a| ≤ R) (s : S) : |policyReward M π s| ≤ R :=
  abs_sum_mul_le hπ (fun a => hR s a) s

/-- **Discount-factor sensitivity of policy values.** Let $M$ be a Markov decision process with
finite sets of states $S$ and actions $A$, rewards $r(s, a)$ with $|r(s, a)| \le R$, and
transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$. Let $\pi$
be a stationary policy, choosing action $a$ in state $s$ with probability $\pi(a \mid s)$, and
let $\gamma, \gamma' \in [0, 1)$. Let $V^\pi_\gamma$ be the value of $\pi$ with discount
$\gamma$, the unique solution of
$V(s) = \sum_a \pi(a \mid s) \bigl(r(s, a) + \gamma \sum_{s'} P(s, a, s')\, V(s')\bigr)$. Then for
every state $s$

$$|V^\pi_\gamma(s) - V^\pi_{\gamma'}(s)|
  \le \frac{R\, |\gamma - \gamma'|}{(1 - \gamma)(1 - \gamma')}.$$

A deterministic policy is the case where each $\pi(\cdot \mid s)$ puts all its mass on one action.

Source: derived here. -/
theorem abs_stochPolicyValue_sub_le {M : MDP S A ℝ} (hM : M.Stochastic) {R : ℝ}
    (hR : ∀ s a, |M.reward s a| ≤ R) {γ γ' : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hγ0' : 0 ≤ γ')
    (hγ1' : γ' < 1) {π : S → A → ℝ} (hπ : IsRowStochastic π) (s : S) :
    |stochPolicyValue M γ hM hγ0 hγ1 π hπ s - stochPolicyValue M γ' hM hγ0' hγ1' π hπ s| ≤
      R * |γ - γ'| / ((1 - γ) * (1 - γ')) :=
  abs_chainValue_sub_le _ hγ0 hγ1 hγ0' hγ1' (abs_policyReward_le hπ hR) s

omit [Fintype A] in
-- The same bound for the value of a deterministic stationary policy.
theorem abs_policyValue_sub_le [Finite A] {M : MDP S A ℝ} (hM : M.Stochastic) {R : ℝ}
    (hR : ∀ s a, |M.reward s a| ≤ R) {γ γ' : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hγ0' : 0 ≤ γ')
    (hγ1' : γ' < 1) (π : S → A) (s : S) :
    |policyValue M γ hM hγ0 hγ1 π s - policyValue M γ' hM hγ0' hγ1' π s| ≤
      R * |γ - γ'| / ((1 - γ) * (1 - γ')) := by
  classical
  have := Fintype.ofFinite A
  rw [← stochPolicyValue_detPolicy hM hγ0 hγ1, ← stochPolicyValue_detPolicy hM hγ0' hγ1']
  exact abs_stochPolicyValue_sub_le hM hR hγ0 hγ1 hγ0' hγ1' _ s

/-- **Discount-factor sensitivity of optimal values.** Let $M$ be a Markov decision process with
finite sets of states $S$ and actions $A$, at least one action, rewards $r(s, a)$ with
$|r(s, a)| \le R$, and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$
over $s'$, and let $\gamma, \gamma' \in [0, 1)$. Let $V^*_\gamma$ be the optimal value with
discount $\gamma$, the unique solution of
$V(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s, a, s')\, V(s')\bigr)$. Then for every state
$s$

$$|V^*_\gamma(s) - V^*_{\gamma'}(s)| \le \frac{R\, |\gamma - \gamma'|}{(1 - \gamma)(1 - \gamma')}.$$

Source: derived here. -/
theorem abs_optimalValue_sub_le [Nonempty A] {M : MDP S A ℝ} (hM : M.Stochastic) {R : ℝ}
    (hR : ∀ s a, |M.reward s a| ≤ R) {γ γ' : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hγ0' : 0 ≤ γ')
    (hγ1' : γ' < 1) (s : S) :
    |optimalValue M γ hM hγ0 hγ1 s - optimalValue M γ' hM hγ0' hγ1' s| ≤
      R * |γ - γ'| / ((1 - γ) * (1 - γ')) := by
  set π := greedy M γ (optimalValue M γ hM hγ0 hγ1)
  set π' := greedy M γ' (optimalValue M γ' hM hγ0' hγ1')
  have hπ := congrFun (policyValue_greedy hM hγ0 hγ1) s
  have hπ' := congrFun (policyValue_greedy hM hγ0' hγ1') s
  have hle := policyValue_le_optimalValue hM hγ0' hγ1' π s
  have hle' := policyValue_le_optimalValue hM hγ0 hγ1 π' s
  have b := abs_policyValue_sub_le hM hR hγ0 hγ1 hγ0' hγ1' π s
  have b' := abs_policyValue_sub_le hM hR hγ0' hγ1' hγ0 hγ1 π' s
  rw [abs_sub_comm γ' γ, mul_comm (1 - γ')] at b'
  rw [abs_le] at b b' ⊢
  constructor <;> linarith [b.1, b.2, b'.1, b'.2]

end Cslib.Algorithms.Lean.MarkovDecision
