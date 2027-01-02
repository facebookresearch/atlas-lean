/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.AbsorbingState
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The discounted value of reaching a goal: subgoals and the triangle inequality

An agent is asked to reach any goal state from any state. Is there a natural distance between
states, and may one plan through subgoals? For a Markov decision process with finitely many states
and actions and a discount $0 < \gamma < 1$, let $V_g$ be the optimal value of the process stopped
at the goal $g$ with value $1$: it is $1$ at $g$ and
$V_g(s) = \gamma \max_a \sum_{s'} P(s, a, s') V_g(s')$ elsewhere. It is the largest expected
discount $E[\gamma^T]$ over the policies, where $T$ is the first time at $g$ (not formalized).

Through any subgoal $w$, $V_g(s) \ge V_w(s) V_g(w)$, with equality for $w = g$ and for $w = s$, so
the value of a goal is the largest product of the values through a subgoal. Where the values are
positive, $d(s, g) = \log V_g(s) / \log \gamma$ is $0$ at $g$, at least $1$ elsewhere, and
satisfies the triangle inequality. It is not symmetric: when one state moves to another at once,
but the way back is slow, the two distances differ, as in the tests with two states.

## Main results

* `goal_reaching_value`: the equations of $V_g$ and of the values of the policies, their uniqueness
  and bounds, and the inequality through a subgoal.
* `goal_reaching_distance`: the distance, at least $1$ between distinct states, and the triangle
  inequality.

## Implementation notes

The process of a goal (`goalMDP`) is the absorbing process of the transitions of `M` with no reward,
at `g` with value `1` (`MDP.absorbing`). Its optimal value (`goalValue`) and the values of the
policies (`goalPolicyValue`) are those of the discounted Bellman equations, so their existence and
uniqueness are those of the fixed points of the Bellman operators. The distance is `goalDistance`.

* Bounds and subgoals come from one comparison: if $W - V$ is at most $\gamma$ times itself at each
  of its positive maxima, then $W \le V$, since at a maximum $D > 0$ this gives $D \le \gamma D$.
  For the subgoal, $W(s) = V_w(s) V_g(w)$ is $V_g(w)$ at $w$, at most $1$ at $g$, and satisfies the
  equations of $V_g$ at the other states, as the maximum commutes with multiplication by
  $V_g(w) \ge 0$ and with the addition of a constant.
* A stationary deterministic policy $\mu$ gives the process with the single action $\mu(s)$ in each
  state $s$; the optimal value of that process is $V^\mu_g$, by uniqueness, so the results for
  $V^\mu_g$ are those for $V_g$.
* The distance inherits $V_g(s) \le \gamma$ and the inequality through a subgoal, since the
  logarithm in base $\gamma$ is decreasing and turns products into sums.

## References

* L. P. Kaelbling, *Learning to Achieve Goals*, Proceedings of the Thirteenth International Joint
  Conference on Artificial Intelligence (IJCAI 1993) (not read; unverified)
* T. Wang, A. Torralba, P. Isola and A. Zhang, *Optimal Goal-Reaching Reinforcement Learning via
  Quasimetric Learning*, ICML 2023 (not read; unverified)
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.GoalReachingDistance

open Finset

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
  {M : MDP S A ℝ} {γ : ℝ}

/-! ### Definitions -/

-- The process with the transitions of `M`, no reward, and the goal `g` made absorbing with the
-- value `1`.
@[nolint docBlame]
def goalMDP (M : MDP S A ℝ) (γ : ℝ) (g : S) : MDP S A ℝ :=
  MDP.absorbing ⟨fun _ _ => 0, M.prob⟩ γ g 1

-- The process of a goal is stochastic.
omit [Fintype A] [Nonempty A] in
@[nolint docBlame]
theorem goalMDP_stochastic (hM : M.Stochastic) (g : S) : (goalMDP M γ g).Stochastic :=
  MDP.Stochastic.absorbing (M := ⟨fun _ _ => 0, M.prob⟩) hM γ g 1

-- The optimal value of reaching the goal `g`.
@[nolint docBlame]
noncomputable def goalValue (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (g : S) : S → ℝ :=
  optimalValue (goalMDP M γ g) γ (goalMDP_stochastic hM g) hγ0 hγ1

-- The value of reaching the goal `g` with the stationary deterministic policy `μ`.
@[nolint docBlame]
noncomputable def goalPolicyValue (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (μ : S → A) (g : S) : S → ℝ :=
  policyValue (goalMDP M γ g) γ (goalMDP_stochastic hM g) hγ0 hγ1 μ

-- The distance from `s` to `g`: `log V_g(s) / log γ`.
@[nolint docBlame]
noncomputable def goalDistance (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (s g : S) : ℝ :=
  Real.log (goalValue M γ hM hγ0 hγ1 g s) / Real.log γ

/-! ### The operator of the equations -/

section Operator

-- The right side of the equations away from the goal: `γ max_a ∑_{s'} P(s, a, s') V(s')`.
private noncomputable def opt (M : MDP S A ℝ) (γ : ℝ) (V : S → ℝ) (s : S) : ℝ :=
  γ * univ.sup' univ_nonempty fun a => ∑ s', M.prob s a s' * V s'

omit [DecidableEq S] in
private theorem opt_mono (hM : M.Stochastic) (hγ0 : 0 ≤ γ) {V W : S → ℝ} (h : V ≤ W) (s : S) :
    opt M γ V s ≤ opt M γ W s := by
  refine mul_le_mul_of_nonneg_left (sup'_le _ _ fun a _ => ?_) hγ0
  refine le_trans ?_ (le_sup' (fun a => ∑ s', M.prob s a s' * W s') (mem_univ a))
  exact sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (h s') (hM.1 s a s')

omit [DecidableEq S] in
private theorem opt_add_const (hM : M.Stochastic) (V : S → ℝ) (c : ℝ) (s : S) :
    opt M γ (fun t => V t + c) s = opt M γ V s + γ * c := by
  have h : ∀ a, ∑ s', M.prob s a s' * (V s' + c) = (∑ s', M.prob s a s' * V s') + c := by
    intro a
    simp only [mul_add, sum_add_distrib, ← sum_mul, hM.2 s a, one_mul]
  simp only [opt, h]
  rw [← mul_add]
  congr 1
  have h2 := apply_sup'_eq_sup'_comp (f := fun a => ∑ s', M.prob s a s' * V s') univ_nonempty
    (fun x : ℝ => x + c) (fun x y => (max_add_add_right x y c).symm)
  simp only [Function.comp_def] at h2
  exact h2.symm

omit [DecidableEq S] in
private theorem opt_mul (V : S → ℝ) {c : ℝ} (hc : 0 ≤ c) (s : S) :
    opt M γ (fun t => c * V t) s = c * opt M γ V s := by
  have h : ∀ a, ∑ s', M.prob s a s' * (c * V s') = c * ∑ s', M.prob s a s' * V s' := by
    intro a
    rw [mul_sum]
    exact sum_congr rfl fun s' _ => by ring
  simp only [opt, h]
  have h2 := apply_sup'_eq_sup'_comp (f := fun a => ∑ s', M.prob s a s' * V s') univ_nonempty
    (fun x : ℝ => c * x) (fun x y => mul_max_of_nonneg x y hc)
  simp only [Function.comp_def] at h2
  rw [← h2]
  ring

omit [DecidableEq S] in
private theorem opt_const (hM : M.Stochastic) (c : ℝ) (s : S) :
    opt M γ (fun _ => c) s = γ * c := by
  have h := opt_add_const (M := M) (γ := γ) hM (fun _ => 0) c s
  simp only [zero_add] at h
  rw [h]
  simp [opt]

-- If `W - V` is at most `γ` times itself at each of its positive maxima, then `W ≤ V`.
private theorem le_of_max_le {T : Type*} [Finite T] (hγ1 : γ < 1) {W V : T → ℝ}
    (h : ∀ s, (∀ t, W t - V t ≤ W s - V s) → 0 < W s - V s → W s - V s ≤ γ * (W s - V s)) :
    W ≤ V := by
  intro t
  by_contra hlt
  have hlt' : V t < W t := lt_of_not_ge hlt
  have : Nonempty T := ⟨t⟩
  obtain ⟨s, hs⟩ := Finite.exists_max fun s => W s - V s
  have hpos : 0 < W s - V s := lt_of_lt_of_le (sub_pos.mpr hlt') (hs t)
  have h2 := h s hs hpos
  nlinarith

end Operator

/-! ### The equations of the values -/

section Values

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

omit [Fintype A] [Nonempty A] in
-- The action values of the process of a goal, at the goal and elsewhere.
private theorem qValue_goalMDP_self (g : S) (V : S → ℝ) (a : A) :
    qValue (goalMDP M γ g) γ V g a = (1 - γ) + γ * V g := by
  rw [goalMDP, qValue_absorbing_self]
  ring

omit [Fintype A] [Nonempty A] in
private theorem qValue_goalMDP_of_ne {g s : S} (h : s ≠ g) (V : S → ℝ) (a : A) :
    qValue (goalMDP M γ g) γ V s a = γ * ∑ s', M.prob s a s' * V s' := by
  rw [goalMDP, qValue_absorbing_of_ne h]
  simp only [qValue, zero_add]

private theorem bellman_goalMDP_self (g : S) (V : S → ℝ) :
    bellman (goalMDP M γ g) γ V g = (1 - γ) + γ * V g := by
  simp only [bellman, qValue_goalMDP_self]
  exact sup'_const _ _

include hγ0 in
private theorem bellman_goalMDP_of_ne {g s : S} (h : s ≠ g) (V : S → ℝ) :
    bellman (goalMDP M γ g) γ V s = opt M γ V s := by
  simp only [bellman, qValue_goalMDP_of_ne h, opt]
  have h2 := apply_sup'_eq_sup'_comp (f := fun a => ∑ s', M.prob s a s' * V s') univ_nonempty
    (fun x : ℝ => γ * x) (fun x y => mul_max_of_nonneg x y hγ0)
  simp only [Function.comp_def] at h2
  exact h2.symm

include hM hγ0 hγ1

-- The goal has the value `1`.
private theorem goalValue_self (g : S) : goalValue M γ hM hγ0 hγ1 g g = 1 :=
  optimalValue_absorbing_self (M := ⟨fun _ _ => 0, M.prob⟩) hM hγ0 hγ1 g 1

-- Away from the goal, the value is `γ max_a ∑_{s'} P(s, a, s') V(s')`.
private theorem goalValue_of_ne {g s : S} (h : s ≠ g) :
    goalValue M γ hM hγ0 hγ1 g s = opt M γ (goalValue M γ hM hγ0 hγ1 g) s := by
  have h1 := congrFun (bellman_optimalValue (goalMDP_stochastic (γ := γ) hM g) hγ0 hγ1) s
  rw [bellman_goalMDP_of_ne hγ0 h] at h1
  exact h1.symm

-- The two equations determine the value.
private theorem eq_goalValue (g : S) {W : S → ℝ} (hg : W g = 1)
    (hW : ∀ s, s ≠ g → W s = opt M γ W s) : W = goalValue M γ hM hγ0 hγ1 g := by
  refine eq_optimalValue_of_bellman_eq (goalMDP_stochastic hM g) hγ0 hγ1 (funext fun s => ?_)
  by_cases h : s = g
  · subst h
    rw [bellman_goalMDP_self, hg]
    ring
  · rw [bellman_goalMDP_of_ne hγ0 h, ← hW s h]

private theorem goalValue_le_one (g : S) : goalValue M γ hM hγ0 hγ1 g ≤ fun _ => 1 := by
  refine le_of_max_le hγ1 fun s hs hpos => ?_
  have hg1 := goalValue_self hM hγ0 hγ1 g
  set V := goalValue M γ hM hγ0 hγ1 g
  have hsg : s ≠ g := by
    rintro rfl
    linarith
  have hle : V ≤ fun t => 1 + (V s - 1) := fun t => by have := hs t; linarith
  have h1 := opt_mono hM hγ0 hle s
  rw [opt_const hM, ← goalValue_of_ne hM hγ0 hγ1 hsg] at h1
  nlinarith

private theorem goalValue_nonneg (g : S) : (fun _ => 0) ≤ goalValue M γ hM hγ0 hγ1 g := by
  refine le_of_max_le hγ1 fun s hs hpos => ?_
  have hg1 := goalValue_self hM hγ0 hγ1 g
  set V := goalValue M γ hM hγ0 hγ1 g
  have hsg : s ≠ g := by
    rintro rfl
    linarith
  have hle : (fun _ => -(0 - V s)) ≤ V := fun t => by have := hs t; linarith
  have h1 := opt_mono hM hγ0 hle s
  rw [opt_const hM, ← goalValue_of_ne hM hγ0 hγ1 hsg] at h1
  nlinarith

private theorem goalValue_le_gamma {g s : S} (h : s ≠ g) : goalValue M γ hM hγ0 hγ1 g s ≤ γ := by
  rw [goalValue_of_ne hM hγ0 hγ1 h]
  have h1 := opt_mono hM hγ0 (goalValue_le_one hM hγ0 hγ1 g) s
  rwa [opt_const hM, mul_one] at h1

-- Item 2: through a subgoal `w`, `V_w(s) V_g(w) ≤ V_g(s)`.
private theorem goalValue_mul_le (s w g : S) :
    goalValue M γ hM hγ0 hγ1 w s * goalValue M γ hM hγ0 hγ1 g w ≤ goalValue M γ hM hγ0 hγ1 g s := by
  have hw1 := goalValue_self hM hγ0 hγ1 w
  have hg1 := goalValue_self hM hγ0 hγ1 g
  have hw0 := goalValue_nonneg hM hγ0 hγ1 w
  have hwle := goalValue_le_one hM hγ0 hγ1 w
  have hc0 : 0 ≤ goalValue M γ hM hγ0 hγ1 g w := goalValue_nonneg hM hγ0 hγ1 g w
  have hc1 : goalValue M γ hM hγ0 hγ1 g w ≤ 1 := goalValue_le_one hM hγ0 hγ1 g w
  set Vw := goalValue M γ hM hγ0 hγ1 w
  set Vg := goalValue M γ hM hγ0 hγ1 g
  set c := Vg w
  have key : (fun t => Vw t * c) ≤ Vg := by
    refine le_of_max_le hγ1 fun t ht hpos => ?_
    by_cases htw : t = w
    · subst htw
      rw [hw1, one_mul] at hpos
      linarith
    by_cases htg : t = g
    · subst htg
      have h1 : Vw t ≤ 1 := hwle t
      nlinarith [hw0 t]
    have hle : (fun u => Vw u * c) ≤ fun u => Vg u + (Vw t * c - Vg t) := fun u => by
      have := ht u
      linarith
    have h1 := opt_mono hM hγ0 hle t
    rw [opt_add_const hM, ← goalValue_of_ne hM hγ0 hγ1 htg] at h1
    have h2 : opt M γ (fun u => Vw u * c) t = Vw t * c := by
      have h3 := opt_mul (M := M) (γ := γ) Vw hc0 t
      simp only [mul_comm _ c]
      rw [h3, ← goalValue_of_ne hM hγ0 hγ1 htw]
    rw [h2] at h1
    linarith
  exact key s

end Values

/-! ### A fixed policy -/

section Policy

-- The process with the single action `μ(s)` in each state `s`.
private def restrict (M : MDP S A ℝ) (μ : S → A) : MDP S Unit ℝ :=
  ⟨fun s _ => M.reward s (μ s), fun s _ s' => M.prob s (μ s) s'⟩

omit [DecidableEq S] [Fintype A] [Nonempty A] in
private theorem restrict_stochastic (hM : M.Stochastic) (μ : S → A) :
    (restrict M μ).Stochastic :=
  ⟨fun s _ s' => hM.1 s (μ s) s', fun s _ => hM.2 s (μ s)⟩

omit [DecidableEq S] [Fintype A] [Nonempty A] in
private theorem opt_restrict (μ : S → A) (V : S → ℝ) (s : S) :
    opt (restrict M μ) γ V s = γ * ∑ s', M.prob s (μ s) s' * V s' := by
  simp [opt, restrict]

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

-- The value of a policy is the optimal value of the process with its actions only.
omit [Fintype A] [Nonempty A] in
private theorem goalPolicyValue_eq (μ : S → A) (g : S) :
    goalPolicyValue M γ hM hγ0 hγ1 μ g =
      goalValue (restrict M μ) γ (restrict_stochastic hM μ) hγ0 hγ1 g := by
  symm
  refine eq_policyValue_of_policyBellman_eq (goalMDP_stochastic hM g) hγ0 hγ1 μ
    (funext fun s => ?_)
  by_cases h : s = g
  · subst h
    rw [policyBellman, qValue_goalMDP_self, goalValue_self]
    ring
  · rw [policyBellman, qValue_goalMDP_of_ne h, goalValue_of_ne _ hγ0 hγ1 h, opt_restrict]

end Policy

/-! ### The theorems -/

/-- **The discounted value of reaching a goal solves its equations, and through any subgoal it is at
least the product of the values.** Let $S$ be a finite set of states, $A$ a nonempty finite set of
actions, $P(s, a, s')$ transition probabilities, nonnegative with $\sum_{s'} P(s, a, s') = 1$, and
$0 \le \gamma < 1$. For a goal $g$, let $V_g$ be the optimal value of the process stopped at $g$
with value $1$: the process with the transitions $P$ and no reward, in which every action at $g$
earns $1 - \gamma$ and stays at $g$. For a stationary deterministic policy $\mu$, let $V^\mu_g$ be
the value of $\mu$ in that process. Then:

1. $V_g(g) = 1$ and $V_g(s) = \gamma \max_a \sum_{s'} P(s, a, s') V_g(s')$ for $s \ne g$, and $V_g$
   is the only function with these two properties;
2. $0 \le V_g \le 1$, and $V_g(s) \le \gamma$ for $s \ne g$;
3. for every $\mu$: $V^\mu_g(g) = 1$ and
   $V^\mu_g(s) = \gamma \sum_{s'} P(s, \mu(s), s') V^\mu_g(s')$ for $s \ne g$, $V^\mu_g$ is the only
   function with these two properties, and $V^\mu_g \le V_g$; for some $\mu$, $V^\mu_g = V_g$;
4. for all states $s$ and $w$, $V_w(s) V_g(w) \le V_g(s)$, and
   $V^\mu_w(s) V^\mu_g(w) \le V^\mu_g(s)$ for every $\mu$;
5. $V_g(s) = \max_w V_w(s) V_g(w)$ for every state $s$.

Source: derived here. Background: L. P. Kaelbling, *Learning to Achieve Goals*, Proceedings of the
Thirteenth International Joint Conference on Artificial Intelligence (IJCAI 1993); T. Wang, A.
Torralba, P. Isola and A. Zhang, *Optimal Goal-Reaching Reinforcement Learning via Quasimetric
Learning*, ICML 2023 (both not read; unverified). -/
theorem goal_reaching_value (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (g : S) :
    (goalValue M γ hM hγ0 hγ1 g g = 1 ∧
      (∀ s, s ≠ g → goalValue M γ hM hγ0 hγ1 g s =
        γ * univ.sup' univ_nonempty fun a => ∑ s', M.prob s a s' * goalValue M γ hM hγ0 hγ1 g s') ∧
      ∀ W : S → ℝ, W g = 1 →
        (∀ s, s ≠ g → W s = γ * univ.sup' univ_nonempty fun a => ∑ s', M.prob s a s' * W s') →
        W = goalValue M γ hM hγ0 hγ1 g) ∧
    (∀ s, 0 ≤ goalValue M γ hM hγ0 hγ1 g s ∧ goalValue M γ hM hγ0 hγ1 g s ≤ 1) ∧
    (∀ s, s ≠ g → goalValue M γ hM hγ0 hγ1 g s ≤ γ) ∧
    (∀ μ : S → A, goalPolicyValue M γ hM hγ0 hγ1 μ g g = 1 ∧
      (∀ s, s ≠ g → goalPolicyValue M γ hM hγ0 hγ1 μ g s =
        γ * ∑ s', M.prob s (μ s) s' * goalPolicyValue M γ hM hγ0 hγ1 μ g s') ∧
      (∀ W : S → ℝ, W g = 1 → (∀ s, s ≠ g → W s = γ * ∑ s', M.prob s (μ s) s' * W s') →
        W = goalPolicyValue M γ hM hγ0 hγ1 μ g) ∧
      goalPolicyValue M γ hM hγ0 hγ1 μ g ≤ goalValue M γ hM hγ0 hγ1 g) ∧
    (∃ μ : S → A, goalPolicyValue M γ hM hγ0 hγ1 μ g = goalValue M γ hM hγ0 hγ1 g) ∧
    (∀ s w, goalValue M γ hM hγ0 hγ1 w s * goalValue M γ hM hγ0 hγ1 g w ≤
      goalValue M γ hM hγ0 hγ1 g s) ∧
    (∀ (μ : S → A) s w, goalPolicyValue M γ hM hγ0 hγ1 μ w s *
      goalPolicyValue M γ hM hγ0 hγ1 μ g w ≤ goalPolicyValue M γ hM hγ0 hγ1 μ g s) ∧
    ∀ s, goalValue M γ hM hγ0 hγ1 g s =
      univ.sup' ⟨g, mem_univ g⟩ fun w => goalValue M γ hM hγ0 hγ1 w s *
        goalValue M γ hM hγ0 hγ1 g w := by
  refine ⟨⟨goalValue_self hM hγ0 hγ1 g, fun s h => goalValue_of_ne hM hγ0 hγ1 h,
    fun W hg hW => eq_goalValue hM hγ0 hγ1 g hg hW⟩,
    fun s => ⟨goalValue_nonneg hM hγ0 hγ1 g s, goalValue_le_one hM hγ0 hγ1 g s⟩,
    fun s h => goalValue_le_gamma hM hγ0 hγ1 h, fun μ => ?_, ?_,
    fun s w => goalValue_mul_le hM hγ0 hγ1 s w g, fun μ s w => ?_, fun s => ?_⟩
  · have hμ := restrict_stochastic hM μ
    rw [goalPolicyValue_eq hM hγ0 hγ1 μ g]
    refine ⟨goalValue_self hμ hγ0 hγ1 g, fun s h => ?_, fun W hg hW => ?_, ?_⟩
    · rw [goalValue_of_ne hμ hγ0 hγ1 h, opt_restrict]
    · exact eq_goalValue hμ hγ0 hγ1 g hg fun s h => by rw [opt_restrict]; exact hW s h
    · rw [← goalPolicyValue_eq hM hγ0 hγ1 μ g]
      exact policyValue_le_optimalValue (goalMDP_stochastic hM g) hγ0 hγ1 μ
  · exact ⟨_, policyValue_greedy (goalMDP_stochastic hM g) hγ0 hγ1⟩
  · rw [goalPolicyValue_eq hM hγ0 hγ1 μ w, goalPolicyValue_eq hM hγ0 hγ1 μ g]
    exact goalValue_mul_le (restrict_stochastic hM μ) hγ0 hγ1 s w g
  · refine le_antisymm ?_ (sup'_le _ _ fun w _ => goalValue_mul_le hM hγ0 hγ1 s w g)
    refine le_trans (le_of_eq ?_) (le_sup' (fun w => goalValue M γ hM hγ0 hγ1 w s *
      goalValue M γ hM hγ0 hγ1 g w) (mem_univ s))
    rw [goalValue_self, one_mul]

/-- **Where the discounted values of reaching goals are positive, their logarithms in base $\gamma$
satisfy the triangle inequality.** Let $S$ be a finite set of states, $A$ a nonempty finite set of
actions, $P(s, a, s')$ transition probabilities, nonnegative with $\sum_{s'} P(s, a, s') = 1$, and
$0 < \gamma < 1$. For a goal $g$, let $V_g$ be the optimal value of the process stopped at $g$ with
value $1$: the process with the transitions $P$ and no reward, in which every action at $g$ earns
$1 - \gamma$ and stays at $g$. The distance from $s$ to $g$ is
$d(s, g) = \log V_g(s) / \log \gamma$. Then:

1. $d(g, g) = 0$ for every state $g$;
2. for $s \ne g$ with $V_g(s) > 0$, the distance is at least $1$: $d(s, g) \ge 1$;
3. for all states $s$, $w$ and $g$ with $V_w(s) > 0$ and $V_g(w) > 0$,
   $d(s, g) \le d(s, w) + d(w, g)$.

Source: derived here. Background: L. P. Kaelbling, *Learning to Achieve Goals*, Proceedings of the
Thirteenth International Joint Conference on Artificial Intelligence (IJCAI 1993); T. Wang, A.
Torralba, P. Isola and A. Zhang, *Optimal Goal-Reaching Reinforcement Learning via Quasimetric
Learning*, ICML 2023 (both not read; unverified). -/
theorem goal_reaching_distance (hM : M.Stochastic) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∀ g, goalDistance M γ hM hγ0.le hγ1 g g = 0) ∧
    (∀ s g, s ≠ g → 0 < goalValue M γ hM hγ0.le hγ1 g s →
      1 ≤ goalDistance M γ hM hγ0.le hγ1 s g) ∧
    ∀ s w g, 0 < goalValue M γ hM hγ0.le hγ1 w s → 0 < goalValue M γ hM hγ0.le hγ1 g w →
      goalDistance M γ hM hγ0.le hγ1 s g ≤
        goalDistance M γ hM hγ0.le hγ1 s w + goalDistance M γ hM hγ0.le hγ1 w g := by
  have hlog : Real.log γ < 0 := Real.log_neg hγ0 hγ1
  refine ⟨fun g => ?_, fun s g h hpos => ?_, fun s w g h1 h2 => ?_⟩
  · simp [goalDistance, goalValue_self hM hγ0.le hγ1 g]
  · rw [goalDistance, le_div_iff_of_neg hlog, one_mul]
    exact Real.log_le_log hpos (goalValue_le_gamma hM hγ0.le hγ1 h)
  · have hmul := goalValue_mul_le hM hγ0.le hγ1 s w g
    have hlogle : Real.log (goalValue M γ hM hγ0.le hγ1 w s) +
        Real.log (goalValue M γ hM hγ0.le hγ1 g w) ≤
          Real.log (goalValue M γ hM hγ0.le hγ1 g s) := by
      rw [← Real.log_mul h1.ne' h2.ne']
      exact Real.log_le_log (mul_pos h1 h2) hmul
    rw [goalDistance, goalDistance, goalDistance, ← add_div]
    exact div_le_div_of_nonpos_of_le hlog.le hlogle

end Cslib.Algorithms.Lean.MarkovDecision.GoalReachingDistance
