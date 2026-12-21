/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.IncreasinglyGreedy
public import CSLibExt.Algorithms.Lean.MDP.NaturalPolicyGradient
public import CSLibExtTest.Algorithms.Lean.MDP.StochasticQBellmanTests

/-!
# Tests for increasingly greedy sequences of policies

* **Boundary cases.** A constant sequence of policies is increasingly greedy for any transition
  values and Q-functions, and any sequence is when every transition value is `0`.
* **A positive case of `isIncreasinglyGreedy_of_greedy`.** On one state and two actions (`Bool`),
  with the transition value `1` (a stochastic MDP) and the Q-function equal to `1` at the action
  `true` and `0` at `false`, the policies that take `false` at step `0` and `true` afterwards
  form an increasingly greedy sequence: only the policies from step `1` on need be greedy.
* **Negative control: nonnegative transition values.** The same policies on the same Q-function
  satisfy the statewise condition of `IsIncreasinglyGreedy.of_expect_le` and the greedy condition
  of `isIncreasinglyGreedy_of_greedy`, but with the transition value `-1` they are not
  increasingly greedy.
* **The source's counter-example** (Appendix B): policies concentrated on minimizing actions.
  With `Q_0 = (0, 1)` and `Q_1 = (1, 0)` on the actions `(true, false)` and the stochastic
  one-state MDP, the policy minimizing `Q_k` takes `true` at step `0` and `false` at step `1`,
  so `(P^{π_1} Q_1) = 0 < 1 = (P^{π_0} Q_1)`.
* **Negative control: `γ > 0` in `isIncreasinglyGreedy_iff_stochQBellman_le`.** For `γ = 0` both
  Bellman operators are the reward, so the Bellman inequality holds for that counter-example,
  which is not increasingly greedy.
* **The converse of the statewise condition fails.** With two states (`Bool`) and every pair
  moving to the state `true`, the property constrains only the averages at `true`: policies that
  agree there form an increasingly greedy sequence although their averages at `false` decrease.
* **Soft-max policies with a constant parameter need not be increasingly greedy.** With the
  parameter `β = 1`, `Q_0 = (100, 0)` and `Q_1 = (1, 0)` on the stochastic one-state MDP, the
  soft-max policy of `Q_1` averages `Q_1` to `e / (e + 1) ≈ 0.73` and that of `Q_0` averages it to
  `e^100 / (e^100 + 1) ≈ 1`, so the inequality fails. The source (Appendix B, Lemma 3) states the
  property for soft-max policies with a non-decreasing parameter.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex.IncreasinglyGreedyTest

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Finset Matrix StochasticPolicy

/-! ## Boundary cases -/

example {S A : Type*} [Fintype S] [Fintype A] (M : MDP S A ℝ) (π : StochasticPolicy S A)
    (Q : ℕ → S × A → ℝ) : IsIncreasinglyGreedy M (fun _ => π) Q :=
  fun _ => le_rfl

example {S A : Type*} [Fintype S] [Fintype A] (r : S → A → ℝ) (π : ℕ → StochasticPolicy S A)
    (Q : ℕ → S × A → ℝ) : IsIncreasinglyGreedy ⟨r, fun _ _ _ => 0⟩ π Q := by
  intro k p
  simp [stateActionKernel, mulVec, dotProduct]

/-! ## Dirac policies on one state -/

/-- Under the Dirac policy of `σ`, `P^π Q` evaluates `Q` at the action `σ x'` of each next
state. -/
theorem mulVec_ofDet {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A] (M : MDP S A ℝ)
    (σ : S → A) (Q : S × A → ℝ) (x : S) (a : A) :
    (stateActionKernel M (ofDet σ) *ᵥ Q) (x, a) = ∑ x', M.prob x a x' * Q (x', σ x') := by
  simp only [(stateActionKernel_mulVec_apply M (ofDet σ) Q x a).2,
    StochasticQBellmanTest.expect_ofDet]

/-- One state, two actions, reward `0` and the transition value `p`. -/
def oneState (p : ℝ) : MDP Unit Bool ℝ := ⟨fun _ _ => 0, fun _ _ _ => p⟩

example : (oneState 1).Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [oneState]⟩

/-- The Q-function equal to `1` at the action `true` and `0` at `false`. -/
def Qtrue (p : Unit × Bool) : ℝ := if p.2 then 1 else 0

/-- The Dirac policy of `false` at step `0`, then of `true`. -/
noncomputable def πup (k : ℕ) : StochasticPolicy Unit Bool := ofDet fun _ => decide (k ≠ 0)

theorem qMax_Qtrue (x : Unit) : qMax Qtrue x = 1 :=
  le_antisymm (Finset.sup'_le _ _ fun b _ => by cases b <;> simp [Qtrue])
    (Finset.le_sup'_of_le _ (Finset.mem_univ true) (by simp [Qtrue]))

-- From step `1` on, `πup` is concentrated on the maximizing action `true` of `Qtrue`.
theorem πup_greedy (k : ℕ) (x : Unit) (a : Bool) (ha : (πup (k + 1)).prob x a ≠ 0) :
    Qtrue (x, a) = qMax Qtrue x := by
  rw [πup, ofDet_prob] at ha
  have : a = true := by simpa using ha
  simp [this, Qtrue, qMax_Qtrue]

-- The statewise averages of `Qtrue` do not decrease along `πup`.
theorem πup_expect_le (k : ℕ) (y : Unit) :
    (πup k).expect Qtrue y ≤ (πup (k + 1)).expect Qtrue y := by
  simp only [StochasticPolicy.expect, πup, ofDet_prob, Fintype.sum_bool, Qtrue]
  by_cases hk : k = 0 <;> simp [hk]

example : IsIncreasinglyGreedy (oneState 1) πup fun _ => Qtrue :=
  isIncreasinglyGreedy_of_greedy (fun _ _ _ => zero_le_one) fun k => πup_greedy k

/-- Negative control: with the transition value `-1`, the hypotheses of
`IsIncreasinglyGreedy.of_expect_le` and `isIncreasinglyGreedy_of_greedy` other than the
nonnegativity of the transition values hold (`πup_expect_le`, `πup_greedy`), and the
conclusion fails. -/
theorem not_isIncreasinglyGreedy_neg :
    ¬ IsIncreasinglyGreedy (oneState (-1)) πup fun _ => Qtrue := by
  intro h
  have := h 0 ((), true)
  simp [mulVec_ofDet, πup, Qtrue, oneState] at this
  norm_num at this

/-! ## The source's counter-example: minimizing policies -/

/-- `Qmin k` is `0` at the action `k == 0` and `1` at the other. -/
def Qmin (k : ℕ) (p : Unit × Bool) : ℝ := if p.2 = (k == 0) then 0 else 1

/-- The Dirac policy of the action `k == 0`, which minimizes `Qmin k`. -/
noncomputable def πmin (k : ℕ) : StochasticPolicy Unit Bool := ofDet fun _ => (k == 0)

example (k : ℕ) (b : Bool) : Qmin k ((), (k == 0)) ≤ Qmin k ((), b) := by
  simp only [Qmin]
  split_ifs <;> norm_num

theorem not_isIncreasinglyGreedy_min : ¬ IsIncreasinglyGreedy (oneState 1) πmin Qmin := by
  intro h
  have := h 0 ((), true)
  simp [mulVec_ofDet, πmin, Qmin, oneState] at this
  norm_num at this

/-- Negative control: for `γ = 0` the Bellman form holds for the minimizing policies, which are
not increasingly greedy. -/
example : ¬ (IsIncreasinglyGreedy (oneState 1) πmin Qmin ↔
    ∀ k, stochQBellman (oneState 1) 0 (πmin k) (Qmin (k + 1)) ≤
      stochQBellman (oneState 1) 0 (πmin (k + 1)) (Qmin (k + 1))) :=
  fun h => not_isIncreasinglyGreedy_min (h.2 fun k => by simp [stochQBellman])

/-! ## The converse of the statewise condition -/

/-- Two states and two actions; every pair moves to the state `true`. -/
def toTrue : MDP Bool Bool ℝ := ⟨fun _ _ => 0, fun _ _ x' => if x' then 1 else 0⟩

example : toTrue.Stochastic :=
  ⟨fun _ _ x' => by cases x' <;> simp [toTrue], fun _ _ => by simp [toTrue]⟩

/-- The Q-function equal to `1` at the action `true` and `0` at `false`, in both states. -/
def Qact (p : Bool × Bool) : ℝ := if p.2 then 1 else 0

/-- At step `0` the action `true` in both states; afterwards the action named by the state. -/
noncomputable def πreach (k : ℕ) : StochasticPolicy Bool Bool :=
  ofDet fun x => if k = 0 then true else x

theorem isIncreasinglyGreedy_reach : IsIncreasinglyGreedy toTrue πreach fun _ => Qact := by
  rintro k ⟨x, a⟩
  by_cases hk : k = 0 <;> simp [πreach, hk, mulVec_ofDet, toTrue, Qact]

theorem not_expect_le_reach :
    ¬ ∀ k y, (πreach k).expect Qact y ≤ (πreach (k + 1)).expect Qact y := by
  intro h
  have := h 0 false
  simp [StochasticPolicy.expect, πreach, ofDet_prob, Qact] at this
  norm_num at this

/-! ## Soft-max policies with a constant parameter -/

/-- `Q_0 = (100, 0)` and `Q_k = (1, 0)` for `k ≥ 1` on the actions `(true, false)`. -/
def Qsoft (k : ℕ) (p : Unit × Bool) : ℝ := if p.2 then (if k = 0 then 100 else 1) else 0

/-- The soft-max policies of `Qsoft k` with the parameter `β = 1`. -/
noncomputable def πsoft (k : ℕ) : StochasticPolicy Unit Bool :=
  softmax fun x a => 1 * Qsoft k (x, a)

theorem not_isIncreasinglyGreedy_soft : ¬ IsIncreasinglyGreedy (oneState 1) πsoft Qsoft := by
  intro h
  have := h 0 ((), true)
  rw [(stateActionKernel_mulVec_apply _ _ _ _ _).2,
    (stateActionKernel_mulVec_apply _ _ _ _ _).2] at this
  simp only [oneState, Fintype.univ_unit, Finset.sum_singleton, one_mul, StochasticPolicy.expect,
    πsoft, softmax_prob, Fintype.sum_bool, Qsoft] at this
  norm_num at this
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at this
  have h1 : Real.exp 1 < Real.exp 100 := Real.exp_lt_exp.2 (by norm_num)
  nlinarith [Real.exp_pos 1, Real.exp_pos 100]

end Cslib.Algorithms.Lean.MarkovDecision.Simplex.IncreasinglyGreedyTest
