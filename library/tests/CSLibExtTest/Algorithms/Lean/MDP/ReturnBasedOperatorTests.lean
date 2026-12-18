/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ReturnBasedOperator
import Mathlib.Tactic.NormNum

/-!
# Tests for return-based off-policy operators

On any finite Markov decision process:

* with `γ = 0` every trace has a finite trace mass and the operator is the reward, `𝓡Q = r`;
* the zero trace, cut at once, has the trace mass `C = 1`, and its operator is the Q-function
  Bellman operator `T^π`.

On one state and one action, with the reward `r`, a constant trace `κ` has the trace masses
`𝔼[∏_{s=1}^t c_s] = κ^t`. The page's divergent example: for `γ = 1/2`, the constant trace
`2/γ = 4`, with `r = 1` and `Q = 0`, has the terms `γ^t 𝔼[(∏ c_s) δ_t] = 2^t`, and its trace mass
is infinite.

On one state and the actions `true` and `false`:

* the forced first action has mass `1` even when the behaviour policy never takes it;
* the trace products are taken at the actions $a_1, \dots, a_t$ and not at the forced $a_0$: for
  the behaviour policy that takes each action with probability `1/2`, the forced first action
  `true` and the trace $c_s(b, h) = 3$ if $b$ is `true` and $1$ otherwise, the trace masses are
  $\mathbb{E}[\prod_{s=1}^t c_s] = 2^t$. A product $\prod_{s=0}^{t-1}$ would give $3 \cdot 2^{t-1}$
  for $t \ge 1$, and a coefficient at $a_0$ would give $3 \cdot 2^t$.
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExtTest.Algorithms.Lean.MarkovDecision.ReturnBasedOperator

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
  Cslib.Algorithms.Lean.MarkovDecision.Simplex.CausalTrace

/-! ## Any finite Markov decision process -/

section General

variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq X]

/-- With `γ = 0`, every trace has a finite trace mass. -/
theorem hasFiniteMass_zero (c : CausalTrace X A) (M : MDP X A ℝ) (hM : M.Stochastic)
    (μ : StochasticPolicy X A) : c.HasFiniteMass M hM 0 μ := fun x a =>
  (hasSum_single 0 fun t ht => by rw [zero_pow ht, zero_mul]).summable

/-- With `γ = 0`, the operator is the reward. -/
example (c : CausalTrace X A) (M : MDP X A ℝ) (hM : M.Stochastic) (π μ : StochasticPolicy X A)
    (Q : X × A → ℝ) (x : X) (a : A) :
    c.returnOperator M hM 0 π μ (hasFiniteMass_zero c M hM μ) Q (x, a) = M.reward x a := by
  rw [returnOperator_apply, tsum_eq_single 0 fun t ht => by rw [zero_pow ht, zero_mul], pow_zero,
    one_mul, tdTerm, HistoryPolicy.sum_law_one_forcedFirst M hM μ x a
      (fun h b y => c.traceProd 0 h b * (M.reward (History.last 0 h) b + 0 * π.expect Q y -
        Q (History.last 0 h, b)))]
  simp only [traceProd_zero, one_mul, zero_mul, add_zero]
  rw [← Finset.sum_mul, hM.2 x a, one_mul]
  change Q (x, a) + (M.reward x a - Q (x, a)) = _
  ring

/-- The zero trace has the trace masses `0` after time `0`. -/
theorem massTerm_constant_zero_succ (M : MDP X A ℝ) (hM : M.Stochastic)
    (μ : StochasticPolicy X A) (x : X) (a : A) (k : ℕ) :
    (constant 0 le_rfl : CausalTrace X A).massTerm M hM μ x a (k + 1) = 0 := by
  rw [massTerm_succ]
  simp [constant]

/-- The zero trace has a finite trace mass, for every `γ`. -/
theorem constant_zero_hasFiniteMass (M : MDP X A ℝ) (hM : M.Stochastic) (γ : ℝ)
    (μ : StochasticPolicy X A) : (constant 0 le_rfl : CausalTrace X A).HasFiniteMass M hM γ μ :=
  fun x a => (hasSum_single 0 fun t ht => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    rw [massTerm_constant_zero_succ, mul_zero]).summable

/-- The zero trace has the trace mass `C = 1`, so the coefficient `1 - (1 - γ) C` is `γ`. -/
example (M : MDP X A ℝ) (hM : M.Stochastic) (γ : ℝ) (μ : StochasticPolicy X A) (x : X) (a : A) :
    (constant 0 le_rfl : CausalTrace X A).traceMass M hM γ μ x a = 1 ∧
      1 - (1 - γ) * (constant 0 le_rfl : CausalTrace X A).traceMass M hM γ μ x a = γ := by
  have h : (constant 0 le_rfl : CausalTrace X A).traceMass M hM γ μ x a = 1 := by
    rw [traceMass, tsum_eq_single 0 fun t ht => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
      rw [massTerm_constant_zero_succ, mul_zero], pow_zero, one_mul, massTerm_zero]
  exact ⟨h, by rw [h]; ring⟩

/-- The operator of the zero trace is the Q-function Bellman operator `T^π`. -/
example (M : MDP X A ℝ) (hM : M.Stochastic) (γ : ℝ) (π μ : StochasticPolicy X A)
    (Q : X × A → ℝ) (x : X) (a : A) :
    (constant 0 le_rfl : CausalTrace X A).returnOperator M hM γ π μ
      (constant_zero_hasFiniteMass M hM γ μ) Q (x, a) = stochQBellman M γ π Q (x, a) := by
  have hsucc : ∀ k, (constant 0 le_rfl : CausalTrace X A).tdTerm M hM γ π μ Q x a (k + 1) = 0 := by
    intro k
    simp [tdTerm, traceProd_succ, constant]
  rw [returnOperator_apply, tsum_eq_single 0 fun t ht => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
      rw [hsucc, mul_zero], pow_zero, one_mul, tdTerm,
    HistoryPolicy.sum_law_one_forcedFirst M hM μ x a
      (fun h b y => (constant 0 le_rfl : CausalTrace X A).traceProd 0 h b *
        (M.reward (History.last 0 h) b + γ * π.expect Q y - Q (History.last 0 h, b))),
    stochQBellman_apply, qValue]
  simp only [traceProd_zero, one_mul]
  change Q (x, a) + ∑ y, M.prob x a y * (M.reward x a + γ * π.expect Q y - Q (x, a)) = _
  have hs : ∑ y, M.prob x a y * (M.reward x a + γ * π.expect Q y - Q (x, a)) =
      (M.reward x a - Q (x, a)) * ∑ y, M.prob x a y + γ * ∑ y, M.prob x a y * π.expect Q y := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hs, hM.2 x a]
  ring

end General

/-! ## One state and one action -/

section OneAction

/-- The Markov decision process on one state and one action, with the reward `r`. -/
def unitMDP (r : ℝ) : MDP Unit Unit ℝ where
  reward _ _ := r
  prob _ _ _ := 1

theorem unitMDP_stochastic (r : ℝ) : (unitMDP r).Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [unitMDP]⟩

theorem prob_unit (π : StochasticPolicy Unit Unit) (y : Unit) (b : Unit) : π.prob y b = 1 := by
  have := π.sum_prob y
  simpa using this

theorem sum_law_unit (r : ℝ) (μ : StochasticPolicy Unit Unit) (a : Unit) (t : ℕ) :
    ∑ q : History Unit Unit t × (Unit × Unit),
      (HistoryPolicy.law (unitMDP r) (unitMDP_stochastic r) (HistoryPolicy.forcedFirst μ a) ()
        (t + 1) q).toReal = 1 :=
  sum_law_forcedFirst_succ _ _ _ () a t

/-- The `t`-th expectations of the operator of a constant trace `κ`. -/
theorem tdTerm_constant (r γ κ : ℝ) (hκ : 0 ≤ κ) (π μ : StochasticPolicy Unit Unit)
    (Q : Unit × Unit → ℝ) (x a : Unit) (t : ℕ) :
    (constant κ hκ).tdTerm (unitMDP r) (unitMDP_stochastic r) γ π μ Q x a t =
      κ ^ t * (r + γ * Q ((), ()) - Q ((), ())) := by
  have he : ∀ y, π.expect Q y = Q ((), ()) := fun y => by
    simp [StochasticPolicy.expect, prob_unit]
  rw [tdTerm]
  simp only [traceProd_constant, he]
  change ∑ q : History Unit Unit t × (Unit × Unit),
    (HistoryPolicy.law (unitMDP r) (unitMDP_stochastic r) (HistoryPolicy.forcedFirst μ a) ()
      (t + 1) q).toReal * (κ ^ t * (r + γ * Q ((), ()) - Q ((), ()))) = _
  rw [← Finset.sum_mul, sum_law_unit, one_mul]

/-- The page's divergent example: for `γ = 1/2`, the constant trace `2/γ = 4` with `r = 1` and
`Q = 0` has the terms `2^t`. -/
example (π μ : StochasticPolicy Unit Unit) (t : ℕ) :
    (1 / 2 : ℝ) ^ t * (constant 4 (by norm_num)).tdTerm (unitMDP 1) (unitMDP_stochastic 1) (1 / 2)
      π μ 0 () () t = 2 ^ t := by
  rw [tdTerm_constant, ← mul_assoc, ← mul_pow]
  norm_num

/-- Its trace mass is infinite. -/
example (μ : StochasticPolicy Unit Unit) :
    ¬ (constant 4 (by norm_num)).HasFiniteMass (unitMDP 1) (unitMDP_stochastic 1) (1 / 2) μ := by
  intro h
  have hs := h () ()
  simp only [massTerm_constant _ _ μ] at hs
  have h1 : Summable fun _ : ℕ => (1 : ℝ) :=
    Summable.of_nonneg_of_le (fun _ => zero_le_one) (fun t => by
      rw [← mul_pow]
      norm_num
      exact one_le_pow₀ (by norm_num)) hs
  exact one_ne_zero ((summable_const_iff (1 : ℝ)).1 h1)


theorem constant_hasFiniteMass_unit (r γ κ : ℝ) (hγ : 0 ≤ γ * κ) (hγ1 : γ * κ < 1)
    (hκ : 0 ≤ κ) (μ : StochasticPolicy Unit Unit) :
    (constant κ hκ).HasFiniteMass (unitMDP r) (unitMDP_stochastic r) γ μ := fun x a => by
  simp only [massTerm_constant _ _ μ, ← mul_pow]
  exact summable_geometric_of_lt_one hγ hγ1

theorem returnOperator_constant_zero_unit (κ : ℝ) (hκ : 0 ≤ κ) (hγκ : 0 ≤ 1 / 2 * κ)
    (hγκ1 : 1 / 2 * κ < 1) (π μ : StochasticPolicy Unit Unit) :
    (constant κ hκ).returnOperator (unitMDP 1) (unitMDP_stochastic 1) (1 / 2) π μ
      (constant_hasFiniteMass_unit 1 (1 / 2) κ hγκ hγκ1 hκ μ) 0 ((), ()) =
        (1 - 1 / 2 * κ)⁻¹ := by
  rw [returnOperator_apply]
  simp only [tdTerm_constant, Pi.zero_apply, mul_zero, sub_zero, add_zero, mul_one, zero_add,
    ← mul_pow]
  exact tsum_geometric_of_lt_one hγκ hγκ1


end OneAction

/-! ## One state and two actions -/

section TwoActions

/-- The policy that takes the action `b` with probability one. -/
noncomputable def only (b : Bool) : StochasticPolicy Unit Bool := StochasticPolicy.ofDet fun _ => b

theorem only_prob (b : Bool) (x : Unit) (b' : Bool) :
    (only b).prob x b' = if b' = b then 1 else 0 := by
  simp [only, StochasticPolicy.ofDet_prob]

/-- The Markov decision process on one state and the actions `true` and `false`, with the reward
`1`. -/
def twoMDP : MDP Unit Bool ℝ where
  reward _ _ := 1
  prob _ _ _ := 1

theorem twoMDP_stochastic : twoMDP.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [twoMDP]⟩

/-- The forced first action `false` has mass `1`, though the behaviour policy never takes it. -/
example : (HistoryPolicy.law twoMDP twoMDP_stochastic (HistoryPolicy.forcedFirst (only true) false)
    () 1 ((), (false, ()))).toReal = 1 := by
  rw [HistoryPolicy.law_toReal_apply_succ, HistoryPolicy.law_zero_toReal_apply,
    HistoryPolicy.forcedFirst_actionLaw_zero_self]
  simp [twoMDP]


/-- The policy that takes each action with probability `1/2`. -/
noncomputable def half : StochasticPolicy Unit Bool :=
  StochasticPolicy.mix (1 / 2) (by norm_num) (by norm_num) (only true) (only false)

theorem half_prob (x : Unit) (b : Bool) : half.prob x b = 1 / 2 := by
  rw [half, StochasticPolicy.mix_prob, only_prob, only_prob]
  cases b <;> norm_num

/-- The trace with the coefficient `3` at the action `true` and `1` at the action `false`. -/
def boolTrace : CausalTrace Unit Bool where
  coeff _ b _ := if b then 3 else 1
  coeff_nonneg _ b _ := by cases b <;> norm_num

/-- With the behaviour `half` and the forced first action `true`, the trace masses of `boolTrace`
are `2^t`: the coefficients are taken at $a_1, \dots, a_t$, each of mean `2`, and not at the forced
$a_0$. -/
theorem massTerm_boolTrace (t : ℕ) :
    boolTrace.massTerm twoMDP twoMDP_stochastic half () true t = 2 ^ t := by
  induction t with
  | zero => exact massTerm_zero _ _ _ _ _ _
  | succ k ih =>
    rw [massTerm_succ]
    have hb : ∀ h : History Unit Bool (k + 1),
        ∑ b, half.prob h.2.2 b * boolTrace.coeff k.succPNat b h = 2 := by
      intro h
      simp only [Fintype.sum_bool, half_prob, boolTrace]
      norm_num
    simp only [hb]
    rw [pow_succ, ← ih, massTerm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun h _ => by ring


end TwoActions

end CSLibExtTest.Algorithms.Lean.MarkovDecision.ReturnBasedOperator
