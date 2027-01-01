/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.TextLearningSpeed
import CSLibExt.Algorithms.Lean.MDP.SoftmaxPolicyGradient
import MathlibExt.Probability.FiniteProbability

/-!
# Tests for the learning speed of a softmax policy over texts

* `one_token_equality`: for one token, two answers and one right answer, the speed limit holds
  with equality.
* `two_tokens_half`: two tokens, one right text, every token right with probability `1/2`:
  `J = 1/4`, squared gradient norm `1/16`, speed limit `9/64`, and the entropy bound.
* `constant_reward_gradient`: a constant reward has a zero gradient.
* `no_success_no_gradient`: rewards in `[0, 1]` with expected reward `0` give a zero gradient.
* `time_from_one_in_a_thousand`: along the gradient flow from `J = 1/1000`, the expected reward
  reaches `1/2` only after the time `499/H`.
* `one_state_policy_gradient`: the policy gradient theorem for softmax policies on a Markov
  decision process with one state and the two tokens as actions.
-/

open Finset Real Cslib.MachineLearning.TextLearningSpeed

namespace CSLibExtTest.MachineLearning.VerifiableRewards.TextLearningSpeedTests

/-- **One token, two answers (`speed_limit_sharp`, items 1 and 2, with $H = 1$).** For one token,
the tokens `true` (right, reward $1$) and `false` (reward $0$) and the softmax policy that writes
`true` with probability $0 < q < 1$, the squared norm of the gradient equals
$2 \cdot 1 \cdot J^2 (1 - J)^2$. -/
theorem one_token_equality {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    gradientNormSq (fun _ b => if b then log q else log (1 - q) : PartialText Bool 1 → Bool → ℝ)
      (fun x => if ∀ i, x i = true then 1 else 0) =
    2 * 1 * expectedReward
        (fun _ b => if b then log q else log (1 - q) : PartialText Bool 1 → Bool → ℝ)
        (fun x => if ∀ i, x i = true then 1 else 0) ^ 2 *
      (1 - expectedReward
        (fun _ b => if b then log q else log (1 - q) : PartialText Bool 1 → Bool → ℝ)
        (fun x => if ∀ i, x i = true then 1 else 0)) ^ 2 := by
  have h := speed_limit_sharp (H := 1) le_rfl hq0 hq1
  dsimp only at h
  obtain ⟨hJ, hG, -, -⟩ := h
  rw [hG, hJ]
  ring

/-- **Two tokens, one right text, probability $1/2$ (`speed_limit_sharp`, items 1 and 2,
`speed_limit` and `entropy_limit`).** For two tokens of two kinds, the reward $1$ for the text
of two right tokens and $0$ otherwise, and the softmax policy that writes a right token with
probability $1/2$ after every partial text: $J = 1/4$, the squared norm of the gradient is
$1/16$, the speed limit $2 \cdot 2 \cdot J^2 (1 - J)^2$ is $9/64$, and the squared norm of the
gradient is at most a quarter of the entropy of the texts. -/
theorem two_tokens_half :
    expectedReward (fun _ b => if b then log (1 / 2) else log (1 - 1 / 2) :
        PartialText Bool 2 → Bool → ℝ) (fun x => if ∀ i, x i = true then 1 else 0) = 1 / 4 ∧
    gradientNormSq (fun _ b => if b then log (1 / 2) else log (1 - 1 / 2) :
        PartialText Bool 2 → Bool → ℝ) (fun x => if ∀ i, x i = true then 1 else 0) = 1 / 16 ∧
    2 * (2 : ℝ) * (1 / 4) ^ 2 * (1 - 1 / 4) ^ 2 = 9 / 64 ∧
    gradientNormSq (fun _ b => if b then log (1 / 2) else log (1 - 1 / 2) :
        PartialText Bool 2 → Bool → ℝ) (fun x => if ∀ i, x i = true then 1 else 0) ≤
      textEntropy (fun _ b => if b then log (1 / 2) else log (1 - 1 / 2) :
        PartialText Bool 2 → Bool → ℝ) / 4 := by
  have h := speed_limit_sharp (H := 2) (by norm_num) (q := 1 / 2) (by norm_num) (by norm_num)
  dsimp only at h
  obtain ⟨hJ, hG, -, -⟩ := h
  refine ⟨by rw [hJ]; norm_num, by rw [hG]; norm_num, by norm_num, ?_⟩
  exact entropy_limit _ fun x => by split_ifs <;> norm_num

/-- **A constant reward has a zero gradient (`reward_gradient`, item 1).** For a finite nonempty
set of tokens, $H \ge 0$, every table of logits and the constant reward $c$, every coordinate of
the gradient is $0$. -/
theorem constant_reward_gradient {V : Type*} [Fintype V] [Nonempty V] {H : ℕ}
    (θ : PartialText V H → V → ℝ) (c : ℝ) (p : PartialText V H) (a : V) :
    gradient θ (fun _ => c) p a = 0 := by
  classical
  have hJ : (fun η => expectedReward η (fun _ : Fin H → V => c)) = fun _ => c := by
    funext η
    simp only [expectedReward, ← sum_mul, textProb,
      MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one, one_mul]
  have h0 : HasFDerivAt (fun η => expectedReward η (fun _ : Fin H → V => c))
      (0 : (PartialText V H → V → ℝ) →L[ℝ] ℝ) θ := by
    rw [hJ]
    exact hasFDerivAt_const c θ
  have hL := (reward_gradient θ (fun _ => c)).1.unique h0
  have := congrArg (fun L : (PartialText V H → V → ℝ) →L[ℝ] ℝ =>
    L (Pi.single p (Pi.single a (1 : ℝ)))) hL
  simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, _root_.zero_apply] at this
  rw [sum_eq_single p (fun b _ hb => by simp [hb]) (by simp)] at this
  rw [sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)] at this
  simpa using this

/-- **No success, no gradient (`speed_limit`).** For a finite nonempty set of tokens, $H \ge 0$,
every table of logits and rewards in $[0, 1]$ with expected reward $J = 0$, the squared norm of
the gradient is $0$. -/
theorem no_success_no_gradient {V : Type*} [Fintype V] [Nonempty V] {H : ℕ}
    (θ : PartialText V H → V → ℝ) {R : (Fin H → V) → ℝ} (hR : ∀ x, 0 ≤ R x ∧ R x ≤ 1)
    (h0 : expectedReward θ R = 0) : gradientNormSq θ R = 0 := by
  have h := speed_limit θ hR
  rw [h0] at h
  have hn : 0 ≤ gradientNormSq θ R := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have : gradientNormSq θ R ≤ 0 := by simpa using h
  linarith

/-- **From one in a thousand (`gradient_flow_time`, item 4).** For a finite nonempty set of
tokens, $H \ge 1$, rewards in $[0, 1]$ and a curve of tables of logits that follows the gradient
of the expected reward at every time $\tau \ge 0$, starting with expected reward $1/1000$: if the
expected reward is at least $1/2$ at a time $t \ge 0$, then $t \ge 499/H$. -/
theorem time_from_one_in_a_thousand {V : Type*} [Fintype V] [Nonempty V] {H : ℕ}
    {R : (Fin H → V) → ℝ} (hR : ∀ x, 0 ≤ R x ∧ R x ≤ 1) {c : ℝ → PartialText V H → V → ℝ}
    (hc : ∀ τ, 0 ≤ τ → HasDerivAt c (gradient (c τ) R) τ)
    (h0 : expectedReward (c 0) R = 1 / 1000) {t : ℝ} (ht : 0 ≤ t)
    (hhalf : 1 / 2 ≤ expectedReward (c t) R) : 499 / H ≤ t := by
  have h := (gradient_flow_time hR hc).2.2.2 (by rw [h0]; norm_num) t ht hhalf
  rw [h0] at h
  convert h using 1
  rcases Nat.eq_zero_or_pos H with hH | hH
  · simp [hH]
  · have : (0 : ℝ) < H := by exact_mod_cast hH
    field_simp
    norm_num

/-- The Markov decision process with one state, the two tokens as actions, the reward $1$ for
the right token `true` and $0$ for `false`, and the one state as next state. -/
noncomputable def oneStateProcess : Cslib.Algorithms.Lean.MarkovDecision.MDP Unit Bool ℝ :=
  ⟨fun _ b => if b then 1 else 0, fun _ _ _ => 1⟩

/-- The one-state process is stochastic. -/
theorem oneStateProcess_stochastic : oneStateProcess.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [oneStateProcess]⟩

/-- **The policy gradient theorem for softmax policies on one state.** For the one-state process,
the discount $1/2$, the initial weight $1$ and every table of logits, the partial derivative of
the softmax objective in the coordinate of an action is the softmax policy gradient, with the
discounted occupancy and the advantage of the softmax policy. -/
theorem one_state_policy_gradient (θ : Unit → Bool → ℝ) (a : Bool) :
    HasDerivAt (fun x => Cslib.Algorithms.Lean.MarkovDecision.Simplex.softmaxObjective
        oneStateProcess_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (fun _ => 1)
        (Function.update θ () (Function.update (θ ()) a x)))
      (Cslib.Algorithms.Lean.MarkovDecision.Simplex.softmaxPolicyGradient
        oneStateProcess_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (fun _ => 1) θ
        () a) (θ () a) :=
  Cslib.Algorithms.Lean.MarkovDecision.Simplex.hasDerivAt_softmaxObjective _ _ _ _ θ () a

end CSLibExtTest.MachineLearning.VerifiableRewards.TextLearningSpeedTests
