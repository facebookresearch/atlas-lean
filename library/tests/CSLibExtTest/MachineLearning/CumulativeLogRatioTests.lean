/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.CumulativeLogRatio
import Mathlib.Tactic

/-!
# Tests for the soft values written with the log-ratios of a policy

* One token: the value of a token is `v + β log (π/π_ref)`, and the Bellman equation at the empty
  prefix gives back `v`.
* A terminal error at most `δ` in absolute value: `|V* − v| ≤ δ`, `β` times the sum of the two
  divergences is at most `min (2 δ) (δ² / β)`, and the objective of the policy is within
  `min (2 δ) (δ² / (2 β))` of the optimum.
* Two tokens with exact numbers: on `Bool` with the uniform reference policy and the reward
  `β log 2` per `true`, the policy playing `true` with probability `2/3` after every prefix has
  values equal to the reward when `v = β log (9/4)`; so its law is the optimal law and
  `β log (9/4)` is the optimal value.
-/

open MeasureTheory InformationTheory Cslib.MachineLearning.TokenLevelKL

namespace CSLibExtTest.MachineLearning.CumulativeLogRatio

section General

variable {V : Type*} [Fintype V]

/-- **One token.** The value of the token `a` after the empty prefix is
`v + β log (π(a) / π_ref(a))`, and the Bellman equation at the empty prefix reads
`β log ∑_a π_ref(a) exp (Q_1(a) / β) = v`. -/
example {π πref : (t : ℕ) → (Fin t → V) → PMF V} (hπ : ∀ t (h : Fin t → V) a, π t h a ≠ 0)
    (hπref : ∀ t (h : Fin t → V) a, πref t h a ≠ 0) {β : ℝ} (hβ : β ≠ 0) (v : ℝ)
    (h0 : Fin 0 → V) :
    (∀ a, logRatioValue π πref β v 1 (Fin.snoc (α := fun _ => V) h0 a) =
      v + β * Real.log ((π 0 h0 a).toReal / (πref 0 h0 a).toReal)) ∧
    β * Real.log (∑ a, (πref 0 h0 a).toReal *
      Real.exp (logRatioValue π πref β v 1 (Fin.snoc (α := fun _ => V) h0 a) / β)) = v := by
  obtain ⟨h1, h2, -⟩ := logRatioValue_spec hπ hπref hβ v
  have hpure : ∀ p : (t : ℕ) → (Fin t → V) → PMF V, seqLaw p 0 h0 = 1 := fun p => by
    rw [seqLaw, PMF.pure_apply, ite_eq_left (funext fun i => i.elim0)]
  refine ⟨fun a => ?_, ?_⟩
  · rw [h1, seqLaw_succ_snoc, seqLaw_succ_snoc, hpure, hpure, one_mul, one_mul]
  · rw [h2 0 h0]
    simp [logRatioValue]

variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **A terminal error at most `δ`.** If `|r(a) − Q_T(a)| ≤ δ` for every sequence `a`, then
`|V* − v| ≤ δ`, `β (KL(π* ‖ π_T) + KL(π_T ‖ π*)) ≤ min (2 δ) (δ² / β)`, and the objective of `π`
is at least `V* − min (2 δ) (δ² / (2 β))`: a small error `δ` costs `δ² / (2 β)`. -/
example {π πref : (t : ℕ) → (Fin t → V) → PMF V} (hπ : ∀ t (h : Fin t → V) a, π t h a ≠ 0)
    (hπref : ∀ t (h : Fin t → V) a, πref t h a ≠ 0) {β : ℝ} (hβ : 0 < β) {T : ℕ}
    (r : (Fin T → V) → ℝ) (v : ℝ) {δ : ℝ}
    (hδ : ∀ a, |r a - logRatioValue π πref β v T a| ≤ δ) :
    |optimalSeqValue πref β T r - v| ≤ δ ∧
    β * ((klDiv (optimalSeqLaw πref β T r).toMeasure (seqLaw π T).toMeasure).toReal +
        (klDiv (seqLaw π T).toMeasure (optimalSeqLaw πref β T r).toMeasure).toReal) ≤
      min (2 * δ) (δ ^ 2 / β) ∧
    optimalSeqValue πref β T r - min (2 * δ) (δ ^ 2 / (2 * β)) ≤
      ∑ a, (seqLaw π T a).toReal * r a -
        β * (klDiv (seqLaw π T).toMeasure (seqLaw πref T).toMeasure).toReal := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ :=
    (logRatioValue_terminal_error_spec hπ hπref hβ r v).1 (-δ) δ fun a => abs_le.1 (hδ a)
  have e1 : δ - -δ = 2 * δ := by ring
  have e2 : (2 * δ) ^ 2 / (4 * β) = δ ^ 2 / β := by field_simp; ring
  have e3 : (2 * δ) ^ 2 / (8 * β) = δ ^ 2 / (2 * β) := by field_simp; ring
  rw [e1, e2] at h3
  rw [e1, e3] at h4
  exact ⟨abs_le.2 ⟨h1, h2⟩, h3, h4⟩

end General

/-! ### Two tokens with exact numbers -/

/-- The law on `Bool` giving `true` the probability `p`. -/
noncomputable def coin (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then p else 1 - p)) (by
    rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
      ← ENNReal.ofReal_add hp0 (by linarith), add_sub_cancel, ENNReal.ofReal_one])

theorem coin_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    (coin p hp0 hp1 b).toReal = if b then p else 1 - p := by
  rw [coin, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by split_ifs <;> linarith)]

/-- The uniform reference policy on `Bool`, the same after every prefix. -/
noncomputable def uniformCoin : (t : ℕ) → (Fin t → Bool) → PMF Bool :=
  fun _ _ => coin (1 / 2) (by norm_num) (by norm_num)

/-- The policy playing `true` with probability `2/3` after every prefix. -/
noncomputable def biasedCoin : (t : ℕ) → (Fin t → Bool) → PMF Bool :=
  fun _ _ => coin (2 / 3) (by norm_num) (by norm_num)

/-- The reward `β log 2` per `true` among two tokens. -/
noncomputable def trueReward (β : ℝ) (a : Fin 2 → Bool) : ℝ :=
  β * Real.log 2 * ((if a 0 then 1 else 0) + (if a 1 then 1 else 0))

theorem uniformCoin_ne_zero (t : ℕ) (h : Fin t → Bool) (b : Bool) : uniformCoin t h b ≠ 0 := by
  intro h0
  have := coin_toReal (1 / 2) (by norm_num) (by norm_num) b
  rw [show coin (1 / 2) _ _ = uniformCoin t h from rfl, h0, ENNReal.toReal_zero] at this
  cases b <;> norm_num at this

theorem biasedCoin_ne_zero (t : ℕ) (h : Fin t → Bool) (b : Bool) : biasedCoin t h b ≠ 0 := by
  intro h0
  have := coin_toReal (2 / 3) (by norm_num) (by norm_num) b
  rw [show coin (2 / 3) _ _ = biasedCoin t h from rfl, h0, ENNReal.toReal_zero] at this
  cases b <;> norm_num at this

/-- **Two tokens with exact numbers.** With the uniform reference policy on `Bool` and the
reward `β log 2` per `true` among two tokens, the policy playing `true` with probability `2/3`
after every prefix has values equal to the reward when `v = β log (9/4)`. So its law of the two
tokens is the optimal law, and `β log (9/4)` is the optimal value. -/
example {β : ℝ} (hβ : 0 < β) :
    seqLaw biasedCoin 2 = optimalSeqLaw uniformCoin β 2 (trueReward β) ∧
      β * Real.log (9 / 4) = optimalSeqValue uniformCoin β 2 (trueReward β) := by
  refine (logRatioValue_terminal_error_spec biasedCoin_ne_zero uniformCoin_ne_zero hβ
    (trueReward β) (β * Real.log (9 / 4))).2.1.1 fun a => ?_
  rw [(logRatioValue_spec biasedCoin_ne_zero uniformCoin_ne_zero hβ.ne' _).1 2 a,
    seqLaw_apply, seqLaw_apply, Fin.prod_univ_two, Fin.prod_univ_two, ENNReal.toReal_mul,
    ENNReal.toReal_mul]
  simp only [biasedCoin, uniformCoin, coin_toReal, trueReward]
  rw [← mul_add, ← Real.log_mul (by norm_num) (by split_ifs <;> norm_num)]
  rcases Bool.eq_false_or_eq_true (a 0) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (a 1) with h1 | h1 <;>
    simp only [h0, h1, ite_true, ite_false, Bool.false_eq_true] <;> norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

end CSLibExtTest.MachineLearning.CumulativeLogRatio
