/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.TokenLevelOptimalPolicy

/-!
# Tests for the token-level form of the KL-regularized optimal policy

A two-step example: the vocabulary is `Bool`, the reference policy `coin` draws every token
uniformly, `β = 1`, and the reward `bonus` of a sequence of two tokens is `log 3` when both
tokens are `true` and `0` otherwise.

* The soft values: `V₁(true) = log 2`, `V₁(false) = 0` and `V₀ = log (3 / 2)`.
* The token policy draws `true` first with probability `2 / 3`, then `true` again with
  probability `3 / 4`, so the sequence `(true, true)` has probability `1 / 2`, which is
  `(1 / 4) · 3 / (3 / 2)`, its tilted probability.
* The general statements, applied to the example: the law of the sequences of the token policy
  is the tilted law, `V₀` is `log Z`, and the per-token log-ratios of `(true, true)` sum to
  `log 3 - V₀`.
-/

namespace CSLibExtTest.MachineLearning.TokenLevelOptimalPolicy

open Cslib.MachineLearning.TokenLevelOptimalPolicy Cslib.MachineLearning.TokenLevelKL
  Cslib.MachineLearning.KLRegularizedReward
open scoped ENNReal

/-- The uniform law on `Bool`. -/
noncomputable def coinLaw : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by simp [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top])

/-- Every token uniform. -/
noncomputable def coin : (t : ℕ) → (Fin t → Bool) → PMF Bool := fun _ _ => coinLaw

/-- The reward `log 3` when both tokens are `true`, and `0` otherwise. -/
noncomputable def bonus (o : Fin 2 → Bool) : ℝ := if o 0 = true ∧ o 1 = true then Real.log 3 else 0

theorem coin_toReal (t : ℕ) (h : Fin t → Bool) (b : Bool) : (coin t h b).toReal = 1 / 2 := by
  simp [coin, coinLaw]

theorem softValue_one_true : softValue coin 1 bonus 1 ![true] = Real.log 2 := by
  rw [softValue_of_lt _ _ _ (by norm_num), one_mul, partitionFunction, Fintype.sum_bool]
  simp only [Nat.reduceAdd, softValue_self, coin_toReal, div_one, bonus]
  simp [Fin.snoc, Real.exp_log]
  norm_num

theorem softValue_one_false : softValue coin 1 bonus 1 ![false] = 0 := by
  rw [softValue_of_lt _ _ _ (by norm_num), one_mul, partitionFunction, Fintype.sum_bool]
  simp only [Nat.reduceAdd, softValue_self, coin_toReal, div_one, bonus]
  simp [Fin.snoc]
  norm_num

theorem softValue_zero : softValue coin 1 bonus 0 Fin.elim0 = Real.log (3 / 2) := by
  rw [softValue_of_lt _ _ _ (by norm_num), one_mul, partitionFunction, Fintype.sum_bool]
  simp only [Nat.reduceAdd, coin_toReal, div_one]
  rw [show Fin.snoc (α := fun _ => Bool) (Fin.elim0 : Fin 0 → Bool) true = ![true] from
      funext fun i => by fin_cases i; rfl,
    show Fin.snoc (α := fun _ => Bool) (Fin.elim0 : Fin 0 → Bool) false = ![false] from
      funext fun i => by fin_cases i; rfl,
    softValue_one_true, softValue_one_false, Real.exp_log (by norm_num), Real.exp_zero]
  norm_num

-- The first token is `true` with probability `2 / 3`.
example : (tokenPolicy coin 1 bonus 0 Fin.elim0 true).toReal = 2 / 3 := by
  rw [tokenPolicy_toReal _ _ _ (by norm_num), coin_toReal, div_one,
    show Fin.snoc (α := fun _ => Bool) (Fin.elim0 : Fin 0 → Bool) true = ![true] from
      funext fun i => by fin_cases i; rfl,
    softValue_one_true, softValue_zero, Real.exp_sub, Real.exp_log (by norm_num),
    Real.exp_log (by norm_num)]
  norm_num

-- After `true`, the second token is `true` with probability `3 / 4`.
example : (tokenPolicy coin 1 bonus 1 ![true] true).toReal = 3 / 4 := by
  rw [tokenPolicy_toReal _ _ _ (by norm_num), coin_toReal, div_one, softValue_self,
    softValue_one_true, Real.exp_sub, Real.exp_log (by norm_num)]
  simp [bonus, Fin.snoc, Real.exp_log]
  norm_num

-- The law of the sequences of the token policy is the tilted law.
example : seqLaw (tokenPolicy coin 1 bonus) 2 =
    optimalPolicy (fun p : Unit × (Fin 2 → Bool) => bonus p.2) (fun _ => seqLaw coin 2) 1 () :=
  seqLaw_tokenPolicy (fun _ => coin) 1 (fun p : Unit × (Fin 2 → Bool) => bonus p.2) ()

-- `V₀ = log Z`, so `Z = 3 / 2`.
example : partitionFunction (fun p : Unit × (Fin 2 → Bool) => bonus p.2) (fun _ => seqLaw coin 2)
    1 () = 3 / 2 := by
  have h := softValue_zero_eq_mul_log (fun _ => coin) (fun p : Unit × (Fin 2 → Bool) => bonus p.2)
    () one_ne_zero
  rw [one_mul] at h
  change softValue coin 1 bonus 0 Fin.elim0 = _ at h
  rw [softValue_zero] at h
  have hZ := partitionFunction_pos (fun p : Unit × (Fin 2 → Bool) => bonus p.2)
    (fun _ => seqLaw coin 2) 1 ()
  exact (Real.log_injOn_pos (Set.mem_Ioi.2 hZ) (Set.mem_Ioi.2 (by norm_num)) h.symm)

-- The per-token log-ratios of `(true, true)` sum to `log 3 - V₀`.
example : 1 * ∑ t, tokenLogRatio (tokenPolicy coin 1 bonus) coin ![true, true] t =
    Real.log 3 - Real.log (3 / 2) := by
  have h := mul_sum_tokenLogRatio_tokenPolicy (fun _ => coin)
    (fun p : Unit × (Fin 2 → Bool) => bonus p.2) () one_ne_zero (o := ![true, true])
    (by rw [seqLaw_apply]; simp [coin, coinLaw])
  change _ = bonus ![true, true] - softValue coin 1 bonus 0 Fin.elim0 at h
  rw [h, softValue_zero]
  simp [bonus]

end CSLibExtTest.MachineLearning.TokenLevelOptimalPolicy
