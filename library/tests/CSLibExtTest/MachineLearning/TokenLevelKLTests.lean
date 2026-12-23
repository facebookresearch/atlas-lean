/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.TokenLevelKL
import MathlibExt.InformationTheory.FiniteEntropy

/-!
# Tests for token-level KL penalties

The vocabulary is `Bool`, `coin` draws every token uniformly, and `copy` draws the first token
uniformly and then repeats the previous token, a policy whose next-token law depends on the prefix.

* The product formula: under `copy`, the sequence `(true, true)` has probability `1/2` and
  `(true, false)` probability `0`; under `coin`, every sequence of two tokens has probability `1/4`.
* The law of a prefix: the first token of two tokens drawn from `copy` has the law of one token.
* The chain rule: the divergence of `copy` from `coin` over two tokens, as a real number, is
  `log 2`, all of it from the second token; for one token, the chain rule gives the divergence of
  the first next-token laws.
* The per-token log-ratios: with `π = π_ref`, their expected sum is `0`, and every token's
  KL-shaped reward is `0` except the last one's, which is the reward of the sequence.
* The objective: the identity of the expected return with the KL-regularized objective, applied
  to `copy` against `coin`.
-/

namespace CSLibExtTest.MachineLearning.TokenLevelKL

open Cslib.MachineLearning.TokenLevelKL MeasureTheory InformationTheory Finset
open scoped ENNReal

/-- The uniform law on `Bool`. -/
noncomputable def coinLaw : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by simp [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top])

/-- Every token uniform. -/
noncomputable def coin : (t : ℕ) → (Fin t → Bool) → PMF Bool := fun _ _ => coinLaw

/-- The first token uniform, then the previous token repeated. -/
noncomputable def copy : (t : ℕ) → (Fin t → Bool) → PMF Bool
  | 0, _ => coinLaw
  | t + 1, h => PMF.pure (h (Fin.last t))

theorem coinLaw_apply (b : Bool) : coinLaw b = 2⁻¹ := rfl

theorem coinLaw_ne_zero (b : Bool) : coinLaw b ≠ 0 := by simp [coinLaw_apply]

-- `coin` charges every token, so every policy charges only tokens that `coin` charges.
theorem coin_ac (π : (t : ℕ) → (Fin t → Bool) → PMF Bool) :
    ∀ t (h : Fin t → Bool) v, coin t h v = 0 → π t h v = 0 :=
  fun _ _ v hv => absurd hv (coinLaw_ne_zero v)

example : seqLaw copy 2 ![true, true] = 2⁻¹ := by
  rw [seqLaw_apply, Fin.prod_univ_two]
  simp [copy, coinLaw_apply, Fin.take]

example : seqLaw copy 2 ![true, false] = 0 := by
  rw [seqLaw_apply, Fin.prod_univ_two]
  simp [copy, Fin.take]

example (o : Fin 2 → Bool) : seqLaw coin 2 o = 2⁻¹ * 2⁻¹ := by
  rw [seqLaw_apply, Fin.prod_univ_two]
  rfl

example : (seqLaw copy 2).map (Fin.take 1 (by norm_num)) = seqLaw copy 1 :=
  map_take_seqLaw copy _

example (π πref : (t : ℕ) → (Fin t → Bool) → PMF Bool)
    (hπ : ∀ t (h : Fin t → Bool) v, πref t h v = 0 → π t h v = 0) :
    klDiv (seqLaw π 1).toMeasure (seqLaw πref 1).toMeasure =
      klDiv (π 0 Fin.elim0).toMeasure (πref 0 Fin.elim0).toMeasure := by
  rw [klDiv_seqLaw_eq_sum hπ, sum_range_one,
    Fintype.sum_eq_single Fin.elim0 fun h hh => absurd (funext fun i => i.elim0) hh]
  rw [show seqLaw π 0 Fin.elim0 = 1 by
    rw [seqLaw, PMF.pure_apply, ite_eq_left (funext fun i => i.elim0)], one_mul]

-- The divergence of a point mass from the uniform law on `Bool` is `log 2`.
theorem toReal_klDiv_pure_coinLaw (b : Bool) :
    (klDiv (PMF.pure b).toMeasure coinLaw.toMeasure).toReal = Real.log 2 := by
  rw [toReal_klDiv_toMeasure fun c hc => absurd hc (coinLaw_ne_zero c)]
  cases b <;> simp [coinLaw_apply, PMF.pure_apply]

example : (klDiv (seqLaw copy 2).toMeasure (seqLaw coin 2).toMeasure).toReal = Real.log 2 := by
  have hfin : ∀ t (h : Fin t → Bool),
      seqLaw copy t h * klDiv (copy t h).toMeasure (coin t h).toMeasure ≠ ∞ := fun t h =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (klDiv_ne_top (toMeasure_absolutelyContinuous (coin_ac copy t h)) Integrable.of_finite)
  rw [klDiv_seqLaw_eq_sum (coin_ac copy), sum_range_succ, sum_range_one,
    ENNReal.toReal_add (ENNReal.sum_ne_top.2 fun h _ => hfin 0 h)
      (ENNReal.sum_ne_top.2 fun h _ => hfin 1 h),
    ENNReal.toReal_sum fun h _ => hfin 0 h, ENNReal.toReal_sum fun h _ => hfin 1 h]
  have h0 : ∀ h : Fin 0 → Bool,
      (seqLaw copy 0 h * klDiv (copy 0 h).toMeasure (coin 0 h).toMeasure).toReal = 0 := by
    intro h
    simp [copy, coin]
  have h1 : ∀ h : Fin 1 → Bool,
      (seqLaw copy 1 h * klDiv (copy 1 h).toMeasure (coin 1 h).toMeasure).toReal =
        (seqLaw copy 1 h).toReal * Real.log 2 := by
    intro h
    rw [ENNReal.toReal_mul]
    exact congrArg _ (toReal_klDiv_pure_coinLaw _)
  simp_rw [h0, h1, sum_const_zero, zero_add, ← sum_mul]
  have hs : ∑ h : Fin 1 → Bool, (seqLaw copy 1 h).toReal = 1 := by
    have h := (seqLaw copy 1).tsum_coe
    rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum fun h _ => PMF.apply_ne_top _ _, h, ENNReal.toReal_one]
  rw [hs, one_mul]

example (π : (t : ℕ) → (Fin t → Bool) → PMF Bool) (T : ℕ) :
    ∑ o, (seqLaw π T o).toReal * ∑ t, tokenLogRatio π π o t = 0 := by
  rw [sum_mul_sum_tokenLogRatio (fun _ _ _ h => h), klDiv_self, ENNReal.toReal_zero]

example (β : ℝ) (R : (Fin 3 → Bool) → ℝ) (o : Fin 3 → Bool) (t : Fin 3) (ht : (t : ℕ) ≠ 2) :
    tokenReward coin coin β R o t = 0 := by
  simp [tokenReward, tokenLogRatio, coin, coinLaw_apply, ht]

example (β : ℝ) (R : (Fin 3 → Bool) → ℝ) (o : Fin 3 → Bool) :
    ∑ t, tokenReward coin coin β R o t = R o := by
  rw [sum_tokenReward coin coin β (by norm_num) R o]
  simp [tokenLogRatio, coin, coinLaw_apply]

example (r : Unit × (Fin 2 → Bool) → ℝ) (β : ℝ) :
    ((∑ o, (seqLaw copy 2 o).toReal *
        ∑ t, tokenReward copy coin β (fun o => r ((), o)) o t : ℝ) : EReal) =
      Cslib.MachineLearning.KLRegularizedReward.promptObjective r (fun _ => seqLaw coin 2) β ()
        (seqLaw copy 2) :=
  sum_mul_sum_tokenReward_eq_promptObjective (π := fun _ => copy) (πref := fun _ => coin)
    (fun _ => coin_ac copy) (by norm_num) r β ()

end CSLibExtTest.MachineLearning.TokenLevelKL
