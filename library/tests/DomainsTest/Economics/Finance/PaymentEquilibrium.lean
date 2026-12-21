/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.PaymentEquilibrium
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for clearing vectors and payment equilibria

Two banks each owe the other a face value of 1.

* With a senior obligation of 1, a recovery fraction of 1/2, cash 2 each and a long-term return
  of 1, both banks repay in full and liquidate nothing.
* With the same senior obligation and recovery fraction, no cash and no long-term return, both
  banks default and repay nothing.
* For any cash, returns and parameters, a payment equilibrium exists.
* Two institutions owing each other 1, with outside assets 1 and 0 and no outside obligations,
  clear in full; so, without senior obligations and long-term returns, full repayment is a
  payment equilibrium of the two banks with cash 1 and 0, for any recovery fraction.
* Conversely, without senior obligations and long-term returns, every payment equilibrium of the
  two banks liquidates nothing, and each bank repays the other the payment of a clearing vector.
-/

namespace Domains.Economics.Finance.FinancialNetwork

open Finset

private theorem erase_zero : (univ : Finset (Fin 2)).erase 0 = {1} := by decide

private theorem erase_one : (univ : Finset (Fin 2)).erase 1 = {0} := by decide

-- Each of the two banks owes the other a face value of `1`.
private def twoBanks : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1

private theorem twoBanks_nonneg : ∀ i j : Fin 2, i ≠ j → 0 ≤ twoBanks i j := fun i j hij => by
  simp [twoBanks, hij]

private theorem interbankLiabilities_twoBanks (j : Fin 2) :
    interbankLiabilities twoBanks j = 1 := by
  fin_cases j <;> simp [interbankLiabilities, twoBanks, erase_zero, erase_one]

private theorem funds_twoBanks (c : ℝ) (j : Fin 2) :
    funds (fun _ => c) (fun _ => 0) twoBanks j = c + 1 := by
  fin_cases j <;> simp [funds, twoBanks, erase_zero, erase_one]

private theorem funds_zero (c : Fin 2 → ℝ) (j : Fin 2) :
    funds c (fun _ => 0) (fun _ _ => 0) j = c j := by
  simp [funds]

-- With cash `2` each, both banks repay in full and liquidate nothing.
example :
    IsPaymentEquilibrium twoBanks (fun _ => 2) (fun _ => 0) 1 (1 / 2) 1 twoBanks (fun _ => 0) := by
  refine ⟨fun j => ?_, fun i j hij => ?_⟩
  · rw [interbankLiabilities_twoBanks, funds_twoBanks]
    norm_num
  · rw [interbankLiabilities_twoBanks, funds_twoBanks]
    simp only [twoBanks, hij, ite_false]
    norm_num

-- With no cash and no long-term return, both banks default and repay nothing.
example : IsPaymentEquilibrium twoBanks (fun _ => 0) (fun _ => 0) 1 (1 / 2) 0 (fun _ _ => 0)
    (fun _ => 0) := by
  refine ⟨fun j => ?_, fun i j hij => ?_⟩
  · rw [interbankLiabilities_twoBanks, funds_zero]
    norm_num
  · rw [interbankLiabilities_twoBanks, funds_zero]
    norm_num

-- For any cash, returns and parameters, a payment equilibrium exists.
example (c z : Fin 2 → ℝ) (v ζ A : ℝ) : ∃ x ℓ, IsPaymentEquilibrium twoBanks c z v ζ A x ℓ :=
  (exists_isPaymentEquilibrium_and_isPaymentEquilibrium_zero_iff twoBanks twoBanks_nonneg c z
    ζ).1 v A

private theorem totalObligation_twoBanks (i : Fin 2) : totalObligation 0 twoBanks i = 1 := by
  fin_cases i <;> simp [totalObligation, twoBanks, erase_zero, erase_one]

private theorem sum_relativeLiability_twoBanks (i : Fin 2) :
    ∑ j, relativeLiability 0 twoBanks j i * 1 = 1 := by
  fin_cases i <;> simp [Fin.sum_univ_two, relativeLiability, totalObligation_twoBanks, twoBanks]

-- Two institutions owing each other `1`, with outside assets `1` and `0`, clear in full.
private theorem isClearingVector_twoBanks (c : Fin 2 → ℝ) (hc : ∀ i, 0 ≤ c i) :
    IsClearingVector c 0 0 twoBanks (fun _ => 1) := by
  intro i
  refine ⟨zero_le_one, ?_⟩
  rw [totalObligation_twoBanks, sum_relativeLiability_twoBanks]
  have := hc i
  simp only [Pi.zero_apply, sub_zero]
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]

example : IsClearingVector ![1, 0] 0 0 twoBanks (fun _ => 1) :=
  isClearingVector_twoBanks _ fun i => by fin_cases i <;> norm_num

-- The two banks owe each other the same face values.
private theorem twoBanks_symm : (fun j i => twoBanks i j) = twoBanks := by
  funext j i
  simp only [twoBanks, eq_comm]

-- So, without senior obligations and long-term returns, full repayment is a payment
-- equilibrium of the two banks with cash `1` and `0`.
example (ζ : ℝ) : IsPaymentEquilibrium twoBanks ![1, 0] (fun _ => 0) 0 ζ 0 twoBanks 0 := by
  rw [(exists_isPaymentEquilibrium_and_isPaymentEquilibrium_zero_iff twoBanks twoBanks_nonneg
    ![1, 0] (fun _ => 0) ζ).2]
  refine ⟨rfl, fun _ => 1, ?_, fun i j hij => ?_⟩
  · rw [twoBanks_symm]
    exact isClearingVector_twoBanks _ fun i => by fin_cases i <;> norm_num
  · rw [interbankLiabilities_twoBanks]
    simp [twoBanks, hij]

-- Conversely, without senior obligations and long-term returns, a payment equilibrium of the two
-- banks liquidates nothing, and each bank repays the other the payment of a clearing vector.
example (c z : Fin 2 → ℝ) (ζ : ℝ) (x : Fin 2 → Fin 2 → ℝ) (ℓ : Fin 2 → ℝ)
    (h : IsPaymentEquilibrium twoBanks c z 0 ζ 0 x ℓ) :
    ℓ = 0 ∧ ∃ p, IsClearingVector (fun j => c j + z j) 0 0 twoBanks p ∧
      ∀ i j, i ≠ j → x i j = p j := by
  obtain ⟨hℓ, p, hp, hx⟩ := ((exists_isPaymentEquilibrium_and_isPaymentEquilibrium_zero_iff
    twoBanks twoBanks_nonneg c z ζ).2 x ℓ).1 h
  refine ⟨hℓ, p, twoBanks_symm ▸ hp, fun i j hij => ?_⟩
  rw [hx i j hij, interbankLiabilities_twoBanks]
  simp [twoBanks, hij]

end Domains.Economics.Finance.FinancialNetwork
