/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Actuarial.MarkovChainReserve
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the state-wise reserve in a discrete-time Markov chain model

* A contract with no payments has reserve `0` at every date and in every state.
* A one-year term insurance on the states alive (`0`) and dead (`1`), with interest `i`: the
  premium `10` is received at date `0` while alive, the benefit `100` is paid at date `1` on
  death, and death occurs with probability `1/10`. The initial reserve of the living state is
  `-10 + 10 / (1 + i)`: the death benefit is discounted once. With no interest it is `0`, the
  premium being the expected benefit; with `i = 1/9`, so `v = 9/10`, it is `-1`.
-/

open Domains.Economics.Actuarial

namespace DomainsTest.Economics.Actuarial.MarkovChainReserve

-- With no payments, every cash flow vanishes, so the reserve is `0`.
example {M n : ℕ} (c : MarkovChainContract M n) (hb : ∀ k j, c.benefit k j = 0)
    (hπ : ∀ k j, c.premium k j = 0) (ha : ∀ k j l, c.transitionPayment k j l = 0)
    (τ : Fin (n + 1)) (s : Fin (M + 1)) : c.stateReserve τ s = 0 := by
  rw [MarkovChainContract.stateReserve_eq]
  simp [hb, hπ, ha]

-- One-year transitions: alive stays alive with probability `9/10`; dead is absorbing.
private noncomputable def deathMatrix : StochasticMatrix 1 where
  prob := ![![9 / 10, 1 / 10], ![0, 1]]
  nonneg := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  row_sum := by
    intro i
    fin_cases i <;> norm_num [Fin.sum_univ_succ]

-- The one-year term insurance with interest `i`.
private noncomputable def termInsurance (i : ℝ) (hi : -1 < i) : MarkovChainContract 1 1 where
  interest := i
  neg_one_lt_interest := hi
  transition := fun _ => deathMatrix
  benefit := fun _ _ => 0
  premium := fun k j => if k = 0 ∧ j = 0 then 10 else 0
  premium_nonneg := by
    intro k j
    split_ifs <;> norm_num
  transitionPayment := fun _ j l => if j = 0 ∧ l = 1 then 100 else 0
  transitionPayment_self := by
    intro k j
    split_ifs with h
    · exact absurd (h.1.symm.trans h.2) (by decide)
    · rfl

-- The initial reserve of the living state is `-10 + 10 / (1 + i)`.
theorem termInsurance_stateReserve (i : ℝ) (hi : -1 < i) :
    (termInsurance i hi).stateReserve 0 0 = -10 + 10 * (1 + i)⁻¹ := by
  have : Unique (Fin (1 - ((0 : Fin 2) : ℕ))) := inferInstanceAs (Unique (Fin 1))
  have hI : (termInsurance i hi).interest = i := rfl
  have hT : ∀ k, (termInsurance i hi).transition k = deathMatrix := fun _ => rfl
  have hB : ∀ k j, (termInsurance i hi).benefit k j = 0 := fun _ _ => rfl
  have hP : ∀ k j, (termInsurance i hi).premium k j = if k = 0 ∧ j = 0 then 10 else 0 :=
    fun _ _ => rfl
  have hA : ∀ k j l,
      (termInsurance i hi).transitionPayment k j l = if j = 0 ∧ l = 1 then 100 else 0 :=
    fun _ _ _ => rfl
  have hD : ∀ j l, deathMatrix.prob j l = ![![9 / 10, 1 / 10], ![0, 1]] j l := fun _ _ => rfl
  rw [MarkovChainContract.stateReserve_eq, ← (Equiv.funUnique _ (Fin 2)).symm.sum_comp,
    Fin.sum_univ_two]
  simp only [Fintype.prod_unique, Fin.sum_univ_succ, Fintype.sum_unique, hI, hT, hB, hP, hA, hD]
  -- The path `Fin.cons 0 y` with `y` the state at date `1`.
  have hc : ∀ j : Fin 2,
      (Fin.cons 0 ((Equiv.funUnique (Fin (1 - ((0 : Fin 2) : ℕ))) (Fin 2)).symm j) :
        Fin (1 - ((0 : Fin 2) : ℕ) + 1) → Fin 2) =
      fun m : Fin (1 - ((0 : Fin 2) : ℕ) + 1) => if (m : ℕ) = 0 then 0 else j := by
    intro j
    funext m
    rcases m with ⟨_ | _ | m, hm⟩
    · rfl
    · rfl
    · simp at hm
      omega
  simp only [hc]
  simp [Fin.ext_iff]
  ring

-- With no interest the premium is the expected death benefit, and the initial reserve is `0`.
example : (termInsurance 0 (by norm_num)).stateReserve 0 0 = 0 := by
  rw [termInsurance_stateReserve]
  norm_num

-- With `i = 1/9`, the discounted expected death benefit is `9`, and the initial reserve is `-1`.
example : (termInsurance (1 / 9) (by norm_num)).stateReserve 0 0 = -1 := by
  rw [termInsurance_stateReserve]
  norm_num

end DomainsTest.Economics.Actuarial.MarkovChainReserve
