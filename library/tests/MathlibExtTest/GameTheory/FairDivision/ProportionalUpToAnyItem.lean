/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.ProportionalUpToAnyItem
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for proportionality up to any item

* Two agents with cost `1` for each of two chores: giving both chores to one agent is PROPX, but
  that agent's cost `2` is above its proportional share `1`.
* Two agents with costs `1`, `1` and `0` for three chores: giving every chore to one agent is not
  PROPX, because removing the chore of cost `0` leaves cost `2`, above the share `1`, although
  removing either chore of cost `1` leaves cost `1`.
* Entitlements `1` and `0` with the unit costs: giving each agent one chore is weighted PROPX, and
  giving both chores to the agent with entitlement `0` is not.
* Weighted PROPX with every entitlement `1 / n` is equivalent to PROPX.
* Two agents valuing three goods at `2`, `1` and `1`: giving the good worth `2` to one agent and
  the other two goods to the other is PROPX for goods, while giving every good to one agent is not.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.FairDivision.ProportionalUpToAnyItem

open MathlibExt.GameTheory.FairDivision
open Indivisible (bundle bundleValue)

/-! ### PROPX for chores -/

/-- Two agents, each with cost `1` for each of two chores. -/
def unitCosts : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1

/-- Both chores go to agent `0`. -/
def allToZero : Fin 2 → Fin 2 := fun _ ↦ 0

theorem bundle_allToZero_zero : bundle allToZero 0 = Finset.univ := by decide

theorem bundle_allToZero_one : bundle allToZero 1 = ∅ := by decide

theorem bundleValue_unitCosts_univ (i : Fin 2) : bundleValue unitCosts i Finset.univ = 2 := by
  norm_num [bundleValue, unitCosts]

/-- Giving both chores to agent `0` is PROPX: removing either chore leaves cost `1`, the share
`2 / 2`. -/
theorem isPROPX_allToZero : Chores.IsPROPX unitCosts allToZero := by
  refine Fin.forall_fin_two.2 ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
  · rw [bundle_allToZero_zero] at he ⊢
    rw [bundleValue_unitCosts_univ, bundleValue, Finset.sum_erase_eq_sub he,
      ← bundleValue, bundleValue_unitCosts_univ]
    simp [unitCosts]
    norm_num
  · rw [bundle_allToZero_one] at he
    exact absurd he (Finset.notMem_empty e)

/-- Agent `0`'s cost `2` for both chores is above its proportional share `2 / 2`. -/
theorem share_lt_bundleValue_allToZero :
    bundleValue unitCosts 0 Finset.univ / Fintype.card (Fin 2) <
      bundleValue unitCosts 0 (bundle allToZero 0) := by
  rw [bundle_allToZero_zero, bundleValue_unitCosts_univ, Fintype.card_fin]
  norm_num

/-- Two agents, each with cost `1` for chores `0` and `1` and cost `0` for chore `2`. -/
def zeroCosts : Fin 2 → Fin 3 → ℝ := fun _ ↦ ![1, 1, 0]

/-- Every chore goes to agent `0`. -/
def allToZero' : Fin 3 → Fin 2 := fun _ ↦ 0

theorem bundle_allToZero'_zero : bundle allToZero' 0 = Finset.univ := by decide

theorem bundleValue_zeroCosts_univ (i : Fin 2) : bundleValue zeroCosts i Finset.univ = 2 := by
  norm_num [bundleValue, zeroCosts, Fin.sum_univ_three]

/-- Removing the chore of cost `0` from agent `0`'s bundle leaves cost `2`, above the share
`2 / 2`, so giving every chore to agent `0` is not PROPX. -/
theorem not_isPROPX_allToZero' : ¬ Chores.IsPROPX zeroCosts allToZero' := by
  intro h
  have h2 := h 0 2 (by rw [bundle_allToZero'_zero]; exact Finset.mem_univ 2)
  rw [bundle_allToZero'_zero, bundleValue_zeroCosts_univ, bundleValue,
    Finset.sum_erase_eq_sub (Finset.mem_univ 2), ← bundleValue, bundleValue_zeroCosts_univ,
    Fintype.card_fin] at h2
  norm_num [zeroCosts] at h2

/-- Removing either chore of cost `1` from agent `0`'s bundle, which holds every chore, leaves
cost `1`, at most the share `2 / 2`. -/
theorem bundleValue_erase_allToZero'_le (e : Fin 3) (he : 0 < zeroCosts 0 e) :
    bundleValue zeroCosts 0 ((bundle allToZero' 0).erase e) ≤
      bundleValue zeroCosts 0 Finset.univ / Fintype.card (Fin 2) := by
  rw [bundle_allToZero'_zero, bundleValue, Finset.sum_erase_eq_sub (Finset.mem_univ e),
    ← bundleValue, bundleValue_zeroCosts_univ, Fintype.card_fin]
  revert he
  fin_cases e <;> norm_num [zeroCosts]

/-! ### Weighted PROPX for chores -/

/-- Entitlements `1` for agent `0` and `0` for agent `1`. -/
def weights : Fin 2 → ℝ := ![1, 0]

/-- Chore `0` goes to agent `0` and chore `1` to agent `1`. -/
def oneEach : Fin 2 → Fin 2 := fun e ↦ e

/-- Both chores go to agent `1`. -/
def allToOne : Fin 2 → Fin 2 := fun _ ↦ 1

theorem bundle_oneEach (i : Fin 2) : bundle oneEach i = {i} := by
  fin_cases i <;> decide

theorem bundle_allToOne_one : bundle allToOne 1 = Finset.univ := by decide

/-- With one chore each, the allocation is weighted PROPX, even for the agent with entitlement
`0`: removing its only chore leaves cost `0`. -/
theorem isWeightedPROPX_oneEach : Chores.IsWeightedPROPX unitCosts weights oneEach := by
  intro i e he
  rw [bundle_oneEach, Finset.mem_singleton] at he
  subst he
  rw [bundle_oneEach, Finset.erase_singleton, Indivisible.bundleValue_empty,
    bundleValue_unitCosts_univ]
  fin_cases e <;> norm_num [weights]

/-- Giving both chores to agent `1`, whose entitlement is `0`, is not weighted PROPX: removing
chore `0` leaves cost `1`, above its share `0 · 2`. -/
theorem not_isWeightedPROPX_allToOne : ¬ Chores.IsWeightedPROPX unitCosts weights allToOne := by
  intro h
  have h1 := h 1 0 (by rw [bundle_allToOne_one]; exact Finset.mem_univ 0)
  rw [bundle_allToOne_one, bundleValue, Finset.sum_erase_eq_sub (Finset.mem_univ 0),
    ← bundleValue, bundleValue_unitCosts_univ] at h1
  norm_num [unitCosts, weights] at h1

/-- Weighted PROPX with every entitlement `1 / n`, for `n` agents, is equivalent to PROPX. -/
theorem isWeightedPROPX_inv_card_iff {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    [DecidableEq γ] (c : ι → γ → ℝ) (A : γ → ι) :
    Chores.IsWeightedPROPX c (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) A ↔ Chores.IsPROPX c A := by
  simp only [Chores.IsWeightedPROPX, Chores.IsPROPX, inv_mul_eq_div]

/-! ### PROPX for goods -/

/-- Two agents, each valuing goods `0`, `1` and `2` at `2`, `1` and `1`. -/
def goodValues : Fin 2 → Fin 3 → ℝ := fun _ ↦ ![2, 1, 1]

/-- Good `0` goes to agent `0`, goods `1` and `2` to agent `1`. -/
def splitGoods : Fin 3 → Fin 2 := ![0, 1, 1]

/-- Every good goes to agent `0`. -/
def allGoodsToZero : Fin 3 → Fin 2 := fun _ ↦ 0

theorem bundle_splitGoods_zero : bundle splitGoods 0 = {0} := by decide

theorem bundle_splitGoods_one : bundle splitGoods 1 = {1, 2} := by decide

theorem bundle_allGoodsToZero_one : bundle allGoodsToZero 1 = ∅ := by decide

theorem bundleValue_goodValues_univ (i : Fin 2) : bundleValue goodValues i Finset.univ = 4 := by
  norm_num [bundleValue, goodValues, Fin.sum_univ_three]

/-- Giving good `0` to agent `0` and goods `1` and `2` to agent `1` is PROPX for goods: adding
any good outside a bundle gives value `3` or `4`, at least the share `4 / 2`. -/
theorem isPROPX_splitGoods : Indivisible.IsPROPX goodValues splitGoods := by
  refine Fin.forall_fin_two.2 ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩ <;>
    rw [bundleValue_goodValues_univ, Fintype.card_fin]
  · rw [bundle_splitGoods_zero] at hg ⊢
    rw [bundleValue, Finset.sum_insert hg, Finset.sum_singleton]
    revert hg
    fin_cases g <;> norm_num [goodValues]
  · rw [bundle_splitGoods_one] at hg ⊢
    rw [bundleValue, Finset.sum_insert hg, Finset.sum_pair (by decide)]
    revert hg
    fin_cases g <;> norm_num [goodValues]

/-- Giving every good to agent `0` is not PROPX for goods: agent `1` with good `1` alone has
value `1`, below the share `4 / 2`. -/
theorem not_isPROPX_allGoodsToZero : ¬ Indivisible.IsPROPX goodValues allGoodsToZero := by
  intro h
  have h1 := h 1 1 (by rw [bundle_allGoodsToZero_one]; exact Finset.notMem_empty 1)
  rw [bundle_allGoodsToZero_one, bundleValue_goodValues_univ, Fintype.card_fin,
    insert_empty_eq, bundleValue, Finset.sum_singleton] at h1
  norm_num [goodValues] at h1

end MathlibExtTest.GameTheory.FairDivision.ProportionalUpToAnyItem

end
