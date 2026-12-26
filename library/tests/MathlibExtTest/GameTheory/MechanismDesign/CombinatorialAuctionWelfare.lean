/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionWelfare
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

open Finset

private theorem allBoolBundles :
    (univ : Finset (Finset Bool)) = {∅, {true}, {false}, {true, false}} := by decide

private theorem pair_ne_true : ({true, false} : Finset Bool) ≠ {true} := by decide

private theorem pair_ne_false : ({true, false} : Finset Bool) ≠ {false} := by decide

private theorem sum_allBoolBundles (f : Finset Bool → ℝ) :
    ∑ S, f S = f ∅ + f {true} + f {false} + f {true, false} := by
  rw [allBoolBundles, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_singleton]
  ring

/-- Bidder `true` values any bundle containing item `true` at `3`; bidder `false` values any
bundle containing item `false` at `2`. -/
private def values (i : Bool) (S : Finset Bool) : ℝ :=
  if i then (if true ∈ S then 3 else 0) else (if false ∈ S then 2 else 0)

private def own (i : Bool) : Finset Bool := {i}

private theorem own_disjoint : Set.univ.PairwiseDisjoint own := by
  intro i _ k _ hik
  cases i <;> cases k <;> simp_all [own, Function.onFun]

-- Prices one and one support the allocation of each bidder's own item.
private theorem walrasian : IsWalrasian values own (fun _ => 1) where
  disjoint := own_disjoint
  price_nonneg := fun _ => by norm_num
  demand := by
    intro i S
    have hS : S ∈ (univ : Finset (Finset Bool)) := mem_univ _
    rw [allBoolBundles] at hS
    simp only [mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl <;> cases i <;> norm_num [values, own]
  unallocated_price_eq_zero := by
    intro j hj
    exact absurd (by simp [own] : j ∈ own j) (hj j)

/-! ### First welfare theorem, integral form -/

-- Giving both items to bidder `true` yields `3`, below the Walrasian welfare `5`.
example : ∑ i, values i (if i then ({true, false} : Finset Bool) else ∅) ≤ ∑ i, values i (own i) :=
  walrasian.sum_le (by
    intro i _ k _ hik
    cases i <;> cases k <;> simp_all [Function.onFun])

example : ∑ i, values i (own i) = 5 := by
  norm_num [Fintype.univ_bool, values, own]

-- Integral dominance needs no normalization: shifting every value by `-7` keeps it.
example (B : Bool → Finset Bool) (hB : Set.univ.PairwiseDisjoint B) :
    ∑ i, (values i (B i) - 7) ≤ ∑ i, (values i (own i) - 7) := by
  have hw : IsWalrasian (fun i S => values i S - 7) own (fun _ => 1) :=
    ⟨walrasian.disjoint, walrasian.price_nonneg,
      fun i S => by linarith [walrasian.demand i S], walrasian.unallocated_price_eq_zero⟩
  exact hw.sum_le hB

/-! ### First welfare theorem, fractional form -/

-- Half of each item to each bidder is feasible and dominated.
private noncomputable def halves (_ : Bool) (S : Finset Bool) : ℝ :=
  if S = {true} ∨ S = {false} then 1 / 2 else 0

example : halves ∈ (configurationLP values).primalFeasible := by
  rw [mem_primalFeasible_iff]
  refine ⟨fun i S => by unfold halves; split <;> norm_num, fun i => ?_, fun j => ?_⟩
  · rw [sum_allBoolBundles]
    have ht : (∅ : Finset Bool) ≠ {true} := (Finset.singleton_nonempty true).ne_empty.symm
    have hf : (∅ : Finset Bool) ≠ {false} := (Finset.singleton_nonempty false).ne_empty.symm
    norm_num [halves, pair_ne_true, pair_ne_false, ht, hf]
  · simp only [sum_filter, sum_allBoolBundles]
    cases j <;> norm_num [halves, pair_ne_true, pair_ne_false]

example (x : Bool → Finset Bool → ℝ) (hx : x ∈ (configurationLP values).primalFeasible) :
    (configurationLP values).primalObjective x ≤ 5 := by
  have h := walrasian.primalObjective_le (fun i => by cases i <;> norm_num [values]) hx
  norm_num [Fintype.univ_bool, values, own] at h
  linarith

-- The Walrasian utilities `2` and `1` and prices `1` and `1` are dual optimal with value `5`.
example : IsDualOptimal values ((fun i => values i (own i) - ∑ _j ∈ own i, (1 : ℝ)), fun _ => 1) :=
  walrasian.isDualOptimal fun i => by cases i <;> norm_num [values]

-- With a negative empty-bundle value the fractional form fails.
example : ∃ (v : Unit → Finset Empty → ℝ) (A : Unit → Finset Empty) (p : Empty → ℝ),
    IsWalrasian v A p ∧ ∃ x ∈ (configurationLP v).primalFeasible,
      ∑ i, v i (A i) < (configurationLP v).primalObjective x :=
  exists_isWalrasian_welfare_lt_primalObjective

/-! ### Second welfare theorem -/

private theorem own_isPrimalOptimal : IsPrimalOptimal values (allocationIndicator own) :=
  walrasian.isPrimalOptimal_allocationIndicator fun i => by cases i <;> norm_num [values]

example : ∃ p, IsWalrasian values own p :=
  exists_isWalrasian_of_isPrimalOptimal_allocationIndicator own_isPrimalOptimal

-- Every optimal dual price vector supports `own`; the demand inequalities then bound it.
example (u : Bool → ℝ) (p : Bool → ℝ) (hup : IsDualOptimal values (u, p)) :
    p true ≤ 3 ∧ p false ≤ 2 := by
  have h := hup.isWalrasian own_isPrimalOptimal
  have ht := h.demand true ∅
  have hf := h.demand false ∅
  norm_num [values, own] at ht hf
  exact ⟨ht, hf⟩

-- Complementary slackness forces the utility of bidder `true` to be its net value.
example (u : Bool → ℝ) (p : Bool → ℝ) (hup : (u, p) ∈ (configurationLP values).dualFeasible)
    (heq : (configurationLP values).dualObjective (u, p) = 5) : u true = 3 - p true := by
  have h5 : (5 : ℝ) = ∑ i, values i (own i) := by norm_num [Fintype.univ_bool, values, own]
  have := (isWalrasian_of_dualObjective_eq own_disjoint hup (heq.trans h5)).2 true
  simpa [values, own] using this

/-! ### Integral solutions and missing rows -/

-- Bidder `true` takes item `true`; bidder `false` has no bundle of weight one.
private def oneRow (i : Bool) (S : Finset Bool) : ℝ := if i ∧ S = {true} then 1 else 0

private theorem oneRow_feasible : oneRow ∈ (configurationLP values).primalFeasible := by
  rw [mem_primalFeasible_iff]
  refine ⟨fun i S => by unfold oneRow; split <;> norm_num, fun i => ?_, fun j => ?_⟩
  · rw [sum_allBoolBundles]
    have ht : (∅ : Finset Bool) ≠ {true} := (Finset.singleton_nonempty true).ne_empty.symm
    cases i <;> norm_num [oneRow, pair_ne_true, pair_ne_false, ht]
  · simp only [sum_filter, sum_allBoolBundles]
    cases j <;> norm_num [oneRow, pair_ne_true, pair_ne_false]

private theorem oneRow_integral : IsIntegral oneRow := fun i S => by
  unfold oneRow
  split <;> simp

example : allocationOf oneRow false = ∅ :=
  allocationOf_eq_empty (by simp [oneRow])

example : allocationOf oneRow true = {true} :=
  allocationOf_eq_of_eq_one oneRow_feasible oneRow_integral (by simp [oneRow])

-- Completing the missing row changes its weight on the empty bundle from zero to one.
example : oneRow false ∅ = 0 ∧ allocationIndicator (allocationOf oneRow) false ∅ = 1 := by
  have h : allocationOf oneRow false = ∅ := allocationOf_eq_empty (by simp [oneRow])
  simp [oneRow, allocationIndicator_apply, h]

-- With zero empty values the integral objective equals the welfare of the allocation.
example : (configurationLP values).primalObjective oneRow = ∑ i, values i (allocationOf oneRow i) :=
  primalObjective_eq_welfare_allocationOf oneRow_feasible oneRow_integral
    fun i => by cases i <;> norm_num [values]

-- If bidder `false` valued the empty bundle at `1`, its missing row would lose that value, so
-- the integral objective is strictly below the welfare of `allocationOf`.
private def shifted (i : Bool) (S : Finset Bool) : ℝ := values i S + if i then 0 else 1

example : (configurationLP shifted).primalObjective oneRow <
    ∑ i, shifted i (allocationOf oneRow i) := by
  have h1 : allocationOf oneRow true = {true} :=
    allocationOf_eq_of_eq_one oneRow_feasible oneRow_integral (by simp [oneRow])
  have h0 : allocationOf oneRow false = ∅ := allocationOf_eq_empty (by simp [oneRow])
  rw [primalObjective_eq_welfare]
  simp only [VCG.welfare, Fintype.sum_bool, h1, h0, sum_allBoolBundles]
  norm_num [oneRow, shifted, values, pair_ne_true, pair_ne_false]

/-! ### Existence of Walrasian equilibria -/

example : ∃ x, IsPrimalOptimal values x ∧ IsIntegral x :=
  (exists_isWalrasian_iff_exists_isIntegral_isPrimalOptimal
    fun i => by cases i <;> norm_num [values]).mp ⟨own, _, walrasian⟩

example : ∃ A p, IsWalrasian values A p :=
  (exists_isWalrasian_iff_exists_isIntegral_isPrimalOptimal
    fun i => by cases i <;> norm_num [values]).mpr
    ⟨allocationIndicator own, own_isPrimalOptimal, isIntegral_allocationIndicator own⟩

-- A client with an abstract market obtains supporting prices from any integral optimum.
example {ι M : Type*} [Fintype ι] [Fintype M] [DecidableEq M] (v : ι → Finset M → ℝ)
    (h0 : ∀ i, 0 ≤ v i ∅) (x : ι → Finset M → ℝ) (hx : IsPrimalOptimal v x)
    (hint : IsIntegral x) : ∃ p, IsWalrasian v (allocationOf x) p :=
  exists_isWalrasian_of_isPrimalOptimal_allocationIndicator
    (hx.allocationIndicator_allocationOf hint h0)

#print axioms MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality_of_fintype
#print axioms MathlibExt.Analysis.Convex.LPDuality.weak_linear_programming_duality_of_fintype
#print axioms exists_primalObjective_eq_dualObjective
#print axioms mem_dualFeasible_iff_maxSurplus_le
#print axioms allocationIndicator_mem_primalFeasible_iff
#print axioms IsWalrasian.sum_le
#print axioms IsWalrasian.primalObjective_le
#print axioms exists_isWalrasian_of_isPrimalOptimal_allocationIndicator
#print axioms exists_isWalrasian_iff_exists_isIntegral_isPrimalOptimal
#print axioms exists_isWalrasian_welfare_lt_primalObjective

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
