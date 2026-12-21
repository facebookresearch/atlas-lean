/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AllocationLottery
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv

/-! # Tests for lotteries over feasible allocations -/

open Convexity
open MathlibExt.GameTheory.MechanismDesign

noncomputable section

private def awardFirst (i : Bool) (g : Bool) : Option Bool :=
  if g then none else some i

private def split : AllocationLottery Bool Bool :=
  convexCombPair (1 / 4 : ℝ) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
    (.single (awardFirst false)) (.single (awardFirst true))

private def itemValue (g : Bool) : ℝ := if g then 11 else 8

private theorem itemValue_nonneg (g : Bool) : 0 ≤ itemValue g := by
  cases g <;> norm_num [itemValue]

-- Worked exercise: the first good is always sold, the second always withheld.
private theorem split_expectedValue_false :
    split.expectedValue false (BundleValuation.ofAdditive itemValue itemValue_nonneg) = 2 := by
  rw [AllocationLottery.expectedValue_ofAdditive, Fintype.sum_bool]
  norm_num [split, AllocationLottery.marginal_convexCombPair, awardFirst, itemValue]

example : split.expectedValue true (BundleValuation.ofAdditive itemValue itemValue_nonneg) = 6 := by
  rw [AllocationLottery.expectedValue_ofAdditive, Fintype.sum_bool]
  norm_num [split, AllocationLottery.marginal_convexCombPair, awardFirst, itemValue]

-- Weights are on whole allocations; both outcomes are legal and exhaust the mass.
example : split.weights (awardFirst false) = 1 / 4 ∧
    split.weights (awardFirst true) = 3 / 4 ∧ ∑ A, split.weights A = 1 := by
  have h : awardFirst false ≠ awardFirst true := by
    intro h
    have := congrFun h false
    simp [awardFirst] at this
  refine ⟨?_, ?_, split.total_of_fintype⟩
  · norm_num [split, StdSimplex.weights_convexCombPair, Finsupp.single_apply, h.symm]
  · norm_num [split, StdSimplex.weights_convexCombPair, Finsupp.single_apply, h]

-- A point mass giving neither bidder anything has zero expected bundle value.
private theorem expectedValue_unassigned (v : BundleValuation Bool) :
    AllocationLottery.expectedValue (.single (fun _ => (none : Option Bool))) false v = 0 := by
  rw [AllocationLottery.expectedValue_single, ← v.value_empty]
  congr 1

-- Finite mixing: an outside draw returns the split lottery with weight 3/4 or an empty outcome.
example : AllocationLottery.expectedValue
    ((StdSimplex.duple false true (s := (3 / 4 : ℝ)) (t := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num)).iConvexComb
      (fun b => if b then .single (fun _ => none) else split))
    false (BundleValuation.ofAdditive itemValue itemValue_nonneg) = 3 / 2 := by
  rw [AllocationLottery.expectedValue_iConvexComb, Fintype.sum_bool]
  norm_num [-AllocationLottery.expectedValue_single, StdSimplex.duple, Finsupp.single_apply,
    split_expectedValue_false, expectedValue_unassigned]

-- A 100% marginal for each of two bidders on the same item is impossible.
example : ¬ ∃ L : AllocationLottery Unit Bool, L.marginal false () = 1 ∧
    L.marginal true () = 1 := by
  rintro ⟨L, h₀, h₁⟩
  have h := L.sum_marginal_le_one ()
  norm_num [Fintype.sum_bool, h₀, h₁] at h

-- Empty goods need no special exclusion; the additive marginal sum is empty.
example (L : AllocationLottery (Fin 0) Bool) (v : Fin 0 → ℝ) (hv : ∀ g, 0 ≤ v g) :
    L.expectedValue true (BundleValuation.ofAdditive v hv) = 0 := by
  simp [AllocationLottery.expectedValue_ofAdditive]

-- The zero-weight endpoint ignores the first lottery altogether.
example (L M : AllocationLottery Bool Bool) (v : BundleValuation Bool) :
    AllocationLottery.expectedValue
      (convexCombPair (0 : ℝ) 1 (by norm_num) (by norm_num) (by norm_num) L M) false v =
        M.expectedValue false v := by
  simp

-- Negative test: no formula using only bidder-item marginals handles all bundle valuations.
example : ¬ ∀ (v : BundleValuation Bool) (L M : AllocationLottery Bool Unit),
    (∀ g, L.marginal () g = M.marginal () g) → L.expectedValue () v = M.expectedValue () v := by
  intro h
  obtain ⟨v, L, M, -, hm, hL, hM⟩ := AllocationLottery.exists_same_marginals_different_expectedValue
  have he := h v L M fun g => (hm g).1.trans (hm g).2.symm
  norm_num [hL, hM] at he
