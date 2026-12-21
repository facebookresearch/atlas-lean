/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.AverageTimeDomination

open Cslib.Turing Cslib.Complexity.AverageTime
open scoped ENNReal NNReal

-- No worst-case time bound follows: a point law has finite moments for any natural-valued clock.
private theorem at_point (w : List Bool) (T : List Bool → ℕ) : Average (PMF.pure w) T := by
  refine ⟨1, zero_lt_one, ?_⟩
  simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
  exact ENNReal.coe_lt_top

-- Replace the first input bit by false in one actual machine step, preserving the suffix.
private def clear : List Bool → List Bool
  | [] => []
  | _ :: xs => false :: xs

private def machine : SingleTapeTM Bool where
  State := Unit
  q₀ := ()
  tr _ b := (⟨b.map (fun _ ↦ false), none⟩, none)

private noncomputable def reduction : SingleTapeTM.PolyTimeComputable clear where
  tm := machine
  timeBound _ := 1
  outputsFunInTime x := by cases x <;> exact Relation.RelatesWithinSteps.single rfl
  poly := 1
  bounds _ := by simp

-- Every law on singleton words, including laws putting positive mass on both bits, pushes
-- forward to a point: no injectivity hypothesis may be used in the transfer.
example (p : PMF Bool) (L : List Bool → Bool) (M : SingleTapeTM Bool) (T : List Bool → ℕ)
    (h : ∀ y, M.OutputsWithinTime y [L y] (T y)) :
    ∃ (N : SingleTapeTM Bool) (S : List Bool → ℕ),
      (∀ x, N.OutputsWithinTime x [L (clear x)] (S x)) ∧ Average (p.map (fun b ↦ [b])) S := by
  apply dominated_reduction (ν := PMF.pure [false]) reduction (fun _ ↦ rfl)
    (K := 1) (c := 0) _ M T h (at_point _ _)
  intro y
  rw [PMF.map_comp]
  change (p.map (Function.const Bool [false])) y ≤ _
  rw [PMF.map_const]; simp only [pow_zero, mul_one, ENNReal.coe_one, one_mul, le_refl]
