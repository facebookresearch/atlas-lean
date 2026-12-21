/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.Probability.FiniteStatisticalDistance
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped BigOperators
open MathlibExt.Probability.MarkovMixing (tvDist tvDist_eq_sum_abs_sub_div_two)
open MathlibExt.Probability.FiniteStatisticalDistance

-- No factors: every empty tuple has mass one, even when the supplied family is everywhere zero.
example (x : Fin 0 → Bool) : productMass (fun (_ : Fin 0) (_ : Bool) => 0) x = 1 := by
  simp [productMass]

-- The mass of a true then a false from two independent Bernoulli(3/4) coordinates is 3/16.
example : productMass (fun (_ : Fin 2) (a : Bool) => if a then 3 / 4 else 1 / 4)
    (fun i => decide (i = 0)) = 3 / 16 := by
  norm_num [productMass, Fin.prod_univ_two]

-- Retaining a zero-mass sample still gives no mass to an outcome in that row.
example : sharedMass (fun s : Bool => if s then 1 else 0)
    (fun s a : Bool => if s = a then 1 else 0) (false, false) = 0 := by
  norm_num [sharedMass]

-- Marginalizing a sample with weights (1/4, 3/4) retains the mass 3/4 of its second row.
example : mixtureMass (fun s : Fin 2 => if s = 0 then 1 / 4 else 3 / 4)
    (fun s a : Fin 2 => if s = a then 1 else 0) 1 = 3 / 4 := by
  norm_num [mixtureMass, Fin.sum_univ_two]

-- Independent computation of the half-L1 distance for oppositely biased two-point laws.
example : tvDist (fun a : Fin 2 => if a = 0 then 3 / 4 else 1 / 4)
    (fun a : Fin 2 => if a = 0 then 1 / 4 else 3 / 4) = 1 / 2 := by
  norm_num [tvDist_eq_sum_abs_sub_div_two, Fin.sum_univ_two]

-- The overlap lemma predicts the same value for the overlap of those two laws.
example : (∑ a : Fin 2, min (if a = 0 then (3 / 4 : ℝ) else 1 / 4)
    (if a = 0 then 1 / 4 else 3 / 4)) = 1 / 2 := by
  have hp : (∑ a : Fin 2, if a = 0 then (3 / 4 : ℝ) else 1 / 4) = 1 := by
    norm_num [Fin.sum_univ_two]
  have hq : (∑ a : Fin 2, if a = 0 then (1 / 4 : ℝ) else 3 / 4) = 1 := by
    norm_num [Fin.sum_univ_two]
  rw [sum_min_eq_one_sub_tvDist hp hq]
  norm_num [tvDist_eq_sum_abs_sub_div_two, Fin.sum_univ_two]
