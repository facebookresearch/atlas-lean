/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryKrawtchouk
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset Polynomial BooleanCube MathlibExt.InformationTheory

private theorem quadratic :
    binaryKrawtchouk 4 2 = 2 * (X : Polynomial ℚ) ^ 2 - 8 * X + 6 := by
  norm_num [binaryKrawtchouk, Finset.sum_range_succ, descPochhammer_succ_right, mul_comp,
    sub_comp, C_ofNat]
  have h : (C (1 / 2 : ℚ) : Polynomial ℚ) * 2 = 1 := by
    rw [← C_ofNat 2, ← map_mul, ← map_one C]
    norm_num
  linear_combination (X ^ 2 - 4 * X + 6) * h

example : (binaryKrawtchouk 4 2).eval 2 = -2 := by
  rw [quadratic]
  norm_num

example : (binaryKrawtchouk 4 2).degree = 2 := by
  rw [quadratic]
  compute_degree!

example (n : ℕ) : binaryKrawtchouk n 0 = 1 := by
  simp [binaryKrawtchouk]

-- Even when `n - X` evaluates at a negative argument, this is a polynomial, not a table.
example : (binaryKrawtchouk 0 1).eval 1 = -2 := by
  norm_num [binaryKrawtchouk, Finset.sum_range_succ, descPochhammer_succ_eval, eval_finsetSum,
    eval_comp]

example : (binaryKrawtchouk 2 2).eval 1 = -1 := by
  norm_num [binaryKrawtchouk, Finset.sum_range_succ, descPochhammer_succ_eval, eval_finsetSum,
    eval_comp]

-- An index above the dimension has value zero at a weight of the cube.
example : (binaryKrawtchouk 1 2).eval 1 = 0 := by
  norm_num [binaryKrawtchouk, Finset.sum_range_succ, descPochhammer_succ_eval, eval_finsetSum,
    eval_comp]

-- Count the weight-two supports independently of the polynomial and the general identity.
example : (∑ T ∈ (univ : Finset (Fin 4)).powersetCard 2,
    (-1 : ℚ) ^ (T ∩ ({0, 1} : Finset (Fin 4))).card) = -2 := by
  decide +kernel

-- At distance two from the all-true word only the all-false word contributes.
example : (∑ y ∈ univ.filter (fun y : BoolCube 2 ↦ hammingDist (fun _ ↦ true) y = 2),
    cubeChi 2 {0} y) = -1 := by
  have h : univ.filter (fun y : BoolCube 2 ↦ hammingDist (fun _ ↦ true) y = 2) =
      {fun _ ↦ false} := by decide
  rw [h, sum_singleton, cubeChi_singleton, cubeVal_false]

-- Client of the public API through an ordinary import.
example (S : Finset (Fin 4)) :
    (binaryKrawtchouk 4 2).eval (S.card : ℚ) =
      ∑ T ∈ (univ : Finset (Fin 4)).powersetCard 2, (-1 : ℚ) ^ (T ∩ S).card :=
  eval_binaryKrawtchouk_eq_sum 4 2 S
