/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Combinatorics.Enumerative.ParkingFunctionDescentGeneratingFunction

/-! # Regression tests for the parking-function descent polynomial -/

namespace MetaMathlibExt

set_option quotPrecheck false in
local notation "pfTwo" =>
  Finset.univ.filter (fun f : Fin 2 → Fin 2 => IsParkingFunction 2 f)

set_option quotPrecheck false in
local notation "ndpfTwo" =>
  Finset.univ.filter (fun f : Fin 2 → Fin 2 => IsParkingFunction 2 f ∧ Monotone f)

set_option quotPrecheck false in
local notation "desSet" w:max =>
  Finset.image (fun i => i.val + 1)
    (Finset.filter (fun i => ∃ j, j.val = i.val + 1 ∧ w j < w i) Finset.univ)

set_option quotPrecheck false in
local notation "rearrangements" β:max =>
  Finset.univ.filter (fun w : Fin 2 → Fin 2 => Finset.univ.val.map w = Finset.univ.val.map β)

open Polynomial (C X)

-- In zero-based notation the only excluded word is (1, 1): it leaves spot 0 unused.
private lemma pfTwo_eq : pfTwo = {![0, 0], ![0, 1], ![1, 0]} := by
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isParkingFunction_iff_card_filter_le]
  revert f
  decide

private lemma ndpfTwo_eq : ndpfTwo = {![0, 0], ![0, 1]} := by
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isParkingFunction_iff_card_filter_le]
  revert f
  decide

-- The two nondecreasing words have no descent; (1, 0) descends at position 1.
private lemma des00 : (desSet (![0, 0] : Fin 2 → Fin 2)).card = 0 := by decide
private lemma des01 : (desSet (![0, 1] : Fin 2 → Fin 2)).card = 0 := by decide
private lemma des10 : (desSet (![1, 0] : Fin 2 → Fin 2)).card = 1 := by decide

example : ∑ f ∈ pfTwo, (X : Polynomial ℕ) ^ (desSet f).card = 2 + X := by
  rw [pfTwo_eq]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, des00, des01, des10,
    pow_zero, pow_one, ← add_assoc, one_add_one_eq_two]

private lemma countPolynomial_two :
    ∑ j ∈ Finset.range 2, C ((pfTwo).filter (fun f => (desSet f).card = j)).card *
      X ^ j = (2 + X : Polynomial ℕ) := by
  rw [pfTwo_eq, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : (({![0, 0], ![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)).filter
      (fun f => (desSet f).card = 0)).card = 2 := by decide
  have h1 : (({![0, 0], ![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)).filter
      (fun f => (desSet f).card = 1)).card = 1 := by decide
  rw [h0, h1]
  simp

-- The constant word has one rearrangement; the distinct letters have two.
example : ∑ β ∈ ndpfTwo, ∑ w ∈ rearrangements β, (X : Polynomial ℕ) ^ (desSet w).card =
    2 + X := by
  have h00 : rearrangements ![0, 0] = {![0, 0]} := by decide
  have h01 : rearrangements ![0, 1] = {![0, 1], ![1, 0]} := by decide
  rw [ndpfTwo_eq]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, h00, h01, des00, des01,
    des10, pow_zero, pow_one, ← add_assoc, one_add_one_eq_two]

-- Client check using the proved theorem and the independently counted coefficients.
example : ∑ β ∈ ndpfTwo, ∑ w ∈ rearrangements β, (X : Polynomial ℕ) ^ (desSet w).card =
    2 + X :=
  (parkingFunction_descent_genFun 2 (by decide)).2.symm.trans countPolynomial_two

end MetaMathlibExt
