/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.SmoothCapacityRecurrence

open Finset MetaMathlibExt Polynomial LaurentPolynomial

open smoothCapacityDist_recurrence

-- A singleton needs no step, but two consecutive ones cannot satisfy a strict step relation.
example : plateauWordsFor (· < ·) 1 1 = {![1]} ∧ plateauWordsFor (· < ·) 2 1 = ∅ := by
  decide

-- The suffix after the rightmost 2 has length one, not two.
example : Fin.append ![2, 2] ![1] ∈ gapsIn {Fin.append ![2, 2] ![1]} 2 1 := by
  classical
  rw [gapsIn, mem_filter]
  exact ⟨mem_singleton_self _, (isGap_append (p := 1) (m := 0) ![2, 2] ![1]).mpr (by decide)⟩

-- No positive gap length fits when n = i + 1.
example : toLaurent (smoothCapacityDist 3 2) =
    toLaurent (smoothCapacityDist 2 2) + toLaurent (smoothCapacityDist 2 3) +
      toLaurent (smoothMaxEndCapacityDist 2 1) := by
  simpa [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1)] using
    smoothCapacityDist_recurrence 3 2 (by decide) (by decide)

-- At (4, 2), 1122 and 1232 come from the penultimate letters 2 and 3, 1112 from the bounded
-- prefix, and 1212 is the unique positive gap, holding one cell of water.
example : toLaurent (smoothCapacityDist 4 2) = 4 + T 1 := by
  have h₁ : wordsEndingIn (smoothWords 3) 2 = {![1, 1, 2], ![1, 2, 2]} := by decide
  have h₂ : wordsEndingIn (smoothWords 3) 3 = {![1, 2, 3]} := by decide
  have h₃ : wordsBoundedBy (wordsEndingIn (smoothWords 3) 1) 1 = {![1, 1, 1]} := by decide
  have h₄ : wordsEndingIn (smoothWords 2) 2 = {![1, 2]} := by decide
  have hz₁ : wordCapacity ![1, 1, 2] = 0 := by decide
  have hz₂ : wordCapacity ![1, 2, 2] = 0 := by decide
  have hz₃ : wordCapacity ![1, 2, 3] = 0 := by decide
  have hz₄ : wordCapacity ![1, 1, 1] = 0 := by decide
  have hz₅ : wordCapacity ![1, 2] = 0 := by decide
  have ht : smoothPlateauAreaDist 1 1 = X := by
    have e : wordsEndingIn ((Fintype.piFinset fun _ : Fin 1 => Icc 1 1).filter fun w =>
        (∀ i : Fin 1, i.val = 0 → w i = 1) ∧
          ∀ i k : Fin 1, k.val = i.val + 1 → w k ≤ w i + 1 ∧ w i ≤ w k + 1) 1 = {![1]} := by
      decide
    have ha : wordArea ![1] = 1 := by decide
    rw [smoothPlateauAreaDist, e, areaDist, sum_singleton, ha, pow_one]
  have ha : smoothCapacityDist 3 2 = 2 := by
    rw [smoothCapacityDist, h₁, capacityDist, sum_insert (by decide), sum_singleton, hz₁, hz₂]
    norm_num
  have hb : smoothCapacityDist 3 3 = 1 := by
    rw [smoothCapacityDist, h₂, capacityDist, sum_singleton, hz₃, pow_zero]
  have hc : smoothMaxEndCapacityDist 3 1 = 1 := by
    rw [smoothMaxEndCapacityDist, h₃, capacityDist, sum_singleton, hz₄, pow_zero]
  have hd : smoothCapacityDist 2 2 = 1 := by
    rw [smoothCapacityDist, h₄, capacityDist, sum_singleton, hz₅, pow_zero]
  rw [smoothCapacityDist_recurrence 4 2 (by decide) (by decide)]
  norm_num only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat, Icc_self,
    sum_singleton, ha, hb, hc, hd, ht, map_one, map_ofNat, toLaurent_X, invert_T, mul_one,
    ← T_add]
