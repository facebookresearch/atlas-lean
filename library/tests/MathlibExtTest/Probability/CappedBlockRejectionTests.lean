/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CappedBlockRejection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MeasureTheory
open MathlibExt.Probability MathlibExt.Probability.TotalVariationDistance

namespace MathlibExtTest.Probability.CappedBlockRejection

-- Sampling from `Fin 3` reads two bits per block.
private lemma clog_two_three : Nat.clog 2 3 = 2 := by decide

-- The case `m = 1` reads zero-bit blocks.
example : Nat.clog 2 1 = 0 := by decide

-- Blocks are read little-endian: the first bit is the least significant one.
example : Nat.ofDigits 2 (List.ofFn fun i : Fin 2 => (![true, false] i).toNat) = 1 := by
  decide

example : Nat.ofDigits 2 (List.ofFn fun i : Fin 2 => (![false, true] i).toNat) = 2 := by
  decide

-- Client of the refinement for a three-element output space.
example (d : Fin 3) (T : ℕ) :
    totalVariationDist (firstSuccessLaw (uniformBlockAttempt 3) d T)
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))) ≤ (1 / 2 : ℝ) ^ T :=
  totalVariationDist_cappedBlockRejection_le.{0}.2 3 (by norm_num) d T

-- The refinement with `m = 1` and the empty budget `T = 0`.
example (d : Fin 1) :
    totalVariationDist (firstSuccessLaw (uniformBlockAttempt 1) d 0)
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 1))) ≤ 1 := by
  simpa using totalVariationDist_cappedBlockRejection_le.{0}.2 1 one_pos d 0

/-- Accept every one-bit block and output its bit. -/
private def bitOf : ↥(Finset.univ : Finset (Fin 1 → Bool)) → Bool := fun b => b.1 0

private lemma bitOf_surjective : Function.Surjective bitOf := fun s =>
  ⟨⟨fun _ => s, Finset.mem_univ _⟩, rfl⟩

private lemma card_fiber_bitOf (s : Bool) : Nat.card {b // bitOf b = s} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y => ?_⟩, ⟨⟨⟨fun _ => s, Finset.mem_univ _⟩, rfl⟩⟩⟩
  apply Subtype.ext
  apply Subtype.ext
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  exact x.2.trans y.2.symm

-- Client of the general clause with no rejection: one block already has the target law,
-- so a budget of one block gives distance zero.
example (d : Bool) :
    totalVariationDist (firstSuccessLaw (blockRejectionAttempt 1 Finset.univ bitOf) d 1)
      (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) ≤ 0 := by
  have h := totalVariationDist_cappedBlockRejection_le.{0}.1 Bool
    (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) 1 Finset.univ bitOf bitOf_surjective
    (fun s => by
      rw [card_fiber_bitOf, ProbabilityTheory.uniformOn_univ, Measure.count_singleton]
      norm_num [Finset.card_univ]) d 1
  norm_num [Finset.card_univ] at h
  simpa using h

-- The fallback bias for `m = 3`, one attempt and fallback `0`. Each of the four two-bit blocks
-- has mass `1/4`. The block of value `3` is rejected, so `0` gets mass `1/2` and `1` and `2`
-- get `1/4` each, against `1/3` under the uniform law.
private lemma card_blocks_three : Fintype.card (Fin (Nat.clog 2 3) → Bool) = 4 := by
  simp [clog_two_three]

private lemma measurableSet_singleton_sum (x : Unit ⊕ Fin 3) : MeasurableSet {x} := by
  rcases x with u | j
  · simpa using (MeasurableSet.singleton u).inl_image (β := Fin 3)
  · simpa using (MeasurableSet.singleton j).inr_image (α := Unit)

-- One attempt gives each of its four outcomes (rejection, `0`, `1`, `2`) mass `1/4`.
private lemma count_three (x : Unit ⊕ Fin 3) :
    uniformBlockAttempt 3 {x} = 1 / 4 := by
  unfold uniformBlockAttempt
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton_sum x),
    ProbabilityTheory.uniformOn_univ, card_blocks_three]
  simp only [Set.preimage, Set.mem_singleton_iff]
  rw [← Finset.coe_filter_univ, Measure.count_apply_finset]
  congr 1
  norm_cast
  rcases x with ⟨⟨⟩⟩ | j
  · decide
  · fin_cases j <;> decide

-- The fallback `0` gets the rejected mass on top of its own block.
example : firstSuccessLaw (uniformBlockAttempt 3) 0 1 {0} = 1 / 2 := by
  rw [firstSuccessLaw_succ_apply _ _ 0 (measurableSet_singleton 0), Set.image_singleton,
    count_three, count_three, firstSuccessLaw_zero, Measure.dirac_apply_of_mem rfl, mul_one,
    ENNReal.div_add_div_same, one_add_one_eq_two,
    ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

-- The other two values keep the mass `1/4` of their own block.
example (j : Fin 3) (hj : j ≠ 0) : firstSuccessLaw (uniformBlockAttempt 3) 0 1 {j} = 1 / 4 := by
  rw [firstSuccessLaw_succ_apply _ _ 0 (measurableSet_singleton j), Set.image_singleton,
    count_three, firstSuccessLaw_zero, Measure.dirac_apply' _ (measurableSet_singleton j)]
  simp [Ne.symm hj]

end MathlibExtTest.Probability.CappedBlockRejection
