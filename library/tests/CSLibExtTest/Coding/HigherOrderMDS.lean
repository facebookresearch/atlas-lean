/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.HigherOrderMDS

/-!
# Tests for higher order MDS codes

Over `ℚ`, the identity generator of length two is MDS(2) and its code has minimum distance one,
and the generator `[1 0]` is not MDS(2); MDS(3) implies MDS for a generator matrix of full row rank.
-/

namespace CSLibExtTest.Coding.HigherOrderMDS

open Cslib.CodingTheory Cslib.CodingTheory.HigherOrderMDS LinearCode Matrix Module

private def I2 : Matrix (Fin 2) (Fin 2) ℚ := 1

private lemma rank_I2 : I2.rank = 2 := by simp [I2, rank_one]

-- `I2` generates all of `ℚ²`: no erasure to correct, so it is MDS(2).
private lemma mds2_I2 : IsHigherOrderMDS 2 I2 := by
  refine (isHigherOrderMDS_two_iff_isMDS_and_of_le I2 rank_I2).1.2 fun S hS c₁ _ c₂ _ h ↦ ?_
  rw [finrank_ofGenerator, rank_I2, Nat.sub_self, Finset.card_eq_zero] at hS
  funext i
  exact h i (by simp [hS])

-- Its code meets the Singleton bound `d = 2 - 2 + 1 = 1`.
example : (ofGenerator I2).minDist = 1 := by
  have hne : ofGenerator I2 ≠ ⊥ := fun h ↦ by
    have h0 := Submodule.finrank_eq_zero.2 h
    rw [finrank_ofGenerator, rank_I2] at h0
    exact absurd h0 (by norm_num)
  have h := ((isHigherOrderMDS_two_iff_isMDS_and_of_le I2 rank_I2).2.1 hne).1 mds2_I2
  rwa [finrank_ofGenerator, rank_I2] at h

private def E : Matrix (Fin 1) (Fin 2) ℚ := !![1, 0]

private lemma rank_E : E.rank = 1 := by
  rw [rank_eq_finrank_span_row, Set.range_unique, finrank_span_singleton]
  intro h
  simpa [E] using congrFun h 0

-- The codeword `(1, 0)` vanishes off the erased coordinate `0`, so `E` is not MDS(2).
example : ¬ IsHigherOrderMDS 2 E := by
  rw [(isHigherOrderMDS_two_iff_isMDS_and_of_le E rank_E).1]
  intro h
  have hS : ({0} : Finset (Fin 2)).card = 2 - finrank ℚ (ofGenerator E) := by
    rw [finrank_ofGenerator, rank_E]
    rfl
  have h10 := h {0} hS (encode E ![1]) (encode_mem_ofGenerator E _) 0 (ofGenerator E).zero_mem
    fun i hi ↦ by
      obtain rfl : i = 1 := by fin_cases i <;> simp_all
      simp [encode, E, vecMul, dotProduct]
  simpa [encode, E, vecMul, dotProduct] using congrFun h10 0

-- MDS(3) implies MDS for every generator matrix of full row rank.
example {F : Type*} [Field F] [DecidableEq F] {k n : ℕ} (G : Matrix (Fin k) (Fin n) F)
    (hG : G.rank = k) (h : IsHigherOrderMDS 3 G) : IsMDS (ofGenerator G) :=
  (isHigherOrderMDS_two_iff_isMDS_and_of_le G hG).1.1
    ((isHigherOrderMDS_two_iff_isMDS_and_of_le G hG).2.2 3 2 (by norm_num) (by norm_num) h)

end CSLibExtTest.Coding.HigherOrderMDS
