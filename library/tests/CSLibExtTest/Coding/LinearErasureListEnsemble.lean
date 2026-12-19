/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Coding.LinearErasureListEnsemble
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Small projected linear codes and full-rank existence -/

namespace Cslib.CodingTheory.LinearErasureListEnsembleTest

open LinearErasureListEnsemble Finset Module Matrix LinearCode

private abbrev B := ZMod 2

-- A binary 2×2 matrix has a four-message list on some single visible coordinate exactly
-- when at least one of its two columns is zero: 4+4−1=7 of the 16 matrices.
example : (bad B 2 2 1 2).card = 7 ∧ (bad B 2 2 1 3).card = 0 := by decide +kernel

-- For the repetition generator, one visible bit gives one message. With both bits visible,
-- a contradictory observation is unattained, whereas hiding both bits leaves two messages.
private def rep : Matrix (Fin 1) (Fin 2) B := !![1, 1]
example : (fiber rep {0} (fun _ ↦ 1)).card = 1 ∧
    (fiber rep univ (fun j ↦ if j.val = 0 then 0 else 1)).card = 0 ∧
    (fiber rep ∅ (fun _ ↦ 0)).card = 2 := by decide +kernel

-- The joint finite criterion is nonvacuous: the list bound costs 3/32 and rank loss 1/16.
example : ∃ G : Matrix (Fin 2) (Fin 6) B, finrank B (ofGenerator G) = 2 ∧
    ∀ S : Finset (Fin 6), 5 ≤ S.card → ∀ y : S → B, (fiber G S y).card ≤ 2 := by
  apply exists_full_rank B 2 6 5 1
  norm_num [ZMod.card, Nat.choose]

-- The same criterion in the repository's erasure-list language: some binary rank-two code of
-- length six keeps lists of at most two codewords after any single erasure.
example : ∃ G : Matrix (Fin 2) (Fin 6) B, finrank B (ofGenerator G) = 2 ∧
    IsErasureListDecodable (ofGenerator G) 1 2 := by
  apply exists_erasureListDecodable B 2 6 5 1 (by decide)
  norm_num [ZMod.card, Nat.choose]

end Cslib.CodingTheory.LinearErasureListEnsembleTest
