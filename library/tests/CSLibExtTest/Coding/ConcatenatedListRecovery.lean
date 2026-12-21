/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ConcatenatedListRecovery
import Mathlib.Tactic

namespace ConcatenatedListRecoveryTest

open Cslib.CodingTheory Cslib.CodingTheory.ConcatenatedLists Finset
open MathlibExt.Combinatorics.Coding.ListDecoding

private def rep (v : Bool) : Fin 3 → Bool := fun _ ↦ v
private def C := (univ : Finset Bool).image rep
private def z : Fin 3 → Fin 3 → Bool := ![![true,true,false], ![true,false,false], rep false]
private def z' : Fin 3 → Fin 3 → Bool := ![![true,true,false], ![true,true,false], rep false]

-- Inner and outer threefold repetition: two of the three inner block lists contain false.
-- The first block has two errors, the second has one; the full decode accepts 000.
example : decode C rep z 1 1 3 = {rep false} := by decide +kernel

-- Here the 000 concatenation is exactly four symbols away, but two inner lists exclude
-- false. At the product boundary the block-list algorithm can thus miss a nearby word.
example : (∑ i, hammingDist (z' i) (rep false)) = 4 ∧ rep false ∉ decode C rep z' 1 1 4 := by
  decide +kernel

private theorem outerSpec : IsListRecoverable C (1 / 3) 1 1 := by
  rw [isListRecoverable_iff_ceil]
  norm_num
  decide +kernel

example (v : Fin 3 → Fin 3 → Bool) : (decode C rep v 1 1 3).card ≤ 1 := by
  have hf : Function.Injective rep := fun _ _ h ↦ congrFun h 0
  have hi : IsListDecodable (univ.image rep) 1 1 := by
    unfold IsListDecodable
    decide +kernel
  have ho : IsListRecoverable C ((1 : ℕ) / (3 : ℝ)) 1 1 := by norm_num; exact outerSpec
  exact (decode_spec (e := 1) (b := 1) (E := 3) C rep hf v (by decide) (by decide) hi ho).2

end ConcatenatedListRecoveryTest
