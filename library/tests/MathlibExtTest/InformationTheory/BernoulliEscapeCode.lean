/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BernoulliEscapeCode

open InformationTheory.BernoulliEscape Finset MeasureTheory
open MathlibExt.Probability.Combinatorics.RandomSubset
open scoped unitInterval

-- Length four and radius one give five dictionary entries and three index bits. Check a
-- nonzero dictionary word and a raw escape whose individual payload bits are distinguishable.
example : let x : Fin 4 → Bool := ![false, true, false, false]
    let y : Fin 4 → Bool := ![true, false, true, false]
    (encode 1 x).length = 4 ∧ decode 4 1 (encode 1 x) = x ∧
      encode 1 y = [true, true, false, true, false] ∧
      decode 4 1 [true, true, false, true, false] = y := by
  intro x y
  have hx : x ∈ dictionary 4 1 := by decide
  have hy : y ∉ dictionary 4 1 := by decide
  have he : encode 1 y = [true, true, false, true, false] := (encode_escape hy).trans rfl
  refine ⟨?_, decode_encode 1 x, he, he ▸ decode_encode 1 y⟩
  rw [length_encode, ite_eq_left hx]; decide

-- At length two, radius zero gives a sixteenth-resolution tail: seven out of sixteen parts
-- escape for p=1/4. Mean length is 9/16 times one plus 7/16 times three.
example : let p : I := ⟨1 / 4, by constructor <;> norm_num⟩
    meanLength 2 0 p = 15 / 8 := by
  intro p
  let z : Fin 2 → Bool := fun _ ↦ false
  have he : dictionary 2 0 = {z} := by decide
  rw [mean_exact, he, width, he, card_singleton, Nat.clog_one_right]
  rw [measureReal_compl (Finset.measurableSet _)]
  simp [law, randomSubsetLaw_real_singleton, p, z]
  norm_num

-- The full dictionary at a fair prior costs a tag on top of the two data bits.
example : meanLength 2 2 (⟨1 / 2, by constructor <;> norm_num⟩ : I) = 3 := by
  rw [mean_full]; norm_num
