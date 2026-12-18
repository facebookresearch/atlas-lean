/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.TensorReliabilityDecoder
import Mathlib.Data.Fin.VecNotation
meta import CSLibExt.Coding.TensorReliabilityDecoder
meta import Mathlib.Data.Fin.VecNotation

/-! # Two miscorrected columns and a shared erasure pattern -/

namespace Cslib.CodingTheory.TensorReliabilityTests

open TensorReliability Finset

private abbrev W := Fin 3 → Bool
private abbrev Z := Fin 3 → Option Bool
private abbrev G := Fin 3 × Fin 3 → Bool
private def zero : W := fun _ ↦ false
private def one : W := fun _ ↦ true
private def rep : Set W := {w | w = zero ∨ w = one}
private local instance : DecidablePred (· ∈ rep) := fun w ↦
  inferInstanceAs (Decidable (w = zero ∨ w = one))

private def D (w : W) : W := if hammingDist w one < hammingDist w zero then one else zero
private def U (z : Z) : W :=
  if #{j | z j = some false} < #{j | z j = some true} then one else zero
private def zeroGrid : G := fun _ ↦ false
private def oneGrid : G := fun _ ↦ true
private def y : G := fun p ↦ decide (p.1.val < 2 ∧ p.2.val < 2)

private lemma sep : ∀ a ∈ rep, ∀ b ∈ rep, a ≠ b → 3 ≤ hammingDist a b := by decide +kernel
private lemma D_ok : ∀ a ∈ rep, ∀ z, 2 * hammingDist z a < 3 → D z = a := by decide +kernel
private lemma U_ok : ∀ a ∈ rep, ∀ z : Z,
    (∑ j, (z j).elim 1 (fun b ↦ if b = a j then 0 else 2)) < 3 → U z = a := by
  decide +kernel

-- The received rows are 110,110,000, at distance four from the all-zero product word.
-- Column hard decisions are 111,111,000, causing hard row majority to output the wrong word.
private def hard : G := fun p ↦ U (fun j ↦ some (D (fun i ↦ y (i, j)) p.1)) p.2

example : hammingDist y zeroGrid = 4 ∧ hard = oneGrid := by decide +kernel

-- Column penalties are 2,2,0. Erasing the first two columns (threshold 0 or 1) is enough
-- for every row, while the threshold retaining all columns yields the farther all-one tensor.
example : decode rep rep 3 D U y = some zeroGrid :=
  decode_correct rep rep 3 3 D U sep sep D_ok U_ok (by decide) (by decide) (by decide)

#guard decode rep rep 3 D U y == some zeroGrid

-- The decoder is permitted to output a non-codeword outside its guaranteed column radius.
-- Invalid trial columns are erased for every threshold, including the highest one.
private def D' (z : W) : W := if z = ![true, true, false] then ![true, false, true] else D z

-- D' is not a bounded-distance decoder for all sources of rep, but is one for the singleton
-- column code {000}; the full decoder rejects its invalid outputs when computing reliability.
private def onlyZero : Set W := {w | w = zero}
private local instance : DecidablePred (· ∈ onlyZero) := fun w ↦
  inferInstanceAs (Decidable (w = zero))

#guard decode rep onlyZero 3 D' U y == some zeroGrid

end Cslib.CodingTheory.TensorReliabilityTests
