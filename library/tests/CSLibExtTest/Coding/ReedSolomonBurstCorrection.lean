/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ReedSolomonBurstCorrection
import Mathlib.Algebra.Field.ZMod

open Cslib.CodingTheory.ReedSolomon Polynomial

-- Two adjacent bits can affect two distinct three-bit symbols, although ceil(2/3) = 1.
example : touchedBlocks 7 3 2 2 = {0, 1} ∧ touchedBlocks 7 3 3 2 = {1} ∧
    touchedBlocks 7 3 2 0 = ∅ := by decide

-- A [7,3,5] code over the 7-element field. Three bits represent a symbol (one label is
-- unused). Flip the last bit of the first block and the first bit of the second block.
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev α : Fin 7 → ZMod 7 := fun i ↦ i
private noncomputable def bits := binaryLabel (ZMod 7) 3 (by rw [ZMod.card]; decide)
private def flipAcross (x : Fin (7 * 3) → Bool) (i : Fin (7 * 3)) :=
  if i.val = 2 ∨ i.val = 3 then !(x i) else x i

example (p : (ZMod 7)[X]) (hp : p.degree < 3) :
    decode (KeySolver.ofChoice α 3 2)
      (readBlocks bits (flipAcross (serializeBits bits (encode α p)))) = some p := by
  apply decode_readBlocks_of_bursts (s := 1) (t := 2) (α := α) (k := 3)
    (show Function.Injective α by decide) (by decide) (by decide) bits (by decide) _ hp
  refine ⟨fun _ ↦ 2, fun i hi ↦ ⟨0, ?_⟩⟩
  by_cases h : i.val = 2 ∨ i.val = 3
  · change 2 ≤ i.val ∧ i.val < 2 + 2
    omega
  · exact (hi (by simp [flipAcross, h])).elim

-- At the long-window threshold 2m = εt, the normalized hypothesis implies the strict
-- symbol-distance inequality without any block-alignment hypothesis.
example : 2 * (3 * (1 + ((56-1) ⌈/⌉ 7))) < 127-32+1 :=
  burstBudget_lt_of_fraction (by decide) (by decide) (by decide)
    (show (0 : ℝ) ≤ 1/4 by norm_num) (by norm_num) (by norm_num)
