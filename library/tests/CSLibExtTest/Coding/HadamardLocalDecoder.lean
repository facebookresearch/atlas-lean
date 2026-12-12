/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.HadamardLocalDecoder

/-! # Two-query Hadamard decoder: cancellation, sharpness, and the quarter-distance endpoint -/

namespace Cslib.CodingTheory.HadamardLocalDecoderTests

open Hadamard MeasureTheory
open scoped Finset

-- Even at dimension one the message need not be zero and the seed may start on either bit.
private theorem clean_one (y : Fin 1 → ZMod 2) : localDecode (encode 1) 0 y = 1 :=
  localDecode_encode 1 0 y

-- The zero message with bits flipped precisely on `s`.
private def flipAt {m : ℕ} (s : Finset (Fin m → ZMod 2)) (y : Fin m → ZMod 2) : ZMod 2 :=
  if y ∈ s then 1 else 0

private abbrev singleError (m : ℕ) : Finset (Fin m → ZMod 2) := {0}

-- At length two one corrupt position makes both seeds wrong.
private theorem one_bit_failure : ∀ y : Fin 1 → ZMod 2,
    localDecode (flipAt (singleError 1)) 0 y ≠ 0 := by decide

-- At length 16, the same two errors cancel for coordinate 0, but not for coordinate 1.
private abbrev errorsAlong : Finset (Fin 4 → ZMod 2) := {0, Pi.single 0 1}
private abbrev errorsAcross : Finset (Fin 4 → ZMod 2) := {0, Pi.single 1 1}

private theorem paired_errors : #{y | localDecode (flipAt errorsAlong) 0 y = 0} = 16 ∧
    #{y | localDecode (flipAt errorsAlong) 1 y = 0} = 12 := by decide

private theorem separated_errors : #{y | localDecode (flipAt errorsAcross) 0 y = 0} = 12 :=
  by decide

-- Use the public guarantee with an arbitrary word, nonzero error budget and any requested bit.
private theorem one_error_guarantee (a : Fin 4 → ZMod 2) (w : (Fin 4 → ZMod 2) → ZMod 2)
    (i : Fin 4) (h : hammingDist w (encode a) ≤ 1) :
    7 / 8 ≤ (Measure.uniformOfFinset Finset.univ).real {y | localDecode w i y = a i} := by
  have hδ : (1 / 16 : ℝ) ∈ Set.Ico 0 (1 / 4) := ⟨by norm_num, by norm_num⟩
  have hd : (hammingDist w (encode a) : ℝ) / 2 ^ 4 ≤ 1 / 16 := by
    have : (hammingDist w (encode a) : ℝ) ≤ 1 := by exact_mod_cast h
    linarith
  convert (localDecode_of_lt_quarter a w i hδ hd).2 using 1
  norm_num

-- Compute actual uniform probabilities for these zero-message fixtures.
private theorem uniform_success {m : ℕ} (s : Finset (Fin m → ZMod 2)) (i : Fin m) :
    (Measure.uniformOfFinset Finset.univ).real {y | localDecode (flipAt s) i y = 0} =
      (#{y | localDecode (flipAt s) i y = 0} : ℝ) / 2 ^ m := by
  simp only [Measure.real_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div,
    ENNReal.toReal_natCast, Finset.card_univ, card_positions, Nat.cast_pow, Nat.cast_ofNat,
    Set.mem_ofPred_eq, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

-- Independent query errors would give (15/16)² + (1/16)², not 7/8.
private theorem single_error_success : (Measure.uniformOfFinset Finset.univ).real
    {y | localDecode (flipAt (singleError 4)) 0 y = 0} = 7 / 8 := by
  rw [uniform_success, show #{y | localDecode (flipAt (singleError 4)) 0 y = 0} = 14 by decide]
  norm_num

-- At the excluded quarter-distance endpoint, there need not be a strict majority.
private theorem quarter_distance_tie : hammingDist (flipAt (singleError 2)) (encode 0) = 1 ∧
    (Measure.uniformOfFinset Finset.univ).real
      {y | localDecode (flipAt (singleError 2)) 0 y = 0} = 1 / 2 := by
  constructor
  · rw [encode_zero]
    decide
  · rw [uniform_success, show #{y | localDecode (flipAt (singleError 2)) 0 y = 0} = 2 by decide]
    norm_num

end Cslib.CodingTheory.HadamardLocalDecoderTests
