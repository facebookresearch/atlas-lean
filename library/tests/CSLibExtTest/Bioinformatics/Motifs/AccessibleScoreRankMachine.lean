/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Motifs.AccessibleScoreRankMachine

/-!
# Tests of the rank-search machine

The binary numerals of the initial state, and the machine's agreement with the rank search.
-/

open Cslib.Bioinformatics.Motifs.PWM Cslib.Complexity.PolynomialEncoding.Fueled
open WantedExt.Biology.AccessibleScoreWanted Computability

-- `2 ^ 2` in binary: two zeros and a one.
example : pow2Raw [false, true] = [false, false, true] := by decide

example (l : List Bool) : bitsVal (pow2Raw l) = 2 ^ l.length := bitsVal_pow2Raw l

-- The oracle's answer is the sign followed by the magnitude.
example (f : List Bool × ℕ × ℕ → Bool × ℕ) (tab : List Bool) :
    oracleBits f tab [true] [false, true] =
      (f (tab, (1, 2))).1 :: encodeNat (f (tab, (1, 2))).2 := by
  simp [oracleBits, bitsVal]

-- The arguments of the oracle decode from their encoding.
example (q : List Bool × ℕ × ℕ) : decThr (MetaMathlibExt.BitstringEncoding.bitEncode q) = q :=
  decThr_encode q

-- The middle rank of `1` and `4` is `2`.
example : bitsVal (srMid [true] [false, false, true]) = 2 := by
  rw [bitsVal_srMid]; decide

-- A polynomial-time oracle gives a polynomial-time decider.
example (f : List Bool × (ℕ × ℕ) → Bool × ℕ)
    (hf : MetaMathlibExt.ComplexityTheory.IsPolyTime f) :
    MetaMathlibExt.ComplexityTheory.IsPolyTime (accessibleViaThreshold f) :=
  isPolyTime_accessibleViaThreshold hf
