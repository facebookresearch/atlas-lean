/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.OddParityDetection

open Cslib.CodingTheory.LinearCode

private abbrev H : Matrix Unit (Fin 5) (ZMod 2) := fun _ _ ↦ 1
private def w : Fin 5 → ZMod 2 := ![1, 1, 0, 0, 0]

private lemma hw : w ∈ ofParityCheck H := by
  rw [mem_ofParityCheck]; decide +kernel

-- Two genuine flips are invisible, but three are detected on the same nonzero codeword.
example : w + ![0, 0, 1, 1, 0] ∈ ofParityCheck H ∧
    w + ![0, 0, 1, 1, 1] ∉ ofParityCheck H := by
  constructor
  · by_contra hh
    exact (by decide +kernel : ¬ Odd (hammingNorm (![0, 0, 1, 1, 0] : Fin 5 → ZMod 2)))
      ((notMem_singleParityCheck_iff_odd hw _).mp hh)
  · apply (notMem_singleParityCheck_iff_odd hw _).mpr
    decide +kernel
