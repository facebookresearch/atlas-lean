/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.OneBitHammingQuantizer

import Mathlib.Algebra.BigOperators.Fin

open InformationTheory Finset

-- For a balanced four-symbol block the tie bit is true and exactly two positions disagree.
example : (∑ i : Fin 4, if (![true,false,false,true] i) = true then (0:ℝ) else 1) = 2 := by
  have h := (one_bit_hamming_quantizer 4 (by decide)).1 (![true,false,false,true] : Fin 4 → Bool)
  simpa [Fin.sum_univ_succ,show (4:ℝ)/2=2 by norm_num] using h
