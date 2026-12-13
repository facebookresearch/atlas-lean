/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeSmoothResidueCountsModuloSeven

import Mathlib

example :
    ((Nat.smoothNumbersUpTo 37 4).filter (fun n ↦ n % 7 = 1)) = {1, 8, 36} := by decide +kernel

example : (Nat.smoothNumbersUpTo 1000000 4).card = 142 := by
  exact (Prod.mk.inj MetaMathlibExt.three_smooth_residue_counts_modulo_seven.2).1
