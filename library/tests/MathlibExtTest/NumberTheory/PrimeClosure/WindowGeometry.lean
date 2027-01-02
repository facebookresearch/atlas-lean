/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.WindowGeometry

open Finset MathlibExt.NumberTheory.PrimeClosure

example : (625 : ℕ) + 825 + 750 + 1 = 2201 := by
  refine recover_sum (x := 625) (y := 825) (r := 750) (t := 2201)
    (N := 1000) (L := 2300) (by decide) ?_ ?_ ?_ ?_ ?_
  · rw [output, mem_Ico]; decide
  · rw [third, mem_Ico]; decide
  · rw [inputs, mem_Ico]; decide
  · rw [inputs, mem_Ico]; decide
  · decide
