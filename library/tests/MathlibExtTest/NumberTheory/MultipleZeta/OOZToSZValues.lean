/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MultipleZeta.OOZDuality

open MetaMathlibExt PowerSeries

-- The empty index gives the constant series 1 in OOZ and a single empty basis index in SZ.
example : oozQMZV [] = (oozToSZ []).sum (fun w c => c • szQMZV w) := by
  calc
    oozQMZV [] = 1 := oozQMZV_nil
    _ = _ := by
      rw [oozToSZ_nil, Finsupp.sum_single_index (by simp), szQMZV_nil, one_smul]

example : coeff 1 (oozQMZV [1]) = 1 := by
  rw [oozQMZV_eq_sum_szQMZV_oozToSZ [1] (by simp), oozToSZ_one,
    Finsupp.sum_single_index (by simp), one_smul, coeff_one_szQMZV_singleton_one]
