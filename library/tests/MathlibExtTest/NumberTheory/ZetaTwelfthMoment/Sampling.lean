/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.Sampling

open MetaMathlibExt.ZetaTwelfthMoment
open scoped SchwartzMap

-- Test the last retained and first discarded differences at concrete scales.
example (A : 𝓢(ℝ, ℂ)) (G t : ℝ) :
    piece A 4 G (10 * 4 / (32 * 16)) t = piece A 4 G 0 t ∧ samples A 16 4 G t 257 = 0 := by
  constructor
  · simpa using piece_plateau A (T := 16) (X := 4) (h := 10) (by norm_num) (by norm_num)
      (by norm_num) G t
  · exact samples_zero A (by norm_num) (by norm_num) (by norm_num) G t
