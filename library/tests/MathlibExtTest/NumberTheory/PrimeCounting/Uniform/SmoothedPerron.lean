/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.Uniform.SmoothedPerron

open PerronKernel

#print axioms PerronKernel.smoothed_perron

example {T : ℝ} (hT : 4 ≤ T) : ‖vertical (riesz 1) 1 T‖ ≤ 12 / T := by
  simpa using smoothed_perron (y := 1) (c := 1) one_pos one_pos (by norm_num) hT
