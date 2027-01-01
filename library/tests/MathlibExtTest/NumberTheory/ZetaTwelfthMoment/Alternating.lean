/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.Alternating

open Complex Filter Finset MetaMathlibExt.ZetaTwelfthMoment
open scoped Topology

-- No absolute convergence hypothesis is needed on the critical line.
example {t : ℝ} (ht : 0 < t) :
    let s := (1 / 2 : ℂ) + t * I
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Icc 1 N, (-1 : ℂ) ^ n / (n : ℂ) ^ s) atTop
      (𝓝 (((2 : ℂ) ^ (1 - s) - 1) * riemannZeta s)) := by
  intro s
  apply tendsto_alternating <;> norm_num [s, ht]
