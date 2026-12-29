/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SemigroupPrimes.Arcs

/-! # The seam and full arc -/

open Filter Topology MetaMathlibExt.SemigroupPrimes.Generators
open MetaMathlibExt.SemigroupPrimes

example : Tendsto (fun g : Generators => mass (g.arc 1 0) / g.area) large (𝓝 0) := by
  simpa using arc_limit (b := 0) (by simp) (t := 1) (by norm_num)

example : Tendsto (fun g : Generators => mass (g.arc 1 1) / g.area) large (𝓝 1) := by
  simpa using arc_limit (b := 1) (by simp) (t := 1) (by norm_num)
