/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SmallCriticalExponent.Orbit

open MathlibExt.OrbitPotential

example (x : ℝ) : potential Unit x x = 1 := by
  simp [potential]
