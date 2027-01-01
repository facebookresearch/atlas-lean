/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.GompertzGrowthCurve

/-!
# Tests for the Gompertz growth curve

The curve with asymptotes `0` and `1` and shape parameters `b = c = 1` takes the value
`exp (-1)` at `0`, rises from `0` to `1` and is strictly increasing; with `b = 2` and `c = 1` it
is that curve shifted to the right by `log 2`.
-/

open Filter Topology Domains.Biology.Dynamics.GompertzGrowthCurve

namespace DomainsTest.Biology.Dynamics.GompertzGrowthCurve

-- The curve with `b = c = 1` and asymptotes `0` and `1` takes the value `exp (-1)` at `0`.
example : gompertzCurve 0 1 1 1 0 = Real.exp (-1) := by
  rw [gompertzCurve_eq]
  simp

-- That curve rises from `0` to `1` and is strictly increasing.
example : Tendsto (gompertzCurve 0 1 1 1) atBot (𝓝 0) ∧
    Tendsto (gompertzCurve 0 1 1 1) atTop (𝓝 1) ∧ StrictMono (gompertzCurve 0 1 1 1) := by
  obtain ⟨h1, h2, h3, -⟩ :=
    gompertzCurve_spec (yi := 0) (yf := 1) (b := 1) (c := 1) one_pos one_pos one_pos
  exact ⟨h1, h2, h3⟩

-- With `b = 2` and `c = 1` the curve at `log 2` equals the curve with `b = 1` at `0`.
example : gompertzCurve 0 1 2 1 (Real.log 2) = gompertzCurve 0 1 1 1 0 := by
  obtain ⟨-, -, -, h4, -⟩ :=
    gompertzCurve_spec (yi := 0) (yf := 1) (b := 2) (c := 1) one_pos two_pos one_pos
  rw [h4]
  simp

-- Doubling `c` evaluates the curve with `c = 1` at twice the argument.
example (x : ℝ) : gompertzCurve 0 1 1 2 x = gompertzCurve 0 1 1 1 (2 * x) :=
  (gompertzCurve_spec (yi := 0) (yf := 1) (b := 1) (c := 2) one_pos one_pos two_pos).2.2.2.2 x

end DomainsTest.Biology.Dynamics.GompertzGrowthCurve
