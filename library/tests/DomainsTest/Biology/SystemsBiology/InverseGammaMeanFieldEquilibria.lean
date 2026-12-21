/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.InverseGammaMeanFieldEquilibria

/-! # Distinct equilibrium parameters for the four cell populations -/

@[expose] public section

open Biology.MuscularDystrophy Biology.MuscularDystrophy.Population ProbabilityTheory

private def rates : Population → ℝ
  | normal => 1
  | damaged => 2
  | macrophage => 3
  | cytotoxic => 4

private def noise : Population → ℝ
  | normal => 2
  | damaged => 3
  | macrophage => 4
  | cytotoxic => 5

example : let m := equilibriumMean rates 6 2 10
    m normal = 8 ∧ m damaged = 2 ∧ m macrophage = 4 ∧ m cytotoxic = 2 := by
  norm_num [equilibriumMean, rates]

example : let ω := equilibriumScale rates noise 6 2 10
    ω normal = 4 ∧ ω damaged = 8 / 9 ∧ ω macrophage = 3 / 2 ∧ ω cytotoxic = 16 / 25 := by
  norm_num [equilibriumScale, equilibriumMean, rates, noise]

example : IsAffineNoFluxEquilibrium (equilibriumDensity rates noise 6 2 10 cytotoxic)
    2 4 8 (25 / 2) := by
  have h := (equilibriumDensity_stationary (β := rates) (σ := noise) (γM := 6) (γC := 2)
    (s := 10) (by intro j; cases j <;> norm_num [rates]) (by intro j; cases j <;> norm_num [noise])
    (by norm_num) (by norm_num) (by norm_num)).2.2.2
  norm_num [equilibriumMean, rates, noise] at h
  exact h
