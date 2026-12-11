/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.PoincareDiscNeuralField

/-! The zero-frequency horocyclic mode responds only to the mass of the kernel. -/

open Complex MeasureTheory PoincareDiscNeuralField

example (μ : ℝ) (χ : ℝ → ℂ) (τ : ℝ) :
    -1 + (μ : ℂ) * (∫ s : ℝ, χ s * exp (I * (0 : ℂ) * (τ - s))) =
      -1 + (μ : ℂ) * ∫ s : ℝ, χ s := by
  simp only [mul_zero, zero_mul, exp_zero, mul_one]

example (k : ℝ → ℂ) (μ : ℝ) (ρ : ℂ) (b : Circle) :
    -1 + (μ : ℂ) * UnitDisc.radialConvolution k (fun y ↦ UnitDisc.horocyclicWave ρ b y) 0 =
      -1 + μ * UnitDisc.helgasonTransform (fun y ↦ k (UnitDisc.poincareDistance 0 y)) (-ρ) b := by
  simpa using linearized_radial_mode k μ ρ b 0
