/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PatternFormation.AtomicStationary
import Mathlib.Tactic.NormNum

/-! # Two equal masses under a unit cutoff -/

open MeasureTheory Laplacian Domains.Biology.PatternFormation

local notation "E" => EuclideanSpace ℝ (Fin 2)

-- The two sites may coincide. At either site, its own contribution already exceeds one.
example (x : Bool → E) (W : E → ℝ) (hW : ∀ y, 0 ≤ W y) (h₀ : W 0 = 3)
    (T : ℝ) (φ : ℝ → E → ℝ) (hφ : ∀ y, AbsolutelyContinuousOnInterval (fun t => φ t y) 0 T)
    (hT : ∀ y, φ T y = 0) :
    let ρ := Measure.sum fun i => ENNReal.ofReal (1 / 2) • Measure.dirac (x i)
    let D := fun y => max (1 - ∫ z, W (y - z) ∂ρ) 0 ^ 2 / 2
    (∫ t in (0 : ℝ)..T, ∫ y, deriv (fun s => φ s y) t + D y * (Δ (φ t)) y ∂ρ) +
      (∫ y, φ 0 y ∂ρ) = 0 := by
  have cut (s : ℝ) (hs : 1 ≤ s) : max (1 - s) 0 = 0 := max_eq_right (sub_nonpos.mpr hs)
  exact (atomic_stationary (G := fun s => max (1 - s) 0) (c := fun _ => 1 / 2)
    hW cut x (by norm_num) (by norm_num [Fintype.sum_bool]) (by norm_num [h₀])).2.2 T φ hφ hT
