/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.EntireHeatThreshold
import MathlibExt.Analysis.PDE.EntireHeatThreshold.Assembly
import MathlibExt.Analysis.PDE.EntireHeatThreshold.Iteration
import MathlibExt.Analysis.PDE.EntireHeatThreshold.Planes
import Mathlib.Tactic.Linarith

/-! # Checks for the entire heat equation threshold -/

open MathlibExt.Analysis.ParabolicLiouvilleCriticalExponentOWR1050Problem012Wanted
open MathlibExt.Analysis.PDE.EntireHeatThreshold
open Laplacian

-- Check the quantifiers and the two slice derivatives without the proposition abbreviation.
example (N : ℕ) (hN : 1 ≤ N) (p : ℝ) (hp : 1 < p) :
    (∃ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, ContDiff ℝ 2 u ∧ (∀ z, 0 < u z) ∧
      ∀ x t, deriv (fun s => u (x, s)) t - Δ (fun y => u (y, t)) x = u (x, t) ^ p) ↔
      (N : ℝ) + 2 ≤ p * ((N : ℝ) - 2) :=
  positiveSolutionIffSupercritical_holds N hN p hp

example (N : ℕ) (hN : 1 ≤ N) (h : N ≤ 2) (p : ℝ) (hp : 1 < p) :
    ¬∃ u, IsPositiveClassicalSolution N p u := by
  rw [positiveSolutionIffSupercritical_holds N hN p hp]
  have hle : (N : ℝ) ≤ 2 := by exact_mod_cast h
  nlinarith

example : ¬∃ u, IsPositiveClassicalSolution 3 4 u := by
  rw [positiveSolutionIffSupercritical_holds 3 (by decide) 4 (by norm_num)]
  norm_num

example : ∃ u, IsPositiveClassicalSolution 3 5 u := by
  rw [positiveSolutionIffSupercritical_holds 3 (by decide) 5 (by norm_num)]
  norm_num

-- The critical witness is radial, time independent, positive and bounded, including at zero.
example : ∃ f : ℝ → ℝ, f 0 = 1 ∧
    IsPositiveClassicalSolution 3 5 (fun z => f (‖z.1‖ ^ 2 / 2)) ∧
    ∀ x : EuclideanSpace ℝ (Fin 3), f (‖x‖ ^ 2 / 2) ≤ 1 := by
  obtain ⟨f, _, h0, hu, hn, he⟩ := stationary_solution (N := 3) (p := 5)
    (by decide) (by norm_num) (by norm_num)
  exact ⟨f, h0, ⟨hu, fun z => (hn z).1, fun x t => he (x, t)⟩, fun x => (hn (x, 0)).2⟩

example : ∃ u, IsPositiveClassicalSolution 4 (7 / 2) u := by
  rw [positiveSolutionIffSupercritical_holds 4 (by decide) (7 / 2) (by norm_num)]
  norm_num

example : NoSteady 3 (9 / 2) := noSteady_subcritical (by norm_num) (by norm_num)

-- The zoom changes both coordinates, with the square of the spatial factor in time.
example (w : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (q z : EuclideanSpace ℝ (Fin 2) × ℝ) :
    zoom 1 w q 2 z = 2 * w (q.1 + (2 : ℝ) • z.1, q.2 + 4 * z.2) := by
  norm_num [zoom]

example (w : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (k α : ℝ) :
    profile α w k 0 = w (0, k - 1) := by simp [profile]
