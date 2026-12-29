/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.ViscositySolutions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Hyperbolic motions from a collision

Two unequal masses start together in the plane. The real potential at the initial
configuration is zero by convention, but the solution separates at every positive time.
-/

open MathlibExt.Analysis.ViscositySolutionsWanted.ViscositySolutions
open Filter

namespace MathlibExtTest.Analysis.ViscositySolutions

local notation "Config" => EuclideanSpace ℂ (Fin 2)

example : U ![1, 4] (0 : Config) = 0 := by simp [U, r]

example : ¬ WithoutCollisions (0 : Config) := by
  intro h
  exact h 0 1 (by decide) (by simp [r])

example : ∃ x o : ℝ → Config, (o =o[atTop] fun t ↦ t) ∧ x 0 = 0 ∧
    IsNBodySolution ![1, 4] x ∧ (∀ t > 0, x t 0 ≠ x t 1) ∧
    ∀ t ≥ 0, x t = (2 * t) • (WithLp.toLp 2 ![(1 : ℂ), 0] : Config) + o t := by
  let a : Config := WithLp.toLp 2 ![(1 : ℂ), 0]
  have ha : WithoutCollisions a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [a, r]
  have hn : weightedNorm ![1, 4] a = 1 := by
    simp [weightedNorm, a, Fin.sum_univ_two]
  obtain ⟨x, o, ho, hx, hs, hc, he⟩ := theorem_1_1 (by simp [Complex.finrank_real_complex])
    ![1, 4] (by intro i; fin_cases i <;> norm_num) 0 a ha hn 2 (by norm_num)
  refine ⟨x, o, ho, hx, hs, fun t ht ↦ dist_ne_zero.mp (hc t ht 0 1 (by decide)), ?_⟩
  have h : Real.sqrt (2 * 2) = 2 := Real.sqrt_mul_self (by norm_num)
  simpa only [h] using he

end MathlibExtTest.Analysis.ViscositySolutions
