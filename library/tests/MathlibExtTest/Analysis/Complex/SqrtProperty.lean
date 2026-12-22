/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.SqrtProperty
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Tests for the global holomorphic square-root property

The empty set has the property vacuously. The punctured plane, a plane domain, does not: a
continuous square root of `z` along the unit circle would change sign after one turn.
-/

open Complex Real

-- The empty set has the property vacuously.
example : HasSqrtProperty ∅ := fun F _ _ => ⟨F, differentiableOn_empty, fun _ h => h.elim⟩

-- The punctured plane does not: `F(z) = z` has no holomorphic square root on `ℂ \ {0}`.
example : ¬ HasSqrtProperty {z : ℂ | z ≠ 0} := by
  intro h
  obtain ⟨g, hg, hsq⟩ := h id differentiableOn_id fun z hz => hz
  -- Along the unit circle, `φ t = g(e^{it}) e^{-it/2}` is continuous with `φ t ^ 2 = 1`.
  set φ : ℝ → ℂ := fun t => g (exp (t * I)) * exp (-(t / 2 * I)) with hφ
  have hcont : Continuous φ := by
    refine Continuous.mul ?_ (by fun_prop)
    refine hg.continuousOn.comp_continuous (by fun_prop) fun t => ?_
    exact Complex.exp_ne_zero _
  have hsq1 (t : ℝ) : φ t ^ 2 = 1 := by
    rw [hφ, mul_pow, hsq _ (Complex.exp_ne_zero _), id, ← Complex.exp_nat_mul, ← Complex.exp_add]
    rw [show (t : ℂ) * I + (2 : ℕ) * -((t : ℂ) / 2 * I) = 0 by push_cast; ring, Complex.exp_zero]
  -- So `φ` takes values in the discrete set `{1, -1}` and is constant on `ℝ`.
  have hmaps : Set.MapsTo φ Set.univ ({1, -1} : Set ℂ) := by
    intro t _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have h1 := hsq1 t
    have : (φ t - 1) * (φ t + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hconst : φ (2 * π) = φ 0 :=
    isPreconnected_univ.constant_of_mapsTo (Set.toFinite _).isDiscrete hcont.continuousOn hmaps
      (Set.mem_univ _) (Set.mem_univ _)
  -- But `φ (2π) = -g(1)` and `φ 0 = g(1)`, while `g(1)² = 1`.
  have h2pi : φ (2 * π) = -g 1 := by
    have e1 : exp (((2 * π : ℝ) : ℂ) * I) = 1 := by
      rw [show (((2 * π : ℝ) : ℂ) * I) = 2 * π * I by push_cast; ring]
      exact exp_two_pi_mul_I
    have e2 : exp (-(((2 * π : ℝ) : ℂ) / 2 * I)) = -1 := by
      rw [show -(((2 * π : ℝ) : ℂ) / 2 * I) = -(π * I) by push_cast; ring, Complex.exp_neg,
        exp_pi_mul_I]
      norm_num
    simp only [hφ, e1, e2, mul_neg, mul_one]
  have h0 : φ 0 = g 1 := by simp [hφ]
  have hg1 : g 1 ^ 2 = 1 := by simpa using hsq 1 one_ne_zero
  rw [h2pi, h0] at hconst
  have : g 1 = 0 := by linear_combination -hconst / 2
  rw [this] at hg1
  norm_num at hg1
