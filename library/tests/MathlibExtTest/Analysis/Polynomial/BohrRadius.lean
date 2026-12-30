/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.BohrRadius
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace BohrRadiusTest
open Polynomial Real Finset
local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private noncomputable def p : ℂ[X] := 1 + X - X ^ 2

private lemma bound : ‖p.toAddCircle‖ ≤ √5 := by
  apply (ContinuousMap.norm_le _ (sqrt_nonneg _)).mpr; intro x
  let z : ℂ := x.toCircle
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  have eq : p.toAddCircle x = 1 + z - z ^ 2 := by simp [p, z, toAddCircle]
  rw [eq]; apply (sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mp; rw [Real.sq_sqrt (by norm_num)]
  have u : z.re * z.re + z.im * z.im = 1 := by
    have h := Complex.sq_norm z; rw [hz, one_pow, Complex.normSq_apply] at h; linarith
  have h := Complex.sq_norm (1 + z - z ^ 2)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, pow_two, Complex.mul_re, Complex.mul_im] at h
  rw [pow_two z]
  nlinarith [sq_nonneg z.re, congrArg (fun t : ℝ ↦ t * t) u,
    congrArg (fun t : ℝ ↦ t * z.re) u]

-- For this polynomial the majorant at 3/4 is 37/16, strictly larger than the circle norm.
example : ‖p.toAddCircle‖ < ∑ k ∈ range 3, ‖p.coeff k‖ * (3 / 4 : ℝ) ^ k := by
  have h : √5 < (37 / 16 : ℝ) := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  apply bound.trans_lt; convert h using 1
  norm_num [p, sum_range_succ, coeff_sub, coeff_add, coeff_one, coeff_X, coeff_X_pow]

-- The endpoint r=1/3 is included; the existence theorem works arbitrarily close above it.
example (p : ℂ[X]) : (∑ k ∈ range (p.natDegree + 1), ‖p.coeff k‖ * (1 / 3 : ℝ) ^ k) ≤
    ‖p.toAddCircle‖ := bohr_polynomial p (by norm_num) le_rfl

example : ∃ q : ℂ[X], ‖q.toAddCircle‖ <
    ∑ k ∈ range (q.natDegree + 1), ‖q.coeff k‖ * (1001 / 3000 : ℝ) ^ k :=
  bohr_polynomial_sharp (by norm_num) (by norm_num)

end BohrRadiusTest
