/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.ConverseJensen

open Set MeasureTheory
open scoped unitInterval

-- A zero cut leaves just one exceptional endpoint; even an arbitrary F integrates to F(b).
example (F : ℝ → ℝ) (a b : ℝ) : (∫ u : I, F (if u ≤ 0 then a else b)) = F b := by
  simpa using (Real.integral_comp_two_value_cut F 0 a b).2

-- A full cut gives the left value everywhere, with no measurability assumption on F.
example (F : ℝ → ℝ) (a b : ℝ) : Integrable (fun u : I ↦ F (if u ≤ 1 then a else b)) ∧
    (∫ u : I, F (if u ≤ 1 then a else b)) = F a := by
  simpa using Real.integral_comp_two_value_cut F 1 a b

-- Forward: convexity gives the Jensen bound for the two-level test with values −1 and 1.
example (F : ℝ → ℝ) (hF : ConvexOn ℝ univ F) (t : I) :
    F (∫ u : I, if u ≤ t then (-1 : ℝ) else 1) ≤ ∫ u : I, F (if u ≤ t then -1 else 1) :=
  (Real.convexOn_iff_jensen_two_value_cut F).mp hF t (-1) 1

-- Reverse: the concave negative square already fails on two-valued tests.
example : ¬∀ (t : I) (a b : ℝ), -(∫ u : I, if u ≤ t then a else b) ^ 2 ≤
    ∫ u : I, -(if u ≤ t then a else b) ^ 2 := by
  intro h
  have hF := (Real.convexOn_iff_jensen_two_value_cut (fun x ↦ -x ^ 2)).mpr h
  have he := hF.2 (mem_univ (-1 : ℝ)) (mem_univ (1 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num [smul_eq_mul] at he

-- The all-test hypothesis implies the ordinary midpoint inequality, with unequal function values.
example (F : ℝ → ℝ) (h : ∀ g : I → ℝ, Measurable g → (∃ M : ℝ, ∀ u, |g u| ≤ M) →
    F (∫ u, g u) ≤ ∫ u, F (g u)) : F 1 ≤ (F 0 + F 2) / 2 := by
  have hF := Real.convexOn_of_jensen_bounded_measurable F h
  have he := hF.2 (mem_univ (0 : ℝ)) (mem_univ (2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num [smul_eq_mul] at he
  linarith
