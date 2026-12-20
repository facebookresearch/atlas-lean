/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.StatisticalMechanics.KahaneGaussianInterpolation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Swapping the variances of two independent coordinates

For the difference of squares, both diagonal entries contribute to the derivative of the
interpolated expectation, which equals `-2`; the off-diagonal entries agree throughout the
interpolation.
-/

open MeasureTheory ProbabilityTheory WithLp Filter Set

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def q (x : Plane) := x 0 ^ 2 - x 1 ^ 2
private def qPartial (i : Fin 2) (x : Plane) := (if i = 0 then 2 else -2) * x i
private def curvature (i j : Fin 2) (_ : Plane) : ℝ :=
  if i = j then (if i = 0 then 2 else -2) else 0

private lemma growth (u : Plane → ℝ)
    (h : ∀ x, |u x| ≤ 2 * (1 + (x 0 ^ 2 + x 1 ^ 2))) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun x => |u x| * Real.exp (-a * ∑ j, x j ^ 2)) (cocompact _) (nhds 0) := by
  have ht : Tendsto (fun x : Plane => ∑ j, x j ^ 2) (cocompact _) atTop := by
    have hn := tendsto_norm_cocompact_atTop (E := Plane)
    simpa only [← sq, EuclideanSpace.real_norm_sq_eq] using hn.atTop_mul_atTop₀ hn
  have hb : Tendsto (fun r : ℝ => 2 * (1 + r) * Real.exp (-a * r)) atTop (nhds 0) := by
    simpa [mul_add, add_mul, mul_assoc] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a ha).add
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha)).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hb.comp ht)
    (fun _ => by positivity) fun x => ?_
  simp only [Function.comp_apply, Fin.sum_univ_two]
  exact mul_le_mul_of_nonneg_right (h x) (Real.exp_pos _).le

private def S := Matrix.diagonal (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 2)
private def T := Matrix.diagonal (fun i : Fin 2 => if i = 0 then (2 : ℝ) else 1)

private def expectation (t : ℝ) :=
  ∫ x, q x ∂multivariateGaussian 0 (t • S + (1 - t) • T)

example :
    ContinuousOn expectation (Icc 0 1) ∧ DifferentiableOn ℝ expectation (Ioo 0 1) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, deriv expectation t = -2) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, deriv expectation t ≤ 0) ∧
    (∫ x, q x ∂multivariateGaussian 0 S) ≤ ∫ x, q x ∂multivariateGaussian 0 T := by
  have hs : S.PosSemidef := Matrix.PosSemidef.diagonal (by intro i; simp; split <;> norm_num)
  have ht : T.PosSemidef := Matrix.PosSemidef.diagonal (by intro i; simp; split <;> norm_num)
  have hq : ContDiff ℝ 2 q := by
    have h (i : Fin 2) : ContDiff ℝ 2 (fun x : Plane => x i) :=
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff
    exact ((h 0).pow 2).sub ((h 1).pow 2)
  have h := kahane_gaussian_interpolation 2 (by decide) S T hs ht q hq qPartial
    (by
      intro i x t
      fin_cases i
      · simpa [q, qPartial] using ((hasDerivAt_id' t).pow 2).sub_const (x 1 ^ 2)
      · simpa [q, qPartial] using ((hasDerivAt_id' t).pow 2).const_sub (x 0 ^ 2))
    curvature (by
      intro i j x t
      by_cases hij : i = j
      · subst j
        simpa [qPartial, curvature] using
          (hasDerivAt_id' t).const_mul (if i = 0 then (2 : ℝ) else -2)
      · simp [qPartial, curvature, hij, Ne.symm hij, hasDerivAt_const])
    (growth q (by
      intro x
      rw [abs_le]
      unfold q
      constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]))
    (fun i => growth _ (by
      intro x
      rw [abs_le]
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> norm_num [qPartial] <;> constructor <;>
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 - 1),
          sq_nonneg (x 0 + 1), sq_nonneg (x 1 - 1), sq_nonneg (x 1 + 1)]))
    (fun i j => growth _ (by
      intro x
      unfold curvature
      split_ifs <;> norm_num <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]))
  obtain ⟨hc, hd, he, hcompare⟩ := h
  have hsign := hcompare {(0, 0)} {(1, 1)} (by simp)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [S, T])
    (by rintro i j hij; simp at hij; obtain ⟨rfl, rfl⟩ := hij; norm_num [S, T])
    (by rintro i j x hij; simp at hij; obtain ⟨rfl, rfl⟩ := hij; norm_num [curvature])
    (by rintro i j hij; simp at hij; obtain ⟨rfl, rfl⟩ := hij; norm_num [S, T])
    (by rintro i j x hij; simp at hij; obtain ⟨rfl, rfl⟩ := hij; norm_num [curvature])
  refine ⟨hc, hd, ?_, hsign⟩
  intro t ht'
  unfold expectation
  rw [he t ht']
  norm_num [Fin.sum_univ_two, S, T, Matrix.diagonal_apply, curvature]
