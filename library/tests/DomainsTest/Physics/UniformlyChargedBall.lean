/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.UniformlyChargedBall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Tests for the field and potential of a uniformly charged ball -/

noncomputable section

open MeasureTheory Real WantedExt.Physics

local notation "V" => EuclideanSpace ℝ (Fin 3)

-- A radius-two ball with Q = 32π and unit permittivity.
private def density (y : V) : ℝ := if ‖y‖ ≤ 2 then 3 * (32 * π) / (4 * π * 2 ^ 3) else 0
private def field (x : V) : V :=
  (1 / (4 * π * 1)) • ∫ y, density y • (‖x - y‖ ^ 3)⁻¹ • (x - y)
private def potential (x : V) : ℝ := 1 / (4 * π * 1) * ∫ y, density y / ‖x - y‖
private def point (r : ℝ) : V := EuclideanSpace.single (0 : Fin 3) r

private lemma point_norm (r : ℝ) (hr : 0 ≤ r) : ‖point r‖ = r := by
  simp [point, EuclideanSpace.single, Real.norm_eq_abs, abs_of_nonneg hr]

-- A noncentral interior point sees the linear field and the quadratic potential.
example : field (point 1) = point 1 ∧ potential (point 1) = 11 / 2 := by
  have law := uniformlyChargedBall_field (Q := 32 * π) (R := 2) (ε₀ := 1)
    (by norm_num) (by norm_num)
  have hn := point_norm 1 (by norm_num)
  have hi : ‖point 1‖ ≤ 2 := by rw [hn]; norm_num
  have he : field (point 1) = _ := law.2.1 _ hi
  have hp : potential (point 1) = _ := law.2.2.2.1 _ hi
  rw [he, hp, hn]
  norm_num [pi_ne_zero]
  constructor
  · convert one_smul ℝ (point 1) using 2
    field_simp
    norm_num
  · field_simp
    norm_num

-- The boundary is admitted by both closed inequalities.
example : field (point 2) = point 2 ∧ potential (point 2) = 4 := by
  have law := uniformlyChargedBall_field (Q := 32 * π) (R := 2) (ε₀ := 1)
    (by norm_num) (by norm_num)
  have hn := point_norm 2 (by norm_num)
  have he : field (point 2) = _ := law.2.1 _ hn.le
  have hp : potential (point 2) = _ := law.2.2.2.2.1 _ hn.ge
  rw [he, hp, hn]
  norm_num [pi_ne_zero]
  constructor
  · convert one_smul ℝ (point 2) using 2
    field_simp
    norm_num
  · field_simp
    norm_num

-- At twice the source radius the point-charge law gives E = x/8 and φ = 2.
example : field (point 4) = (1 / 8 : ℝ) • point 4 ∧ potential (point 4) = 2 := by
  have law := uniformlyChargedBall_field (Q := 32 * π) (R := 2) (ε₀ := 1)
    (by norm_num) (by norm_num)
  have hn := point_norm 4 (by norm_num)
  have ho : 2 ≤ ‖point 4‖ := by rw [hn]; norm_num
  have he : field (point 4) = _ := law.2.2.1 _ ho
  have hp : potential (point 4) = _ := law.2.2.2.2.1 _ ho
  rw [he, hp, hn]
  norm_num [pi_ne_zero]
  constructor
  · congr 1
    field_simp
    norm_num
  · field_simp
    norm_num
