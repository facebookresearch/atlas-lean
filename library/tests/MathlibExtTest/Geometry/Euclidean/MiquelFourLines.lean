/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Euclidean.MiquelFourLines
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Miquel point of a concrete complete quadrilateral

The lines are `y = 0`, `x = 0`, `x + y = 1`, and `y = 2x + 2`. Their Miquel point
is `(3/5, 6/5)`, as certified from the equations of all four circumcircles.
-/

open EuclideanGeometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private noncomputable def planeLine (a b u v : ℝ) : AffineSubspace ℝ Plane :=
  AffineSubspace.mk' (pt a b) (ℝ ∙ pt u v)

private theorem mem_planeLine {a b u v x y k : ℝ}
    (hx : x - a = k * u) (hy : y - b = k * v) : pt x y ∈ planeLine a b u v := by
  rw [planeLine, AffineSubspace.mem_mk']
  refine Submodule.mem_span_singleton.mpr ⟨k, ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i
  · change k * u = x - a
    exact hx.symm
  · change k * v = y - b
    exact hy.symm

private theorem planeLine_ne {a b u v c d s t : ℝ} (h : u * t ≠ v * s) :
    planeLine a b u v ≠ planeLine c d s t := by
  intro heq
  have hh := congrArg AffineSubspace.direction heq
  simp only [planeLine, AffineSubspace.direction_mk'] at hh
  have hp : pt u v ∈ ℝ ∙ pt s t := hh ▸ Submodule.mem_span_singleton_self (pt u v)
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hp
  have hx := congrArg (fun p : Plane ↦ p (0 : Fin 2)) hk
  have hy := congrArg (fun p : Plane ↦ p (1 : Fin 2)) hk
  change k * s = u at hx
  change k * t = v at hy
  exact h (by rw [← hx, ← hy]; ring)

private noncomputable def lines : Fin 4 → AffineSubspace ℝ Plane :=
  ![planeLine 0 0 1 0, planeLine 0 0 0 1, planeLine 1 0 (-1) 1, planeLine (-1) 0 1 2]

private theorem lines_injective : Function.Injective lines := by
  have h01 : lines 0 ≠ lines 1 := planeLine_ne (by norm_num)
  have h02 : lines 0 ≠ lines 2 := planeLine_ne (by norm_num)
  have h03 : lines 0 ≠ lines 3 := planeLine_ne (by norm_num)
  have h12 : lines 1 ≠ lines 2 := planeLine_ne (by norm_num)
  have h13 : lines 1 ≠ lines 3 := planeLine_ne (by norm_num)
  have h23 : lines 2 ≠ lines 3 := planeLine_ne (by norm_num)
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact False.elim (h01 h)
    | exact False.elim (h02 h)
    | exact False.elim (h03 h)
    | exact False.elim (h12 h)
    | exact False.elim (h13 h)
    | exact False.elim (h23 h)
    | exact False.elim (h01 h.symm)
    | exact False.elim (h02 h.symm)
    | exact False.elim (h03 h.symm)
    | exact False.elim (h12 h.symm)
    | exact False.elim (h13 h.symm)
    | exact False.elim (h23 h.symm)

private theorem planeLine_dim (a b u v : ℝ) (h : u ≠ 0 ∨ v ≠ 0) :
    Module.finrank ℝ (planeLine a b u v).direction = 1 := by
  rw [planeLine, AffineSubspace.direction_mk', finrank_span_singleton]
  intro hz
  rcases h with hu | hv
  · exact hu (congrArg (fun p : Plane ↦ p (0 : Fin 2)) hz)
  · exact hv (congrArg (fun p : Plane ↦ p (1 : Fin 2)) hz)

private noncomputable def points : Fin 6 → Plane :=
  ![pt 0 0, pt 1 0, pt 0 1, pt (-(1 / 3)) (4 / 3), pt 0 2, pt (-1) 0]

private theorem points_injective : Function.Injective points := by
  intro i j h
  have hx := congrArg (fun p : Plane ↦ p (0 : Fin 2)) h
  have hy := congrArg (fun p : Plane ↦ p (1 : Fin 2)) h
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals norm_num [points, pt] at hx
  all_goals norm_num [points, pt] at hy

private noncomputable def quad : MiquelFourLines where
  p12 := points 0
  p13 := points 1
  p23 := points 2
  p34 := points 3
  p24 := points 4
  p14 := points 5
  lines := lines
  lineDim := by
    intro i
    fin_cases i
    · exact planeLine_dim _ _ _ _ (by norm_num)
    · exact planeLine_dim _ _ _ _ (by norm_num)
    · exact planeLine_dim _ _ _ _ (by norm_num)
    · exact planeLine_dim _ _ _ _ (by norm_num)
  lineDistinct := lines_injective
  pointDistinct := by simpa [points] using points_injective
  onFirst := ⟨mem_planeLine (k := 0) (by norm_num) (by norm_num),
    mem_planeLine (k := 1) (by norm_num) (by norm_num),
    mem_planeLine (k := -1) (by norm_num) (by norm_num)⟩
  onSecond := ⟨mem_planeLine (k := 0) (by norm_num) (by norm_num),
    mem_planeLine (k := 1) (by norm_num) (by norm_num),
    mem_planeLine (k := 2) (by norm_num) (by norm_num)⟩
  onThird := ⟨mem_planeLine (k := 0) (by norm_num) (by norm_num),
    mem_planeLine (k := 1) (by norm_num) (by norm_num),
    mem_planeLine (k := 4 / 3) (by norm_num) (by norm_num)⟩
  onFourth := ⟨mem_planeLine (k := 2 / 3) (by norm_num) (by norm_num),
    mem_planeLine (k := 1) (by norm_num) (by norm_num),
    mem_planeLine (k := 0) (by norm_num) (by norm_num)⟩

private theorem sphere_eq_of_three {S T : Sphere Plane} {a b c : Plane}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hS : a ∈ S ∧ b ∈ S ∧ c ∈ S) (hT : a ∈ T ∧ b ∈ T ∧ c ∈ T) : S = T := by
  by_contra h
  have hdim : Module.finrank ℝ Plane = 2 := by simp
  exact (eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two hdim h hab
    hS.1 hS.2.1 hS.2.2 hT.1 hT.2.1 hT.2.2).elim hac.symm hbc.symm

private noncomputable def testCircle (a b r : ℝ) : Sphere Plane := ⟨pt a b, Real.sqrt r⟩

private theorem dist_sq_pt (x y a b : ℝ) :
    dist (pt x y) (pt a b) ^ 2 = (x - a) ^ 2 + (y - b) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [pt, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private theorem mem_testCircle {x y a b r : ℝ} (hr : 0 ≤ r)
    (h : (x - a) ^ 2 + (y - b) ^ 2 = r) : pt x y ∈ testCircle a b r := by
  change dist (pt x y) (pt a b) = Real.sqrt r
  exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp (by rw [dist_sq_pt, Real.sq_sqrt hr, h])

private theorem numeric_point_mem : pt (3 / 5) (6 / 5) ∈ quad.circle123 ∧
    pt (3 / 5) (6 / 5) ∈ quad.circle124 ∧ pt (3 / 5) (6 / 5) ∈ quad.circle134 ∧
      pt (3 / 5) (6 / 5) ∈ quad.circle234 := by
  have ne (i j : Fin 6) (h : i ≠ j) : points i ≠ points j := fun he ↦ h (points_injective he)
  have h1 : quad.circle123 = testCircle (1 / 2) (1 / 2) (1 / 2) :=
    sphere_eq_of_three (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 1 2 (by decide))
      quad.mem_circle123 ⟨mem_testCircle (by norm_num) (by norm_num),
        mem_testCircle (by norm_num) (by norm_num), mem_testCircle (by norm_num) (by norm_num)⟩
  have h2 : quad.circle124 = testCircle (-(1 / 2)) 1 (5 / 4) :=
    sphere_eq_of_three (ne 0 5 (by decide)) (ne 0 4 (by decide)) (ne 5 4 (by decide))
      quad.mem_circle124 ⟨mem_testCircle (by norm_num) (by norm_num),
        mem_testCircle (by norm_num) (by norm_num), mem_testCircle (by norm_num) (by norm_num)⟩
  have h3 : quad.circle134 = testCircle 0 (1 / 3) (10 / 9) :=
    sphere_eq_of_three (ne 1 5 (by decide)) (ne 1 3 (by decide)) (ne 5 3 (by decide))
      quad.mem_circle134 ⟨mem_testCircle (by norm_num) (by norm_num),
        mem_testCircle (by norm_num) (by norm_num), mem_testCircle (by norm_num) (by norm_num)⟩
  have h4 : quad.circle234 = testCircle (1 / 6) (3 / 2) (5 / 18) :=
    sphere_eq_of_three (ne 2 4 (by decide)) (ne 2 3 (by decide)) (ne 4 3 (by decide))
      quad.mem_circle234 ⟨mem_testCircle (by norm_num) (by norm_num),
        mem_testCircle (by norm_num) (by norm_num), mem_testCircle (by norm_num) (by norm_num)⟩
  rw [h1, h2, h3, h4]
  exact ⟨mem_testCircle (by norm_num) (by norm_num), mem_testCircle (by norm_num) (by norm_num),
    mem_testCircle (by norm_num) (by norm_num), mem_testCircle (by norm_num) (by norm_num)⟩

example (p : Plane) (hp : p ∈ quad.circle123 ∧ p ∈ quad.circle124 ∧
    p ∈ quad.circle134 ∧ p ∈ quad.circle234) : p = pt (3 / 5) (6 / 5) := by
  obtain ⟨m, _, h⟩ := quad.existsUnique_miquelPoint
  exact (h p hp).trans (h _ numeric_point_mem).symm
