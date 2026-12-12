/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.CoordinateGradientBounds
import Mathlib.Analysis.Calculus.LineDeriv.Basic

open Metric Set CoordinateGradientBounds

local notation "P" => EuclideanSpace ℝ (Fin 2)
local notation "disk" => (ball (0 : P) 1)
local notation "e" => (fun i : Fin 2 => EuclideanSpace.single i (1 : ℝ))
private abbrev ones : P := WithLp.toLp 2 (fun _ => (1 : ℝ))

private theorem norm_ones : ‖ones‖ = Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq]; norm_num [ones, Fin.sum_univ_two]

-- The actual coordinate partial derivatives on the open unit disk, together with `|f 0| ≤ 1`, give
-- both bounds in the exercise.
example {f : P → ℝ} (hd : DifferentiableOn ℝ f disk) (h₀ : |f 0| ≤ 1)
    (hp : ∀ x ∈ disk, ∀ i, |lineDeriv ℝ f x (e i)| ≤ 1) (x : P) (hx : x ∈ disk) :
    ‖fderiv ℝ f x‖ ≤ Real.sqrt 2 ∧ |f x| ≤ 1 + Real.sqrt 2 := by
  have D (z) (hz : z ∈ disk) := hd.differentiableAt (isOpen_ball.mem_nhds hz)
  have H (z) (hz : z ∈ disk) (i : Fin 2) : |fderiv ℝ f z (e i)| ≤ ones i := by
    rw [← (D z hz).lineDeriv_eq_fderiv]; exact hp z hz i
  have hw (i : Fin 2) : 0 ≤ ones i := zero_le_one
  rw [← norm_ones]
  refine ⟨(greatest_dual_norm hw).2 ⟨_, H x hx, rfl⟩, ?_⟩
  simpa only [one_mul] using (value_isLUB hw (R := 1) (c := 1) zero_lt_one zero_le_one).1
    ⟨f, h₀, D, H, x, hx, rfl⟩

-- No smaller value bound works throughout the disk, even though the ball is open.
example {C : ℝ} (hC : C < 1 + Real.sqrt 2) : ∃ f : P → ℝ, |f 0| ≤ 1 ∧
    (∀ z ∈ disk, DifferentiableAt ℝ f z) ∧ (∀ z ∈ disk, ∀ i, |fderiv ℝ f z (e i)| ≤ 1) ∧
    ∃ x ∈ disk, C < |f x| := by
  by_contra! h
  apply hC.not_ge
  rw [← norm_ones, ← one_mul ‖ones‖]
  apply (value_isLUB (w := ones) (fun _ => zero_le_one) zero_lt_one zero_le_one).2
  rintro _ ⟨f, h₀, hd, hp, x, hx, rfl⟩; exact h f h₀ hd hp x hx

-- The anisotropic 3–4 bound really is attained by a functional of norm five.
example : ∃ L : P →L[ℝ] ℝ, |L (e 0)| ≤ 3 ∧ |L (e 1)| ≤ 4 ∧ ‖L‖ = 5 := by
  let w : P := WithLp.toLp 2 ![3, 4]
  have hw (i : Fin 2) : 0 ≤ w i := by fin_cases i <;> norm_num [w]
  obtain ⟨L, h, hn⟩ := (greatest_dual_norm hw).1
  refine ⟨L, h 0, h 1, ?_⟩
  rw [hn, EuclideanSpace.norm_eq]; norm_num [w, Fin.sum_univ_two]
  rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]

-- For a function differentiable at every point of a convex set, zero coordinate derivative bounds
-- force it to be constant there.
example (f : P → ℝ) (hd : Differentiable ℝ f) (hp : ∀ x i, fderiv ℝ f x (e i) = 0)
    (x y : P) : f x = f y := by
  have H := increment_le (w := (0 : P)) (fun _ => le_rfl) convex_univ (fun z _ => hd z)
    (fun z _ i => by simp [hp]) (mem_univ x) (mem_univ y)
  simpa [sub_eq_zero, eq_comm] using H
