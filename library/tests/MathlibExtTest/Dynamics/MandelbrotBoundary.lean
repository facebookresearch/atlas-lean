/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Dynamics.MandelbrotBoundary

/-! # Tests for the Hausdorff dimension of the boundary of the Mandelbrot set -/

namespace MathlibExtTest.Dynamics.MandelbrotBoundary

open Function MeasureTheory
open MathlibExt.Dynamics.MandelbrotBoundaryWanted.Dynamics.MandelbrotBoundary
open scoped NNReal

/-- The critical orbit of `z ^ 2 - 1` alternates `0, -1, 0, -1, …`. -/
private theorem neg_one_mem : (-1 : ℂ) ∈ Mandelbrot := by
  have h : ∀ n : ℕ, (Tc (-1))^[n] 0 = if Even n then 0 else -1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', ih]
      by_cases hn : Even n
      · have hodd : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
        simp [hn, hodd, Tc]
      · have hev : Even (n + 1) := by simpa [Nat.even_add_one] using hn
        simp [hn, hev, Tc]
  refine ⟨1, fun n => ?_⟩
  rw [h n]
  split_ifs <;> norm_num

/-- The critical orbit of `z ^ 2 + 2` grows without bound. -/
private theorem two_notMem : (2 : ℂ) ∉ Mandelbrot := by
  have h : ∀ n : ℕ, ∃ x : ℕ, n ≤ x ∧ (Tc 2)^[n] 0 = x := by
    intro n
    induction n with
    | zero => exact ⟨0, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨x, hx, hn⟩ := ih
      refine ⟨x ^ 2 + 2, ?_, by rw [iterate_succ_apply', hn]; simp [Tc]⟩
      have := Nat.le_self_pow two_ne_zero x
      omega
  rintro ⟨R, hR⟩
  obtain ⟨n, hn⟩ := exists_nat_gt R
  obtain ⟨x, hx, hnx⟩ := h n
  have h1 := hR n
  rw [hnx, Complex.norm_natCast] at h1
  have h2 : (n : ℝ) ≤ x := by exact_mod_cast hx
  linarith

-- The set is neither empty nor the whole plane, so its boundary is a genuine object.
example : (frontier Mandelbrot).Nonempty :=
  nonempty_frontier_iff.2 ⟨⟨-1, neg_one_mem⟩, fun h => two_notMem (h ▸ Set.mem_univ _)⟩

-- The Hausdorff measure of the boundary is infinite in every dimension below two, for example in
-- dimension `199 / 100`.
example : μH[(199 / 100 : ℝ≥0)] (frontier Mandelbrot) = ⊤ := by
  refine hausdorffMeasure_of_lt_dimH ?_
  rw [mandelbrot_boundary_dimh]
  have h : (199 / 100 : ℝ≥0) < 2 := by rw [div_lt_iff₀ (by norm_num)]; norm_num
  exact_mod_cast h

-- It vanishes in every dimension above two, for example in dimension `201 / 100`.
example : μH[(201 / 100 : ℝ≥0)] (frontier Mandelbrot) = 0 := by
  refine hausdorffMeasure_of_dimH_lt ?_
  rw [mandelbrot_boundary_dimh]
  have h : (2 : ℝ≥0) < 201 / 100 := by rw [lt_div_iff₀ (by norm_num)]; norm_num
  exact_mod_cast h

-- The boundary is uncountable.
example : ¬ (frontier Mandelbrot).Countable := fun h => by
  have h1 := h.dimH_zero
  rw [mandelbrot_boundary_dimh] at h1
  exact two_ne_zero h1

-- The boundary is not contained in a differentiable curve.
example (γ : ℝ → ℂ) (hγ : Differentiable ℝ γ) : ¬ frontier Mandelbrot ⊆ Set.range γ := fun h => by
  have h1 := (dimH_mono h).trans hγ.dimH_range_le
  rw [mandelbrot_boundary_dimh, Module.finrank_self] at h1
  norm_num at h1

-- The dimension is invariant under the reflection `c ↦ -c`, an isometry of the parameter plane.
example : dimH ((fun c : ℂ => -c) '' frontier Mandelbrot) = 2 := by
  rw [(isometry_neg (G := ℂ)).dimH_image, mandelbrot_boundary_dimh]

end MathlibExtTest.Dynamics.MandelbrotBoundary
