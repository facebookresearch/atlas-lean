/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A mean value theorem for mixed second differences

For `f : ℝ → ℝ → ℝ` on a rectangle `[a, b] × [c, d]` with `a < b` and `c < d`, the mixed second
difference `f b d - f b c - (f a d - f a c)` equals `(b - a) (d - c) f_xy (x₀, y₀)` for some
interior point, where `f_xy` is a derivative in `y` of the partial derivative `∂f/∂x`. This needs
continuity of the edge difference `x ↦ f x d - f x c` on `[a, b]`, continuity of
`y ↦ ∂f/∂x (x, y)` on `[c, d]` for each interior `x`, the interior derivative conditions for both,
and the compatibility of the edge-difference derivative with the difference of the partial
derivatives at the edges. Apply the mean value theorem to `x ↦ f x d - f x c` and then to
`y ↦ ∂f/∂x (x₀, y)`.

## Main results

* `exists_sub_sub_sub_eq_mul_mul_deriv`
-/

@[expose] public section

open Set

private theorem rectangular_mvt_aux
    {a b c d : ℝ} (hab : a < b) (_hcd : c < d)
    (f : ℝ → ℝ → ℝ)
    (hg_cont : ContinuousOn (fun x => f x d - f x c) (Icc a b))
    (g' : ℝ → ℝ)
    (hg'_deriv : ∀ x ∈ Ioo a b, HasDerivAt (fun x => f x d - f x c) (g' x) x) :
    ∃ x₀ ∈ Ioo a b, f b d - f b c - (f a d - f a c) = (b - a) * g' x₀ := by
  have hmvt := exists_hasDerivAt_eq_slope (fun x => f x d - f x c) g' hab hg_cont hg'_deriv
  obtain ⟨x₀, hx₀, heq⟩ := hmvt
  exact ⟨x₀, hx₀, by field_simp [ne_of_gt (sub_pos.mpr hab)] at heq ⊢; linarith⟩

/-- With `a < b` and `c < d`, continuity of the edge difference `x ↦ f x d - f x c` on `[a, b]`,
continuity of `y ↦ ∂f/∂x (x, y)` on `[c, d]` for each `x ∈ (a, b)`, interior differentiability
of both maps, and the edge-difference compatibility `g' x = ∂f/∂x (x, d) - ∂f/∂x (x, c)`,
`f b d - f b c - (f a d - f a c) = (b - a) * (d - c) * fxy x₀ y₀` for some `x₀ ∈ (a, b)` and
`y₀ ∈ (c, d)`. -/
theorem exists_sub_sub_sub_eq_mul_mul_deriv
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (f : ℝ → ℝ → ℝ)
    (hg_cont : ContinuousOn (fun x => f x d - f x c) (Icc a b))
    (g' : ℝ → ℝ)
    (hg'_deriv : ∀ x ∈ Ioo a b, HasDerivAt (fun x => f x d - f x c) (g' x) x)
    (fxy : ℝ → ℝ → ℝ)
    (h_cont : ∀ x ∈ Ioo a b, ContinuousOn (fun y => deriv (fun t => f t y) x) (Icc c d))
    (h_deriv : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d,
      HasDerivAt (fun y => deriv (fun t => f t y) x) (fxy x y) y)
    (hg'_eq : ∀ x ∈ Ioo a b,
      g' x = deriv (fun t => f t d) x - deriv (fun t => f t c) x) :
    ∃ x₀ ∈ Ioo a b, ∃ y₀ ∈ Ioo c d,
      f b d - f b c - (f a d - f a c) = (b - a) * (d - c) * fxy x₀ y₀ := by
  obtain ⟨x₀, hx₀, heq1⟩ := rectangular_mvt_aux hab hcd f hg_cont g' hg'_deriv
  have hmvt2 := exists_hasDerivAt_eq_slope
    (fun y => deriv (fun t => f t y) x₀) (fxy x₀) hcd (h_cont x₀ hx₀) (h_deriv x₀ hx₀)
  obtain ⟨y₀, hy₀, heq2⟩ := hmvt2
  refine ⟨x₀, hx₀, y₀, hy₀, ?_⟩
  rw [heq1, hg'_eq x₀ hx₀]
  have hdc : d - c ≠ 0 := ne_of_gt (sub_pos.mpr hcd)
  have : deriv (fun t => f t d) x₀ - deriv (fun t => f t c) x₀ = (d - c) * fxy x₀ y₀ := by
    field_simp at heq2; linarith
  rw [this]; ring
