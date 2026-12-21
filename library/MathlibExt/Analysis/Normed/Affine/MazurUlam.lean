/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Surjective similarities of real normed spaces are affine

Mathlib's Mazur–Ulam theorem (`IsometryEquiv.toRealLinearIsometryEquiv`) says that a surjective
isometry between real normed spaces is affine. This file proves the same for a surjective map that
multiplies every distance by one positive factor: rescaled by that factor, it is a surjective
isometry.

## Main results

* `exists_linearIsometryEquiv_of_dist_eq_mul`: if `g : E → F` is surjective and
  `dist (g x) (g y) = s * dist x y` with `s > 0`, then `g x = g 0 + s • φ x` for a linear isometry
  equivalence `φ : E ≃ₗᵢ[ℝ] F`.

## References

* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Mazur–Ulam for similarities.** Let `E` and `F` be real normed spaces and `g : E → F` a
surjective map with `dist (g x) (g y) = scale * dist x y` for all `x`, `y`, where `scale > 0`. Then
there is a linear isometry equivalence `φ : E ≃ₗᵢ[ℝ] F` with `g x = g 0 + scale • φ x` for all
`x`. -/
theorem exists_linearIsometryEquiv_of_dist_eq_mul (g : E → F) (hg : Function.Surjective g)
    (scale : ℝ) (hscale : 0 < scale) (hdist : ∀ x y, dist (g x) (g y) = scale * dist x y) :
    ∃ φ : E ≃ₗᵢ[ℝ] F, ∀ x, g x = g 0 + scale • φ x := by
  let normalized : E → F := fun x => (1 / scale) • g x
  have hnormalized : Function.Bijective normalized := by
    constructor
    · intro x y hxy
      have hg : g x = g y := by
        have h := congrArg (fun z : F => scale • z) hxy
        simpa [normalized, smul_smul, hscale.ne'] using h
      have h := hdist x y
      rw [hg, dist_self] at h
      exact dist_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hscale.ne')
    · intro y
      obtain ⟨x, hx⟩ := hg (scale • y)
      refine ⟨x, ?_⟩
      simp [normalized, hx, smul_smul, hscale.ne']
  have hisometry : Isometry normalized := by
    apply Isometry.of_dist_eq
    intro x y
    change dist ((1 / scale) • g x) ((1 / scale) • g y) = dist x y
    rw [dist_smul₀, hdist]
    simp [Real.norm_eq_abs, abs_of_pos hscale, hscale.ne']
  let normalizedEquiv : E ≃ᵢ F := {
    toEquiv := Equiv.ofBijective normalized hnormalized
    isometry_toFun := hisometry }
  refine ⟨normalizedEquiv.toRealLinearIsometryEquiv, ?_⟩
  intro x
  rw [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  change g x = g 0 + scale • ((1 / scale) • g x - (1 / scale) • g 0)
  simp only [smul_sub, smul_smul, mul_one_div_cancel hscale.ne', one_smul]
  abel
