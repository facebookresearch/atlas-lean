/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.BabuskaBrezzi
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for the Babuška–Brezzi theorem

The model problem lives on `V = ℝ²` with multiplier space `Q = ℝ`: the form `a` is the inner
product and the constraint is `b v q = v 0 * q`, so the constraint kernel is the nonzero line
spanned by `(0, 1)`. The tests derive well-posedness from the inf–sup conditions, apply the
a priori estimates with explicit constants, and use necessity to show that the problem is ill
posed when `a` vanishes on the kernel or when the constraint form is zero.
-/

namespace MathlibExtTest.Analysis.BabuskaBrezzi

open MathlibExt.Analysis.InnerProductSpace.BabuskaBrezzi
open MathlibExt.Analysis.InnerProductSpace.BanachNecasBabuska

section General

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- The inner product satisfies the kernel inf–sup bound with constant `1` for any
constraint form. -/
theorem kernelForm_innerSL_bound (b : V →L[ℝ] Q →L[ℝ] ℝ) (v : LinearMap.ker b.toLinearMap) :
    1 * ‖v‖ ≤ ‖kernelForm (innerSL ℝ) b v‖ := by
  rw [one_mul]
  rcases eq_or_lt_of_le (norm_nonneg v) with h0 | hpos
  · linarith [norm_nonneg (kernelForm (innerSL ℝ) b v)]
  · have h : ‖v‖ * ‖v‖ ≤ ‖kernelForm (innerSL ℝ) b v‖ * ‖v‖ := by
      calc ‖v‖ * ‖v‖ = ‖(v : V)‖ ^ 2 := (sq ‖(v : V)‖).symm
        _ = kernelForm (innerSL ℝ) b v v := by
          rw [kernelForm_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq]
        _ ≤ ‖kernelForm (innerSL ℝ) b v v‖ := Real.le_norm_self _
        _ ≤ ‖kernelForm (innerSL ℝ) b v‖ * ‖v‖ := (kernelForm (innerSL ℝ) b v).le_opNorm v
    exact le_of_mul_le_mul_right h hpos

/-- The inner product is right nondegenerate on every constraint kernel. -/
theorem kernelForm_innerSL_nondegenerate (b : V →L[ℝ] Q →L[ℝ] ℝ) :
    IsNondegenerate (kernelForm (innerSL ℝ) b) := by
  intro y hy
  have h := hy y
  rw [kernelForm_apply, innerSL_apply_apply] at h
  exact Subtype.ext (inner_self_eq_zero.mp h)

end General

/-- The constraint form `b v q = v 0 * q` on `ℝ² × ℝ`. -/
noncomputable def firstCoord : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).comp (EuclideanSpace.proj 0)

theorem firstCoord_apply (v : EuclideanSpace ℝ (Fin 2)) (q : ℝ) : firstCoord v q = v 0 * q := by
  simp [firstCoord]

/-- The flipped constraint form satisfies the inf–sup bound with constant `1`, tested
against the unit vector `(1, 0)`. -/
theorem firstCoord_flip_bound (p : ℝ) : 1 * ‖p‖ ≤ ‖firstCoord.flip p‖ := by
  have h := (firstCoord.flip p).le_opNorm (EuclideanSpace.single 0 1)
  simpa [firstCoord_apply] using h

/-- Sufficiency: the model saddle-point problem is well posed. -/
example : ∀ (f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (g : ℝ →L[ℝ] ℝ),
    ∃! z : EuclideanSpace ℝ (Fin 2) × ℝ, IsSolution (innerSL ℝ) firstCoord f g z.1 z.2 :=
  (wellPosed_iff_and_estimates (innerSL ℝ) firstCoord).1.mpr
    ⟨⟨1, one_pos, kernelForm_innerSL_bound _⟩, kernelForm_innerSL_nondegenerate _,
      ⟨1, one_pos, firstCoord_flip_bound⟩⟩

/-- The a priori estimates with `α = β = 1` and `‖a‖ ≤ 1`. -/
example (f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (g : ℝ →L[ℝ] ℝ) :
    ∃ u p, IsSolution (innerSL ℝ) firstCoord f g u p ∧
      ‖u‖ ≤ ‖f‖ + 2 * ‖g‖ ∧ ‖p‖ ≤ 2 * ‖f‖ + 2 * ‖g‖ := by
  obtain ⟨u, p, hs, hu, hp⟩ := (wellPosed_iff_and_estimates (innerSL ℝ) firstCoord).2 1 1
    one_pos one_pos (kernelForm_innerSL_bound _) (kernelForm_innerSL_nondegenerate _)
    firstCoord_flip_bound f g
  have ha : ‖(innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] _ →L[ℝ] ℝ)‖ ≤ 1 := norm_innerSL_le ℝ
  have ha0 := norm_nonneg (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] _ →L[ℝ] ℝ)
  simp only [inv_one, div_one, one_mul, one_pow] at hu hp
  have h2 : ‖(innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] _ →L[ℝ] ℝ)‖ *
      (1 + ‖(innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] _ →L[ℝ] ℝ)‖) ≤ 2 := by
    nlinarith
  refine ⟨u, p, hs, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right ha (norm_nonneg g)]
  · nlinarith [mul_le_mul_of_nonneg_right ha (norm_nonneg f),
      mul_le_mul_of_nonneg_right h2 (norm_nonneg g)]

/-- Necessity of the kernel inf–sup bound: with `a = 0` the problem is ill posed, since `a`
vanishes on the kernel vector `(0, 1)`. -/
example : ¬ ∀ (f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (g : ℝ →L[ℝ] ℝ),
    ∃! z : EuclideanSpace ℝ (Fin 2) × ℝ, IsSolution 0 firstCoord f g z.1 z.2 := by
  intro h
  obtain ⟨⟨α, hα, ha⟩, -, -⟩ := (wellPosed_iff_and_estimates _ _).1.mp h
  have hmem : (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) ∈
      LinearMap.ker firstCoord.toLinearMap := by
    refine LinearMap.mem_ker.mpr ?_
    ext
    simp [firstCoord_apply]
  have h0 := ha ⟨_, hmem⟩
  have hk : kernelForm 0 firstCoord ⟨_, hmem⟩ = 0 := by
    ext
    simp
  have hn : ‖(⟨_, hmem⟩ : LinearMap.ker firstCoord.toLinearMap)‖ = 1 := by
    change ‖(EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))‖ = 1
    simp
  rw [hk, norm_zero, hn, mul_one] at h0
  linarith

/-- Necessity of the inf–sup bound for the flipped form: with `b = 0` the problem is ill
posed even though `a` is the inner product. -/
example : ¬ ∀ (f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (g : ℝ →L[ℝ] ℝ),
    ∃! z : EuclideanSpace ℝ (Fin 2) × ℝ, IsSolution (innerSL ℝ) 0 f g z.1 z.2 := by
  intro h
  obtain ⟨-, -, β, hβ, hb⟩ := (wellPosed_iff_and_estimates _ _).1.mp h
  have hz : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ →L[ℝ] ℝ).flip 1 = 0 := by
    ext
    simp
  have h1 := hb 1
  rw [hz, norm_zero, norm_one, mul_one] at h1
  linarith

end MathlibExtTest.Analysis.BabuskaBrezzi
