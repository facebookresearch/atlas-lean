/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import MathlibExt.Analysis.ODE.FlatConnection

/-!
# Tests for local parallel sections of a flat connection
-/

open Set Metric
open scoped ContDiff

namespace MathlibExtTest.Analysis.ODE.FlatConnection

-- Over a one-dimensional base every connection is flat, and parallel sections solve a linear
-- ordinary differential equation.
example {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {Ω : ℝ → ℝ →L[ℝ] W →L[ℝ] W} (hΩ : ContDiff ℝ ∞ Ω) (t₀ : ℝ) (w₀ : W) :
    ∃ ρ > 0, ∃ g : ℝ → W, g t₀ = w₀ ∧ ∀ t ∈ ball t₀ ρ, HasDerivAt g (-Ω t 1 (g t)) t := by
  obtain ⟨ρ, hρ, -, h⟩ := FlatConnection.exists_ball_parallel_section (n := ⊤) le_top isOpen_univ
    hΩ.contDiffOn (fun y _ u v ↦ by
      have hu : ∀ L : ℝ →L[ℝ] W →L[ℝ] W, ∀ s : ℝ, L s = s • L 1 := fun L s ↦ by
        rw [← map_smul, smul_eq_mul, mul_one]
      have hD : ∀ s : ℝ, fderiv ℝ Ω y s = s • fderiv ℝ Ω y 1 := fun s ↦ by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [hD u, hD v, hu (Ω y) u, hu (Ω y) v, smul_apply, smul_apply, hu _ u, hu _ v]
      refine ContinuousLinearMap.ext fun w ↦ ?_
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, map_smul,
        zero_apply]
      module) (mem_univ t₀)
  obtain ⟨g, hg, hgs, hg'⟩ := h w₀
  refine ⟨ρ, hρ, g, hg, fun t ht ↦ ?_⟩
  have h1 := ((hgs.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  rwa [← fderiv_apply_one_eq_deriv, hg' t ht] at h1

-- The connection form `Df` of a smooth function has a nowhere zero parallel section.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (z₀ : E) :
    ∃ ρ > 0, ∃ g : E → ℝ, ∀ y ∈ ball z₀ ρ,
      g y ≠ 0 ∧ ∀ u, fderiv ℝ g y u = -(fderiv ℝ f y u * g y) := by
  obtain ⟨ρ, hρ, -, G, K, -, -, hKG, hG, -⟩ := FlatConnection.exists_ball_parallel_frame
    (ContinuousLinearMap.mul ℝ ℝ) mul_assoc (mul_one 1) (n := ⊤) le_top isOpen_univ
    (hf.fderiv_right (m := ∞) (by simp)).contDiffOn (fun y _ u v ↦ by
      have h := (hf.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
      simp [h.eq u v, mul_comm]) (mem_univ z₀)
  exact ⟨ρ, hρ, G, fun y hy ↦ ⟨fun h ↦ by simpa [h] using hKG y hy, hG y hy⟩⟩

-- The curvature hypothesis cannot be dropped: `x dy` on the plane is not flat, and no parallel
-- section around the origin has the value `1` there.
example {ρ : ℝ} (hρ : 0 < ρ) :
    ¬∃ g : ℝ × ℝ → ℝ, g 0 = 1 ∧ DifferentiableOn ℝ g (ball 0 ρ) ∧
      ∀ y ∈ ball (0 : ℝ × ℝ) ρ, ∀ u, fderiv ℝ g y u = -(y.1 * u.2 * g y) := by
  rintro ⟨g, h0, hd, hg⟩
  have hd' : ∀ y ∈ ball (0 : ℝ × ℝ) ρ, HasFDerivAt g (fderiv ℝ g y) y := fun y hy ↦
    (hd.differentiableAt (isOpen_ball.mem_nhds hy)).hasFDerivAt
  have hmem : ∀ a ∈ ball (0 : ℝ) ρ, ∀ b ∈ ball (0 : ℝ) ρ, (a, b) ∈ ball (0 : ℝ × ℝ) ρ :=
    fun a ha b hb ↦ by
      rw [← Prod.mk_zero_zero, ← ball_prod_same]
      exact ⟨ha, hb⟩
  have h00 : (0 : ℝ) ∈ ball (0 : ℝ) ρ := mem_ball_self hρ
  have hconst : ∀ f : ℝ → ℝ, (∀ s ∈ ball (0 : ℝ) ρ, HasDerivAt f 0 s) →
      ∀ s ∈ ball (0 : ℝ) ρ, f s = f 0 := fun f hf s hs ↦
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 ρ).isPreconnected
      (fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt) (fun t ht ↦ (hf t ht).deriv)
      hs h00
  have h1 : ∀ a ∈ ball (0 : ℝ) ρ, ∀ b ∈ ball (0 : ℝ) ρ, g (a, b) = 1 := by
    intro a ha b hb
    rw [hconst (fun s ↦ g (s, b)) (fun s hs ↦ ?_) a ha,
      hconst (fun s ↦ g (0, s)) (fun s hs ↦ ?_) b hb]
    · exact h0
    · exact ((hd' _ (hmem 0 h00 s hs)).comp_hasDerivAt s
        ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s))).congr_deriv
          (by simp [hg _ (hmem 0 h00 s hs)])
    · exact ((hd' _ (hmem s hs b hb)).comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s b))).congr_deriv
          (by simp [hg _ (hmem s hs b hb)])
  have hρ2 : ρ / 2 ∈ ball (0 : ℝ) ρ := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have h2 : g =ᶠ[nhds (ρ / 2, 0)] fun _ ↦ 1 := by
    filter_upwards [isOpen_ball.mem_nhds (hmem _ hρ2 0 h00)] with y hy
    rw [← Prod.mk_zero_zero, ← ball_prod_same] at hy
    exact h1 _ hy.1 _ hy.2
  have h3 := hg _ (hmem _ hρ2 0 h00) (0, 1)
  rw [h2.fderiv_eq, h1 _ hρ2 0 h00] at h3
  exact hρ.ne' (by simpa using h3)

end MathlibExtTest.Analysis.ODE.FlatConnection
