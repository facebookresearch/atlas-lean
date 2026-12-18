/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.ContinuousSubharmonic

/-!
# Tests for continuous subharmonic functions in the plane
-/

@[expose] public section

open Complex Metric

namespace MathlibExtTest.Analysis.Complex.ContinuousSubharmonic

-- The real part is harmonic, hence continuous subharmonic, on the plane.
theorem isContinuousSubharmonicOn_re : IsContinuousSubharmonicOn (fun z ↦ z.re) Set.univ :=
  InnerProductSpace.HarmonicOnNhd.isContinuousSubharmonicOn
    (fun z _ ↦ (analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt_re) isOpen_univ

-- `|Re| = max Re (-Re)` is continuous subharmonic: `-Re` is the constant `0` minus the harmonic
-- function `Re`.
example : IsContinuousSubharmonicOn (fun z : ℂ ↦ max z.re (-z.re)) Set.univ :=
  isContinuousSubharmonicOn_re.max (by
    have h : IsContinuousSubharmonicOn ((fun _ ↦ (0 : ℝ)) - fun z : ℂ ↦ z.re) Set.univ :=
      (isContinuousSubharmonicOn_const 0 isOpen_univ).sub_harmonicOnNhd fun z _ ↦
        (analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt_re
    convert h using 1
    funext z
    simp)

-- Restriction to an open subset, and the characterisation by Poisson extension.
example : IsContinuousSubharmonicOn (fun z ↦ z.re) (ball 0 2) :=
  isContinuousSubharmonicOn_re.mono isOpen_ball (Set.subset_univ _)

example : ∀ z ∈ ball (0 : ℂ) 1, z.re ≤ poissonExtension (fun z ↦ z.re) 0 1 z :=
  (isContinuousSubharmonicOn_iff_le_poissonExtension.1 isContinuousSubharmonicOn_re).2.2 0 1
    one_pos (Set.subset_univ _)

-- The sub-mean-value inequality for `Re`, on the unit circle and in coordinates on `ℝ × ℝ`.
example : (0 : ℂ).re ≤ Real.circleAverage (fun z : ℂ ↦ z.re) 0 1 :=
  isContinuousSubharmonicOn_re.le_circleAverage one_pos (Set.subset_univ _)

example (p : ℝ × ℝ) (r : ℝ) (hr : 0 < r) :
    p.1 ≤ (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (p.1 + r * Real.cos θ) :=
  (isContinuousSubharmonicOn_re.upperSemicontinuous_and_le_intervalIntegral_prod).2 p r hr

-- `-‖z‖` is not continuous subharmonic: it would violate the sub-mean-value inequality at `0`.
example : ¬ IsContinuousSubharmonicOn (fun z : ℂ ↦ -‖z‖) Set.univ := by
  intro h
  have h1 := h.le_circleAverage one_pos (Set.subset_univ (closedBall (0 : ℂ) 1))
  have h2 : Real.circleAverage (fun z : ℂ ↦ -‖z‖) 0 1 = -1 := by
    rw [Real.circleAverage_congr_sphere (f₂ := fun _ ↦ (-1 : ℝ)) (fun z hz ↦ by
      have hz' : ‖z‖ = 1 := by simpa using hz
      simp [hz']), Real.circleAverage_const]
  rw [h2] at h1
  norm_num at h1

-- Weak maximum principle: `Re ≤ 1` on the unit circle forces `Re ≤ 1` inside.
example : ∀ z ∈ ball (0 : ℂ) 1, z.re ≤ 1 :=
  isContinuousSubharmonicOn_re.le_on_ball_of_le_on_sphere one_pos (Set.subset_univ _)
    fun ζ hζ ↦ by
      have := Complex.re_le_norm ζ
      simp only [mem_sphere_iff_norm, sub_zero] at hζ
      linarith

-- Strong maximum principle: a constant attains its maximum and is locally constant.
example : ∃ ρ : ℝ, 0 < ρ ∧ ball (0 : ℂ) ρ ⊆ Set.univ ∧ ∀ z ∈ ball (0 : ℂ) ρ, (fun _ ↦ (2 : ℝ)) z =
    (fun _ ↦ (2 : ℝ)) 0 :=
  (isContinuousSubharmonicOn_const 2 isOpen_univ).exists_ball_eq_of_isMaxOn (Set.mem_univ 0)
    fun _ _ ↦ le_rfl

-- Maximum principle on the annulus `1 ≤ ‖z‖ ≤ 2` for `Re`, which is at most `2` on both circles.
example : ∀ z : ℂ, 1 ≤ ‖z - 0‖ → ‖z - 0‖ ≤ 2 → z.re ≤ 2 :=
  isContinuousSubharmonicOn_re.le_of_le_on_annulus_spheres one_pos one_lt_two
    (fun z _ _ ↦ Set.mem_univ z)
    (fun ζ hζ ↦ by
      have := Complex.re_le_norm ζ
      simp only [mem_sphere_iff_norm, sub_zero] at hζ
      linarith)
    (fun ζ hζ ↦ by
      have := Complex.re_le_norm ζ
      simp only [mem_sphere_iff_norm, sub_zero] at hζ
      linarith)

-- Maximum principle with boundary limits for `Re - 1` on the unit disc.
example : ∀ z ∈ ball (0 : ℂ) 1, z.re - 1 ≤ 0 := by
  have h : IsContinuousSubharmonicOn ((fun z : ℂ ↦ z.re) - fun _ ↦ (1 : ℝ)) (ball 0 1) :=
    (isContinuousSubharmonicOn_re.mono isOpen_ball (Set.subset_univ _)).sub_harmonicOnNhd
      (InnerProductSpace.harmonicOnNhd_const 1)
  refine h.le_zero_of_forall_nhdsWithin_sphere fun ζ hζ η hη ↦ ?_
  have hc : ContinuousAt ((fun z : ℂ ↦ z.re) - fun _ ↦ (1 : ℝ)) ζ := by fun_prop
  have hζ' : ζ.re - 1 ≤ 0 := by
    have := Complex.re_le_norm ζ
    simp only [mem_sphere_iff_norm, sub_zero] at hζ
    linarith
  exact (hc.eventually (gt_mem_nhds (by simp only [Pi.sub_apply]; linarith))).filter_mono
    nhdsWithin_le_nhds

end MathlibExtTest.Analysis.Complex.ContinuousSubharmonic
