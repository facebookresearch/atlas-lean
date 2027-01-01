/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.PositiveApproximateIdentityCircle

/-!
# Tests for positive approximate identities on the circle

Box kernels of height `(n + 1) / 2` on `[-1/(n + 1), 1/(n + 1)]` form a positive approximate
identity. The constant kernel `1/(2π)` has integral one over a period but does not concentrate
at `0`, so it is not one.
-/

namespace MathlibExtTest.Analysis.Fourier.PositiveApproximateIdentityCircle

open MeasureTheory Filter Topology Set
open MathlibExt.Analysis.Fourier
open MathlibExt.Analysis.Fourier.ConvolutionTranslateClosureCircleWanted (T)

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

-- The box of height `(n + 1) / 2` on `[-1/(n + 1), 1/(n + 1)]`.
private noncomputable def box (n : ℕ) : ℝ → ℝ :=
  (Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))).indicator fun _ => ((n : ℝ) + 1) / 2

-- The box, read on the circle through the representatives in `(-π, π]`.
private noncomputable def boxKernel (n : ℕ) : T → ℝ :=
  AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (box n)

private theorem boxKernel_coe {n : ℕ} {y : ℝ} (hy : y ∈ Ioc (-Real.pi) Real.pi) :
    boxKernel n y = box n y :=
  AddCircle.liftIoc_coe_apply (by rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring])

example : IsPositiveApproximateIdentityCircle boxKernel := by
  have hpi := Real.two_le_pi
  refine ⟨fun n x => ?_, fun n => ?_, ?_⟩
  · -- Nonnegativity.
    change 0 ≤ box n _
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
  · -- Integral one.
    have hr : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_congr_fun measurableSet_Ioc fun y hy => boxKernel_coe hy, box,
      setIntegral_indicator measurableSet_Icc, setIntegral_const,
      inter_eq_right.mpr (Icc_subset_Ioc (by linarith) (by linarith)),
      Real.volume_real_Icc_of_le (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]),
      smul_eq_mul]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  · -- Concentration at `0`.
    intro δ hδ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ⌈1 / δ⌉₊] with n hn
    have hr : 1 / ((n : ℝ) + 1) < δ := by
      have h1 : 1 / δ < (n : ℝ) + 1 := by
        have := Nat.le_ceil (1 / δ)
        have : (⌈1 / δ⌉₊ : ℝ) < n := by exact_mod_cast hn
        linarith
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ] at h1
      linarith
    -- The box vanishes at every `y` with `|y| ≥ δ`.
    have hbox : ∀ y : ℝ, δ ≤ |y| → box n y = 0 := by
      intro y hy
      refine Set.indicator_of_notMem (fun h => ?_) _
      have := abs_le.mpr h
      linarith
    symm
    refine setIntegral_eq_zero_of_forall_eq_zero fun y ⟨hyI, hyd⟩ => ?_
    by_cases hy : y = -Real.pi
    · subst hy
      have hcoe : ((-Real.pi : ℝ) : T) = ((Real.pi : ℝ) : T) := by
        rw [← AddCircle.coe_add_period (2 * Real.pi) (-Real.pi)]
        congr 1
        ring
      rw [hcoe, boxKernel_coe ⟨by linarith, le_rfl⟩]
      exact hbox _ (by rwa [abs_neg] at hyd)
    · rw [boxKernel_coe ⟨lt_of_le_of_ne hyI.1 (Ne.symm hy), hyI.2⟩]
      exact hbox _ hyd

-- The constant kernel `1/(2π)` keeps the mass `1/4` on `[π/2, π]`.
example : ¬ IsPositiveApproximateIdentityCircle fun _ _ => 1 / (2 * Real.pi) := by
  rintro ⟨-, -, htail⟩
  have hpi := Real.pi_pos
  have h := htail (Real.pi / 2) (by positivity)
  have hsub : Icc (Real.pi / 2) Real.pi ⊆
      {y : ℝ | y ∈ Icc (-Real.pi) Real.pi ∧ Real.pi / 2 ≤ |y|} := by
    intro y hy
    refine ⟨⟨by linarith [hy.1], hy.2⟩, ?_⟩
    rw [abs_of_nonneg (by linarith [hy.1])]
    exact hy.1
  have hfin : volume {y : ℝ | y ∈ Icc (-Real.pi) Real.pi ∧ Real.pi / 2 ≤ |y|} ≠ ⊤ :=
    ((measure_mono (show {y : ℝ | y ∈ Icc (-Real.pi) Real.pi ∧ Real.pi / 2 ≤ |y|} ⊆
      Icc (-Real.pi) Real.pi from fun _ hy => hy.1)).trans_lt measure_Icc_lt_top).ne
  have hle : ∫ _ in Icc (Real.pi / 2) Real.pi, 1 / (2 * Real.pi) ≤
      ∫ _ in {y : ℝ | y ∈ Icc (-Real.pi) Real.pi ∧ Real.pi / 2 ≤ |y|}, 1 / (2 * Real.pi) :=
    setIntegral_mono_set (integrableOn_const hfin) (ae_of_all _ fun _ => by positivity)
      (ae_of_all _ fun x (hx : x ∈ Icc (Real.pi / 2) Real.pi) => hsub hx)
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)] at hle
  have h0 : ∫ _ in {y : ℝ | y ∈ Icc (-Real.pi) Real.pi ∧ Real.pi / 2 ≤ |y|},
      1 / (2 * Real.pi) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  have hq : (Real.pi - Real.pi / 2) * (1 / (2 * Real.pi)) = 1 / 4 := by
    field_simp
    ring
  rw [h0, smul_eq_mul, hq] at hle
  linarith

end MathlibExtTest.Analysis.Fourier.PositiveApproximateIdentityCircle
