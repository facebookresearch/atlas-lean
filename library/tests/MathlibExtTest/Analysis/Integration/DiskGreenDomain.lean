/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.DiskGreenDomain

open DiskGreenDomain Complex Set Metric Filter
open scoped Topology Real

private abbrev diskCenter : ℂ := ⟨3, 4⟩

private lemma sqrt_sixteen : Real.sqrt 16 = 4 := by
  have h := Real.sqrt_mul_self (show (0 : ℝ) ≤ 4 by norm_num)
  norm_num at h
  exact h

-- Vertical and horizontal sections of a translated disk. The endpoints do not belong.
example (y : ℝ) : (⟨6, y⟩ : ℂ) ∈ ball diskCenter 5 ↔ y ∈ Ioo 0 8 := by
  have h := (mem_disk_chords diskCenter (⟨6, y⟩ : ℂ) (r := 5) (by norm_num)).1
  norm_num [diskCenter, mem_Ioo, sqrt_sixteen] at h ⊢
  exact h

example (x : ℝ) : (⟨x, 7⟩ : ℂ) ∈ ball diskCenter 5 ↔ x ∈ Ioo (-1) 7 := by
  have h := (mem_disk_chords diskCenter (⟨x, 7⟩ : ℂ) (r := 5) (by norm_num)).2
  norm_num [diskCenter, mem_Ioo, sqrt_sixteen] at h ⊢
  exact h

-- A step of size one along the unnormalized inward normal reaches the center; two reaches the rim.
example (t : ℝ) : circleMap diskCenter 5 t + (1 : ℝ) • (I * deriv (circleMap diskCenter 5) t) ∈
    ball diskCenter 5 := (left_normal_step_mem_disk_iff diskCenter (by norm_num) t 1).mpr (by norm_num)

example (t : ℝ) : circleMap diskCenter 5 t + (2 : ℝ) • (I * deriv (circleMap diskCenter 5) t) ∉
    ball diskCenter 5 := by
  intro h
  have hlt := ((left_normal_step_mem_disk_iff diskCenter (by norm_num) t 2).mp h).2
  exact lt_irrefl _ hlt

-- The very same angular parametrization is simple on the half-open turn and positively oriented.
example : InjOn (circleMap diskCenter 5) (Ico 0 (2 * π)) ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), circleMap diskCenter 5 0 + ε • (I * deriv (circleMap diskCenter 5) 0) ∈
      ball diskCenter 5 := by
  obtain ⟨-, -, -, -, -, -, -, -, hi, -, -, hpos⟩ :=
    disk_typeIII_and_positive_orientation diskCenter (r := 5) (by norm_num)
  exact ⟨hi, hpos 0⟩
