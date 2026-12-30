/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.ClassicalMechanics.Acoustics.Doppler
import Mathlib.Tactic.NormNum

/-!
# Doppler shift checks

A counterflow can reverse the sign of the laboratory frequency. For a source moving at half
the sound speed, the receiver measures twice the emitted frequency, even on a restricted interval.
-/

open Acoustics
open scoped RealInnerProductSpace

/-- A unit wavevector against a stream of speed two, with intrinsic frequency one. -/
example (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    let k : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let U := (-2 : ℝ) • k
    let θ := fun y (s : ℝ) => ⟪k, y - s • U⟫ - s
    gradient (fun y => θ y t) x = k ∧ -deriv (θ x) t = -1 := by
  intro k U θ
  have hk : k ≠ 0 := by simp [k]
  obtain ⟨hx, ht⟩ := uniformStream_dopplerShift U k hk (fun _ => 1) x t
  constructor
  · simpa only [θ, one_mul] using hx.gradient
  · have hUk : ⟪U, k⟫ = -2 := by
      simp [U, k, real_inner_smul_left]
    norm_num [θ, hUk] at ht ⊢
    rw [ht.deriv]

/-- With `d = c = 2`, `V = 1`, emission at zero reaches the receiver at one. -/
example :
    let T := fun τ : ℝ => τ + (2 - 1 * τ) / 2
    let τₑ := Function.invFunOn T (Set.Ioo (-1) 2)
    deriv (fun s => 3 * τₑ s) 1 = 6 := by
  intro T τₑ
  have hR : ∀ τ ∈ Set.Ioo (-1 : ℝ) 2, 0 < 2 - 1 * τ := by
    intro τ hτ
    simpa only [one_mul, lt_sub_iff_add_lt, zero_add] using hτ.2
  have ht : (1 : ℝ) ∈ T '' Set.Ioo (-1) 2 :=
    ⟨0, by norm_num, by norm_num [T]⟩
  have h := approachingSource_dopplerShift (c := 2) (ω₀ := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ⟨0, by norm_num⟩ isOpen_Ioo
    Set.ordConnected_Ioo hR 1 ht
  rw [h.deriv]
  norm_num
