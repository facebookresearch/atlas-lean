/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.AddCircle.Localization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Pointwise convergence and localization on the circle of period one -/

open AddCircle MeasureTheory Filter Set
open scoped Topology

local notation "S" => AddCircle (1 : ℝ)
local notation "m" => (haarAddCircle (T := (1 : ℝ)))
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

-- The divided difference of a constant vanishes even at its zero denominator.
example (x : S) : Tendsto (fun N ↦ partialFourierSum (fun _ : S ↦ (3 : ℂ)) N x)
    atTop (𝓝 3) := by
  apply tendsto_partialFourierSum_of_integrable_dividedDifference (integrable_const (3 : ℂ))
  simp

-- An isolated spike is identically zero on a neighborhood of any other point.
example (a x : S) (hx : x ≠ a) : Tendsto (fun N ↦ partialFourierSum
    (({a} : Set S).indicator (fun _ ↦ (4 : ℂ))) N x) atTop (𝓝 0) := by
  apply tendsto_partialFourierSum_of_locally_zero
    ((integrable_const (4 : ℂ)).indicator (measurableSet_singleton a))
  filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
  exact indicator_of_notMem hy _

-- Compare an integrable input to a constant when only their local germs agree.
example (f : S → ℂ) (hf : Integrable f m) (h : f =ᶠ[𝓝 0] (fun _ ↦ Complex.I)) :
    Tendsto (fun N ↦ partialFourierSum f N 0 - partialFourierSum (fun _ : S ↦ Complex.I) N 0)
      atTop (𝓝 0) :=
  tendsto_partialFourierSum_sub_of_eventuallyEq hf (integrable_const Complex.I) h

-- The first nonconstant character satisfies the real-increment estimate at zero.
example : Tendsto (fun N ↦ partialFourierSum (AddCircle.fourier 1 : C(S, ℂ)) N 0) atTop
    (𝓝 ((AddCircle.fourier 1 : C(S, ℂ)) 0)) := by
  apply tendsto_partialFourierSum_of_local_lipschitz
    ((AddCircle.fourier 1 : C(S, ℂ)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) 0
    (δ := 1) (M := 2 * Real.pi) zero_lt_one (by positivity)
  intro t _
  rw [zero_add, AddCircle.fourier_eval_zero, AddCircle.fourier_coe_apply]
  have he : 2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) * t / 1 =
      Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) := by push_cast; ring
  rw [Complex.ofReal_one, he]
  calc
    _ ≤ ‖2 * Real.pi * t‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
