/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.AddCircle.IntegrableUniqueness

/-! # Integrable Fourier uniqueness: zero, constant, and negative-frequency examples -/

open AddCircle MeasureTheory

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local notation "S" => AddCircle (1 : ℝ)
local notation "m" => (haarAddCircle (T := (1 : ℝ)))

-- Zero coefficients imply vanishing only almost everywhere, so null-set changes are harmless.
example (f : S → ℂ) (hf : Integrable f m) (h : AddCircle.fourierCoeff f = 0) : ∀ᵐ x ∂m, f x = 0 :=
  ae_eq_zero_of_integrable_of_fourierCoeff_zero hf (fun n ↦ congrFun h n)

-- Forward direction: the spectrum of a constant identifies the function up to null sets.
example (f : S → ℂ) (hf : Integrable f m) (h : AddCircle.fourierCoeff f = Pi.single 0 (3 : ℂ)) :
    f =ᵐ[m] fun _ ↦ 3 := by
  apply (fourierCoeff_eq_iff_ae_eq_of_integrable hf (integrable_const _)).mp
  rwa [AddCircle.fourierCoeff_const]

-- Reverse direction: a representative of the constant class has the same zeroth coefficient.
example (f : S → ℂ) (hf : Integrable f m) (h : f =ᵐ[m] fun _ ↦ (3 : ℂ)) :
    AddCircle.fourierCoeff f 0 = 3 := by
  rw [(fourierCoeff_eq_iff_ae_eq_of_integrable hf (integrable_const _)).mpr h,
    AddCircle.fourierCoeff_const, Pi.single_eq_same]

-- The one-mode case retains the sign of the frequency.
example (f : S → ℂ) (hf : Integrable f m) (h : ∀ n : ℤ, n ≠ -2 → AddCircle.fourierCoeff f n = 0) :
    f =ᵐ[m] fun x ↦ AddCircle.fourierCoeff f (-2) * AddCircle.fourier (-2) x := by
  simpa using ae_eq_sum_fourier_of_coeff_zero_off hf {-2} (by simpa using h)
