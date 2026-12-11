/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ConvolutionMultiplicativeProbes
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (L : (BoolCube n → ℝ) →ₗ[ℝ] ℝ) (nz : L ≠ 0)
    (mult : ∀ f g,L (boolConv f g)=L f*L g) : ∃ S : Finset (Fin n),L (cubeChi n S)=1 := by
  obtain ⟨S,h,_⟩ := ((convolution_multiplicative_probes L).mp mult).resolve_left nz
  exact ⟨S,by rw [h,boolFourierCoeff_cubeChi]; simp⟩
