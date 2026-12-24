/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ImaginaryQuadraticSplitDyadicPrincipalSeven

open MetaMathlibExt NumberField Ideal
open scoped NumberField

example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (θ : K) (h : θ ^ 2 = -23) (P : Ideal (𝓞 K)) (hp : P.IsPrime) (h₂ : (2 : 𝓞 K) ∈ P) :
    ¬ P.IsPrincipal := by
  have H := (imaginary_quadratic_split_dyadic_principal_seven hK 23 (by decide +kernel)
    (by decide) θ (by simpa using h)).2 P hp h₂
  exact fun e ↦ (by decide : (23 : ℕ) ≠ 7) (H.mp e)
