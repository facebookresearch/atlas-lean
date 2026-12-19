/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticIdealRectangularResidueSystem

open MetaMathlibExt NumberField
open scoped NumberField

example {K : Type*} [Field K] [NumberField K] (ω : 𝓞 K) (e : ℤ × ℤ ≃+ 𝓞 K)
    (he : ∀ x y : ℤ, e (x, y) = x + y * ω) (I : Ideal (𝓞 K))
    (hI : ∀ z, z ∈ I ↔ ∃ k l : ℤ, z = e (6 * k + 2 * 1 * l, 2 * l)) :
    Ideal.absNorm I = 12 :=
  (quadratic_ideal_rectangular_residue_system ω e he I 6 2 (by decide) (by decide) 1 hI).2
