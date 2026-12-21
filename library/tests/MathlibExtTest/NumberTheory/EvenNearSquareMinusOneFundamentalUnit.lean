/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenNearSquareMinusOneFundamentalUnit

open MetaMathlibExt NumberField
open scoped NumberField

example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (θ : K) (ht : θ ^ 2 = 15) (σ : K →+* ℝ) (hσ : 0 < σ θ) :
    ∃ ε : 𝓞 K, (ε : K) = 4 + θ ∧ IsUnit ε ∧ Algebra.norm ℤ ε = 1 := by
  obtain ⟨_,ε,E,U,N,_⟩ := even_near_square_minus_one_fundamental_unit hK 4 15
    (by decide)
    (by decide) (by decide) (Int.squarefree_natAbs.mp (by decide +kernel)) θ
    (by simpa using ht) σ hσ
  exact ⟨ε,by simpa using E,U,N⟩
