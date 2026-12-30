/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceTriangular

/-!
# Decay after three differences
-/

open Filter MathlibExt.Combinatorics.PrimeWalk
open scoped ArithmeticFunction.vonMangoldt

example {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hc : χ ^ 2 ≠ 1) :
    ∀ᶠ X : ℝ in atTop, (X ^ 16)⁻¹ *
      ‖moment (fun n => χ n * (Λ n : ℂ)) (1 + (X ^ 16)⁻¹) ((X ^ 16)⁻¹) 3‖ ≤ (X ^ 12)⁻¹ := by
  filter_upwards [norm_twist_moment_le 3, (tendsto_pow_atTop (by decide : 512 ≠ 0)).eventually
    (eventually_ge_atTop (q : ℝ))] with X hb hX
  exact hb χ hc hX
