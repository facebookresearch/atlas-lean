/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HalfSignalConvexOrder
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (X : Fin 2 → Bool → ℝ) (z : ∀ i, (𝔼 t, X i t) = 0) (ψ : ℝ → ℝ)
    (cv : ConvexOn ℝ Set.univ ψ) :=
  half_signal_convex_order 2 X z (fun x => x 0 * x 1) (by
    intro i x; fin_cases i
    · exact ⟨0, x 1, fun t => by simp [Function.update, mul_comm]⟩
    · exact ⟨0, x 0, fun t => by simp [Function.update]⟩) ψ cv
