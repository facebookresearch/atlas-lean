/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.RecursionSchemes.SimpleTypes

/-! # Tests for simple types over the tree sort -/

namespace Cslib.Automata.RecursionSchemes

open Cslib.LambdaCalculus.LocallyNameless.Stlc

/-- The tree sort. -/
private abbrev ι : SimpleType := Ty.base ()

-- Arrows associate to the right.
example (σ τ ρ : SimpleType) : (σ ⤳ τ ⤳ ρ) = (σ ⤳ (τ ⤳ ρ)) := rfl

-- The type of a binary tree constructor, `ι → ι → ι`, is `ι → (ι → ι)`.
example : (ι ⤳ ι ⤳ ι) = Ty.arrow ι (Ty.arrow ι ι) := rfl

-- No arrow type is the tree sort.
example (σ τ : SimpleType) : (σ ⤳ τ) ≠ ι := by
  simp [ι]

-- Every simple type is the tree sort or an arrow type.
example (σ : SimpleType) : σ = ι ∨ ∃ τ ρ, σ = (τ ⤳ ρ) := by
  cases σ with
  | base b => exact Or.inl rfl
  | arrow τ ρ => exact Or.inr ⟨τ, ρ, rfl⟩

-- The order of the arrows matters: `(ι → ι) → ι` is not `ι → ι → ι`.
example : ((ι ⤳ ι) ⤳ ι) ≠ (ι ⤳ ι ⤳ ι) := by
  simp [ι]

end Cslib.Automata.RecursionSchemes
