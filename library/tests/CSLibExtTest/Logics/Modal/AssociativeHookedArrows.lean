/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Modal.AssociativeHookedArrows

/-!
# Tests for the hooked arrows and the box of the binary diamond

The hooked arrows unfold to the negated diamonds of their definitions, the box unfolds to its
three bracketed conjuncts, and in a model a point satisfies `φ ↪ ψ` exactly when no pair of
related points satisfies `φ` on the left and fails `ψ` on the right.
-/

open Cslib.Logic.Modal Cslib
open AssociativeModalLogic

-- The right hooked arrow is the negation of `φ ∘ ¬ψ`.
example (φ ψ : Formula ℕ) :
    hookRight φ ψ = Proposition.not (binaryDiamond φ (Proposition.not ψ)) := rfl

-- The left hooked arrow is the negation of `¬ψ ∘ φ`, with `ψ` first.
example (φ ψ : Formula ℕ) :
    hookLeft ψ φ = Proposition.not (binaryDiamond (Proposition.not ψ) φ) := rfl

-- The box of the variable `p₀`, written out with `⊤ = ¬⊥` and `χ ∧ θ = ¬(¬χ ∨ ¬θ)`.
example : box (Proposition.atom 0 : Formula ℕ) =
    let p : Formula ℕ := .atom 0
    let t : Formula ℕ := .not .false
    let a : Formula ℕ := .not (binaryDiamond t (.not p))
    let b : Formula ℕ := .not (binaryDiamond (.not p) t)
    let c : Formula ℕ := .not (binaryDiamond (.not a) t)
    .not (.or (.not a) (.not (.not (.or (.not b) (.not c))))) := rfl

-- A point satisfies `φ ↪ ψ` exactly when no pair of related points satisfies `φ` on the left
-- and fails `ψ` on the right.
example {X : Type} (M : Model X signature ℕ) (x : X) (φ ψ : Formula ℕ) :
    Satisfies M x (hookRight φ ψ) ↔
      ¬∃ y z, Satisfies M y φ ∧ ¬Satisfies M z ψ ∧ Frame.rel M.toFrame x y z := by
  change ¬Satisfies M x (binaryDiamond φ (Proposition.not ψ)) ↔ _
  rw [satisfies_binaryDiamond]
  rfl
