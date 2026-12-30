/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.InitialNerveHornPairs.StarPairing
import Mathlib.CategoryTheory.WithTerminal.Basic

open CategoryTheory Limits Opposite SSet Subcomplex.PairingCore
open scoped Simplicial

-- The original category needs no order structure or inhabitants.
example {J : Type} [Category.{0} J] {Y : SSet.{2}}
    (R : ∀ m : ℕ, (SSet.uliftFunctor.{2}.obj (nerve (WithTerminal J)ᵒᵖ)) _⦋m⦌ →
      Y _⦋m⦌ → Prop) (y : Y _⦋0⦌)
    (ha : Related R (Subcomplex.ofSimplex (X := SSet.uliftFunctor.{2}.obj
      (nerve (WithTerminal J)ᵒᵖ)) (ULift.up (ComposableArrows.mk₀ (op WithTerminal.star)))).ι
      (SSet.const y))
    (step : ∀ (m : ℕ) (x : (SSet.uliftFunctor.{2}.obj (nerve (WithTerminal J)ᵒᵖ)) _⦋m + 1⦌),
      x.down.left = op WithTerminal.star → x.down.obj 1 ≠ op WithTerminal.star →
        CanFill R 0 (SSet.yonedaEquiv.symm x)) :
    ∃ b, Related R (𝟙 _) b := by
  obtain ⟨b, _, hb⟩ := NerveInitial.extend (IsTerminal.op _ WithTerminal.starTerminal) ha step
  exact ⟨b, hb⟩
