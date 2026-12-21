/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RationalTorsionReduction
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum

open WeierstrassCurve WeierstrassCurve.Affine

-- The integral model y² + y = x³ has discriminant −27, so reduction also works at 2.
private abbrev W : WeierstrassCurve ℤ := ⟨0, 0, 1, 0, 0⟩

example : Nat.card (Submodule.torsionBy ℤ (W⁄ℚ).Point 3) ≤
    Nat.card (Submodule.torsionBy ℤ (W⁄(ZMod 2)).Point 3) := by
  refine Nat.card_le_card_of_injective _
    (W.reduceRationalTorsion_injective 2 (m := 3) ?_ (by decide))
  norm_num [W, Δ, b₂, b₄, b₆, b₈]
