/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.InitialSectionLifting.Parameters

open CategoryTheory MonoidalCategory SSet
open MathlibExt.AlgebraicTopology.InitialSectionLifting
open scoped Simplicial

universe u

example {V A E B : SSet.{u}} {n : ℕ} (p : E ⟶ B) (q : A ⟶ B)
    (b : A ⊗ ∂Δ[n].toSSet ⟶ E) (c : V ⟶ A) (a : V ⊗ Δ[n] ⟶ E)
    (ha : Extends p q b c a) :
    Subcomplex.PairingCore.Related (compatible p q b) c (transpose V Δ[n] E a) := by
  rw [related_iff, Equiv.symm_apply_apply]
  exact ha
