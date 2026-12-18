/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SpecificGroups.PSL2AlternatingFive
import Mathlib.FieldTheory.Finite.GaloisField

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- `PSL₂(ZMod 5)` and `PSL₂(GaloisField 2 2)` are isomorphic to `A₅`. -/
example :
    Nonempty (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 2) ≃*
        alternatingGroup (Fin 5)) ∧
      Nonempty (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5) ≃*
        alternatingGroup (Fin 5)) :=
  Matrix.ProjectiveSpecialLinearGroup.nonempty_fin_two_mulEquiv_alternatingGroup_five _ _
    (by rw [GaloisField.card 2 2 (by norm_num)]; norm_num) (Nat.card_zmod 5)
