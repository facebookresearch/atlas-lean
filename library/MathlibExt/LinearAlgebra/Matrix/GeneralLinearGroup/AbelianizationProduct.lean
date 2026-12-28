/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.Product
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Abelianization of the general linear group over a product semiring

The finite-index general linear group over a product semiring abelianizes to the product
of the two abelianizations. The coordinate maps are induced by the two ring projections.
-/

@[expose] public section

namespace Matrix.GeneralLinearGroup

variable {n R S : Type*} [Fintype n] [DecidableEq n] [Semiring R] [Semiring S]

/-- The abelianization of the finite-index general linear group over `R × S` is the product of
those over `R` and `S`. -/
def abelianizationProdSemiringEquiv :
    Group.Abelianization (GL n (R × S)) ≃*
      Group.Abelianization (GL n R) × Group.Abelianization (GL n S) :=
  (prodSemiringEquiv n).abelianizationCongr.trans <|
    (QuotientGroup.quotientMulEquivOfEq (by
      rw [_root_.commutator_def (GL n R × GL n S), ← Subgroup.top_prod_top,
        Subgroup.commutator_prod_prod]
      rfl)).trans <|
    QuotientGroup.prodMulEquiv (commutator (GL n R)) (commutator (GL n S))

@[simp]
theorem abelianizationProdSemiringEquiv_of_fst (A : GL n (R × S)) :
    (abelianizationProdSemiringEquiv (Group.Abelianization.of A)).1 =
      Group.Abelianization.of (mapRingHom (RingHom.fst R S) A) := by
  change Group.Abelianization.of (prodSemiringEquiv n A).1 = _
  exact congrArg Group.Abelianization.of (prodSemiringEquiv_apply_fst n A)

@[simp]
theorem abelianizationProdSemiringEquiv_of_snd (A : GL n (R × S)) :
    (abelianizationProdSemiringEquiv (Group.Abelianization.of A)).2 =
      Group.Abelianization.of (mapRingHom (RingHom.snd R S) A) := by
  change Group.Abelianization.of (prodSemiringEquiv n A).2 = _
  exact congrArg Group.Abelianization.of (prodSemiringEquiv_apply_snd n A)

end Matrix.GeneralLinearGroup
