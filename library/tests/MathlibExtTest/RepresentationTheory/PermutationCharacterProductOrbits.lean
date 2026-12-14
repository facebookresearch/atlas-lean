/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.PermutationCharacterProductOrbits

open MulAction

/-- For finite `X`, the orbits of a finite group on `X × X` are counted by `⟨π_X, π_X⟩_G`. -/
example {G : Type} [Group G] [Fintype G] (X : Type) [MulAction G X] [Finite X] :
    letI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by simp)
    (Nat.card (orbitRel.Quotient G (X × X)) : ℂ) =
      CharacterTheory.classInnerProduct (k := ℂ) (fun g : G => (Nat.card (fixedBy X g) : ℂ))
        (fun g : G => (Nat.card (fixedBy X g) : ℂ)) :=
  CharacterTheory.card_orbits_prod_eq_classInnerProduct X X
