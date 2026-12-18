/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ProductProjectionLocalFaithfulnessCriterion

/-!
# Exact zero-component criterion for local nonfaithful projection recovery

In categories with zero morphisms, uniqueness of every incoming or outgoing
Hom component at an object forces its identity equal zero. Thus native IsZero
is exactly the local original-map recovery condition for first projection at
(X,Z), provided C supplies an actual zero object to test dropped components.
This gives a sharp local hypothesis while allowing global projection nonfaithfulness,
with no expected kernel/cokernel comparison or target model assumed.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroObject C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D] {X : C × D}

/-- **Unique original incoming dropped components force the second object to be zero.**
For X.2, uniqueness of Hom(Z,X.2) for every original Z identifies id_X.2
with zero in Hom(X.2,X.2). Native zero-identity characterization then earns
IsZero X.2, without a global projection faithful or expected comparison premise.

Source: derived here.
-/
theorem isZero_snd_of_unique_incoming
    (h : ∀ Z : D, Subsingleton (Z ⟶ X.2)) : IsZero X.2 :=
  (IsZero.iff_id_eq_zero _).mpr ((h X.2).elim (𝟙 X.2) 0)

/-- **Unique original outgoing dropped components force the second object to be zero.**
For uniqueness of Hom(X.2,Z), choose original Z=X.2 and compare identity
with zero. This earns IsZero of the actual dropped object, without assumed
zero-object or comparison-model outcome hypotheses.

Source: derived here.
-/
theorem isZero_snd_of_unique_outgoing
    (h : ∀ Z : D, Subsingleton (X.2 ⟶ Z)) : IsZero X.2 :=
  (IsZero.iff_id_eq_zero _).mpr ((h X.2).elim (𝟙 X.2) 0)

/-- **Local original incoming recovery under first projection is exactly second-component zero.**
For X, original projection injectivity forces uniqueness of dropped Hom
components by the prior sharp criterion, hence native IsZero X.2. Conversely
IsZero gives the actual original second-map equality. This precisely identifies
the weak local hypothesis used by native kernel comparison reflection.

Source: derived here.
-/
theorem prod_fst_injective_into_iff_isZero_snd :
    (∀ {Z : C × D} (a b : Z ⟶ X),
      (CategoryTheory.Prod.fst C D).map a = (CategoryTheory.Prod.fst C D).map b → a = b) ↔
    IsZero X.2 := by
  constructor
  · intro h
    exact isZero_snd_of_unique_incoming (unique_snd_into_of_prod_fst_injective h)
  · intro h
    exact prod_fst_maps_into_injective_of_isZero_snd h

/-- **Local original outgoing recovery under first projection is exactly second-component zero.**
For X, original projection injectivity out of X forces unique dropped
outgoing Hom components and thus identity-zero of X.2. Conversely IsZero
supplies all actual second-map equalities. This sharp native criterion needs
no global projection faithful or expected cokernel comparison hypothesis.

Source: derived here.
-/
theorem prod_fst_injective_out_iff_isZero_snd :
    (∀ {Z : C × D} (a b : X ⟶ Z),
      (CategoryTheory.Prod.fst C D).map a = (CategoryTheory.Prod.fst C D).map b → a = b) ↔
    IsZero X.2 := by
  constructor
  · intro h
    exact isZero_snd_of_unique_outgoing (unique_snd_out_of_prod_fst_injective h)
  · intro h
    exact prod_fst_maps_out_injective_of_isZero_snd h

end CategoryTheory.Limits
