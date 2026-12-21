/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Pushout-product and pullback-Hom conditions on morphism properties

In a closed monoidal category with pushouts and pullbacks, `PushoutProductLe P Q R` states
that the pushout-product of a `P`-map and a `Q`-map belongs to `R`. The dual
`PullbackHomLe P Q R` states that the pullback-Hom of a `P`-map against a `Q`-map belongs to `R`.

The tensor–Hom lifting adjunction identifies `P □ Q ≤ R.llp` with `P ⋔ R ≤ Q.rlp`.
See Hovey, *Model Categories*, Lemma 4.2.2.
-/

@[expose] public section

set_option autoImplicit false

universe v u

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalCategory

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]
variable [HasPushouts C] [HasPullbacks C]
variable [MonoidalCategory C] [MonoidalClosed C]

/-- Every pushout-product of a morphism in `P` and a morphism in `Q` belongs to `R`. -/
def PushoutProductLe (P Q R : MorphismProperty C) : Prop :=
  ∀ ⦃A B K L : C⦄ (i : A ⟶ B) (j : K ⟶ L),
    P i → Q j → R ((Arrow.mk i □ Arrow.mk j).hom)

/-- Every pullback-Hom of a morphism in `P` against a morphism in `Q` belongs to `R`. -/
def PullbackHomLe (P Q R : MorphismProperty C) : Prop :=
  ∀ ⦃A B X Y : C⦄ (i : A ⟶ B) (p : X ⟶ Y),
    P i → Q p →
      R (((Opposite.op (Arrow.mk i)) ⋔ Arrow.mk p).hom)

/-- In a closed monoidal category with pushouts and pullbacks, every `P □ Q` map has the left
lifting property against `R` if and only if every `P ⋔ R` map has the right lifting property
against `Q` (Hovey, Lemma 4.2.2). -/
theorem pushoutProduct_le_llp_iff_pullbackHom_le_rlp
    (P Q R : MorphismProperty C) :
    PushoutProductLe P Q R.llp ↔ PullbackHomLe P R Q.rlp := by
  constructor
  · intro h A B X Y i p hi hp K L j hj
    apply MonoidalCategory.Arrow.PushoutProduct.hasLiftingProperty_mk_iff.mp
    exact h i j hi hj p hp
  · intro h A B K L i j hi hj X Y p hp
    apply MonoidalCategory.Arrow.PushoutProduct.hasLiftingProperty_mk_iff.mpr
    exact h i p hi hp j hj

end CategoryTheory.MorphismProperty
