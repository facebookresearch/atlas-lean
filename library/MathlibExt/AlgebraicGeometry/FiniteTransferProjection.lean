/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels

/-!
# The projection of the intersection of two finite correspondences

Let `U`, `X` and `Y` be smooth separated schemes of finite type over a field, and let `g` and `h`
be generators of the finite correspondences from `U` to `X` and from `X` to `Y`. The pullbacks of
their integral closed subschemes to the triple product of `U`, `X` and `Y` meet in the scheme
`compositionScheme g h`. `finite_correspondence_projection` is the finite morphism from this scheme
to the product of `U` and `Y` that forgets the coordinate in `X`.

The definitions and their sources are in `MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels

private theorem outer_condition {S U X Y Z W : Scheme.{0}} (u : U ⟶ S) (x : X ⟶ S) (y : Y ⟶ S)
    (l : Z ⟶ pullback (pullback.snd u x) (pullback.fst x y))
    (r : W ⟶ pullback (pullback.snd u x) (pullback.fst x y)) :
    (pullback.fst l r ≫ l ≫ pullback.fst _ _ ≫ pullback.fst u x) ≫ u =
      (pullback.snd l r ≫ r ≫ pullback.snd _ _ ≫ pullback.snd x y) ≫ y := by
  simp only [Category.assoc, pullback.condition, pullback.condition_assoc]

-- The intersection is `Z ×[X] W`, so it is finite over `Z`, hence over `U`.
private theorem isFinite_of_comp_fst_eq {S U X Y Z W : Scheme.{0}}
    (u : U ⟶ S) (x : X ⟶ S) (y : Y ⟶ S) (a : Z ⟶ pullback u x) (b : W ⟶ pullback x y)
    [IsSeparated y] (ha : IsFinite (a ≫ pullback.fst u x)) (hb : IsFinite (b ≫ pullback.fst x y))
    (m : pullback (pullback.snd a (pullback.fst (pullback.snd u x) (pullback.fst x y)))
      (pullback.snd b (pullback.snd (pullback.snd u x) (pullback.fst x y))) ⟶ pullback u y)
    (hm : m ≫ pullback.fst u y =
      pullback.fst _ _ ≫ pullback.snd a _ ≫ pullback.fst _ _ ≫ pullback.fst u x) :
    IsFinite m := by
  have right : IsFinite (pullback.snd b (pullback.snd (pullback.snd u x) (pullback.fst x y)) ≫
      pullback.fst _ _) :=
    MorphismProperty.of_isPullback
      ((IsPullback.of_hasPullback b _).paste_vert (IsPullback.of_hasPullback _ _).flip) hb
  have left := MorphismProperty.of_isPullback (P := @IsFinite)
    ((IsPullback.of_hasPullback _ _).flip.paste_vert (IsPullback.of_hasPullback a _).flip) right
  have : IsFinite (m ≫ pullback.fst u y) := by
    rw [hm, ← pullback.condition_assoc, ← Category.assoc]
    infer_instance
  exact .of_comp m (pullback.fst u y)

/-- The projection from the actual proper intersection is normalized on both source-product
coordinates. -/
@[nolint defsWithUnderscore]
def finite_correspondence_projection (k : Type) [Field k]
    (U X Y : SmoothScheme k) (g : Generator U X) (h : Generator X Y) :
    CompositionProjection g h where
  map := pullback.lift
    (pullback.fst (leftInclusion g) (rightInclusion h) ≫ leftInclusion g ≫
      pullback.fst _ _ ≫ pullback.fst U.scheme.hom X.scheme.hom)
    (pullback.snd (leftInclusion g) (rightInclusion h) ≫ rightInclusion h ≫
      pullback.snd _ _ ≫ pullback.snd X.scheme.hom Y.scheme.hom)
    (by exact outer_condition _ _ _ _ _)
  fst_eq := pullback.lift_fst _ _ _
  snd_eq := pullback.lift_snd _ _ _
  finite := by
    exact isFinite_of_comp_fst_eq _ _ _ _ _ g.presentation.finite h.presentation.finite _
      (pullback.lift_fst _ _ _)
