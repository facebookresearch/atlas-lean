/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Finite coproducts of finite étale coverings

Over a scheme, a finite family of finite étale coverings has its disjoint union as coproduct.
Forgetting to the slice category or to schemes preserves finite coproducts.

Source: The Stacks Project, [Tag 0BN9](https://stacks.math.columbia.edu/tag/0BN9) (coproducts)
and [Tag 0BNA](https://stacks.math.columbia.edu/tag/0BNA), item 1 (preservation).
-/

@[expose] public noncomputable section

open CategoryTheory Limits
open _root_.AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.IsFinite

-- In the slice, it suffices to check the empty coproduct and the binary coproduct.
private theorem overClosedUnderFiniteCoproducts (X : Scheme.{u}) :
    (MorphismProperty.overObj @IsFinite (X := X)).IsClosedUnderFiniteCoproducts := by
  let P := MorphismProperty.overObj @IsFinite (X := X)
  have : P.IsClosedUnderColimitsOfShape (Discrete.{0} PEmpty) := by
    constructor
    intro Y hY
    obtain ⟨t⟩ := (ObjectProperty.colimitsOfShape_isEmpty_iff _ _ _).mp hY
    have ht : IsInitial Y.left := IsInitial.isInitialObj (Over.forget X) _ t
    have : IsEmpty Y.left := isInitial_iff_isEmpty.mp ⟨ht⟩
    exact inferInstanceAs (IsFinite Y.hom)
  have : P.IsClosedUnderBinaryCoproducts := by
    constructor
    rintro Y ⟨d⟩
    let L := d.diag.obj ⟨WalkingPair.left⟩
    let R := d.diag.obj ⟨WalkingPair.right⟩
    have : IsFinite L.hom := d.prop_diag_obj _
    have : IsFinite R.hom := d.prop_diag_obj _
    let Z := Over.mk (coprod.desc L.hom R.hom)
    let i : L ⟶ Z := Over.homMk coprod.inl (coprod.inl_desc _ _)
    let j : R ⟶ Z := Over.homMk coprod.inr (coprod.inr_desc _ _)
    let b := BinaryCofan.mk i j
    have hb : IsColimit b := isColimitOfReflects (Over.forget X)
      (BinaryCofan.isColimitMapCoconeEquiv.symm (coprodIsCoprod L.left R.left))
    let e := d.isColimit.coconePointsIsoOfNatIso hb (diagramIsoPair _)
    change IsFinite Y.hom
    rw [← Over.w e.hom]
    exact inferInstanceAs (IsFinite (e.hom.left ≫ coprod.desc L.hom R.hom))
  exact ObjectProperty.IsClosedUnderFiniteCoproducts.mk' (P := P)

variable {X : Scheme.{u}} {ι : Type v} [Finite ι]

/-- The structure map from a finite disjoint union is finite if every summand is finite over
`X`. -/
theorem sigmaDesc {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ X) (hf : ∀ i, IsFinite (f i)) :
    IsFinite (Sigma.desc f) := by
  let D (i : ι) : Over X := Over.mk (f i)
  let Z := Over.mk (Sigma.desc f)
  let incl (i : ι) : D i ⟶ Z := Over.homMk (Sigma.ι Y i) (Sigma.ι_comp_desc f i)
  have hc : IsColimit (Cofan.mk Z incl) :=
    isColimitOfIsColimitCofanMkObj (Over.forget X) D incl (coproductIsCoproduct Y)
  have := overClosedUnderFiniteCoproducts X
  exact (MorphismProperty.overObj @IsFinite (X := X)).prop_of_isColimit_cofan hc hf

end AlgebraicGeometry.IsFinite

namespace MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius
namespace FiniteEtaleOver

variable {X : Scheme.{u}} {ι : Type v} [Finite ι]

set_option backward.isDefEq.respectTransparency.types false in
/-- The cofan of a finite family of finite étale coverings of `X`, with the disjoint union of
its source schemes over `X` as vertex and the summand inclusions as legs. -/
def coproductCofan (Y : ι → FiniteEtaleOver X) : Cofan Y :=
  let f (i : ι) := (Y i).hom
  let Z : FiniteEtaleOver X := MorphismProperty.Over.mk ⊤ (Sigma.desc f)
    ⟨IsFinite.sigmaDesc f (fun i ↦ (Y i).prop.1),
      IsZariskiLocalAtSource.sigmaDesc (P := @Etale) (f := f) (fun i ↦ (Y i).prop.2)⟩
  Cofan.mk Z fun i ↦ MorphismProperty.Over.homMk (Sigma.ι (fun j ↦ (Y j).left) i)
    (Sigma.ι_comp_desc f i)

/-- **Finite coproducts of finite étale coverings.** The disjoint-union cofan of a finite
family over `X` is colimiting in finite étale coverings, in schemes over `X`, and in schemes.
For an empty indexing type its vertex has empty source scheme. -/
theorem finiteCoproducts (Y : ι → FiniteEtaleOver X) :
    Nonempty (IsColimit (coproductCofan Y)) ∧
    Nonempty (IsColimit ((MorphismProperty.Over.forget finiteEtale ⊤ X).mapCocone
      (coproductCofan Y))) ∧
    Nonempty (IsColimit ((MorphismProperty.Over.forget finiteEtale ⊤ X ⋙ Over.forget X).mapCocone
      (coproductCofan Y))) ∧
    (IsEmpty ι → IsEmpty (coproductCofan Y).pt.left) := by
  let U := MorphismProperty.Over.forget finiteEtale ⊤ X
  have hs : IsColimit ((U ⋙ Over.forget X).mapCocone (coproductCofan Y)) :=
    (Cofan.isColimitMapCoconeEquiv _ Y _).symm (coproductIsCoproduct (fun i ↦ (Y i).left))
  have ho : IsColimit (U.mapCocone (coproductCofan Y)) := isColimitOfReflects (Over.forget X) hs
  refine ⟨⟨isColimitOfReflects U ho⟩, ⟨ho⟩, ⟨hs⟩, ?_⟩
  intro h
  exact ⟨fun x ↦ h.false ((sigmaOpenCover (fun i ↦ (Y i).left)).idx x)⟩

instance (X : Scheme.{u}) : HasFiniteCoproducts (FiniteEtaleOver X) where
  out n := ⟨fun D ↦ by
    have : HasColimit (Discrete.functor (D.obj ∘ Discrete.mk)) :=
      HasColimit.mk ⟨_, (finiteCoproducts _).1.some⟩
    exact hasColimit_of_iso Discrete.natIsoFunctor⟩

instance (X : Scheme.{u}) : PreservesFiniteCoproducts
    (MorphismProperty.Over.forget finiteEtale ⊤ X ⋙ Over.forget X) where
  preserves n := by
    let U := MorphismProperty.Over.forget finiteEtale ⊤ X ⋙ Over.forget X
    have (Y : Fin n → FiniteEtaleOver X) : PreservesColimit (Discrete.functor Y) U :=
      preservesColimit_of_preserves_colimit_cocone (finiteCoproducts Y).1.some
        (finiteCoproducts Y).2.2.1.some
    exact preservesColimitsOfShape_of_discrete U

instance (X : Scheme.{u}) : PreservesFiniteCoproducts
    (MorphismProperty.Over.forget finiteEtale ⊤ X) :=
  preservesFiniteCoproducts_of_reflects_of_preserves _ (Over.forget X)

/-- A finite étale covering of `X` is initial if and only if its source scheme is empty. -/
theorem isInitial_iff_isEmpty (Y : FiniteEtaleOver X) : Nonempty (IsInitial Y) ↔ IsEmpty Y.left :=
  (IsInitial.isInitialIffObj (MorphismProperty.Over.forget finiteEtale ⊤ X ⋙ Over.forget X)
    Y).nonempty_congr.trans _root_.AlgebraicGeometry.isInitial_iff_isEmpty

end FiniteEtaleOver

end MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius
