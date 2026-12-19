/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.NativeExactConeSixTermComposition
public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeSixTermCoefficientMaps

/-!
# Horizontal coefficient composition of the actual cone sequence maps

Changing the first exact coefficient and applying the second one gives the
image of the published six-term coefficient map conjugated by the second-stage
comparisons. Changing the second coefficient is the published coefficient map
on the actual first-stage image of the source. These two descriptions commute
by native naturality and yield both orders of the joint coefficient rectangle.

All maps and sequence isomorphisms are the published original cone constructions.
No transformation is required to be invertible, and no desired horizontal map
or exactness property is an assumption. Only the coefficient functors preserve
finite limits and colimits.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uC vC uD vD uE vE

namespace CochainComplex.NativeConeSequence

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F F' : C ⥤ D) (G G' : D ⥤ E)
  [F.Additive] [F'.Additive] [G.Additive] [G'.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
  {I J : CochainComplex C ℤ}

/-- Changing the first coefficient by `τ` and then applying `G` gives the
`G`-image of the existing original six-term coefficient map, conjugated by the
two second-stage native sequence comparisons. The arbitrary transformation
`τ` is represented by its actual horizontal whiskering `whiskerRight τ G`. -/
theorem exactConeSixTermCoefficientMap_first (τ : F ⟶ F') (φ : I ⟶ J) (n : ℤ) :
    exactConeSixTermCoefficientMap (F ⋙ G) (F' ⋙ G) (whiskerRight τ G) φ n =
      (exactConeSixTermTransportIso G
          ((F.mapHomologicalComplex (.up ℤ)).map φ) n).hom ≫
        (G.mapComposableArrows 5).map (exactConeSixTermCoefficientMap F F' τ φ n) ≫
          (exactConeSixTermTransportIso G
            ((F'.mapHomologicalComplex (.up ℤ)).map φ) n).inv := by
  simp only [exactConeSixTermCoefficientMap,
    exactConeSixTermTransportIso_comp F G φ n,
    exactConeSixTermTransportIso_comp F' G φ n,
    Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    (G.mapComposableArrows 5).map_comp, assoc]

/-- Changing the second coefficient by `υ` gives the existing six-term map for
`υ` on the actual `F`-image of `φ`. Native naturality of `υ` on the first-stage
sequence comparison identifies this with the horizontal map for
`whiskerLeft F υ`; no comparison square is supplied as input. -/
theorem exactConeSixTermCoefficientMap_second (υ : G ⟶ G') (φ : I ⟶ J) (n : ℤ) :
    exactConeSixTermCoefficientMap (F ⋙ G) (F ⋙ G') (whiskerLeft F υ) φ n =
      exactConeSixTermCoefficientMap G G' υ
        ((F.mapHomologicalComplex (.up ℤ)).map φ) n := by
  let e := exactConeSixTermTransportIso F φ n
  let a := exactConeSixTermTransportIso G ((F.mapHomologicalComplex (.up ℤ)).map φ) n
  let b := exactConeSixTermTransportIso G' ((F.mapHomologicalComplex (.up ℤ)).map φ) n
  let U : G.mapComposableArrows 5 ⟶ G'.mapComposableArrows 5 :=
    (whiskeringRight (Fin 6) D E).map υ
  have h := U.naturality e.hom
  dsimp only [exactConeSixTermCoefficientMap]
  rw [exactConeSixTermTransportIso_comp F G φ n,
    exactConeSixTermTransportIso_comp F G' φ n]
  simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv, assoc]
  simpa only [assoc, ← (G'.mapComposableArrows 5).map_comp_assoc,
    Iso.hom_inv_id, (G'.mapComposableArrows 5).map_id, id_comp] using congrArg
      (fun t => a.hom ≫ t ≫ (G'.mapComposableArrows 5).map e.inv ≫ b.inv) h

/-- Jointly changing the two exact coefficients is first the transported map
for `τ`, then the original second-coefficient map for `υ` on the actual `F'`-image
of the source. Both transformations are arbitrary. This is an equality of the
published native six-term morphisms, including their actual cone terms. -/
theorem exactConeSixTermCoefficientMap_joint (τ : F ⟶ F') (υ : G ⟶ G')
    (φ : I ⟶ J) (n : ℤ) :
    exactConeSixTermCoefficientMap (F ⋙ G) (F' ⋙ G')
        (whiskerRight τ G ≫ whiskerLeft F' υ) φ n =
      (exactConeSixTermTransportIso G
          ((F.mapHomologicalComplex (.up ℤ)).map φ) n).hom ≫
        (G.mapComposableArrows 5).map (exactConeSixTermCoefficientMap F F' τ φ n) ≫
          (exactConeSixTermTransportIso G
            ((F'.mapHomologicalComplex (.up ℤ)).map φ) n).inv ≫
              exactConeSixTermCoefficientMap G G' υ
                ((F'.mapHomologicalComplex (.up ℤ)).map φ) n := by
  have h := exactConeSixTermCoefficientMap_comp
    (F := F ⋙ G) (G := F' ⋙ G) (H := F' ⋙ G')
    (whiskerRight τ G) (whiskerLeft F' υ) φ n
  simpa only [exactConeSixTermCoefficientMap_first F F' G τ φ n,
    exactConeSixTermCoefficientMap_second F' G G' υ φ n, assoc] using h.symm

/-- Reversing the two horizontal coefficient changes gives the same natural
transformation. At every original object, this is the native naturality square
of `υ` on the actual map `τ.app X`, with neither transformation assumed an Iso. -/
theorem horizontalCoefficient_interchange (τ : F ⟶ F') (υ : G ⟶ G') :
    whiskerRight τ G ≫ whiskerLeft F' υ =
      whiskerLeft F υ ≫ whiskerRight τ G' := by
  ext X
  exact υ.naturality (τ.app X)

/-- The joint native six-term coefficient map can instead apply `υ` first on
the actual `F`-image of `φ`, followed by the `G'`-image of the original map for
`τ` conjugated by the two `G'` comparisons. This is the second route through the
same horizontal rectangle, derived from native coefficient interchange. -/
theorem exactConeSixTermCoefficientMap_joint_reverse (τ : F ⟶ F') (υ : G ⟶ G')
    (φ : I ⟶ J) (n : ℤ) :
    exactConeSixTermCoefficientMap (F ⋙ G) (F' ⋙ G')
        (whiskerRight τ G ≫ whiskerLeft F' υ) φ n =
      exactConeSixTermCoefficientMap G G' υ
          ((F.mapHomologicalComplex (.up ℤ)).map φ) n ≫
        (exactConeSixTermTransportIso G'
          ((F.mapHomologicalComplex (.up ℤ)).map φ) n).hom ≫
            (G'.mapComposableArrows 5).map (exactConeSixTermCoefficientMap F F' τ φ n) ≫
              (exactConeSixTermTransportIso G'
                ((F'.mapHomologicalComplex (.up ℤ)).map φ) n).inv := by
  rw [horizontalCoefficient_interchange F F' G G' τ υ]
  have h := exactConeSixTermCoefficientMap_comp
    (F := F ⋙ G) (G := F ⋙ G') (H := F' ⋙ G')
    (whiskerLeft F υ) (whiskerRight τ G') φ n
  simpa only [exactConeSixTermCoefficientMap_second F G G' υ φ n,
    exactConeSixTermCoefficientMap_first F F' G' τ φ n, assoc] using h.symm

end CochainComplex.NativeConeSequence
