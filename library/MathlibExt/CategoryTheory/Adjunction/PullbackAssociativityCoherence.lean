/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Adjunction.CanonicalPullbackSquareCoherence

/-!
# Associativity of canonical pullback compositors

Both parenthesizations retain their limit-chosen pullback objects. Their component comparison is
Mathlib's `pullback.congrHom`, applied to the equality of base maps from associativity. Its
projection equations identify the three-stage canonical compositor through the three slice
adjunctions. Only pullbacks along the indicated arrows are required.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section


open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Over

universe v u

variable {C : Type u} [Category.{v} C]

/-- For `h : f = g`, the natural isomorphism `Over.pullback f ≅ Over.pullback g` has underlying
component `pullback.congrHom rfl h : pullback E.hom f ≅ pullback E.hom g` at `E : Over B`.
These are the actual limit-chosen pullback objects, with the first leg `E.hom` unchanged. -/
def pullbackOfHomEqIso {A B : C} {f g : A ⟶ B} (h : f = g)
    [HasPullbacksAlong f] [HasPullbacksAlong g] :
    Over.pullback f ≅ Over.pullback g :=
  NatIso.ofComponents
    (fun E => Over.isoMk
      (pullback.congrHom (f₁ := E.hom) rfl h)
      (by simp [pullback.congrHom]))
    (by
      intro E E' k
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · simp [Over.pullback, pullback.congrHom, Category.assoc]
      · simp [Over.pullback, pullback.congrHom, Category.assoc])

/-- For `h : f = g` and `E : Over B`, the limit-chosen equal-arrow comparison satisfies
`((pullbackOfHomEqIso h).hom.app E).left ≫ pullback.fst E.hom g = pullback.fst E.hom f`. -/
@[reassoc (attr := simp)]
theorem pullbackOfHomEqIso_hom_fst {A B : C} {f g : A ⟶ B}
    [HasPullbacksAlong f] [HasPullbacksAlong g]
    (h : f = g) (E : Over B) :
    ((pullbackOfHomEqIso h).hom.app E).left ≫ pullback.fst E.hom g =
      pullback.fst E.hom f := by
  simp [pullbackOfHomEqIso, pullback.congrHom]

/-- For `h : f = g` and `E : Over B`, the limit-chosen equal-arrow comparison satisfies
`((pullbackOfHomEqIso h).hom.app E).left ≫ pullback.snd E.hom g = pullback.snd E.hom f`. -/
@[reassoc (attr := simp)]
theorem pullbackOfHomEqIso_hom_snd {A B : C} {f g : A ⟶ B}
    [HasPullbacksAlong f] [HasPullbacksAlong g]
    (h : f = g) (E : Over B) :
    ((pullbackOfHomEqIso h).hom.app E).left ≫ pullback.snd E.hom g =
      pullback.snd E.hom f :=
  Over.w ((pullbackOfHomEqIso h).hom.app E)

/-- For composable `f,g,k`, the natural isomorphism
`Over.pullback (f ≫ (g ≫ k)) ≅ Over.pullback ((f ≫ g) ≫ k)` uses
`pullbackOfHomEqIso (Category.assoc f g k).symm`, retaining both limit-chosen pullback objects. -/
def pullbackAssociator {A B D E : C} (f : A ⟶ B) (g : B ⟶ D) (k : D ⟶ E)
    [HasPullbacksAlong f] [HasPullbacksAlong g] [HasPullbacksAlong k] :
    Over.pullback (f ≫ (g ≫ k)) ≅ Over.pullback ((f ≫ g) ≫ k) :=
  pullbackOfHomEqIso (Category.assoc f g k).symm

/-- For composable `f,g,k` and `Z` over their final codomain, the canonical compositors satisfy
`(Over.pullbackComp f (g ≫ k)).hom.app Z ≫
(Over.pullback f).map ((Over.pullbackComp g k).hom.app Z) =
(pullbackAssociator f g k).hom.app Z ≫ (Over.pullbackComp (f ≫ g) k).hom.app Z ≫
(Over.pullbackComp f g).hom.app ((Over.pullback k).obj Z)`.
Every pullback object and compositor here is Mathlib's limit-chosen one. -/
theorem pullbackComp_associativity {A B D E : C}
    (f : A ⟶ B) (g : B ⟶ D) (k : D ⟶ E)
    [HasPullbacksAlong f] [HasPullbacksAlong g] [HasPullbacksAlong k]
    (Z : Over E) :
    (Over.pullbackComp f (g ≫ k)).hom.app Z ≫
        (Over.pullback f).map ((Over.pullbackComp g k).hom.app Z) =
      (pullbackAssociator f g k).hom.app Z ≫
        (Over.pullbackComp (f ≫ g) k).hom.app Z ≫
          (Over.pullbackComp f g).hom.app ((Over.pullback k).obj Z) := by
  apply DependentBeckChevalley.pullbackTwiceChosen_over_hom_ext f g k Z
    (pbEta := ChosenPullbacksAlong.ofHasPullbacksAlong k)
  simp only [Over.comp_left, Category.assoc, ChosenPullbacksAlong.fst, ChosenPullbacksAlong.fst',
    ChosenPullbacksAlong.ofHasPullbacksAlong_mapPullbackAdj, Over.mapPullbackAdj_counit_app,
    Over.homMk_left]
  erw [CategoryTheory.DependentBeckChevalley.overPullbackMap_fst_assoc (f := f)
    ((Over.pullbackComp g k).hom.app Z)
    (pullback.fst (pullback.snd Z.hom k) g ≫ pullback.fst Z.hom k)]
  erw [Over.pullbackComp_hom_app_fst_fst g k Z]
  erw [Over.pullbackComp_hom_app_fst_fst f (g ≫ k) Z]
  erw [Over.pullbackComp_hom_app_fst_fst_assoc f g ((Over.pullback k).obj Z)
    (pullback.fst Z.hom k)]
  erw [Over.pullbackComp_hom_app_fst_fst (f ≫ g) k Z]
  exact (pullbackOfHomEqIso_hom_fst (Category.assoc f g k).symm Z).symm

end CategoryTheory.Over
