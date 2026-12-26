/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Sites.CanonicalSheafCover
import MathlibExt.CategoryTheory.Sites.SheafYonedaEffectiveEpi
import MathlibExt.CategoryTheory.Sites.TrivialCoverEvaluation
import Mathlib.CategoryTheory.Topos.Sheaf

/-!
# Consumers of sheaf presentations and covers

These examples keep the site, coefficient, and indexing universes independent.
They exercise actual cocone legs, gluing and its inverse, supplied pullback
squares, and selections retaining original family domains. The represented
presentation examples assume neither weak sheafification nor colimits of the
whole sheaf category.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w z t s

namespace MathlibExtTest.CategoryTheory.Sites.SheafPresentationTests

variable {C : Type u} [Category.{v} C]

section Represented

variable (J : GrothendieckTopology C) [J.Subcanonical]
  (X Y Z : Sheaf J (Type (max w v)))

-- The same actual cocone is colimiting after inclusion into presheaves.
example (f g : X.obj ⟶ Y.obj)
    (h : ∀ j : X.obj.Elementsᵒᵖ,
      ((Sheaf.representableColimitPresentation.{w} J X).ι.app j).hom ≫ f =
        ((Sheaf.representableColimitPresentation.{w} J X).ι.app j).hom ≫ g) :
    f = g :=
  (Sheaf.representableCoconeIsColimitUnderlying.{w} J X).hom_ext h

-- Descent of a cocone induced by a map recovers that map, without sheafification.
example (f : X ⟶ Y) :
    let P := Sheaf.representableColimitPresentation.{w} J X
    let c : Cocone P.diag :=
      { pt := Y, ι := P.ι ≫ (Functor.const X.obj.Elementsᵒᵖ).map f }
    P.isColimit.desc c = f := by
  let P := Sheaf.representableColimitPresentation.{w} J X
  let c : Cocone P.diag :=
    { pt := Y, ι := P.ι ≫ (Functor.const X.obj.Elementsᵒᵖ).map f }
  change P.isColimit.desc c = f
  exact (P.isColimit.uniq c f (fun _ ↦ rfl)).symm

-- Composition and the induced map of indexing categories commute on actual legs.
example (f : X ⟶ Y) (g : Y ⟶ Z) (j : X.obj.Elementsᵒᵖ) :
    ((Sheaf.representableColimitPresentation.{w} J X).ι.app j ≫ f) ≫ g =
      (Sheaf.representableColimitPresentation.{w} J Z).ι.app
        ((NatTrans.mapElements (f ≫ g).hom).op.obj j) := by
  rw [Category.assoc]
  exact Sheaf.representableColimitPresentation_ι_natural.{w} J (f ≫ g) j

-- The leg is the literal inverse-Yoneda map of the element indexing it.
example (j : X.obj.Elementsᵒᵖ) :
    (Sheaf.representableColimitPresentation.{w} J X).ι.app j =
      J.uliftYonedaEquiv.symm j.unop.val :=
  Sheaf.representableColimitPresentation_ι_eq.{w} J X j

-- The underlying leg uses the represented-sheaf comparison, not a replacement map.
example (j : X.obj.Elementsᵒᵖ) :
    ((Sheaf.representableColimitPresentation.{w} J X).ι.app j).hom =
      (J.uliftYonedaCompSheafToPresheaf.{w}.app j.unop.obj.unop).hom ≫
        (Functor.Elements.uliftYonedaCocone X.obj).ι.app j :=
  Sheaf.representableColimitPresentation_ι_hom.{w} J X j

-- Descent is computed at every section, not just at an identity probe.
example (c : Cocone (Sheaf.representableColimitPresentation.{w} J X).diag)
    (j : X.obj.Elementsᵒᵖ) :
    ((Sheaf.representableColimitPresentation.{w} J X).isColimit.desc c).hom.app
        j.unop.obj j.unop.val = J.uliftYonedaEquiv (c.ι.app j) :=
  Sheaf.representableColimitPresentation_desc_section.{w} J X c j

example (V : C) :
    let R := J.uliftYoneda.{w}.obj V
    let j : R.obj.Elementsᵒᵖ :=
      op (Functor.elementsMk _ (op V) (ULift.up.{w, v} (𝟙 V)))
    (Sheaf.representableColimitPresentation.{w} J R).ι.app j = 𝟙 R :=
  Sheaf.representableColimitPresentation_uliftYoneda_identity.{w} J V

end Represented

section Sheafified

-- This presentation is available on any site; subcanonicity is absent.
variable (J : GrothendieckTopology C) [HasWeakSheafify J (Type (max w v))]
  (X : Sheaf J (Type (max w v)))

example (c : Cocone (Sheaf.sheafifiedRepresentableColimitPresentation.{w} J X).diag)
    (j : X.obj.Elementsᵒᵖ) :
    (Sheaf.sheafifiedRepresentableColimitPresentation.{w} J X).ι.app j ≫
        (Sheaf.sheafifiedRepresentableColimitPresentation.{w} J X).isColimit.desc c =
      c.ι.app j :=
  (Sheaf.sheafifiedRepresentableColimitPresentation.{w} J X).isColimit.fac c j

-- This is the chosen sheafification map followed by its counit.
example (j : X.obj.Elementsᵒᵖ) :
    (Sheaf.sheafifiedRepresentableColimitPresentation.{w} J X).ι.app j =
      (presheafToSheaf J (Type (max w v))).map
        ((Functor.Elements.uliftYonedaCocone X.obj).ι.app j) ≫
      (sheafificationNatIso J (Type (max w v))).inv.app X :=
  Sheaf.sheafifiedRepresentableColimitPresentation_ι.{w} J X j

end Sheafified

section SiteCovers

-- No smallness, coproduct, or sheafification premise is available in this section.
variable (J : GrothendieckTopology C) [J.Subcanonical]
  {I : Type t} (U : I → C) {V : C} (π : (i : I) → U i ⟶ V)
  (hπ : Sieve.ofArrows U π ∈ J V)

-- Restricting and then gluing recovers a map out of the represented target.
example (W : Sheaf J (Type (max v w))) (f : J.uliftYoneda.{w}.obj V ⟶ W) :
    let e := fun i ↦ J.uliftYoneda.map (π i) ≫ f
    let he := fun {Z : Sheaf J (Type (max v w))} (i j : I)
      (g₁ : Z ⟶ J.uliftYoneda.obj (U i)) (g₂ : Z ⟶ J.uliftYoneda.obj (U j))
      (h : g₁ ≫ J.uliftYoneda.map (π i) = g₂ ≫ J.uliftYoneda.map (π j)) ↦
        by simpa only [e, ← Category.assoc] using congrArg (fun a ↦ a ≫ f) h
    J.uliftYonedaCoverGlue U π hπ W e he = J.uliftYonedaEquiv f := by
  dsimp only
  apply Eq.symm
  apply J.uliftYonedaCoverGlue_unique
  intro i
  exact J.uliftYonedaEquiv_naturality f (π i)

-- The gluing inverse commutes with every target-sheaf morphism.
example (W W' : Sheaf J (Type (max v w))) (f : W ⟶ W')
    (e : (i : I) → J.uliftYoneda.{w}.obj (U i) ⟶ W)
    (he : ∀ {Z : Sheaf J (Type (max v w))} (i j : I)
      (g₁ : Z ⟶ J.uliftYoneda.obj (U i)) (g₂ : Z ⟶ J.uliftYoneda.obj (U j)),
      g₁ ≫ J.uliftYoneda.map (π i) = g₂ ≫ J.uliftYoneda.map (π j) →
        g₁ ≫ e i = g₂ ≫ e j) :
    let he' := fun {Z : Sheaf J (Type (max v w))} (i j : I)
      (g₁ : Z ⟶ J.uliftYoneda.obj (U i)) (g₂ : Z ⟶ J.uliftYoneda.obj (U j))
      (h : g₁ ≫ J.uliftYoneda.map (π i) = g₂ ≫ J.uliftYoneda.map (π j)) ↦
        by simpa only [← Category.assoc] using
          congrArg (fun a ↦ a ≫ f) (he i j g₁ g₂ h)
    f.hom.app (op V) (J.uliftYonedaCoverGlue U π hπ W e he) =
      J.uliftYonedaCoverGlue U π hπ W' (fun i ↦ e i ≫ f) he' := by
  dsimp only
  apply J.uliftYonedaCoverGlue_unique
  intro i
  calc
    W'.obj.map (π i).op (f.hom.app (op V) (J.uliftYonedaCoverGlue U π hπ W e he)) =
        f.hom.app (op (U i))
          (W.obj.map (π i).op (J.uliftYonedaCoverGlue U π hπ W e he)) :=
      (f.hom.naturality_apply (π i).op _).symm
    _ = f.hom.app (op (U i)) (J.uliftYonedaEquiv (e i)) :=
      congrArg (fun a ↦ f.hom.app (op (U i)) a)
        (J.uliftYonedaCoverGlue_restrict U π hπ W e he i)
    _ = J.uliftYonedaEquiv (e i ≫ f) := (J.uliftYonedaEquiv_comp (e i) f).symm

end SiteCovers

section TrivialEvaluation

-- The bottom and top topologies probe the exact trivial-cover boundary.
example (V : C) : (⊥ : GrothendieckTopology C).IsCoverTrivialAt V := by
  intro S hS
  exact hS

example (V : C) : ¬ (⊤ : GrothendieckTopology C).IsCoverTrivialAt V := by
  intro h
  have hEmpty : (⊥ : Sieve V) = ⊤ := h _ (by trivial)
  have hid : (⊥ : Sieve V) (𝟙 V) := hEmpty ▸ (by trivial)
  exact hid

-- The coverage condition is sufficient without a sheafification premise.
example (K : Coverage C) (V : C)
    (hK : ∀ (R : Presieve V), R ∈ K V → Sieve.generate R = ⊤) :
    K.toGrothendieck.IsCoverTrivialAt V :=
  K.toGrothendieck_isCoverTrivialAt_of_generate_eq_top V hK

variable (J : GrothendieckTopology C) [HasWeakSheafify J (Type (max u v z))]
  {V : C} (hV : J.IsCoverTrivialAt V)
  {P Q R : Cᵒᵖ ⥤ Type (max u v z)}

example (x : P.obj (op V)) :
    (hV.sheafifySectionEquiv P).symm ((CategoryTheory.toSheafify J P).app (op V) x) = x :=
  (hV.sheafifySectionEquiv P).symm_apply_apply x

example (x : (CategoryTheory.sheafify J P).obj (op V)) :
    (CategoryTheory.toSheafify J P).app (op V) ((hV.sheafifySectionEquiv P).symm x) = x :=
  (hV.sheafifySectionEquiv P).apply_symm_apply x

example (f : P ⟶ Q) (g : Q ⟶ R)
    (x : (CategoryTheory.sheafify J P).obj (op V)) :
    (hV.sheafifySectionEquiv R).symm
        ((CategoryTheory.sheafifyMap J (f ≫ g)).app (op V) x) =
      g.app (op V) (f.app (op V) ((hV.sheafifySectionEquiv P).symm x)) := by
  calc
    _ = (f ≫ g).app (op V) ((hV.sheafifySectionEquiv P).symm x) :=
      hV.sheafifySectionEquiv_symm_naturality (f ≫ g) x
    _ = _ := ConcreteCategory.congr_hom (NatTrans.comp_app f g (op V)) _

-- An actual lift through an epi is supplied by the projective represented sheaf.
example [J.Subcanonical] {A B : Sheaf J (Type (max u v z))}
    (f : J.uliftYoneda.{max u z}.obj V ⟶ B) (e : A ⟶ B) [Epi e] :
    let _ : Projective (J.uliftYoneda.{max u z}.obj V) := hV.projective_uliftYoneda
    Projective.factorThru f e ≫ e = f := by
  let _ : Projective (J.uliftYoneda.{max u z}.obj V) := hV.projective_uliftYoneda
  dsimp only
  exact Projective.factorThru_comp f e

end TrivialEvaluation

section ImageSelection

variable {J : GrothendieckTopology C} {I : Type t}
  {X : Sheaf J (Type s)} {U : I → Sheaf J (Type s)} {p : (i : I) → U i ⟶ X}
  (S : SheafImageRangeSelection U p)

-- The selected family has exactly the original range of image subobjects.
example :
    Set.range (fun k : S.Index ↦ Subobject.mk (Sheaf.imageι (S.arrows k))) =
      Set.range (fun i : I ↦ Subobject.mk (Sheaf.imageι (p i))) :=
  S.image_range

-- The comparison starts at the original domain, not at an image replacement.
example (i : I) :
    (Sheaf.toImage (p i) ≫ (S.imageIso i).hom) ≫
        Sheaf.imageι (S.arrows (S.index i)) = p i := by
  simp only [Category.assoc, S.imageIso_hom_comp, Sheaf.toImage_ι]

example (i : I) :
    (Sheaf.toImage (S.arrows (S.index i)) ≫ (S.imageIso i).inv) ≫
        Sheaf.imageι (p i) = S.arrows (S.index i) := by
  simp only [Category.assoc, S.imageIso_inv_comp, Sheaf.toImage_ι]

example (i : I) : (S.imageIso i).hom ≫ (S.imageIso i).inv = 𝟙 _ :=
  (S.imageIso i).hom_inv_id

-- The conclusion is about the coproduct of selected original domains.
example [EffectiveEpiFamily U p] [HasCoproduct S.objects] :
    Epi (Sigma.desc S.arrows) :=
  S.epi_sigmaDesc_of_effectiveEpiFamily

-- Selecting original arrows cannot introduce indices when the input is empty.
example [IsEmpty I] : IsEmpty S.Index :=
  ⟨fun k ↦ isEmptyElim (S.select k)⟩

-- Repeated identity arrows may have an arbitrarily large index universe.
example [Nonempty I]
    (S : SheafImageRangeSelection (fun _ : I ↦ X) (fun _ ↦ 𝟙 X))
    [HasCoproduct S.objects] : Epi (Sigma.desc S.arrows) := by
  apply S.epi_sigmaDesc
  intro Z f g h
  obtain ⟨i⟩ := ‹Nonempty I›
  simpa only [Category.id_comp] using h i

-- An actual classifier supplies the size bound; it is not assumed to supply a cover.
example [EssentiallySmall.{s} C] [LocallySmall.{s} (Sheaf J (Type s))] :
    SheafImageRangeSelection U p := by
  let _ : Small.{s} (Subobject X) := smallSubobjectOfClassifier X
  exact sheafImageRangeSelection U p

end ImageSelection

section ChosenPullbacks

variable (J : GrothendieckTopology C) [J.Subcanonical]
  {I : Type t} (U : I → Sheaf J (Type max u v w))
  (X : Sheaf J (Type max u v w)) (p : (i : I) → U i ⟶ X)
  (hlocal : ∀ (V : C) (x : J.uliftYoneda.{max u w}.obj V ⟶ X),
    ∃ R : Sieve V, R ∈ J V ∧
      ∀ ⦃W : C⦄ (g : W ⟶ V), R g →
        ∃ (i : I) (y : J.uliftYoneda.{max u w}.obj W ⟶ U i),
          J.uliftYoneda.map g ≫ x = y ≫ p i)
  {Y : Sheaf J (Type max u v w)} (f : Y ⟶ X)
  (Q : I → Sheaf J (Type max u v w))
  (a : (i : I) → Q i ⟶ U i) (q : (i : I) → Q i ⟶ Y)
  (hQ : ∀ i, IsPullback (a i) (q i) (p i) f)

-- This direction needs only the particular coproduct, even for an unbounded index.
example [HasCoproduct U] : Epi (Sigma.desc p) :=
  J.epi_sigmaDesc_of_uliftYoneda_locally_factors U X p hlocal

-- The supplied squares need not use the library's chosen pullback objects.
example (V : C) (x : J.uliftYoneda.{max u w}.obj V ⟶ Y) :
    ∃ R : Sieve V, R ∈ J V ∧
      ∀ ⦃W : C⦄ (g : W ⟶ V), R g →
        ∃ (i : I) (y : J.uliftYoneda.{max u w}.obj W ⟶ Q i),
          J.uliftYoneda.map g ≫ x = y ≫ q i :=
  J.uliftYoneda_locally_factors_pullback U X p hlocal f Q a q hQ V x

example [Small.{max u v w} I] [HasSheafify J (Type max u v w)] :
    Sieve.ofArrows Q q ∈ Sheaf.canonicalTopology (Sheaf J (Type max u v w)) Y :=
  J.canonicalCover_of_uliftYoneda_locally_factors Q Y q
    (J.uliftYoneda_locally_factors_pullback U X p hlocal f Q a q hQ)

end ChosenPullbacks

section CanonicalCriteria

variable (J : GrothendieckTopology C) [J.Subcanonical]
  [HasSheafify J (Type max u v w)]
  {I : Type t} [Small.{max u v w} I]
  (U : I → Sheaf J (Type max u v w)) (X : Sheaf J (Type max u v w))
  (p : (i : I) → U i ⟶ X)

local instance instTestHasCoproduct : HasCoproduct U := by
  letI : HasColimitsOfShape (Discrete I) (Type max u v w) :=
    Types.hasColimitsOfShape (J := Discrete I)
  let h : HasColimitsOfShape (Discrete I) (Sheaf J (Type max u v w)) :=
    Sheaf.instHasColimitsOfShape (J := J) (K := Discrete I)
  exact h.has_colimit (Discrete.functor U)

-- The iff uses exactly the value-universe bound and the covering-sieve condition.
example :
    Epi (Sigma.desc p) ↔
      (∀ (V : C) (x : J.uliftYoneda.{max u w}.obj V ⟶ X),
        ∃ R : Sieve V, R ∈ J V ∧
          ∀ ⦃W : C⦄ (g : W ⟶ V), R g →
            ∃ (i : I) (y : J.uliftYoneda.{max u w}.obj W ⟶ U i),
              J.uliftYoneda.map g ≫ x = y ≫ p i) :=
  J.epi_sigmaDesc_iff_uliftYoneda_locally_factors (ι := I) U X p

example [Epi (Sigma.desc p)] (V : C) (x : J.uliftYoneda.{max u w}.obj V ⟶ X) :
    ∃ R : Sieve V, R ∈ J V ∧
      ∀ ⦃W : C⦄ (g : W ⟶ V), R g →
        ∃ (i : I) (y : J.uliftYoneda.{max u w}.obj W ⟶ U i),
          J.uliftYoneda.map g ≫ x = y ≫ p i :=
  J.uliftYoneda_locally_factors_of_epi_sigmaDesc (ι := I) U X p V x

-- The canonical cover consists of the actual category-of-elements legs.
example :
    Sieve.ofArrows
      (fun j : X.obj.Elementsᵒᵖ ↦
        (Sheaf.representableColimitPresentation.{max u w} J X).diag.obj j)
      (fun j ↦ (Sheaf.representableColimitPresentation.{max u w} J X).ι.app j) ∈
      Sheaf.canonicalTopology (Sheaf J (Type max u v w)) X :=
  J.canonicalCover_representableColimitPresentation X

end CanonicalCriteria

section CoverSelection

variable (J : GrothendieckTopology C) [J.Subcanonical]
  [HasSheafify J (Type max u v w)]
  {I : Type t} (U : I → C) {V : C} (π : (i : I) → U i ⟶ V)
  (hπ : Sieve.ofArrows U π ∈ J V)
  [Small.{max u v w} (Subobject (J.uliftYoneda.{max u w}.obj V))]

-- A site cover with an unbounded original index gives a small canonical cover
-- by selected original represented domains and arrows.
example :
    let S := sheafImageRangeSelection
      (fun i ↦ J.uliftYoneda.{max u w}.obj (U i)) (fun i ↦ J.uliftYoneda.map (π i))
    Sieve.ofArrows S.objects S.arrows ∈
      Sheaf.canonicalTopology (Sheaf J (Type max u v w)) (J.uliftYoneda.{max u w}.obj V) := by
  let _ : EffectiveEpiFamily (fun i ↦ J.uliftYoneda.{max u w}.obj (U i))
      (fun i ↦ J.uliftYoneda.map (π i)) := J.effectiveEpiFamily_uliftYoneda_of_mem U π hπ
  exact (sheafImageRangeSelection
    (fun i ↦ J.uliftYoneda.{max u w}.obj (U i))
    (fun i ↦ J.uliftYoneda.map (π i))).canonicalCover

end CoverSelection

end MathlibExtTest.CategoryTheory.Sites.SheafPresentationTests
