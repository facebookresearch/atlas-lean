/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.PointStalk
public import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ModuleEmbedding.GabrielPopescu
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit

/-!
# Sheaves of modules as an exact image of a category with enough projectives

If sections of sheaves of modules on a ringed site are determined by their restrictions to a small
family of objects, then there is an exact functor, with a right inverse, to the category of sheaves
of modules from an abelian category with enough projectives that sends projective objects to sheaves
of modules with projective stalks.
-/

open CategoryTheory Limits Opposite GrothendieckTopology

universe u u₁

noncomputable section

namespace SheafOfModules

variable {C : Type u₁} [Category.{u} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The sheaf of modules associated to the free presheaf of modules on a representable presheaf. -/
private def freeYonedaSheaf (X : C) : SheafOfModules.{u} R :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).obj
    ((PresheafOfModules.free R.obj).obj (yoneda.obj X))

variable {R}

/-- Maps from `freeYonedaSheaf R X` are sections over `X`. -/
private def freeYonedaSheafEquiv {X : C} {M : SheafOfModules.{u} R} :
    (freeYonedaSheaf R X ⟶ M) ≃ M.val.obj (op X) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ M).trans
    PresheafOfModules.freeYonedaEquiv

private theorem freeYonedaSheafEquiv_comp {X : C} {M N : SheafOfModules.{u} R}
    (f : freeYonedaSheaf R X ⟶ M) (g : M ⟶ N) :
    freeYonedaSheafEquiv (f ≫ g) = (g.val.app (op X)).hom (freeYonedaSheafEquiv f) :=
  congrArg PresheafOfModules.freeYonedaEquiv
    ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv_naturality_right f g)

private instance ab5_presheafOfModules (R₀ : Cᵒᵖ ⥤ RingCat.{u}) :
    AB5OfSize.{u, u} (PresheafOfModules.{u} R₀) :=
  ⟨fun J _ _ ↦ ⟨⟨fun _ _ _ ↦ ⟨fun {F} ↦
    have : PreservesLimit F (colim (J := J) ⋙ PresheafOfModules.toPresheaf R₀) :=
      preservesLimit_of_natIso _ (preservesColimitNatIso (PresheafOfModules.toPresheaf R₀)).symm
    preservesLimit_of_reflects_of_preserves _ (PresheafOfModules.toPresheaf R₀)⟩⟩⟩⟩

private instance hasFilteredColimits : HasFilteredColimitsOfSize.{u, u} (SheafOfModules.{u} R) :=
  ⟨fun _ ↦ inferInstance⟩

private instance ab5_sheafOfModules : AB5OfSize.{u, u} (SheafOfModules.{u} R) :=
  ⟨fun K _ _ ↦ (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).hasExactColimitsOfShape K⟩

section generator

variable {I : Type u} (U : I → C)

private instance hasCoproducts : HasCoproductsOfShape I (SheafOfModules.{u} R) :=
  HasColimitsOfSize.has_colimits_of_shape.{u, u} (Discrete I)

variable (R) in
/-- The coproduct of the sheaves of modules `freeYonedaSheaf R (U i)`. -/
private def generatorOfFamily : SheafOfModules.{u} R := ∐ fun i => freeYonedaSheaf R (U i)

variable {U}

/-- If sections of sheaves of modules are determined by their restrictions to the objects `U i`,
then `generatorOfFamily R U` is a separator. -/
private theorem isSeparator_generatorOfFamily
    (hU : ∀ (M : SheafOfModules.{u} R) (V : C) (m m' : M.val.obj (op V)),
      (∀ (i : I) (f : U i ⟶ V), (M.val.map f.op).hom m = (M.val.map f.op).hom m') → m = m') :
    IsSeparator (generatorOfFamily R U) := by
  refine (isSeparator_sigma _).2 fun M N f g h => ?_
  apply SheafOfModules.hom_ext
  ext V m
  obtain ⟨V⟩ := V
  apply hU N V
  intro i a
  let x : M.val.obj (op (U i)) := (M.val.map a.op).hom m
  have h₁ := congrArg freeYonedaSheafEquiv (h _ ⟨i⟩ (freeYonedaSheafEquiv.symm x))
  rw [freeYonedaSheafEquiv_comp, freeYonedaSheafEquiv_comp, Equiv.apply_symm_apply] at h₁
  exact (PresheafOfModules.naturality_apply f.val a.op m).symm.trans
    (h₁.trans (PresheafOfModules.naturality_apply g.val a.op m))

variable [LocallySmall.{u} (Sheaf J AddCommGrpCat.{u})]

omit [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
private instance locallySmall_sheafOfModules : LocallySmall.{u} (SheafOfModules.{u} R) :=
  locallySmall_of_faithful (toSheaf R)

private theorem isGrothendieckAbelian_of_family
    (hU : ∀ (M : SheafOfModules.{u} R) (V : C) (m m' : M.val.obj (op V)),
      (∀ (i : I) (f : U i ⟶ V), (M.val.map f.op).hom m = (M.val.map f.op).hom m') → m = m') :
    IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) where
  hasSeparator := ⟨_, isSeparator_generatorOfFamily hU⟩

section projective

omit [LocallySmall.{u} (Sheaf J AddCommGrpCat.{u})] in
/-- Maps from `generatorOfFamily R U` to a skyscraper sheaf of modules lift along epimorphisms of
modules over the stalk of the sheaf of rings. -/
private theorem generatorOfFamily_lift_skyscraper (Φ : Point.{u} J)
    {T T' : ModuleCat.{u} (pointRing Φ R)} (g : T ⟶ T') [Epi g]
    (h : generatorOfFamily R U ⟶ (skyscraperModuleFunctor Φ).obj T') :
    ∃ h' : generatorOfFamily R U ⟶ (skyscraperModuleFunctor Φ).obj T,
      h' ≫ (skyscraperModuleFunctor Φ).map g = h := by
  have hg : Function.Surjective g.hom := (ModuleCat.epi_iff_surjective g).1 inferInstance
  have hi (i : I) : ∃ h' : freeYonedaSheaf R (U i) ⟶ (skyscraperModuleFunctor Φ).obj T,
      h' ≫ (skyscraperModuleFunctor Φ).map g =
        Sigma.ι (fun i => freeYonedaSheaf R (U i)) i ≫ h := by
    let t' : Φ.fiber.obj (U i) → T' :=
      freeYonedaSheafEquiv (Sigma.ι (fun i => freeYonedaSheaf R (U i)) i ≫ h)
    let t : ((skyscraperModuleFunctor Φ).obj T).val.obj (op (U i)) :=
      fun x : Φ.fiber.obj (U i) => (hg (t' x)).choose
    refine ⟨freeYonedaSheafEquiv.symm t, freeYonedaSheafEquiv.injective ?_⟩
    rw [freeYonedaSheafEquiv_comp, Equiv.apply_symm_apply]
    funext x
    exact (hg (t' x)).choose_spec
  choose h' hh' using hi
  refine ⟨Sigma.desc h', Sigma.hom_ext _ _ fun i => ?_⟩
  exact (Sigma.ι_comp_desc_assoc h' i _).trans (hh' i)

-- Let `R` be a sheaf of rings on a site whose category of abelian sheaves is locally small, and let
-- `U` be a small family of objects of the site such that two sections of a sheaf of modules over an
-- object `V` are equal if their restrictions along all morphisms `U i ⟶ V` are equal. Then there
-- are an abelian category `A` with enough projectives, an exact additive functor `a` from `A` to
-- sheaves of modules over `R` and an additive functor `r` from sheaves of modules over `R` to `A`
-- such that `r` followed by `a` is isomorphic to the identity and, for every projective object `P`
-- of `A`, the stalk of `a.obj P` at every point of the site is a projective module.
public theorem exists_projective_source
    (hU : ∀ (M : SheafOfModules.{u} R) (V : C) (m m' : M.val.obj (op V)),
      (∀ (i : I) (f : U i ⟶ V), (M.val.map f.op).hom m = (M.val.map f.op).hom m') → m = m') :
    ∃ (A : Type (u + 1)) (_ : Category.{u} A) (_ : Abelian A) (_ : EnoughProjectives A)
      (a : A ⥤ SheafOfModules.{u} R) (r : SheafOfModules.{u} R ⥤ A) (_ : a.Additive)
      (_ : r.Additive) (_ : PreservesFiniteLimits a) (_ : PreservesFiniteColimits a)
      (_ : r ⋙ a ≅ 𝟭 (SheafOfModules.{u} R)),
      ∀ P : A, Projective P → ∀ Φ : Point.{u} J,
        Projective ((stalkFunctor Φ (R := R)).obj (a.obj P)) := by
  have := isGrothendieckAbelian_of_family hU
  let e := ShrinkHoms.equivalence.{u} (SheafOfModules.{u} R)
  let G := e.functor.obj (generatorOfFamily R U)
  have hG : IsSeparator G := (isSeparator_generatorOfFamily hU).of_equivalence e
  let a := IsGrothendieckAbelian.tensorObj G ⋙ e.inverse
  let r := e.functor ⋙ preadditiveCoyonedaObj G
  let adj : a ⊣ r := (IsGrothendieckAbelian.tensorObjPreadditiveCoyonedaObjAdjunction G).comp
    e.symm.toAdjunction
  have : (preadditiveCoyonedaObj G).Full := IsGrothendieckAbelian.GabrielPopescu.full G hG
  have : (preadditiveCoyonedaObj G).Faithful :=
    (isSeparator_iff_faithful_preadditiveCoyonedaObj G).1 hG
  have : PreservesFiniteLimits (IsGrothendieckAbelian.tensorObj G) :=
    IsGrothendieckAbelian.GabrielPopescu.preservesFiniteLimits G hG
  have ha₁ : PreservesFiniteLimits a := comp_preservesFiniteLimits _ _
  have ha₂ : PreservesFiniteColimits a :=
    have := adj.leftAdjoint_preservesColimits
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} a
  have hr : PreservesFiniteLimits r :=
    have := adj.rightAdjoint_preservesLimits
    PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} r
  have ha₃ : a.Additive := Functor.additive_of_preserves_binary_products a
  have hr₂ : r.Additive := Functor.additive_of_preserves_binary_products r
  refine ⟨_, inferInstance, inferInstance, inferInstance, a, r, ha₃, hr₂, ha₁, ha₂,
    asIso adj.counit, fun P hP Φ => ?_⟩
  have h : (skyscraperModuleFunctor Φ (R := R) ⋙ r).PreservesEpimorphisms := by
    constructor
    intro T T' g hg
    rw [ModuleCat.epi_iff_surjective]
    intro x
    obtain ⟨y, hy⟩ := generatorOfFamily_lift_skyscraper Φ g (e.functor.preimage x)
    exact ⟨e.functor.map y, (e.functor.map_comp _ _).symm.trans
      ((congrArg e.functor.map hy).trans (e.functor.map_preimage x))⟩
  exact (adj.comp (stalkSkyscraperAdjunction Φ)).map_projective P hP

end projective

end generator

end SheafOfModules
