/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmallEtaleLocallyConstant

/-!
# Naturality of the constant sheaf on the small étale site in the coefficients

For a scheme `X`, a ring `R : Type (u + 1)` and `R`-modules `M` and `M'`, a morphism
`f : ULift M ⟶ ULift M'` of coefficients induces

* `AlgebraicGeometry.Scheme.Etale.locallyConstantModuleSheafMap`: the morphism of sheaves of
  locally constant functions given by postcomposition with `f`;

and `AlgebraicGeometry.Scheme.Etale.constantSheafIsoLocallyConstantModule_hom_naturality` says that
the identification of the constant sheaf with the sheaf of locally constant functions
(`AlgebraicGeometry.Scheme.Etale.constantSheafIsoLocallyConstantModule`) is natural in the
coefficients.

`AlgebraicGeometry.Scheme.Etale.constantSheafIsoLocallyConstant_spec` collects, clause by clause,
the description of the constant sheaf on the small étale site: the sheaf of locally constant
functions and its identification with the functor of points of the constant scheme, the
identification of the constant sheaf with it through the constant-function map, both for a type
and for a module, and the naturality of the module version.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Etale

variable (X : Scheme.{u}) {R : Type (u + 1)} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]
  {M' : Type u} [AddCommGroup M'] [Module R M']

/-- The morphism of sheaves of locally constant functions on the small étale site induced by a
morphism `f` of coefficients: postcomposition with `f`. -/
def locallyConstantModuleSheafMap
    (f : ModuleCat.of R (ULift.{u + 1} M) ⟶ ModuleCat.of R (ULift.{u + 1} M')) :
    locallyConstantModuleSheaf X R M ⟶ locallyConstantModuleSheaf X R M' :=
  ⟨{ app U := ModuleCat.ofHom
        { toFun s := ULift.up (s.down.map fun m ↦ (f.hom (ULift.up m)).down)
          map_add' s t := ULift.ext (LocallyConstant.ext fun x ↦
            congr_arg ULift.down (map_add f.hom (ULift.up (s.down x)) (ULift.up (t.down x))))
          map_smul' r s := ULift.ext (LocallyConstant.ext fun x ↦
            congr_arg ULift.down (map_smul f.hom r (ULift.up (s.down x)))) }
     naturality U V g := by
       ext s
       rfl }⟩

-- Through the unit of sheafification, the sheafification of `φ` followed by the inverse of
-- `sheafificationIso` is `φ`, for sheaves with values in any category `A`.
@[reassoc]
lemma toSheafify_comp_map_comp_sheafificationIso_inv {A : Type*} [Category A]
    [HasWeakSheafify X.smallEtaleTopology A] {P : X.Etaleᵒᵖ ⥤ A}
    {F : Sheaf X.smallEtaleTopology A} (φ : P ⟶ F.obj) :
    toSheafify X.smallEtaleTopology P ≫
      ((presheafToSheaf X.smallEtaleTopology _).map φ ≫ (sheafificationIso F).inv).hom = φ := by
  rw [ObjectProperty.FullSubcategory.comp_hom, sheafificationIso_inv_hom, isoSheafify_inv]
  rw [← sheafifyMap.eq_def, ← toSheafify_naturality_assoc, toSheafify_sheafifyLift,
    Category.comp_id]

-- The isomorphism `constantSheafIsoLocallyConstant` restricts to the canonical map from the
-- constant presheaf, sending a value to its constant function.
@[reassoc]
lemma toSheafify_comp_constantSheafIsoLocallyConstant_hom (N : Type u) :
    toSheafify X.smallEtaleTopology _ ≫ (constantSheafIsoLocallyConstant X N).hom.hom =
      constToLocallyConstant X N :=
  toSheafify_comp_map_comp_sheafificationIso_inv X (F := locallyConstantSheaf X N)
    (constToLocallyConstant X N)

-- The isomorphism `constantSheafIsoLocallyConstantModule` restricts to the canonical map from the
-- constant presheaf, sending a value to its constant function.
@[reassoc]
lemma toSheafify_comp_constantSheafIsoLocallyConstantModule_hom :
    toSheafify X.smallEtaleTopology _ ≫ (constantSheafIsoLocallyConstantModule X R M).hom.hom =
      constToLocallyConstantModule X R M :=
  toSheafify_comp_map_comp_sheafificationIso_inv X (F := locallyConstantModuleSheaf X R M)
    (constToLocallyConstantModule X R M)

/-- The identification of the constant sheaf of `R`-modules with the sheaf of locally constant
functions is natural in the coefficients. -/
theorem constantSheafIsoLocallyConstantModule_hom_naturality
    (f : ModuleCat.of R (ULift.{u + 1} M) ⟶ ModuleCat.of R (ULift.{u + 1} M')) :
    (constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} R)).map f ≫
        (constantSheafIsoLocallyConstantModule X R M').hom =
      (constantSheafIsoLocallyConstantModule X R M).hom ≫ locallyConstantModuleSheafMap X f := by
  ext1
  apply sheafify_hom_ext _ _ _ (locallyConstantModuleSheaf X R M').property
  simp only [ObjectProperty.FullSubcategory.comp_hom, constantSheaf, Functor.comp_map]
  rw [← toSheafify_naturality_assoc, toSheafify_comp_constantSheafIsoLocallyConstantModule_hom,
    toSheafify_comp_constantSheafIsoLocallyConstantModule_hom_assoc]
  ext U s
  rfl

variable (R M) in
/-- **The constant sheaf on the small étale site.** Let `X` be a scheme and `N` a type. For `U`
étale over `X` let `LC(U, N)` be the type of locally constant functions from the underlying
topological space of `U` to `N`.

1. The presheaf `U ↦ LC(U, N)` on the small étale site of `X`, with restriction by composition
   (`locallyConstantPresheaf`), is a sheaf. Its isomorphism `locallyConstantPresheafIso` with the
   presheaf `U ↦ Hom_X(U, ∐_N X)` represented by the constant `X`-scheme on `N` is, on each `U`,
   the inverse of the bijection `AlgebraicGeometry.Scheme.constantHomEquiv` between `X`-morphisms
   `U → ∐_N X` and `LC(U, N)`.
2. The isomorphism `constantSheafIsoLocallyConstant` from the constant sheaf on `N` (the
   sheafification of the constant presheaf with value `N`) to the sheaf `U ↦ LC(U, N)`, composed
   with the unit of sheafification, is the map from the constant presheaf sending `n ∈ N` to the
   constant function with value `n`.
3. Let `R` be a ring and `M` an `R`-module. Universe convention: `M : Type u` and
   `R : Type (u + 1)`, sheaves of `R`-modules take values in `ModuleCat.{u + 1} R`, and `M` and
   each `LC(U, M)` enter lifted to universe `u + 1` by `ULift`. Then:
   * the presheaf `U ↦ LC(U, M)` with the pointwise `R`-module structure
     (`locallyConstantModulePresheaf`) is a sheaf of `R`-modules;
   * the isomorphism `constantSheafIsoLocallyConstantModule` from the constant sheaf of `R`-modules
     on `M` to it, composed with the unit of sheafification, is the map sending `m ∈ M` to the
     constant function with value `m`;
   * it is natural in `M`: for every `R`-module `M' : Type u` and `R`-linear map `f : M → M'`, the
     map of constant sheaves induced by `f`, followed by the isomorphism for `M'`, is the
     isomorphism for `M` followed by `locallyConstantModuleSheafMap`, whose component at `U`
     sends `s` to `f ∘ s`.

Source: The Stacks Project, Remark 59.23.2 (Tag 03P5), with Lemma 59.15.8 (Tag 03O3), for an
abstract group `G`: the sheafification of the constant presheaf on `G` has as sections over `U`
the locally constant maps `U → G`, and it is represented by the constant group scheme `G_X`.
Derived here: the statement for an arbitrary type `N`, the identifications through
`constantHomEquiv` and through the constant-function map, and item 3. -/
theorem constantSheafIsoLocallyConstant_spec (N : Type u) :
    (Presheaf.IsSheaf X.smallEtaleTopology (locallyConstantPresheaf X N) ∧
      ∀ (U : X.Etaleᵒᵖ) (s : LocallyConstant U.unop.left N),
        (locallyConstantPresheafIso X N).hom.app U s =
          (constantHomEquiv X N ((Etale.forget X).obj U.unop)).symm s) ∧
    toSheafify X.smallEtaleTopology _ ≫ (constantSheafIsoLocallyConstant X N).hom.hom =
      constToLocallyConstant X N ∧
    (Presheaf.IsSheaf X.smallEtaleTopology (locallyConstantModulePresheaf X R M) ∧
      toSheafify X.smallEtaleTopology _ ≫ (constantSheafIsoLocallyConstantModule X R M).hom.hom =
        constToLocallyConstantModule X R M ∧
      ∀ (M' : Type u) [AddCommGroup M'] [Module R M'] (f : M →ₗ[R] M'),
        (constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} R)).map
            (ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ f ∘ₗ
              ULift.moduleEquiv.toLinearMap)) ≫
            (constantSheafIsoLocallyConstantModule X R M').hom =
          (constantSheafIsoLocallyConstantModule X R M).hom ≫
            locallyConstantModuleSheafMap X
              (ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ f ∘ₗ
                ULift.moduleEquiv.toLinearMap)) ∧
        ∀ (U : X.Etaleᵒᵖ) (s : (locallyConstantModulePresheaf X R M).obj U),
          ((locallyConstantModuleSheafMap X
              (ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ f ∘ₗ
                ULift.moduleEquiv.toLinearMap))).hom.app U s).down = s.down.map f) :=
  -- Each clause is a declaration of this module or of `SmallEtaleLocallyConstant`; the
  -- component of `locallyConstantPresheafIso` and of `locallyConstantModuleSheafMap` hold by
  -- definition.
  ⟨⟨isSheaf_locallyConstantPresheaf X N, fun _ _ ↦ rfl⟩,
    toSheafify_comp_constantSheafIsoLocallyConstant_hom X N,
    isSheaf_locallyConstantModulePresheaf X R M,
    toSheafify_comp_constantSheafIsoLocallyConstantModule_hom X,
    fun _ _ _ _ ↦ ⟨constantSheafIsoLocallyConstantModule_hom_naturality X _, fun _ _ ↦ rfl⟩⟩

end AlgebraicGeometry.Scheme.Etale
