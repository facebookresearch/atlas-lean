/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.TensorRestriction.RingHom
public import MathlibExt.LinearAlgebra.TensorProduct.PiFiniteFactor
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Limits of tensor products with finite projective restricted coefficients

For a homomorphism f : R → S of commutative rings and an S-module M,
restriction along f makes M an R-module. If this R-module is finite
projective, the functor X ↦ M ⊗_R X preserves products and limits.
Its product comparison sends m ⊗ (x_i) to (m ⊗ x_i)_i.

Projectivity of M over R, hence flatness, also makes the functor exact.
These hypotheses concern the restricted R-module; M need not be flat over S.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe uR uS t v w

namespace ModuleCat.FiniteProjectiveRestrictedTensorLimits

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]
  (f : R →+* S) (M : ModuleCat.{t} S)

/-- The R-module obtained from M by restriction along f. -/
abbrev restricted : ModuleCat.{t} R := (ModuleCat.restrictScalars.{t} f).obj M

variable [finiteRestricted : Module.Finite R (restricted f M)]
  [projectiveRestricted : Module.Projective R (restricted f M)]
  {ι : Type w} (X : ι → ModuleCat.{max w v} R)

open ModuleCat.TensorRestriction (functorForMap functorForMap_map_tmul)

/-- The S-linear comparison from a tensor product with a product to the product
of tensor products. -/
def concreteComparison :
    (functorForMap.{uR, uS, t, max w v} f M).obj (ModuleCat.of R (∀ i, X i)) ⟶
      ModuleCat.of S (∀ i, (functorForMap.{uR, uS, t, max w v} f M).obj (X i)) := by
  let F := functorForMap.{uR, uS, t, max w v} f M
  let P : ModuleCat.{max w v} R := ModuleCat.of R (∀ i, X i)
  let component (i : ι) : F.obj P →ₗ[S] F.obj (X i) :=
    (F.map (ModuleCat.ofHom (LinearMap.proj i : (∀ j, X j) →ₗ[R] X i))).hom
  exact ModuleCat.ofHom (X := F.obj P) (Y := ∀ i, F.obj (X i)) (LinearMap.pi component)

/-- The product comparison sends a pure tensor to its coordinatewise tensors. -/
@[simp]
theorem concreteComparison_tmul (m : M) (x : ∀ i, X i) (i : ι) :
    letI : Module R M := Module.compHom M f
    concreteComparison.{uR, uS, t, v, w} f M X (m ⊗ₜ[R] x) i = m ⊗ₜ[R] x i := by
  letI : Module R M := Module.compHom M f
  let π : ModuleCat.of R (∀ j, X j) ⟶ X i :=
    ModuleCat.ofHom (LinearMap.proj i : (∀ j, X j) →ₗ[R] X i)
  change ((functorForMap.{uR, uS, t, max w v} f M).map π).hom (m ⊗ₜ[R] x) =
    m ⊗ₜ[R] x i
  exact functorForMap_map_tmul.{uR, uS, t, max w v} f M π m x

include finiteRestricted projectiveRestricted in
/-- The product comparison is bijective when the restricted coefficient is finite projective. -/
theorem concreteComparison_bijective :
    Function.Bijective (concreteComparison.{uR, uS, t, v, w} f M X) := by
  let F := functorForMap.{uR, uS, t, max w v} f M
  let P : ModuleCat.{max w v} R := ModuleCat.of R (∀ i, X i)
  let left : F.obj P →ₗ[S] (∀ i, F.obj (X i)) :=
    (concreteComparison.{uR, uS, t, v, w} f M X).hom
  let right := TensorProduct.piRightHom R R (restricted f M) (fun i => (X i).carrier)
  have h : (left : F.obj P → (∀ i, F.obj (X i))) = right := by
    funext z
    induction z using TensorProduct.inductionOn with
    | tmul m x =>
        funext i
        exact (concreteComparison_tmul.{uR, uS, t, v, w} f M X m x i).trans
          (congrFun (TensorProduct.piRightHom_tmul R R (restricted f M)
            (fun j => (X j).carrier) m x) i).symm
    | add x y hx hy =>
        exact (left.map_add x y).trans
          ((congrArg₂ (fun a b : ∀ i, F.obj (X i) => a + b) hx hy).trans
            (right.map_add x y).symm)
  change Function.Bijective (left : F.obj P → (∀ i, F.obj (X i)))
  rw [h]
  exact (TensorProduct.piRightFiniteFactor R (fun i => (X i).carrier) (restricted f M)).bijective

private theorem isIso_of_restriction {A B : ModuleCat.{max t w v} S} (g : A ⟶ B)
    [IsIso ((ModuleCat.restrictScalars.{max t w v, uR, uS} f).map g)] : IsIso g := by
  have hi : Function.Injective g :=
    (ModuleCat.mono_iff_injective
      ((ModuleCat.restrictScalars.{max t w v, uR, uS} f).map g)).mp inferInstance
  have hs : Function.Surjective g :=
    (ModuleCat.epi_iff_surjective
      ((ModuleCat.restrictScalars.{max t w v, uR, uS} f).map g)).mp inferInstance
  letI : Mono g := (ModuleCat.mono_iff_injective g).mpr hi
  letI : Epi g := (ModuleCat.epi_iff_surjective g).mpr hs
  exact isIso_of_mono_of_epi g

include finiteRestricted projectiveRestricted in
/-- The product comparison is an isomorphism of S-modules. -/
instance concreteComparison_isIso : IsIso (concreteComparison.{uR, uS, t, v, w} f M X) := by
  let q := (ModuleCat.restrictScalars.{max t w v, uR, uS} f).map
    (concreteComparison.{uR, uS, t, v, w} f M X)
  have h := concreteComparison_bijective.{uR, uS, t, v, w} f M X
  letI : Mono q := (ModuleCat.mono_iff_injective q).mpr h.injective
  letI : Epi q := (ModuleCat.epi_iff_surjective q).mpr h.surjective
  letI : IsIso q := isIso_of_mono_of_epi q
  exact isIso_of_restriction.{uR, uS, t, v, w} f (concreteComparison.{uR, uS, t, v, w} f M X)

/-- Tensoring with M commutes with the categorical product of X. -/
def productIso :
    (functorForMap.{uR, uS, t, max w v} f M).obj (∏ᶜ X) ≅
      ∏ᶜ (fun i => (functorForMap.{uR, uS, t, max w v} f M).obj (X i)) := by
  let F := functorForMap.{uR, uS, t, max w v} f M
  letI : IsIso (concreteComparison.{uR, uS, t, v, w} f M X) :=
    concreteComparison_isIso.{uR, uS, t, v, w} f M X
  exact F.mapIso (ModuleCat.piIsoPi X) ≪≫
    asIso (concreteComparison.{uR, uS, t, v, w} f M X) ≪≫
      (ModuleCat.piIsoPi (fun i => F.obj (X i))).symm

/-- The forward map of productIso is the canonical product comparison. -/
theorem productIso_hom :
    (productIso.{uR, uS, t, v, w} f M X).hom =
      piComparison (functorForMap.{uR, uS, t, max w v} f M) X := by
  let F := functorForMap.{uR, uS, t, max w v} f M
  apply Pi.hom_ext
  intro i
  rw [piComparison_comp_π]
  simp only [productIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    asIso_hom, Category.assoc, ModuleCat.piIsoPi_inv_kernel_ι]
  have h : concreteComparison.{uR, uS, t, v, w} f M X ≫ ModuleCat.ofHom (LinearMap.proj i) =
      F.map (ModuleCat.ofHom (LinearMap.proj i : (∀ j, X j) →ₗ[R] X i)) := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun z => rfl)
  rw [h, ← F.map_comp, ModuleCat.piIsoPi_hom_ker_subtype]

/-- Finite projectivity of the restricted coefficient makes the product comparison invertible. -/
instance productComparison_isIso :
    IsIso (piComparison (functorForMap.{uR, uS, t, max w v} f M) X) := by
  rw [← productIso_hom.{uR, uS, t, v, w} f M X]
  infer_instance

include finiteRestricted projectiveRestricted in
instance preservesProduct :
    PreservesLimit (Discrete.functor X) (functorForMap.{uR, uS, t, max w v} f M) := by
  let F := functorForMap.{uR, uS, t, max w v} f M
  letI : IsIso (piComparison F X) := productComparison_isIso.{uR, uS, t, v, w} f M X
  exact PreservesProduct.of_iso_comparison F X

include finiteRestricted projectiveRestricted in
/-- The result covers every diagram on the discrete index category. -/
instance preservesProducts :
    PreservesLimitsOfShape (Discrete ι) (functorForMap.{uR, uS, t, max w v} f M) where
  preservesLimit {K} := by
    let F := functorForMap.{uR, uS, t, max w v} f M
    letI : PreservesLimit (Discrete.functor (fun i => K.obj (Discrete.mk i))) F :=
      preservesProduct.{uR, uS, t, v, w} f M (fun i => K.obj (Discrete.mk i))
    exact preservesLimit_of_iso_diagram F (Discrete.natIsoFunctor (F := K)).symm

include projectiveRestricted in
/-- Projectivity, hence flatness, of the restricted R-module makes tensoring with M exact. -/
instance preservesHomology : (functorForMap.{uR, uS, t, max w v} f M).PreservesHomology := by
  let F := functorForMap.{uR, uS, t, max w v} f M
  have flatRestricted : Module.Flat R (restricted f M) :=
    Module.Flat.of_projective (R := R) (M := restricted f M)
  refine ((Functor.exact_tfae F).out 2 3).mp ?_
  intro Q hQ
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hQ ⊢
  exact @Module.Flat.lTensor_exact (R := R) (M := restricted f M)
    inferInstance inferInstance inferInstance flatRestricted
    Q.X₁ Q.X₂ Q.X₃ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance Q.f.hom Q.g.hom hQ

include projectiveRestricted in
instance preservesFiniteLimits :
    PreservesFiniteLimits (functorForMap.{uR, uS, t, max w v} f M) := by
  let F := functorForMap.{uR, uS, t, max w v} f M
  letI : F.PreservesHomology := preservesHomology.{uR, uS, t, v, w} f M
  exact Functor.preservesFiniteLimits_of_preservesHomology F

include projectiveRestricted in
instance preservesFiniteColimits :
    PreservesFiniteColimits (functorForMap.{uR, uS, t, max w v} f M) := by
  let F := functorForMap.{uR, uS, t, max w v} f M
  letI : F.PreservesHomology := preservesHomology.{uR, uS, t, v, w} f M
  exact Functor.preservesFiniteColimits_of_preservesHomology F

include finiteRestricted projectiveRestricted in
/-- Tensoring with M preserves limits by preserving products and equalizers. -/
instance preservesLimits :
    PreservesLimitsOfSize.{w, w} (functorForMap.{uR, uS, t, max w v} f M) := by
  let F := functorForMap.{uR, uS, t, max w v} f M
  letI : PreservesFiniteLimits F := preservesFiniteLimits.{uR, uS, t, v, w} f M
  letI : ∀ J : Type w, PreservesLimitsOfShape (Discrete J) F :=
    fun J => preservesProducts.{uR, uS, t, v, w} f M (ι := J)
  exact preservesLimits_of_preservesEqualizers_and_products F

end ModuleCat.FiniteProjectiveRestrictedTensorLimits
