/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Right tensoring with an independent coefficient universe

For a commutative ring $R$ and an $R$-module $Q$ of universe $u_Q$, right
tensoring maps modules of universe $u_M$ to modules of universe
$\max(u_M,u_Q)$. The native tensor maps give an additive functor and
natural maps in $Q$. Right exactness and preservation of cokernels follow
from the native exact-pair and surjectivity theorems, without flatness.
At a common universe this agrees with the native monoidal tensor functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe uR uM uQ

namespace ModuleCat

variable {R : Type uR} [CommRing R]
  (Q : Type uQ) [AddCommGroup Q] [Module R Q]

/-- Native right tensor maps form a functor into the common carrier universe. -/
def rightTensorFunctor : ModuleCat.{uM} R ⥤ ModuleCat.{max uM uQ} R where
  obj M := ModuleCat.of R (M ⊗[R] Q)
  map f := ModuleCat.ofHom (f.hom.rTensor Q)
  map_id M := by
    apply ModuleCat.hom_ext
    exact LinearMap.rTensor_id Q M
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact LinearMap.rTensor_comp Q f.hom g.hom

/-- Addition of morphisms is preserved by right tensoring. -/
instance rightTensorFunctor_additive : (rightTensorFunctor (R := R) (uM := uM) Q).Additive where
  map_add := by
    intro M N f g
    apply ModuleCat.hom_ext
    exact LinearMap.rTensor_add Q f.hom g.hom

/-- The functor map has the native pure-tensor formula. -/
theorem rightTensorFunctor_map_tmul {M N : ModuleCat.{uM} R} (f : M ⟶ N) (m : M) (q : Q) :
    (rightTensorFunctor (R := R) Q).map f (m ⊗ₜ[R] q) = f m ⊗ₜ[R] q := by
  simp only [rightTensorFunctor, LinearMap.rTensor_tmul]

/-- A coefficient map gives a natural map between the two tensor functors. -/
def rightTensorCoefficientMap {Q' : Type uQ} [AddCommGroup Q'] [Module R Q'] (q : Q →ₗ[R] Q') :
    rightTensorFunctor (R := R) (uM := uM) Q ⟶ rightTensorFunctor (R := R) (uM := uM) Q' where
  app M := ModuleCat.ofHom (TensorProduct.map LinearMap.id q)
  naturality f := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    intro m x
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.rTensor_tmul, LinearMap.id_apply]

/-- The coefficient map has the expected formula on a pure tensor. -/
theorem rightTensorCoefficientMap_tmul {Q' : Type uQ} [AddCommGroup Q'] [Module R Q']
    (q : Q →ₗ[R] Q') (M : ModuleCat.{uM} R) (m : M) (x : Q) :
    (rightTensorCoefficientMap Q q).app M (m ⊗ₜ[R] x) = m ⊗ₜ[R] q x := rfl

/-- Identity coefficient maps give the identity natural transformation. -/
theorem rightTensorCoefficientMap_id :
    rightTensorCoefficientMap (R := R) (uM := uM) Q LinearMap.id = 𝟙 _ := by
  apply NatTrans.ext
  funext M
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  intro m q
  simp only [TensorProduct.map_tmul, LinearMap.id_apply]

/-- Composition of coefficient maps is retained by tensor-functor naturality. -/
theorem rightTensorCoefficientMap_comp
    {Q' Q'' : Type uQ} [AddCommGroup Q'] [Module R Q'] [AddCommGroup Q''] [Module R Q'']
    (q : Q →ₗ[R] Q') (q' : Q' →ₗ[R] Q'') :
    rightTensorCoefficientMap (uM := uM) Q (q'.comp q) =
      rightTensorCoefficientMap (uM := uM) Q q ≫ rightTensorCoefficientMap (uM := uM) Q' q' := by
  apply NatTrans.ext
  funext M
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  intro m x
  simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply,
    TensorProduct.map_tmul, LinearMap.id_apply]

/-- An epimorphism remains epic under right tensoring. -/
theorem rightTensorFunctor_map_epi {M N : ModuleCat.{uM} R} (f : M ⟶ N) [Epi f] :
    Epi ((rightTensorFunctor Q).map f) := by
  apply (ModuleCat.epi_iff_surjective _).2
  exact LinearMap.rTensor_surjective Q ((ModuleCat.epi_iff_surjective f).1 inferInstance)

/-- Right tensoring retains exactness of a row whose last map is epic. -/
theorem rightTensorFunctor_map_exact (S : ShortComplex (ModuleCat.{uM} R))
    (hS : S.Exact) [Epi S.g] : (S.map (rightTensorFunctor Q)).Exact := by
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
  exact LinearMap.rTensor_exact Q
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS)
    ((ModuleCat.epi_iff_surjective S.g).1 inferInstance)

/-- The independent-universe tensor functor preserves every defining cokernel cofork. -/
instance rightTensorFunctor_preservesCokernel {M N : ModuleCat.{uM} R} (f : M ⟶ N) :
    PreservesColimit (parallelPair f 0) (rightTensorFunctor Q) := by
  let T := rightTensorFunctor (R := R) (uM := uM) Q
  have hfg : Function.Exact f.hom (cokernel.π f).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (ShortComplex.cokernelSequence f)).1
      (ShortComplex.cokernelSequence_exact f)
  have hg : Function.Surjective (cokernel.π f).hom :=
    (ModuleCat.epi_iff_surjective (cokernel.π f)).1 inferInstance
  let c := CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f)
  have hc : IsColimit (c.map T) := by
    exact ModuleCat.isColimitCokernelCofork (T.map f) (T.map (cokernel.π f))
      (LinearMap.rTensor_exact Q hfg hg) (LinearMap.rTensor_surjective Q hg)
  apply preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f)
  exact (c.isColimitMapCoconeEquiv T).symm hc

omit Q [AddCommGroup Q] [Module R Q] in
/-- At a common universe the independent-universe functor is the native right tensor functor. -/
def rightTensorFunctorNativeIso (N : ModuleCat.{uR} R) :
    rightTensorFunctor (R := R) (uM := uR) N ≅ CategoryTheory.MonoidalCategory.tensorRight N :=
  NatIso.ofComponents (fun M => Iso.refl _) (by intro M M' f; rfl)

end ModuleCat
