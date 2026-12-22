/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.RelativeSubmoduleQuotientSequenceNaturality
public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaSplittingDetection
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Connecting morphisms of nested-submodule sequences

The factor sequence has a connecting morphism of degree one. Coefficient
maps preserving the submodules commute with it. The relative-kernel
isomorphism identifies the connecting maps of the two quotient rows. The
factor connecting morphism vanishes exactly when its short exact row splits.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR v t

namespace CategoryTheory.ShortComplex

variable {R : Type uR} [Ring R] [HasDerivedCategory.{t} (ModuleCat.{v} R)]
  {M N O : Type v} [AddCommGroup M] [AddCommGroup N] [AddCommGroup O]
  [Module R M] [Module R N] [Module R O]
  {P Q : Submodule R M} {P' Q' : Submodule R N} {P'' Q'' : Submodule R O}

/-- **A filtration-preserving coefficient map gives the connecting-map naturality square.**
For `f:M→N`, the first map is its restriction between factor kernels
and the last map is `Q.mapQ Q' f`. Both rows are short exact.
-/
theorem submoduleFactorRow_singleDelta_naturality (h : P ≤ Q) (h' : P' ≤ Q')
    (f : M →ₗ[R] N) (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f) :
    (submoduleFactorRow_shortExact h).singleδ ≫
        ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).map
          (ModuleCat.ofHom (Submodule.factorKernelMap h h' f hP hQ)))⟦(1 : ℤ)⟧' =
      (DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).map (ModuleCat.ofHom (Q.mapQ Q' f hQ)) ≫
        (submoduleFactorRow_shortExact h').singleδ :=
  (ShortComplex.ShortExact.singleTriangle.map (submoduleFactorRow_shortExact h)
    (submoduleFactorRow_shortExact h') (submoduleFactorRowMap h h' f hP hQ)).comm₃

/-- **The boundary square respects successive coefficient maps.**
The left side retains both shifted kernel maps. The right side uses
the final quotient map of the composite `g.comp f`.
-/
theorem submoduleFactorRow_singleDelta_comp
    (h : P ≤ Q) (h' : P' ≤ Q') (h'' : P'' ≤ Q'')
    (f : M →ₗ[R] N) (g : N →ₗ[R] O)
    (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f)
    (gP : P' ≤ P''.comap g) (gQ : Q' ≤ Q''.comap g) :
    (submoduleFactorRow_shortExact h).singleδ ≫
        ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).map
          (ModuleCat.ofHom (Submodule.factorKernelMap h h' f hP hQ)))⟦(1 : ℤ)⟧' ≫
        ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).map
          (ModuleCat.ofHom (Submodule.factorKernelMap h' h'' g gP gQ)))⟦(1 : ℤ)⟧' =
      (DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).map
          (ModuleCat.ofHom (Q.mapQ Q'' (g.comp f) (fun _ hx => gQ (hQ hx)))) ≫
        (submoduleFactorRow_shortExact h'').singleδ := by
  rw [← Category.assoc, submoduleFactorRow_singleDelta_naturality h h' f hP hQ,
    Category.assoc, submoduleFactorRow_singleDelta_naturality h' h'' g gP gQ,
    ← Category.assoc, ← Functor.map_comp]
  exact congrArg (fun f => (DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).map f ≫
    (submoduleFactorRow_shortExact h'').singleδ)
    (ModuleCat.hom_ext (Submodule.mapQ_comp Q Q' Q'' f g hQ gQ)).symm

/-- **The concrete relative row reads the same factor boundary.**
The first comparison is the relative-kernel equivalence and the
final comparison is identity on the quotient `M/Q`.
-/
theorem relativeSubmoduleRow_singleDelta_comparison (h : P ≤ Q) :
    (relativeSubmoduleRow_shortExact h).singleδ ≫
        ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).map
          (ModuleCat.ofHom (Submodule.relativeQuotientKernelEquiv h).toLinearMap))⟦(1 : ℤ)⟧' =
      (submoduleFactorRow_shortExact h).singleδ := by
  have hn := (ShortComplex.ShortExact.singleTriangle.map (relativeSubmoduleRow_shortExact h)
    (submoduleFactorRow_shortExact h) (relativeSubmoduleRowIso h).hom).comm₃
  change (relativeSubmoduleRow_shortExact h).singleδ ≫
      ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).map
        (ModuleCat.ofHom (Submodule.relativeQuotientKernelEquiv h).toLinearMap))⟦(1 : ℤ)⟧' =
    (DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).map (𝟙 (ModuleCat.of R (M ⧸ Q))) ≫
      (submoduleFactorRow_shortExact h).singleδ at hn
  simpa only [Functor.map_id, Category.id_comp] using hn

/-- **The concrete relative boundary is the factor boundary followed by
its inverse chart.**
The inverse chart is supplied by the relative-kernel equivalence.
-/
theorem relativeSubmoduleRow_singleDelta_reader (h : P ≤ Q) :
    (relativeSubmoduleRow_shortExact h).singleδ =
      (submoduleFactorRow_shortExact h).singleδ ≫
        ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).map
          (ModuleCat.ofHom
            (Submodule.relativeQuotientKernelEquiv h).symm.toLinearMap))⟦(1 : ℤ)⟧' := by
  have he : ModuleCat.ofHom (Submodule.relativeQuotientKernelEquiv h).toLinearMap ≫
      ModuleCat.ofHom (Submodule.relativeQuotientKernelEquiv h).symm.toLinearMap = 𝟙 _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    exact (Submodule.relativeQuotientKernelEquiv h).symm_apply_apply q
  have hn := congrArg (fun f => f ≫
    ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).map
      (ModuleCat.ofHom (Submodule.relativeQuotientKernelEquiv h).symm.toLinearMap))⟦(1 : ℤ)⟧')
    (relativeSubmoduleRow_singleDelta_comparison h)
  rw [Category.assoc,
    ← (shiftFunctor (DerivedCategory (ModuleCat.{v} R)) (1 : ℤ)).map_comp,
    ← (DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).map_comp] at hn
  erw [he] at hn
  simpa only [CategoryTheory.Functor.map_id, Category.comp_id] using hn

/-- **The factor connecting map vanishes exactly when its row splits.**
This is the zero-connecting-map criterion for the factor short exact row.
-/
theorem submoduleFactorRow_singleDelta_zero_iff_splitting (h : P ≤ Q) :
    (submoduleFactorRow_shortExact h).singleδ = 0 ↔
      Nonempty (submoduleFactorRow h).Splitting :=
  singleDelta_eq_zero_iff_splitting (submoduleFactorRow_shortExact h)

end CategoryTheory.ShortComplex
