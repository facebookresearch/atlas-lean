/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import MathlibExt.CategoryTheory.Abelian.RightDerived.RightDerivedOneClassAdditivity

/-!
# Representable presheaves of first-derived obstruction classes

For each original short complex, the annihilator groups form an additive
presheaf on the target category. Original source maps and coefficient natural
transformations induce natural maps between these presheaves.

For an original short exact sequence, its class presheaf is canonically
isomorphic to the native preadditive Yoneda presheaf of the original mapped
cokernel. The isomorphism uses the published universal obstruction inclusion
and factor, with the natural linear coordinates retained at every object.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasInjectiveResolutions C] [EnoughInjectives C]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- **The actual annihilator-class presheaf.** For original \(S\), the presheaf
on \(D\) sends \(T\) to the additive group of morphisms
\(v:T\to R^1F(S.X_1)\) with \(R^1F(S.f)\circ v=0\).
Its maps are the actual testing-object precompositions. The category and functor
contexts are displayed above; \(S\) need not be short exact.

Source: derived here. -/
def rightDerivedOneClassPresheaf (S : ShortComplex C) : Dᵒᵖ ⥤ AddCommGrpCat.{vD} where
  obj T := AddCommGrpCat.of (F.rightDerivedOneKernelClasses S T.unop)
  map f := AddCommGrpCat.ofHom (F.rightDerivedOneClassPrecompose S f.unop)
  map_id T := by
    apply AddCommGrpCat.hom_ext
    exact F.rightDerivedOneClassPrecompose_id S T.unop
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    exact F.rightDerivedOneClassPrecompose_comp S f.unop g.unop

/-- **The class presheaf is additive in testing-object maps.** Addition of
original morphisms \(u,u':U\to T\) adds their class precomposition maps.
This gives additivity of the presheaf for every original \(S\), under the
native and left-exact contexts displayed above.

Source: derived here. -/
instance rightDerivedOneClassPresheaf_additive (S : ShortComplex C) :
    (F.rightDerivedOneClassPresheaf S).Additive := by
  constructor
  intro T U f g
  apply AddCommGrpCat.ext
  intro v
  apply Subtype.ext
  change (f.unop + g.unop) ≫ v.val = f.unop ≫ v.val + g.unop ≫ v.val
  exact Preadditive.add_comp _ _ _ _ _ _

/-- **Original source maps give natural class-presheaf maps.** For
\(\phi:S\to S'\), the component at \(T\) is the original first-derived source
class map. Its naturality in \(T\) is testing-object/source interchange.
Both original complexes are arbitrary and all displayed contexts are retained.

Source: derived here. -/
def rightDerivedOneClassPresheafSource {S S' : ShortComplex C} (φ : S ⟶ S') :
    F.rightDerivedOneClassPresheaf S ⟶ F.rightDerivedOneClassPresheaf S' where
  app T := AddCommGrpCat.ofHom (F.rightDerivedOneClassSource φ T.unop).toAddMonoidHom
  naturality f := by
    apply AddCommGrpCat.ext
    intro v
    apply Subtype.ext
    exact Category.assoc f.unop v.val ((F.rightDerived 1).map φ.τ₁)

/-- **The annihilator presheaf is functorial in the original short complex.**
The source category is the actual category of short complexes in \(C\).
Its maps act by \(R^1F(\phi_1)\) on every annihilator group. Identity and
composition are inherited from the native first-derived functor.
The category universes remain independent and all displayed contexts are retained.

Source: derived here. -/
def rightDerivedOneClassFunctor : ShortComplex C ⥤ Dᵒᵖ ⥤ AddCommGrpCat.{vD} where
  obj S := F.rightDerivedOneClassPresheaf S
  map φ := F.rightDerivedOneClassPresheafSource φ
  map_id S := by
    apply NatTrans.ext
    intro T
    apply AddCommGrpCat.hom_ext
    exact congrArg LinearMap.toAddMonoidHom (F.rightDerivedOneClassSource_id S T.unop)
  map_comp φ ψ := by
    apply NatTrans.ext
    intro T
    apply AddCommGrpCat.ext
    intro v
    apply Subtype.ext
    change v.val ≫ (F.rightDerived 1).map (φ.τ₁ ≫ ψ.τ₁) =
      (v.val ≫ (F.rightDerived 1).map φ.τ₁) ≫ (F.rightDerived 1).map ψ.τ₁
    rw [(F.rightDerived 1).map_comp, Category.assoc]

/-- **Original cokernel objects represent the class presheaf.** For original
short exact \(S\), there is a canonical natural isomorphism from the native
preadditive Yoneda presheaf of \(\operatorname{coker}(Fg)\) to its class presheaf.
At \(T\), the forward map is the actual linear coordinate equivalence.
The additive left-exact functor and categories have the displayed native contexts.

Source: derived here. -/
def rightDerivedOneClassPresheafIso (S : ShortComplex C) (hS : S.ShortExact) :
    preadditiveYoneda.obj (cokernel (F.map S.g)) ≅ F.rightDerivedOneClassPresheaf S :=
  NatIso.ofComponents (fun T =>
    { hom := AddCommGrpCat.ofHom
        (F.rightDerivedOneClassLinearEquiv S hS T.unop).toLinearMap.toAddMonoidHom
      inv := AddCommGrpCat.ofHom
        (F.rightDerivedOneClassLinearEquiv S hS T.unop).symm.toLinearMap.toAddMonoidHom
      hom_inv_id := by
        apply AddCommGrpCat.ext
        intro q
        exact (F.rightDerivedOneClassLinearEquiv S hS T.unop).symm_apply_apply q
      inv_hom_id := by
        apply AddCommGrpCat.ext
        intro v
        exact (F.rightDerivedOneClassLinearEquiv S hS T.unop).apply_symm_apply v }) (by
    intro T U f
    apply AddCommGrpCat.ext
    intro q
    exact F.rightDerivedOneClassLinearEquiv_precompose S hS f.unop q)

variable {F} {G : C ⥤ D} [G.Additive] [PreservesFiniteLimits G]

/-- **Actual coefficient transformations give natural class-presheaf maps.**
For \(\alpha:F\Rightarrow G\), the map at \(T\) is the published first-derived
coefficient action on the annihilator. Naturality is the testing-object/coefficient
interchange law. Both functors are additive and left exact in the displayed contexts.

Source: derived here. -/
def rightDerivedOneClassPresheafCoefficient (α : F ⟶ G) (S : ShortComplex C) :
    F.rightDerivedOneClassPresheaf S ⟶ G.rightDerivedOneClassPresheaf S where
  app T := AddCommGrpCat.ofHom
    (rightDerivedOneClassCoefficient α S T.unop).toAddMonoidHom
  naturality f := by
    apply AddCommGrpCat.ext
    intro v
    apply Subtype.ext
    exact Category.assoc f.unop v.val ((NatTrans.rightDerived α 1).app S.X₁)

/-- **Coefficient transformations are natural in the entire original complex.**
For actual \(\alpha:F\Rightarrow G\), the presheaf coefficient maps form a
natural transformation between the two original short-complex class functors.
Its naturality is the actual source/first-derived coefficient square.
All displayed native and left-exact contexts are retained.

Source: derived here. -/
def rightDerivedOneClassFunctorCoefficient (α : F ⟶ G) :
    F.rightDerivedOneClassFunctor ⟶ G.rightDerivedOneClassFunctor where
  app S := rightDerivedOneClassPresheafCoefficient α S
  naturality φ := by
    apply NatTrans.ext
    intro T
    apply AddCommGrpCat.ext
    intro v
    apply Subtype.ext
    change (v.val ≫ (F.rightDerived 1).map φ.τ₁) ≫
        (NatTrans.rightDerived α 1).app _ =
      (v.val ≫ (NatTrans.rightDerived α 1).app _) ≫ (G.rightDerived 1).map φ.τ₁
    rw [Category.assoc, (NatTrans.rightDerived α 1).naturality, ← Category.assoc]

/-- **The native Yoneda representation respects actual coefficient maps.**
For original short exact \(S\) and actual \(\alpha:F\Rightarrow G\), the two
orders of the original coefficient cokernel map and the class-presheaf isomorphism
agree. At every testing object this is the original coordinate naturality square.
Both coefficient functors have the displayed native and left-exact contexts.

Source: derived here. -/
theorem rightDerivedOneClassPresheafIso_coefficient (α : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) :
    preadditiveYoneda.map (nativeInjectiveCokernelCoefficient α S) ≫
        (G.rightDerivedOneClassPresheafIso S hS).hom =
      (F.rightDerivedOneClassPresheafIso S hS).hom ≫
        rightDerivedOneClassPresheafCoefficient α S := by
  apply NatTrans.ext
  intro T
  apply AddCommGrpCat.ext
  intro q
  exact rightDerivedOneClassLinearEquiv_coefficient α S hS T.unop q

/-- **The native Yoneda representation respects original source maps.**
For original short exact \(S,S'\) and \(\phi:S\to S'\), the native cokernel
Yoneda map and the class-presheaf source map have the same represented square.
The functor and categories have the displayed native and left-exact contexts.

Source: derived here. -/
theorem rightDerivedOneClassPresheafIso_source (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] {S S' : ShortComplex C}
    (hS : S.ShortExact) (hS' : S'.ShortExact) (φ : S ⟶ S') :
    preadditiveYoneda.map (F.nativeInjectiveCokernelMap φ) ≫
        (F.rightDerivedOneClassPresheafIso S' hS').hom =
      (F.rightDerivedOneClassPresheafIso S hS).hom ≫ F.rightDerivedOneClassPresheafSource φ := by
  apply NatTrans.ext
  intro T
  apply AddCommGrpCat.ext
  intro q
  exact F.rightDerivedOneClassLinearEquiv_source hS hS' φ T.unop q

end CategoryTheory.Functor
