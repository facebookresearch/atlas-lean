/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.RightDerivedOneClassMaps

/-!
# Natural linear obstruction coordinates and actual isomorphism transport

The published universal obstruction factor identifies first-derived classes
with morphisms to the original mapped cokernel. This linear identification
commutes with original source maps, coefficient natural transformations and
testing-object precomposition. Actual source or coefficient isomorphisms
therefore give linear equivalences on the entire annihilator module.

The coordinate naturality statements use original short exact sequences.
Isomorphism transport of annihilators themselves also applies to arbitrary
short complexes. All input isomorphisms are actual category isomorphisms.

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

/-- **Source maps preserve linear obstruction coordinates.** For original
short exact \(S,S'\), \(\phi:S\to S'\), and
\(q:T\to\operatorname{coker}(Fg)\), the coordinate of
\(\operatorname{coker}(F\phi)\circ q\) is the source transport of the coordinate of \(q\).
The categories and additive left-exact functor have the displayed native contexts.

Source: derived here. -/
theorem rightDerivedOneClassLinearEquiv_source {S S' : ShortComplex C}
    (hS : S.ShortExact) (hS' : S'.ShortExact) (φ : S ⟶ S') (T : D)
    (q : T ⟶ cokernel (F.map S.g)) :
    F.rightDerivedOneClassLinearEquiv S' hS' T (q ≫ F.nativeInjectiveCokernelMap φ) =
      F.rightDerivedOneClassSource φ T (F.rightDerivedOneClassLinearEquiv S hS T q) := by
  apply Subtype.ext
  change (q ≫ F.nativeInjectiveCokernelMap φ) ≫
      F.rightDerivedOneObstructionInclusion S' hS' =
    (q ≫ F.rightDerivedOneObstructionInclusion S hS) ≫ (F.rightDerived 1).map φ.τ₁
  rw [Category.assoc, Category.assoc]
  exact congrArg (fun k => q ≫ k)
    (F.rightDerivedOneObstructionSequenceMap hS hS' φ).comm₁₂

/-- **Testing-object maps preserve the same linear coordinates.** For original
short exact \(S\), \(u:U\to T\) and \(q:T\to\operatorname{coker}(Fg)\),
the coordinate of \(q\circ u\) is the testing-object transport of the coordinate
of \(q\). This uses arbitrary testing objects and the displayed native contexts.

Source: derived here. -/
theorem rightDerivedOneClassLinearEquiv_precompose (S : ShortComplex C)
    (hS : S.ShortExact) {T U : D} (u : U ⟶ T) (q : T ⟶ cokernel (F.map S.g)) :
    F.rightDerivedOneClassLinearEquiv S hS U (u ≫ q) =
      F.rightDerivedOneClassPrecompose S u (F.rightDerivedOneClassLinearEquiv S hS T q) := by
  apply Subtype.ext
  exact Category.assoc u q (F.rightDerivedOneObstructionInclusion S hS)

variable {F} {G : C ⥤ D} [G.Additive] [PreservesFiniteLimits G]

/-- **Coefficient maps preserve linear obstruction coordinates.** For an actual
\(\alpha:F\Rightarrow G\), original short exact \(S\), and
\(q:T\to\operatorname{coker}(Fg)\), the original coefficient cokernel map carries
\(q\) to the coordinate of \(R^1\alpha_{S.X_1}\circ\operatorname{obs}_{F,S}\circ q\).
Both coefficient functors are additive and left exact in the displayed contexts.

Source: derived here. -/
theorem rightDerivedOneClassLinearEquiv_coefficient (α : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) (T : D)
    (q : T ⟶ cokernel (F.map S.g)) :
    G.rightDerivedOneClassLinearEquiv S hS T (q ≫ nativeInjectiveCokernelCoefficient α S) =
      rightDerivedOneClassCoefficient α S T
        (F.rightDerivedOneClassLinearEquiv S hS T q) := by
  apply Subtype.ext
  change (q ≫ nativeInjectiveCokernelCoefficient α S) ≫
      G.rightDerivedOneObstructionInclusion S hS =
    (q ≫ F.rightDerivedOneObstructionInclusion S hS) ≫
      (NatTrans.rightDerived α 1).app S.X₁
  rw [Category.assoc, Category.assoc]
  exact congrArg (fun k => q ≫ k)
    (rightDerivedOneObstructionSequenceCoefficient α S hS).comm₁₂

/-- **Inverse coordinates retain original coefficient transport.** For an
actual \(\alpha:F\Rightarrow G\) and original short exact \(S\), the inverse
coordinate of a transported annihilator class is its original coordinate
followed by the native coefficient cokernel map. The testing object is arbitrary.
Both functors have the displayed additive, left-exact and native contexts.

Source: derived here. -/
theorem rightDerivedOneClassLinearEquiv_symm_coefficient (α : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) (T : D)
    (v : F.rightDerivedOneKernelClasses S T) :
    (G.rightDerivedOneClassLinearEquiv S hS T).symm
        (rightDerivedOneClassCoefficient α S T v) =
      (F.rightDerivedOneClassLinearEquiv S hS T).symm v ≫
        nativeInjectiveCokernelCoefficient α S := by
  apply (G.rightDerivedOneClassLinearEquiv S hS T).injective
  rw [LinearEquiv.apply_symm_apply, rightDerivedOneClassLinearEquiv_coefficient,
    LinearEquiv.apply_symm_apply]

/-- **Actual source isomorphisms transport all obstruction classes.** For
\(e:S\cong S'\), source transport by \(e\) is a linear equivalence of the
annihilator modules at every \(T\). Its inverse uses the actual map \(e^{-1}\).
The short complexes may be arbitrary; the functor has the displayed contexts.

Source: derived here. -/
def rightDerivedOneClassSourceIso (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] {S S' : ShortComplex C} (e : S ≅ S') (T : D) :
    F.rightDerivedOneKernelClasses S T ≃ₗ[(End T)ᵐᵒᵖ]
      F.rightDerivedOneKernelClasses S' T where
  toFun := F.rightDerivedOneClassSource e.hom T
  invFun := F.rightDerivedOneClassSource e.inv T
  left_inv v := by
    have h := F.rightDerivedOneClassSource_comp e.hom e.inv T
    rw [e.hom_inv_id, F.rightDerivedOneClassSource_id] at h
    exact (congrArg (fun k => k v) h).symm
  right_inv v := by
    have h := F.rightDerivedOneClassSource_comp e.inv e.hom T
    rw [e.inv_hom_id, F.rightDerivedOneClassSource_id] at h
    exact (congrArg (fun k => k v) h).symm
  map_add' := (F.rightDerivedOneClassSource e.hom T).map_add
  map_smul' := (F.rightDerivedOneClassSource e.hom T).map_smul

/-- **Actual coefficient isomorphisms transport all obstruction classes.** For
\(e:F\cong G\), its native first-derived transformation induces a linear
equivalence of annihilator modules for every \(S,T\). The inverse is the
first-derived map of \(e^{-1}\). Both coefficient functors are additive and
left exact in the displayed native category contexts.

Source: derived here. -/
def rightDerivedOneClassCoefficientIso (e : F ≅ G) (S : ShortComplex C) (T : D) :
    F.rightDerivedOneKernelClasses S T ≃ₗ[(End T)ᵐᵒᵖ]
      G.rightDerivedOneKernelClasses S T where
  toFun := rightDerivedOneClassCoefficient e.hom S T
  invFun := rightDerivedOneClassCoefficient e.inv S T
  left_inv v := by
    have h := rightDerivedOneClassCoefficient_comp e.hom e.inv S T
    rw [e.hom_inv_id, rightDerivedOneClassCoefficient_id] at h
    exact (congrArg (fun k => k v) h).symm
  right_inv v := by
    have h := rightDerivedOneClassCoefficient_comp e.inv e.hom S T
    rw [e.inv_hom_id, rightDerivedOneClassCoefficient_id] at h
    exact (congrArg (fun k => k v) h).symm
  map_add' := (rightDerivedOneClassCoefficient e.hom S T).map_add
  map_smul' := (rightDerivedOneClassCoefficient e.hom S T).map_smul

/-- **Isomorphism transport retains original coefficient coordinates.** For
actual \(e:F\cong G\), original short exact \(S\), and
\(q:T\to\operatorname{coker}(Fg)\), the coefficient class equivalence carries
its coordinate to that of the native cokernel map of \(e\). All displayed
native and left-exact contexts are retained.

Source: derived here. -/
theorem rightDerivedOneClassCoefficientIso_coordinate (e : F ≅ G)
    (S : ShortComplex C) (hS : S.ShortExact) (T : D)
    (q : T ⟶ cokernel (F.map S.g)) :
    rightDerivedOneClassCoefficientIso e S T
        (F.rightDerivedOneClassLinearEquiv S hS T q) =
      G.rightDerivedOneClassLinearEquiv S hS T
        (q ≫ nativeInjectiveCokernelCoefficient e.hom S) :=
  (rightDerivedOneClassLinearEquiv_coefficient e.hom S hS T q).symm

end CategoryTheory.Functor
