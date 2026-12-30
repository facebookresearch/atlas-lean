/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources

/-!
# Chart scalars on geometric cochains

A function pulled back from an affine base gives an endomorphism of every sheaf of
modules on the small étale site. Naturality makes the termwise endomorphism a chain
map and lets it commute with homogeneous cochains of every degree. For a change of
affine base the restricted action agrees with the given scalar linearity.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open CochainComplex.HomComplex

namespace MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources

universe u

variable {X : SourceSpace.{u}} [SiteSource X] {A : CommRingCat.{u}}
  (π : X.sheaf ⟶ represented.obj (Spec A))

omit [SiteSource X] in
/-- Apply `chartStructuralMap_normalized` to a morphism of charts. -/
private lemma restrict_scalar (a : A) {U V : EtaleChart X} (f : V ⟶ U) :
    (structurePresheaf X).map f.op (chartScalarMap A π U a) = chartScalarMap A π V a := by
  have he : f.schemeMap ≫ chartStructuralMap π U = chartStructuralMap π V := by
    apply represented.map_injective
    rw [Functor.map_comp, chartStructuralMap_normalized, chartStructuralMap_normalized,
      ← Category.assoc, f.commutes]
  let b := (Scheme.ΓSpecIso A).inv a
  change (Scheme.Γ.map f.schemeMap.op) ((Scheme.Γ.map (chartStructuralMap π U).op) b) =
    (Scheme.Γ.map (chartStructuralMap π V).op) b
  rw [← he, op_comp, Functor.map_comp]
  rfl

private def multiply (a : A) (M : Modules X) : M ⟶ M :=
  ⟨{ app := fun U ↦ ModuleCat.ofHom {
          toFun := fun s ↦ chartScalarMap A π U.unop a • s
          map_add' := fun _ _ ↦ smul_add _ _ _
          map_smul' := fun b s ↦ by
            change chartScalarMap A π U.unop a • (b • s) = b • (chartScalarMap A π U.unop a • s)
            rw [smul_smul, smul_smul]
            have hc (x y : Scheme.Γ.obj (op U.unop.scheme)) : x * y = y * x := mul_comm x y
            exact congrArg (fun z : (structureRing X).obj.obj U ↦ z • s)
              (hc (chartScalarMap A π U.unop a) b) }
     naturality := by
       intro U V f
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       intro s
       symm
       change M.val.map f (chartScalarMap A π U.unop a • s) =
         chartScalarMap A π V.unop a • (M.val.map f s : M.val.obj V)
       rw [M.val.map_smul]
       exact congrArg (fun z : (structurePresheaf X).obj V ↦ z • (M.val.map f s : M.val.obj V))
         (restrict_scalar π a f.unop) }⟩

private lemma natural (a : A) {M N : Modules X} (f : M ⟶ N) :
    multiply π a M ≫ f = f ≫ multiply π a N := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact fun s ↦ (f.val.app U).hom.map_smul (chartScalarMap A π U.unop a) s

private def scale (a : A) (M : CochainComplex (Modules X) ℤ) : M ⟶ M where
  f i := multiply π a (M.X i)
  comm' i j _ := natural π a (M.d i j)

private lemma complex_ext {M : CochainComplex (Modules X) ℤ} {f g : M ⟶ M}
    (h : ∀ i U (s : (M.X i).val.obj U),
      ((f.f i).val.app U).hom s = ((g.f i).val.app U).hom s) : f = g := by
  apply HomologicalComplex.hom_ext
  intro i
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  exact ModuleCat.hom_ext (LinearMap.ext (h i U))

variable {k : CommRingCat.{u}} {ρ : X.sheaf ⟶ represented.obj (Spec k)}
  (S : ScalarLinearitySource k ρ)

/-- For a projection to Spec A and a given base linearity on the same space, multiplication
by an element of A defines a degree-zero cochain on any geometric complex. -/
public def chartAction (M : geometricDG S) (a : A) : DGHom (LargeScalar k) 0 M M :=
  Cochain.ofHom (scale π a M)

/-- On every chart in every degree the action is multiplication by the structural image
of the chosen scalar, by `Cochain.ofHom_v`. -/
public lemma chartAction_apply (M : geometricDG S) (a : A) (j : ℤ) (U : EtaleChart X)
    (s : (M.X j).val.obj (op U)) :
    (((chartAction π S M a : Cochain M M 0).v j j (add_zero j)).val.app (op U)).hom s =
      chartScalarMap A π U a • s := by
  unfold chartAction
  rw [Cochain.ofHom_v]
  rfl

/-- Chart multiplication is a cycle on every geometric complex by `δ_ofHom`. -/
public lemma chartAction_closed (M : geometricDG S) (a : A) :
    dgDifferential (LargeScalar k) 0 (chartAction π S M a) = 0 := by
  let := S.linear
  exact δ_ofHom (scale π a M)

/-- Every homogeneous geometric cochain commutes with every chart scalar.
The signs in `dgComp_linearHomComplex` are trivial in bidegrees (0,n) and (n,0). -/
public lemma chartAction_central {M N : geometricDG S} (a : A) {n : ℤ}
    (z : DGHom (LargeScalar k) n M N) :
    dgComp (LargeScalar k) (chartAction π S M a) z (zero_add n) =
      dgComp (LargeScalar k) z (chartAction π S N a) (add_zero n) := by
  let := S.linear
  change dgComp (LargeScalar k) (C := CochainComplex (Modules X) ℤ)
      (Cochain.ofHom (scale π a M)) z _ =
    dgComp (LargeScalar k) (C := CochainComplex (Modules X) ℤ) z (Cochain.ofHom (scale π a N)) _
  rw [dgComp_linearHomComplex, dgComp_linearHomComplex, zero_mul, mul_zero, Int.negOnePow_zero,
    one_smul, one_smul]
  refine Cochain.ext _ _ fun i j h ↦ ?_
  rw [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.ofHom_v]
  exact natural π a _

/-- The structural map of each chart preserves addition, hence so does its degree-zero
action by `Cochain.ofHom_add`. -/
public lemma chartAction_add (M : geometricDG S) (a b : A) :
    chartAction π S M (a + b) = chartAction π S M a + chartAction π S M b := by
  have e : scale π (a + b) M = scale π a M + scale π b M := by
    apply complex_ext
    intro i U s
    change chartScalarMap A π U.unop (a + b) • s =
      chartScalarMap A π U.unop a • s + chartScalarMap A π U.unop b • s
    rw [map_add, add_smul]
  exact (congrArg Cochain.ofHom e).trans (Cochain.ofHom_add _ _)

/-- The chart action of one is the DG identity on each geometric complex
by `dgId_linearHomComplex`. -/
public lemma chartAction_one (M : geometricDG S) :
    chartAction π S M 1 = dgId (LargeScalar k) M := by
  let := S.linear
  have e : scale π 1 M = 𝟙 (show CochainComplex (Modules X) ℤ from M) := by
    apply complex_ext
    intro i U s
    change chartScalarMap A π U.unop 1 • s = s
    rw [map_one, one_smul]
  exact (congrArg Cochain.ofHom e).trans (dgId_linearHomComplex (LargeScalar k) M).symm

/-- The chart action of a product is the degree-zero composition of the two actions
on each geometric complex, by `Cochain.ofHom_comp`. -/
public lemma chartAction_mul (M : geometricDG S) (a b : A) :
    chartAction π S M (a * b) =
      dgComp (LargeScalar k) (chartAction π S M a) (chartAction π S M b) (add_zero 0) := by
  let := S.linear
  have e : scale π (a * b) M = scale π a M ≫ scale π b M := by
    apply complex_ext
    intro i U s
    change chartScalarMap A π U.unop (a * b) • s =
      chartScalarMap A π U.unop b • (chartScalarMap A π U.unop a • s)
    rw [mul_comm, map_mul, mul_smul]
  refine (congrArg Cochain.ofHom e).trans ((Cochain.ofHom_comp _ _).trans ?_)
  symm
  refine (dgComp_linearHomComplex (LargeScalar k) (C := Modules X)
    (Cochain.ofHom (scale π a M)) (Cochain.ofHom (scale π b M)) (add_zero 0)).trans ?_
  rw [zero_mul, Int.negOnePow_zero, one_smul]

omit [SiteSource X] in
/-- Naturality of `Scheme.ΓSpecIso_inv_naturality` along the structural map. -/
private lemma chart_base (f : k ⟶ A) (U : EtaleChart X) (r : k) :
    chartScalarMap A π U (f r) =
      chartScalarMap k (π ≫ represented.map (Spec.map f)) U r := by
  have h : chartStructuralMap (π ≫ represented.map (Spec.map f)) U =
      chartStructuralMap π U ≫ Spec.map f := by
    apply represented.map_injective
    rw [Functor.map_comp, chartStructuralMap_normalized, chartStructuralMap_normalized,
      Category.assoc]
  unfold chartScalarMap
  rw [h, op_comp, Functor.map_comp]
  exact congrArg (Scheme.Γ.map (chartStructuralMap π U).op)
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality f) r)

/-- Given a base ring map and normalized linearity for the composite projection, the
action of a base scalar is its lifted multiple of the identity, by
`ScalarLinearitySource.normalized`. -/
public lemma chartAction_base (f : k ⟶ A)
    (S : ScalarLinearitySource k (π ≫ represented.map (Spec.map f)))
    (M : geometricDG S) (r : k) :
    chartAction π S M (f r) = (ULift.up r : LargeScalar k) • dgId (LargeScalar k) M := by
  let := S.linear
  have e : scale π (f r) M =
      (ULift.up r : LargeScalar k) • 𝟙 (show CochainComplex (Modules X) ℤ from M) := by
    apply complex_ext
    intro i U s
    exact (congrArg (fun t : (structurePresheaf X).obj U ↦ t • s)
      (chart_base π f U.unop r)).trans
      (S.normalized _ _ (𝟙 (M.X i)) (ULift.up r) U.unop s).symm
  refine (congrArg Cochain.ofHom e).trans ((Cochain.ofHom_smul _ _).trans ?_)
  exact congrArg (fun t : Cochain M M 0 ↦ (ULift.up r : LargeScalar k) • t)
    (dgId_linearHomComplex (LargeScalar k) M).symm

end MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
