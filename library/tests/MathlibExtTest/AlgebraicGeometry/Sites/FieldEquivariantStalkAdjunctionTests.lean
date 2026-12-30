/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.Sites.FieldEquivariantStalkAdjunction

/-!
# Public clients for the original field stalk adjunction

The clients retain independent field and coefficient universes. They use the
actual adjunction, its additive Hom correspondence, the original germ maps,
and the single lift of original coefficients.
-/

@[expose] public section
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.DerivedSections
universe u w
attribute [local instance] IsSepClosure.sep_closed

namespace MathlibExtTest.FieldEquivariantStalkAdjunction

variable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω]

/-- The public constructor gives actual adjunction data for both independent universes. -/
def actualAdjunction :
    fieldGeometricStalkGaloisFunctor.{u, w} k Ω ⊣
      fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω :=
  fieldEquivariantStalkAdjunction.{u, w} k Ω

/-- The public correspondence has the full original additive Hom type. -/
def actualAdditiveHom
    (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w})
    (M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)) :
    ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M) ≃+
      (Q ⟶ (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).obj M) :=
  fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M

/-- The original complete Hom and unit/counit law packet is available to a client. -/
theorem allOriginalLaws :
    FieldEquivariantStalkHomLaws.{u, w} k Ω ∧
      FieldEquivariantStalkUnitCounitLaws.{u, w} k Ω :=
  original_field_equivariant_stalk_adjunction.{u, w} k Ω

/-- The additive upgrade retains the original Hom equivalence. -/
theorem actualHomFamily
    (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w})
    (M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)) :
    (fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M).toEquiv =
      fieldEquivariantStalkHomEquiv.{u, w} k Ω Q M :=
  fieldEquivariantStalkHomAddEquiv_toEquiv.{u, w} k Ω Q M

/-- The forward correspondence respects every original sheaf arrow. -/
theorem sheafMapNaturality
    {Q Q' : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
    {M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
    (τ : Q' ⟶ Q) (f : (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M) :
    fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q' M
        ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).map τ ≫ f) =
      τ ≫ fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M f :=
  fieldEquivariantStalkHomAddEquiv_naturality_left.{u, w} k Ω τ f

/-- The forward correspondence respects every original module arrow. -/
theorem moduleMapNaturality
    {Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
    {M N : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
    (f : (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M) (t : M ⟶ N) :
    fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q N (f ≫ t) =
      fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M f ≫
        (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).map t :=
  fieldEquivariantStalkHomAddEquiv_naturality_right.{u, w} k Ω f t

/-- The unit has the original point-germ coordinates. -/
theorem unitGerm
    (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w})
    (U : (Spec (.of k)).Etale) (z : (fieldGeometricPoint k Ω).fiber.obj U)
    (c : Q.obj.obj (op U)) :
    (show FieldEquivariantFunctions.{u, w} k Ω U
      ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q) from
      ((fieldEquivariantStalkUnit.{u, w} k Ω).app Q).hom.app (op U) c) z =
      (smallEtaleGeometricPointCommon.{u, w} (Spec.algebraMap k Ω)).toPresheafFiber
        U (ULift.up z) Q.obj c :=
  fieldEquivariantStalkUnit_germ.{u, w} k Ω Q U z c

/-- The counit evaluates the original invariant function at the original point. -/
theorem counitEvaluation
    (M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k))
    (U : (Spec (.of k)).Etale) (z : (fieldGeometricPoint k Ω).fiber.obj U)
    (h : FieldEquivariantFunctions.{u, w} k Ω U M) :
    DiscreteAbelianAction.homToAdd ((fieldEquivariantStalkCounit.{u, w} k Ω).app M)
      ((smallEtaleGeometricPointCommon.{u, w} (Spec.algebraMap k Ω)).toPresheafFiber
        U (ULift.up z) ((fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).obj M).obj h) = h z :=
  fieldEquivariantStalkCounit_germ.{u, w} k Ω M U z h

/-- The original stalk-side triangle is available on every common sheaf. -/
theorem leftTriangle
    (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}) :
    (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).map
        ((fieldEquivariantStalkUnit.{u, w} k Ω).app Q) ≫
      (fieldEquivariantStalkCounit.{u, w} k Ω).app
        ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q) = 𝟙 _ :=
  fieldEquivariantStalk_left_triangle.{u, w} k Ω Q

/-- The original inverse-side triangle is available on every module. -/
theorem rightTriangle
    (M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)) :
    (fieldEquivariantStalkUnit.{u, w} k Ω).app
        ((fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).obj M) ≫
      (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).map
        ((fieldEquivariantStalkCounit.{u, w} k Ω).app M) = 𝟙 _ :=
  fieldEquivariantStalk_right_triangle.{u, w} k Ω M

/-- Original coefficients pass through exactly one canonical lift. -/
theorem originalCoefficientGerm
    (F : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{w})
    (U : (Spec (.of k)).Etale) (z : (fieldGeometricPoint k Ω).fiber.obj U)
    (c : F.obj.obj (op U)) :
    (show FieldEquivariantFunctions.{u, w} k Ω U
      ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj
        ((liftCoefficients.{u, w} (Spec (.of k))).obj F)) from
      ((fieldEquivariantStalkUnit.{u, w} k Ω).app
        ((liftCoefficients.{u, w} (Spec (.of k))).obj F)).hom.app (op U) (ULift.up c)) z =
      (smallEtaleGeometricPointCommon.{u, w} (Spec.algebraMap k Ω)).toPresheafFiber U
        (ULift.up z) ((liftCoefficients.{u, w} (Spec (.of k))).obj F).obj (ULift.up c) :=
  fieldEquivariantStalkUnit_original_germ.{u, w} k Ω F U z c

example (K L : Type) [Field K] [Field L] [Algebra K L] [IsSepClosure K L] :
    fieldGeometricStalkGaloisFunctor.{0, 1} K L ⊣
      fieldInvariantSkyscraperInverseSheaf.{0, 1} K L :=
  fieldEquivariantStalkAdjunction.{0, 1} K L

example (K L : Type 1) [Field K] [Field L] [Algebra K L] [IsSepClosure K L] :
    fieldGeometricStalkGaloisFunctor.{1, 0} K L ⊣
      fieldInvariantSkyscraperInverseSheaf.{1, 0} K L :=
  fieldEquivariantStalkAdjunction.{1, 0} K L

#print axioms actualAdjunction
#print axioms actualAdditiveHom
#print axioms allOriginalLaws
#print axioms actualHomFamily
#print axioms sheafMapNaturality
#print axioms moduleMapNaturality
#print axioms unitGerm
#print axioms counitEvaluation
#print axioms leftTriangle
#print axioms rightTriangle
#print axioms originalCoefficientGerm

end MathlibExtTest.FieldEquivariantStalkAdjunction
