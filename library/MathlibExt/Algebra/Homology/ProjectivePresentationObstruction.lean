/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TestPresentationObstructionClass

/-!
# Projective presentations and the full lift-obstruction row

Projectivity of the middle presentation object earns a stage lift for every map
whose original cokernel obstruction vanishes. Its kernel-restriction class is
independent of the chosen lift. These classes form a linear map on the entire
kernel of postcomposition with the target cokernel projection, and give an exact
row retaining every quotient-object lift.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {D : Type u} [Category.{v} D] [Abelian D]
  (S : ShortComplex D) {U V : D} (B : U ⟶ V) [Projective S.X₂]

/-- A projective presentation assigns the actual restriction class to a zero-cokernel map. -/
def projectivePresentationObstruction (y : S.X₃ ⟶ V)
    (hy : y ≫ cokernel.π B = 0) : cokernel (S.presentationCorrectionMap B) :=
  S.presentationObstructionClass B y (S.projectivePresentationStageLift B y hy)
    (S.projectivePresentationStageLift_comp B y hy)

/-- Every actual stage lift computes the same projective-presentation obstruction. -/
theorem projectivePresentationObstruction_eq_class (y : S.X₃ ⟶ V)
    (hy : y ≫ cokernel.π B = 0) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y) :
    S.projectivePresentationObstruction B y hy = S.presentationObstructionClass B y z hz :=
  S.presentationObstructionClass_eq_of_stage_lifts B y
    (S.projectivePresentationStageLift B y hy) z
    (S.projectivePresentationStageLift_comp B y hy) hz

/-- The full obstruction class detects liftability for an actual short-exact presentation. -/
theorem projectivePresentationObstruction_eq_zero_iff (hS : S.ShortExact)
    (y : S.X₃ ⟶ V) (hy : y ≫ cokernel.π B = 0) :
    S.projectivePresentationObstruction B y hy = 0 ↔ ∃ q : S.X₃ ⟶ U, q ≫ B = y :=
  S.presentationObstructionClass_lift_iff B hS y (S.projectivePresentationStageLift B y hy)
    (S.projectivePresentationStageLift_comp B y hy)

/-- The zero map has zero projective-presentation obstruction. -/
@[simp]
theorem projectivePresentationObstruction_zero :
    S.projectivePresentationObstruction B 0 (by simp) = 0 := by
  rw [S.projectivePresentationObstruction_eq_class B 0 (by simp) 0 (by simp)]
  exact S.presentationObstructionClass_zero B

/-- Addition of zero-cokernel maps adds their complete presentation obstructions. -/
theorem projectivePresentationObstruction_add (y y' : S.X₃ ⟶ V)
    (hy : y ≫ cokernel.π B = 0) (hy' : y' ≫ cokernel.π B = 0) :
    S.projectivePresentationObstruction B (y + y')
        (by rw [Preadditive.add_comp, hy, hy', add_zero]) =
      S.projectivePresentationObstruction B y hy +
        S.projectivePresentationObstruction B y' hy' := by
  let z := S.projectivePresentationStageLift B y hy
  let z' := S.projectivePresentationStageLift B y' hy'
  have hz : z ≫ B = S.g ≫ y := S.projectivePresentationStageLift_comp B y hy
  have hz' : z' ≫ B = S.g ≫ y' := S.projectivePresentationStageLift_comp B y' hy'
  have hs : (z + z') ≫ B = S.g ≫ (y + y') := by
    rw [Preadditive.add_comp, hz, hz', Preadditive.comp_add]
  calc
    S.projectivePresentationObstruction B (y + y') _ =
        S.presentationObstructionClass B (y + y') (z + z') hs :=
      S.projectivePresentationObstruction_eq_class B _ _ _ hs
    _ = S.presentationObstructionClass B y z hz +
        S.presentationObstructionClass B y' z' hz' :=
      S.presentationObstructionClass_add B y y' z z' hz hz'
    _ = S.projectivePresentationObstruction B y hy +
        S.projectivePresentationObstruction B y' hy' := by
      rw [← S.projectivePresentationObstruction_eq_class B y hy z hz,
        ← S.projectivePresentationObstruction_eq_class B y' hy' z' hz']

/-- The linear cokernel-projection map on the quotient object's Hom module. -/
def presentationPostCokernel :
    ModuleCat.of ℤ (S.X₃ ⟶ V) ⟶ ModuleCat.of ℤ (S.X₃ ⟶ cokernel B) :=
  ((linearCoyoneda ℤ D).obj (Opposite.op S.X₃)).map (cokernel.π B)

/-- The native linear kernel retains exactly the maps with zero original cokernel obstruction. -/
def presentationLiftDomain : Submodule ℤ (S.X₃ ⟶ V) :=
  LinearMap.ker (S.presentationPostCokernel B).hom

/-- The complete class is an additive map on that native kernel. -/
def presentationObstructionAddHom :
    S.presentationLiftDomain B →+ cokernel (S.presentationCorrectionMap B) where
  toFun y := S.projectivePresentationObstruction B y.val y.property
  map_zero' := S.projectivePresentationObstruction_zero B
  map_add' y y' := S.projectivePresentationObstruction_add B y.val y'.val
    y.property y'.property

/-- Native integer linearization packages the entire presentation obstruction map. -/
def presentationObstructionLinearMap :
    S.presentationLiftDomain B →ₗ[ℤ] cokernel (S.presentationCorrectionMap B) :=
  (S.presentationObstructionAddHom B).toIntLinearMap

/-- On every representative, the linear map is the same actual chosen-lift obstruction. -/
@[simp]
theorem presentationObstructionLinearMap_apply (y : S.presentationLiftDomain B) :
    S.presentationObstructionLinearMap B y =
      S.projectivePresentationObstruction B y.val y.property := rfl

/-- Postcomposition with the target map lands in the full native lift domain. -/
def presentationLiftIntoDomain : (S.X₃ ⟶ U) →ₗ[ℤ] S.presentationLiftDomain B :=
  (((linearCoyoneda ℤ D).obj (Opposite.op S.X₃)).map B).hom.codRestrict _ (fun q => by
    change (q ≫ B) ≫ cokernel.π B = 0
    rw [Category.assoc, cokernel.condition, comp_zero])

/-- Every quotient-object lift retains its original target composite in the domain subtype. -/
@[simp]
theorem presentationLiftIntoDomain_val (q : S.X₃ ⟶ U) :
    (S.presentationLiftIntoDomain B q).val = q ≫ B := rfl

/-- All actual quotient-object lifts have zero complete presentation obstruction. -/
theorem presentationLiftIntoDomain_obstruction (hS : S.ShortExact) (q : S.X₃ ⟶ U) :
    S.presentationObstructionLinearMap B (S.presentationLiftIntoDomain B q) = 0 := by
  apply (S.projectivePresentationObstruction_eq_zero_iff B hS _ _).2
  exact ⟨q, rfl⟩

/-- The complete quotient-lift and obstruction maps form a short complex of Hom modules. -/
def presentationLiftObstructionRow (hS : S.ShortExact) : ShortComplex (ModuleCat.{v} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom (S.presentationLiftIntoDomain B))
    (ModuleCat.ofHom (S.presentationObstructionLinearMap B)) (by
      apply ModuleCat.hom_ext
      ext q
      exact S.presentationLiftIntoDomain_obstruction B hS q)

/-- Every zero obstruction in the full domain comes from an actual quotient-object lift. -/
theorem presentationLiftObstructionRow_exact (hS : S.ShortExact) :
    (S.presentationLiftObstructionRow B hS).Exact := by
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  ext y
  change (∃ q : S.X₃ ⟶ U, S.presentationLiftIntoDomain B q = y) ↔
    S.projectivePresentationObstruction B y.val y.property = 0
  rw [S.projectivePresentationObstruction_eq_zero_iff B hS]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, congrArg Subtype.val hq⟩
  · rintro ⟨q, hq⟩
    refine ⟨q, Subtype.ext ?_⟩
    exact hq

end CategoryTheory.ShortComplex
