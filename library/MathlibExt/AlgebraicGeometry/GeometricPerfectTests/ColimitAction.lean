/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ColimitFibers

/-!
# The DG action on degreewise colimits

If the coefficient module category has colimits of the indexing shape, the degreewise colimits of a
diagram of right DG modules inherit a right DG action. On each colimit leg the action of a
homogeneous arrow agrees with its action at that stage.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MathlibExt.DGSource CochainComplex.HomComplex
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels

namespace MathlibExt.CategoryTheory.DGModuleColimits

universe u v w
variable {k : Type u} [CommRing k] {C : DGCat k} {J : Type v} [Category.{w} J]
    (D : J ⥤ RightModule k C) [HasColimitsOfShape J (ModuleCat.{u} k)]

/-- The action on the fiber colimits is linear in the homogeneous input morphism. -/
def action {x y : Cᵒᵖ} (p : ℤ) : DGHom k p x y →ₗ[k] Cochain (value D x) (value D y) p where
  toFun := onCochain D
  map_add' a b := by
    apply Cochain.ext
    intro i j h
    apply colimit.hom_ext (F := fiber D x i)
    intro t
    change leg D t x i ≫ _ = leg D t x i ≫ _
    rw [Cochain.add_v, Preadditive.comp_add, leg_action, leg_action, leg_action, map_add]
    change ((_ + _ : Cochain _ _ p).v i j h) ≫ _ = _
    rw [Cochain.add_v, Preadditive.add_comp]
  map_smul' c a := by
    apply Cochain.ext
    intro i j h
    apply colimit.hom_ext (F := fiber D x i)
    intro t
    change leg D t x i ≫ _ = leg D t x i ≫ _
    rw [Cochain.smul_v, Linear.comp_smul, leg_action, leg_action, map_smul]
    change ((c • _ : Cochain _ _ p).v i j h) ≫ _ = _
    rw [Cochain.smul_v, Linear.smul_comp]
    rfl

private theorem action_d {x y : Cᵒᵖ} (n : ℤ) (a : DGHom k n x y) :
    onCochain D (dgDifferential k n a) = δ n (n + 1) (onCochain D a) := by
  apply Cochain.ext
  intro i j h
  apply colimit.hom_ext (F := fiber D x i)
  intro t
  change leg D t x i ≫ _ = leg D t x i ≫ _
  rw [leg_action, EnrichedFunctor.dgMap_dgDifferential, dgDifferential_linearHomComplex,
    δ_v n (n + 1) rfl _ i j h (i + n) (i + 1) (by omega) rfl,
    δ_v n (n + 1) rfl _ i j h (i + n) (i + 1) (by omega) rfl]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.units_smul_comp,
    Linear.comp_units_smul, Category.assoc, leg_action_assoc, leg_d_assoc, leg_action, leg_d]

private theorem action_id (x : Cᵒᵖ) : onCochain D (dgId k x) = dgId k (value D x) := by
  rw [dgId_linearHomComplex]
  apply Cochain.ext₀
  intro i
  apply colimit.hom_ext (F := fiber D x i)
  intro t
  change leg D t x i ≫ _ = leg D t x i ≫ _
  rw [leg_action, EnrichedFunctor.dgMap_dgId, dgId_linearHomComplex]
  simp only [Cochain.ofHom_v, HomologicalComplex.id_f, Category.id_comp, Category.comp_id]

private theorem action_comp {x y z : Cᵒᵖ} {p q n : ℤ} (a : DGHom k p x y) (b : DGHom k q y z)
    (h : p + q = n) : onCochain D (dgComp k a b h) = dgComp (X := value D x) (Y := value D y)
      (Z := value D z) k (onCochain D a) (onCochain D b) h := by
  apply Cochain.ext
  intro i j hij
  apply colimit.hom_ext (F := fiber D x i)
  intro t
  change leg D t x i ≫ _ = leg D t x i ≫ _
  rw [leg_action, EnrichedFunctor.dgMap_dgComp, dgComp_v k _ _ h i (i + p) j rfl (by omega),
    dgComp_v k _ _ h i (i + p) j rfl (by omega)]
  simp only [Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc, leg_action_assoc,
    leg_action]

/-- The pointwise colimit right module, with the full DG action of its source. -/
def module : RightModule k C :=
  ⟨EnrichedFunctor.ofDGMap (value D) (action D)
    (by intro x y n a; exact (action_d D n a).trans (dgDifferential_linearHomComplex k n _).symm)
    (by exact action_id D) (by intro x y z p q n a b h; exact action_comp D a b h)⟩

/-- The degree-`p` action of the colimit right module is the colimit of the actions. -/
theorem module_action {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y) :
    (module D).toEnrichedFunctor.dgMap p a = onCochain D a := by
  unfold module
  generalize_proofs
  apply EnrichedFunctor.dgMap_ofDGMap <;> assumption

end MathlibExt.CategoryTheory.DGModuleColimits
