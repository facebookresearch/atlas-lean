/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerivedCoefficientUnit

/-!
# Faithfulness of ordinary degree-zero coefficient maps

For additive left-exact functors, the canonical ordinary degree-zero
normalization gives an additive equivalence on coefficient maps. Its forward
map is the native right-derived transformation, and its inverse is conjugation
by the actual normalization isomorphisms.

Consequently a coefficient transformation can be read back faithfully in
degree zero. The same normalization reflects equality at one object and
reflects zero maps, identity maps, monomorphisms, epimorphisms and isomorphisms.
-/

@[expose] public noncomputable section

namespace CategoryTheory.NatTrans

open Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits G]

/-- Canonical normalization determines the ordinary degree-zero coefficient map. -/
theorem ordinaryZeroCoefficient_conjugate (α : F ⟶ G) :
    α.rightDerived 0 =
      F.rightDerivedZeroIsoSelf.hom ≫ α ≫ G.rightDerivedZeroIsoSelf.inv := by
  have hα := rightDerivedZeroIsoSelf_coefficient_naturality α
  calc
    α.rightDerived 0 = α.rightDerived 0 ≫ 𝟙 (G.rightDerived 0) :=
      (Category.comp_id _).symm
    _ = α.rightDerived 0 ≫
        (G.rightDerivedZeroIsoSelf.hom ≫ G.rightDerivedZeroIsoSelf.inv) := by
      rw [Iso.hom_inv_id]
    _ = (α.rightDerived 0 ≫ G.rightDerivedZeroIsoSelf.hom) ≫
        G.rightDerivedZeroIsoSelf.inv := (Category.assoc _ _ _).symm
    _ = (F.rightDerivedZeroIsoSelf.hom ≫ α) ≫ G.rightDerivedZeroIsoSelf.inv :=
      congrArg (fun t => t ≫ G.rightDerivedZeroIsoSelf.inv) hα
    _ = F.rightDerivedZeroIsoSelf.hom ≫ α ≫ G.rightDerivedZeroIsoSelf.inv :=
      Category.assoc _ _ _

/-- Read a degree-zero coefficient map back through canonical normalization. -/
def ordinaryZeroCoefficientReadback
    (β : F.rightDerived 0 ⟶ G.rightDerived 0) : F ⟶ G :=
  F.rightDerivedZeroIsoSelf.inv ≫ β ≫ G.rightDerivedZeroIsoSelf.hom

@[simp]
theorem ordinaryZeroCoefficientReadback_app
    (β : F.rightDerived 0 ⟶ G.rightDerived 0) (M : C) :
    (ordinaryZeroCoefficientReadback β).app M =
      F.rightDerivedZeroIsoSelf.inv.app M ≫ β.app M ≫
        G.rightDerivedZeroIsoSelf.hom.app M := rfl

/-- Deriving a coefficient map and reading it back returns that map. -/
@[simp]
theorem ordinaryZeroCoefficientReadback_rightDerived (α : F ⟶ G) :
    ordinaryZeroCoefficientReadback (α.rightDerived 0) = α := by
  unfold ordinaryZeroCoefficientReadback
  rw [rightDerivedZeroIsoSelf_coefficient_naturality α]
  calc
    F.rightDerivedZeroIsoSelf.inv ≫ (F.rightDerivedZeroIsoSelf.hom ≫ α) =
        (F.rightDerivedZeroIsoSelf.inv ≫ F.rightDerivedZeroIsoSelf.hom) ≫ α :=
      (Category.assoc _ _ _).symm
    _ = α := by rw [Iso.inv_hom_id, Category.id_comp]

/-- Every ordinary degree-zero coefficient map is obtained by deriving its readback. -/
@[simp]
theorem ordinaryZeroCoefficientReadback_inverse
    (β : F.rightDerived 0 ⟶ G.rightDerived 0) :
    (ordinaryZeroCoefficientReadback β).rightDerived 0 = β := by
  let α := ordinaryZeroCoefficientReadback β
  change α.rightDerived 0 = β
  calc
    α.rightDerived 0 =
        F.rightDerivedZeroIsoSelf.hom ≫ α ≫ G.rightDerivedZeroIsoSelf.inv :=
      ordinaryZeroCoefficient_conjugate α
    _ = (F.rightDerivedZeroIsoSelf.hom ≫ F.rightDerivedZeroIsoSelf.inv) ≫
        β ≫ (G.rightDerivedZeroIsoSelf.hom ≫ G.rightDerivedZeroIsoSelf.inv) := by
      dsimp [α, ordinaryZeroCoefficientReadback]
      simp only [Category.assoc]
    _ = β := by
      simp only [Iso.hom_inv_id, Category.id_comp, Category.comp_id]

/-- The native degree-zero coefficient transformation is a bijection on maps. -/
def ordinaryZeroCoefficientEquiv :
    (F ⟶ G) ≃ (F.rightDerived 0 ⟶ G.rightDerived 0) where
  toFun α := α.rightDerived 0
  invFun := ordinaryZeroCoefficientReadback
  left_inv := ordinaryZeroCoefficientReadback_rightDerived
  right_inv := ordinaryZeroCoefficientReadback_inverse

/-- The coefficient bijection is additive, as seen through canonical normalization. -/
def ordinaryZeroCoefficientAddEquiv :
    (F ⟶ G) ≃+ (F.rightDerived 0 ⟶ G.rightDerived 0) where
  toEquiv := ordinaryZeroCoefficientEquiv
  map_add' α β := by
    change (α + β).rightDerived 0 = α.rightDerived 0 + β.rightDerived 0
    calc
      (α + β).rightDerived 0 =
          F.rightDerivedZeroIsoSelf.hom ≫ (α + β) ≫ G.rightDerivedZeroIsoSelf.inv :=
        ordinaryZeroCoefficient_conjugate (α + β)
      _ = (F.rightDerivedZeroIsoSelf.hom ≫ α ≫ G.rightDerivedZeroIsoSelf.inv) +
          (F.rightDerivedZeroIsoSelf.hom ≫ β ≫ G.rightDerivedZeroIsoSelf.inv) := by
        simp only [Preadditive.comp_add, Preadditive.add_comp]
      _ = α.rightDerived 0 + β.rightDerived 0 := by
        rw [← ordinaryZeroCoefficient_conjugate α, ← ordinaryZeroCoefficient_conjugate β]

@[simp]
theorem ordinaryZeroCoefficientEquiv_apply (α : F ⟶ G) :
    ordinaryZeroCoefficientEquiv α = α.rightDerived 0 := rfl

@[simp]
theorem ordinaryZeroCoefficientEquiv_symm_apply
    (β : F.rightDerived 0 ⟶ G.rightDerived 0) :
    ordinaryZeroCoefficientEquiv.symm β = ordinaryZeroCoefficientReadback β := rfl

/-- Ordinary degree zero reflects equality of coefficient transformations. -/
theorem ordinaryZeroCoefficient_eq_iff (α β : F ⟶ G) :
    α.rightDerived 0 = β.rightDerived 0 ↔ α = β := by
  constructor
  · exact ordinaryZeroCoefficientEquiv.injective
  · exact congrArg (fun γ : F ⟶ G => γ.rightDerived 0)

/-- Equality may also be detected after evaluating at a single object. -/
theorem ordinaryZeroCoefficient_app_eq_iff (α β : F ⟶ G) (M : C) :
    (α.rightDerived 0).app M = (β.rightDerived 0).app M ↔ α.app M = β.app M := by
  have hα := rightDerivedZeroIsoSelf_coefficient_naturality_app α M
  have hβ := rightDerivedZeroIsoSelf_coefficient_naturality_app β M
  constructor
  · intro h
    apply (cancel_epi (F.rightDerivedZeroIsoSelf.hom.app M)).mp
    calc
      F.rightDerivedZeroIsoSelf.hom.app M ≫ α.app M =
          (α.rightDerived 0).app M ≫ G.rightDerivedZeroIsoSelf.hom.app M := hα.symm
      _ = (β.rightDerived 0).app M ≫ G.rightDerivedZeroIsoSelf.hom.app M := by rw [h]
      _ = F.rightDerivedZeroIsoSelf.hom.app M ≫ β.app M := hβ
  · intro h
    apply (cancel_mono (G.rightDerivedZeroIsoSelf.hom.app M)).mp
    calc
      (α.rightDerived 0).app M ≫ G.rightDerivedZeroIsoSelf.hom.app M =
          F.rightDerivedZeroIsoSelf.hom.app M ≫ α.app M := hα
      _ = F.rightDerivedZeroIsoSelf.hom.app M ≫ β.app M := by rw [h]
      _ = (β.rightDerived 0).app M ≫ G.rightDerivedZeroIsoSelf.hom.app M := hβ.symm

/-- Ordinary degree zero reflects a zero coefficient transformation. -/
theorem ordinaryZeroCoefficient_eq_zero_iff (α : F ⟶ G) :
    α.rightDerived 0 = 0 ↔ α = 0 := by
  have hzero : (0 : F ⟶ G).rightDerived 0 = 0 := by
    rw [ordinaryZeroCoefficient_conjugate]
    simp
  constructor
  · intro h
    apply ordinaryZeroCoefficientEquiv.injective
    simpa only [hzero] using h
  · rintro rfl
    exact hzero

/-- A nonidentity coefficient remains nonidentity in ordinary degree zero. -/
theorem ordinaryZeroCoefficient_eq_id_iff (α : F ⟶ F) :
    α.rightDerived 0 = 𝟙 (F.rightDerived 0) ↔ α = 𝟙 F := by
  have hid : (𝟙 F).rightDerived 0 = 𝟙 (F.rightDerived 0) := by
    rw [ordinaryZeroCoefficient_conjugate]
    simp
  constructor
  · intro h
    apply (ordinaryZeroCoefficientEquiv (F := F) (G := F)).injective
    simpa only [hid] using h
  · rintro rfl
    exact hid

/-- The canonical coefficient equivalence reflects invertibility. -/
theorem ordinaryZeroCoefficient_isIso_iff (α : F ⟶ G) :
    IsIso (α.rightDerived 0) ↔ IsIso α := by
  constructor
  · intro h
    letI : IsIso (α.rightDerived 0) := h
    rw [← ordinaryZeroCoefficientReadback_rightDerived α]
    change IsIso (F.rightDerivedZeroIsoSelf.inv ≫ α.rightDerived 0 ≫
      G.rightDerivedZeroIsoSelf.hom)
    infer_instance
  · intro h
    letI : IsIso α := h
    rw [ordinaryZeroCoefficient_conjugate]
    infer_instance

/-- The same canonical conjugation reflects monomorphisms of coefficient functors. -/
theorem ordinaryZeroCoefficient_mono_iff (α : F ⟶ G) :
    Mono (α.rightDerived 0) ↔ Mono α := by
  constructor
  · intro h
    letI : Mono (α.rightDerived 0) := h
    rw [← ordinaryZeroCoefficientReadback_rightDerived α]
    change Mono (F.rightDerivedZeroIsoSelf.inv ≫ α.rightDerived 0 ≫
      G.rightDerivedZeroIsoSelf.hom)
    infer_instance
  · intro h
    letI : Mono α := h
    rw [ordinaryZeroCoefficient_conjugate]
    infer_instance

/-- Epimorphisms are reflected without an additional computing-model assumption. -/
theorem ordinaryZeroCoefficient_epi_iff (α : F ⟶ G) :
    Epi (α.rightDerived 0) ↔ Epi α := by
  constructor
  · intro h
    letI : Epi (α.rightDerived 0) := h
    rw [← ordinaryZeroCoefficientReadback_rightDerived α]
    change Epi (F.rightDerivedZeroIsoSelf.inv ≫ α.rightDerived 0 ≫
      G.rightDerivedZeroIsoSelf.hom)
    infer_instance
  · intro h
    letI : Epi α := h
    rw [ordinaryZeroCoefficient_conjugate]
    infer_instance

end CategoryTheory.NatTrans
