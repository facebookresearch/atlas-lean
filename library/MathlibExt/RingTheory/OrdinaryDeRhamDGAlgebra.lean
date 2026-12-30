/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.OrdinaryDeRhamAlgebraModels
import MathlibExt.RingTheory.Kaehler.DeRham
import Mathlib.LinearAlgebra.ExteriorAlgebra.Product

/-!
# The ordinary de Rham DG algebra

Let `R` be a commutative ring and `B` a commutative `R`-algebra. The ordinary de Rham
complex of `B` over `R`, extended by zero in negative degrees, is a unital,
graded-commutative DG algebra with wedge multiplication.

## References

* [The Stacks project authors, *The Stacks Project*
  (Tags 0FKF and 0FKG)][stacks-project] (not read; unverified).
-/

public noncomputable section

namespace WantedExt.AlgebraicGeometry.OrdinaryDeRhamAlgebraModelsWanted

open CategoryTheory MonoidalCategory HomologicalComplex
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.RingTheory.OrdinaryDeRhamAlgebraModels
open MathlibExt.DeRhamSource.KaehlerDifferential (deRhamComplex deRhamComplex_d
  deRhamDifferential deRhamDifferential_smul_ιMulti_D)
open KaehlerDifferential (deRham deRhamPow)
open scoped TensorProduct

universe u

variable (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]

private abbrev coord (p : ℕ) := (degreeIso R B p).toLinearEquiv

private def form : (i : ℤ) → (complex R B).X i →ₗ[R] ExteriorAlgebra B Ω[B⁄R]
  | .ofNat p => ((⋀[B]^p Ω[B⁄R]).subtype.restrictScalars R).comp (coord R B p).toLinearMap
  | .negSucc _ => 0

private lemma negZero (n : ℕ) : Subsingleton ((complex R B).X (.negSucc n)) := by
  apply ModuleCat.subsingleton_of_isZero
  apply (deRhamComplex R B).isZero_extend_X
  intro i
  simp

private lemma form_inj (i : ℤ) : Function.Injective (form R B i) := by
  cases i with
  | ofNat p => exact Subtype.val_injective.comp (coord R B p).injective
  | negSucc n => exact fun _ _ _ ↦ (negZero R B n).elim _ _

private lemma differential_eq (p : ℕ) :
    (deRhamDifferential (A := R) (B := B) p).toAddMonoidHom = deRhamPow p := by
  apply KaehlerDifferential.addMonoidHom_ext_ιMulti
  intro a b
  apply Subtype.ext
  have h := deRhamDifferential_smul_ιMulti_D (A := R) p (Fin.cons a b)
  simp only [Fin.cons_zero, Fin.cons_succ] at h
  exact (congrArg Subtype.val h).trans (KaehlerDifferential.deRham_smul_ιMulti p a b).symm

private lemma form_d (i : ℤ) (x : (complex R B).X i) :
    form R B (i + 1) ((complex R B).d i (i + 1) x) = deRham R B (form R B i x) := by
  cases i with
  | negSucc n => rw [(negZero R B n).elim x 0]; simp
  | ofNat p =>
    have hd := (deRhamComplex R B).extend_d_eq (ComplexShape.embeddingUpIntGE 0)
      (i := p) (j := p + 1) (i' := (p : ℤ)) (j' := ((p + 1 : ℕ) : ℤ)) (by simp) (by simp)
    change (complex R B).d _ _ = (degreeIso R B p).hom ≫ _ ≫ (degreeIso R B (p + 1)).inv at hd
    rw [deRhamComplex_d] at hd
    change ((coord R B (p + 1) ((complex R B).d (p : ℤ) ((p + 1 : ℕ) : ℤ) x)).val) = _
    rw [hd]
    change ((coord R B (p + 1) ((coord R B (p + 1)).symm _)).val) = _
    rw [LinearEquiv.apply_symm_apply]
    exact congrArg Subtype.val (DFunLike.congr_fun (differential_eq R B p) (coord R B p x))

private def component (p q j : ℤ) (h : p + q = j) :
    (complex R B).X p →ₗ[R] (complex R B).X q →ₗ[R] (complex R B).X j := by
  subst j
  cases p with
  | negSucc => exact 0
  | ofNat p =>
    cases q with
    | negSucc => exact 0
    | ofNat q =>
      let w := DirectSum.gMulLHom B (fun n : ℕ ↦ ↥(⋀[B]^n Ω[B⁄R])) (i := p) (j := q)
      exact (((w.restrictScalars₁₂ R R).compl₁₂ (coord R B p).toLinearMap
        (coord R B q).toLinearMap).compr₂ (coord R B (p + q)).symm.toLinearMap)

private lemma form_component {p q j : ℤ} (h : p + q = j)
    (x : (complex R B).X p) (y : (complex R B).X q) :
    form R B j (component R B p q j h x y) = form R B p x * form R B q y := by
  subst j
  cases p with
  | negSucc n => simp [component, form]
  | ofNat p =>
    cases q with
    | negSucc n => simp [component, form]
    | ofNat q => exact congrArg Subtype.val ((coord R B (p + q)).apply_symm_apply _)

private def summand (p q j : ℤ) (h : p + q = j) :
    (complex R B).X p ⊗ (complex R B).X q ⟶ (complex R B).X j :=
  ModuleCat.ofHom (TensorProduct.lift (component R B p q j h))

private lemma involute_form (p : ℤ) (x : (complex R B).X p) :
    CliffordAlgebra.involute (form R B p x) = p.negOnePow • form R B p x := by
  cases p with
  | negSucc n => simp [form]
  | ofNat n =>
    change CliffordAlgebra.involute (coord R B n x).val = (n : ℤ).negOnePow • (coord R B n x).val
    rw [ExteriorAlgebra.involute_of_mem_exteriorPower (coord R B n x).property,
      Units.smul_def, ← Int.cast_smul_eq_zsmul B, Int.cast_negOnePow_natCast]

private lemma form_comm (p q : ℤ) (x : (complex R B).X p) (y : (complex R B).X q) :
    form R B p x * form R B q y = (p * q).negOnePow • (form R B q y * form R B p x) := by
  cases p with
  | negSucc n => simp [form]
  | ofNat p =>
    cases q with
    | negSucc n => simp [form]
    | ofNat q =>
      -- Fold the two copies of Ω back into one after commuting the factors in Ω ⊕ Ω.
      let fold := ExteriorAlgebra.map (LinearMap.coprod (LinearMap.id : Ω[B⁄R] →ₗ[B] _) .id)
      have h := congrArg fold (ExteriorAlgebra.map_inl_inr_anticomm B p q
        (coord R B p x) (coord R B q y))
      change (coord R B p x).val * (coord R B q y).val =
        ((p : ℤ) * q).negOnePow • ((coord R B q y).val * (coord R B p x).val)
      simpa only [fold, map_mul, map_zsmul, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
        LinearMap.coprod_inl, LinearMap.coprod_inr, ExteriorAlgebra.map_id, AlgHom.id_apply,
        Units.smul_def, ← Nat.cast_mul, Int.coe_negOnePow_natCast, Nat.mul_comm p q] using h

private def productMap (j : ℤ) :
    (complex R B ⊗ complex R B).X j ⟶ (complex R B).X j :=
  mapBifunctorDesc (K₁ := complex R B) (K₂ := complex R B)
    (F := curriedTensor (ModuleCat R)) (c := ComplexShape.up ℤ) (summand R B · · j ·)

@[reassoc]
private lemma ι_productMap (p q j : ℤ) (h : p + q = j) :
    ιTensorObj (complex R B) (complex R B) p q j h ≫ productMap R B j = summand R B p q j h :=
  ι_mapBifunctorDesc _ _ _ _

private def product : complex R B ⊗ complex R B ⟶ complex R B where
  f := productMap R B
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    apply mapBifunctor.hom_ext
    intro p q h
    change p + q = i at h
    rw [ι_productMap_assoc, ι_tensorObj_d'_assoc _ _ h rfl rfl rfl, Preadditive.add_comp,
      Linear.units_smul_comp, Category.assoc, Category.assoc, ι_productMap, ι_productMap]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    apply form_inj R B (i + 1)
    change form R B (i + 1) ((complex R B).d i (i + 1) (component R B p q i h x y)) =
      form R B (i + 1) (component R B (p + 1) q _ _ ((complex R B).d p (p + 1) x) y +
        p.negOnePow • component R B p (q + 1) _ _ x ((complex R B).d q (q + 1) y))
    simp only [map_add, map_zsmul, form_d, form_component, KaehlerDifferential.deRham_mul,
      involute_form, Units.smul_def, smul_mul_assoc]

private def scalarMap : R →ₗ[R] (complex R B).X 0 :=
  (coord R B 0).symm.toLinearMap.comp <|
    ((exteriorPower.zeroEquiv B Ω[B⁄R]).symm.toLinearMap.restrictScalars R).comp
      (Algebra.linearMap R B)

private lemma form_scalar (r : R) : form R B 0 (scalarMap R B r) =
    algebraMap B (ExteriorAlgebra B Ω[B⁄R]) (algebraMap R B r) := by
  change ((coord R B 0) ((coord R B 0).symm _)).val = _
  rw [LinearEquiv.apply_symm_apply]
  change ((exteriorPower.zeroEquiv B Ω[B⁄R]).symm (algebraMap R B r)).val = _
  rw [exteriorPower.zeroEquiv_symm_apply]
  change algebraMap R B r • ExteriorAlgebra.ιMulti B 0 _ = _
  rw [ExteriorAlgebra.ιMulti_zero_apply, Algebra.smul_def, mul_one]

private def scalarUnitMap : 𝟙_ _ ⟶ complex R B :=
  mkHomFromSingle (A := 𝟙_ (ModuleCat R)) (ModuleCat.ofHom (scalarMap R B)) fun k hk ↦ by
    change 0 + 1 = k at hk
    subst k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    apply form_inj R B (0 + 1)
    change form R B _ ((complex R B).d 0 (0 + 1) (scalarMap R B r)) = form R B _ 0
    rw [form_d, form_scalar, KaehlerDifferential.deRham_algebraMap,
      Derivation.map_algebraMap, map_zero, map_zero]

private lemma unit_apply (x : (𝟙_ (MathlibExt.CategoryTheory.DGModelContracts.Cochains R)).X 0) :
    (scalarUnitMap R B).f 0 x = scalarMap R B (unitScalar x) := by
  erw [mkHomFromSingle_f]
  rfl

private lemma unit_one : form R B 0 ((scalarUnitMap R B).f 0 (scalarUnit 1)) = 1 := by
  rw [unit_apply, form_scalar]
  have hu : unitScalar (scalarUnit (1 : R)) = 1 :=
    (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).toLinearEquiv.apply_symm_apply 1
  rw [hu, map_one, map_one]

private lemma one_product : scalarUnitMap R B ▷ complex R B ≫ product R B = (λ_ _).hom := by
  apply (cancel_epi (λ_ (complex R B)).inv).mp
  rw [Iso.inv_hom_id]
  ext j : 1
  simp only [comp_f, leftUnitor_inv_f, leftUnitor'_inv, Category.assoc, ι_whiskerRight_assoc,
    id_f]
  erw [ι_productMap]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply form_inj R B j
  change form R B j (component R B 0 j j _ ((scalarUnitMap R B).f 0 (scalarUnit 1)) x) = _
  rw [form_component, unit_one, one_mul]
  rfl

private lemma product_one : complex R B ◁ scalarUnitMap R B ≫ product R B = (ρ_ _).hom := by
  apply (cancel_epi (ρ_ (complex R B)).inv).mp
  rw [Iso.inv_hom_id]
  ext j : 1
  simp only [comp_f, rightUnitor_inv_f, rightUnitor'_inv, Category.assoc, ι_whiskerLeft_assoc,
    id_f]
  erw [ι_productMap]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply form_inj R B j
  change form R B j (component R B j 0 j _ x ((scalarUnitMap R B).f 0 (scalarUnit 1))) = _
  rw [form_component, unit_one, mul_one]
  rfl

private lemma product_assoc :
    product R B ▷ complex R B ≫ product R B =
      (α_ _ _ _).hom ≫ complex R B ◁ product R B ≫ product R B := by
  ext j : 1
  apply mapBifunctor₁₂.hom_ext
  intro p q r h
  change p + q + r = j at h
  rw [mapBifunctor₁₂.ι_eq_whiskerRight _ _ _ p q r (p + q) j rfl h]
  simp only [comp_f, Category.assoc]
  rw [ι_ι_associator_hom_assoc (complex R B) (complex R B) (complex R B) p q r
    (p + q) (q + r) j rfl rfl h (by omega)]
  rw [ι_whiskerRight_assoc, ι_whiskerLeft_assoc]
  dsimp only [product]
  rw [ι_productMap, ι_productMap, ← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc,
    ι_productMap, ι_productMap]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext_threefold
  intro x y z
  apply form_inj R B j
  change form R B j (component R B _ _ _ h (component R B p q _ rfl x y) z) =
    form R B j (component R B _ _ _ (by omega) x (component R B q r _ rfl y z))
  simp only [form_component, mul_assoc]

private lemma product_comm : (β_ _ _).hom ≫ product R B = product R B := by
  ext j : 1
  apply mapBifunctor.hom_ext
  intro p q h
  change p + q = j at h
  simp only [comp_f, MathlibExt.DGSource.braiding_eq_koszulBraiding,
    MathlibExt.DGSource.koszulBraiding_hom, MathlibExt.DGSource.ι_koszulBraidingHom_assoc,
    MathlibExt.DGSource.koszulBraidingSummand_def, Linear.units_smul_comp, Category.assoc]
  erw [ι_productMap, ι_productMap]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  apply form_inj R B j
  change form R B j ((p * q).negOnePow • component R B q p j _ y x) =
    form R B j (component R B p q j h x y)
  rw [map_zsmul_unit, form_component, form_component, ← form_comm]

private def algebra : DGAlgebra R where
  X := complex R B
  mon := {
    one := scalarUnitMap R B
    mul := product R B
    one_mul := one_product R B
    mul_one := product_one R B
    mul_assoc := product_assoc R B }

-- Keep the public name of the retired construction.
/-- Assemble the native wedge/unit on the completed de Rham differential. -/
@[nolint defsWithUnderscore]
def ordinary_deRham_dg_algebra (R B : Type u) [CommRing R] [CommRing B]
    [Algebra R B] : Σ D : DGAlgebra R, DeRhamAlgebraModel R B D :=
  ⟨algebra R B, {
    complexIso := Iso.refl _
    product p q x y := by
      apply Subtype.ext
      change form R B (↑(p + q)) (((ιTensorObj _ _ _ _ _ _) ≫ productMap R B _).hom
        (x ⊗ₜ[R] y)) = form R B p x * form R B q y
      rw [ι_productMap]
      exact form_component R B (Nat.cast_add p q).symm x y
    unit x := by
      change coord R B 0 ((scalarUnitMap R B).f 0 x) = _
      rw [unit_apply]
      exact (coord R B 0).apply_symm_apply _
    commutative := product_comm R B }⟩

end WantedExt.AlgebraicGeometry.OrdinaryDeRhamAlgebraModelsWanted
