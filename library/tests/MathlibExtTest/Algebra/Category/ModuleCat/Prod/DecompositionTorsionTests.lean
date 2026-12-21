/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.Prod.Decomposition
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Tactic

/-!
# Torsion modules through the product-ring decomposition

The two factors are copies of the integers. Each component is the genuine
integer module `ZMod 4`, and the ambient product module is formed from the
native restriction functors and binary product cone. Its point `(1, 3)` is
chosen before the decomposition. The first and second idempotents detect
`(1, 0)` and `(0, 3)`, while the coefficient map `(x, y) ↦ (3x, 2y)` changes
both components. The native biproduct comparison recovers the same values.

The coefficient module is not flat over the integers: four annihilates its
nonzero unit. Reduction from the integers is surjective and has no linear
section, so the model does not use a projective coefficient module.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.ModuleCat.ProductDecomposition

private abbrev K := ℤ × ℤ
private abbrev Q : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 4)
private abbrev A : ModuleCat.{0} K := (ModuleCat.prodEmbeddingFst ℤ ℤ).obj Q
private abbrev B : ModuleCat.{0} K := (ModuleCat.prodEmbeddingSnd ℤ ℤ).obj Q
private abbrev M : ModuleCat.{0} K := (ModuleCat.binaryProductLimitCone A B).cone.pt

private def point : M := ((1 : ZMod 4), (3 : ZMod 4))
private def firstPoint : M := ((1 : ZMod 4), (0 : ZMod 4))
private def secondPoint : M := ((0 : ZMod 4), (3 : ZMod 4))

private theorem first_idempotent_value :
    ProdIdempotent.e ℤ ℤ • point = firstPoint := by
  have h : ((1 : ℤ) • (1 : ZMod 4), (0 : ℤ) • (3 : ZMod 4)) =
      ((1 : ZMod 4), (0 : ZMod 4)) := by decide
  change ((1 : ℤ) • (1 : ZMod 4), (0 : ℤ) • (3 : ZMod 4)) =
    ((1 : ZMod 4), (0 : ZMod 4))
  exact h

private theorem second_idempotent_value :
    ProdIdempotent.f ℤ ℤ • point = secondPoint := by
  have h : ((0 : ℤ) • (1 : ZMod 4), (1 : ℤ) • (3 : ZMod 4)) =
      ((0 : ZMod 4), (3 : ZMod 4)) := by decide
  change ((0 : ℤ) • (1 : ZMod 4), (1 : ℤ) • (3 : ZMod 4)) =
    ((0 : ZMod 4), (3 : ZMod 4))
  exact h

private abbrev E := ProdIdempotent.eSubmodule (R := ℤ) (S := ℤ) (M := M)
private abbrev F := ProdIdempotent.fSubmodule (R := ℤ) (S := ℤ) (M := M)

private def firstClass : E :=
  ⟨firstPoint, by
    rw [← first_idempotent_value]
    exact ProdIdempotent.e_smul_mem_eSubmodule point⟩

private def secondClass : F :=
  ⟨secondPoint, by
    rw [← second_idempotent_value]
    exact ProdIdempotent.f_smul_mem_fSubmodule point⟩

private def coefficientMap : M →ₗ[K] M where
  toFun x := ((3 : ℤ) • x.1, (2 : ℤ) • x.2)
  map_add' x y := by
    apply Prod.ext
    · change (3 : ℤ) • ((x.1 : ZMod 4) + (y.1 : ZMod 4)) =
        (3 : ℤ) • (x.1 : ZMod 4) + (3 : ℤ) • (y.1 : ZMod 4)
      exact smul_add (3 : ℤ) _ _
    · change (2 : ℤ) • ((x.2 : ZMod 4) + (y.2 : ZMod 4)) =
        (2 : ℤ) • (x.2 : ZMod 4) + (2 : ℤ) • (y.2 : ZMod 4)
      exact smul_add (2 : ℤ) _ _
  map_smul' r x := by
    rcases r with ⟨r, s⟩
    apply Prod.ext
    · change (3 : ℤ) • (r • x.1) = r • ((3 : ℤ) • x.1)
      exact smul_comm 3 r x.1
    · change (2 : ℤ) • (s • x.2) = s • ((2 : ℤ) • x.2)
      exact smul_comm 2 s x.2

private def coefficientHom : M ⟶ M := ModuleCat.ofHom coefficientMap

private theorem coefficient_value :
    coefficientMap point = ((3 : ZMod 4), (2 : ZMod 4)) := by
  have h : ((3 : ℤ) • (1 : ZMod 4), (2 : ℤ) • (3 : ZMod 4)) =
      ((3 : ZMod 4), (2 : ZMod 4)) := by decide
  change ((3 : ℤ) • (1 : ZMod 4), (2 : ℤ) • (3 : ZMod 4)) =
    ((3 : ZMod 4), (2 : ZMod 4))
  exact h

private def rawDecomposition := ProdIdempotent.decompEquiv (R := ℤ) (S := ℤ) (M := M)
private def categoricalDecomposition := ProdIdempotent.prodDecompositionIso M

private theorem raw_decomposition_value : rawDecomposition point = (firstClass, secondClass) := by
  apply Prod.ext <;> apply Subtype.ext
  · exact first_idempotent_value
  · exact second_idempotent_value

private def independentlyFormedBiprodPoint :=
  (biprod.mapIso (ProdIdempotent.eSubmoduleIsoEmbeddingFst M)
      (ProdIdempotent.fSubmoduleIsoEmbeddingSnd M)).hom.hom
    ((ProdIdempotent.prodToBiprodIso ℤ ℤ M).hom.hom (firstClass, secondClass))

private theorem categorical_decomposition_value :
    categoricalDecomposition.hom.hom point = independentlyFormedBiprodPoint := by
  change (ProdIdempotent.prodDecompositionIso M).hom.hom point =
    independentlyFormedBiprodPoint
  rw [ProdIdempotent.prodDecompositionIso_hom_apply]
  exact congrArg
    (fun z : E × F =>
      (biprod.mapIso (ProdIdempotent.eSubmoduleIsoEmbeddingFst M)
          (ProdIdempotent.fSubmoduleIsoEmbeddingSnd M)).hom.hom
        ((ProdIdempotent.prodToBiprodIso ℤ ℤ M).hom.hom z))
    (show ((⟨ProdIdempotent.e ℤ ℤ • point,
          ProdIdempotent.e_smul_mem_eSubmodule point⟩ : E),
        (⟨ProdIdempotent.f ℤ ℤ • point,
          ProdIdempotent.f_smul_mem_fSubmodule point⟩ : F)) =
        (firstClass, secondClass) from raw_decomposition_value)

private theorem categorical_reconstruction_value :
    categoricalDecomposition.inv.hom independentlyFormedBiprodPoint = point := by
  have hcancel : categoricalDecomposition.inv.hom
      (categoricalDecomposition.hom.hom point) = point := by
    have h := congrArg (fun f : M ⟶ M => f.hom point)
      categoricalDecomposition.hom_inv_id
    exact h
  have h := congrArg (fun z => categoricalDecomposition.inv.hom z)
    categorical_decomposition_value
  exact h.symm.trans hcancel

private def reduction : ℤ →ₗ[ℤ] ZMod 4 :=
  (Int.castAddHom (ZMod 4)).toIntLinearMap

private theorem reduction_surjective : Function.Surjective reduction := by
  intro x
  refine ⟨(x.val : ℤ), ?_⟩
  change ((x.val : ℤ) : ZMod 4) = x
  rw [Int.cast_natCast]
  exact ZMod.natCast_zmod_val x

private theorem reduction_has_no_section :
    ¬ ∃ s : ZMod 4 →ₗ[ℤ] ℤ, reduction.comp s = LinearMap.id := by
  rintro ⟨s, hs⟩
  have hfour : (4 : ℤ) • (1 : ZMod 4) = 0 := by decide
  have hz : (4 : ℤ) * s 1 = 0 := by
    have h := s.map_smul (4 : ℤ) (1 : ZMod 4)
    rw [hfour, map_zero] at h
    exact (show (4 : ℤ) * s 1 = 0 from h.symm)
  have hs1 : s 1 = 0 := (mul_eq_zero.mp hz).resolve_left (by norm_num)
  have hid := LinearMap.congr_fun hs (1 : ZMod 4)
  simp only [LinearMap.comp_apply, LinearMap.id_apply, hs1, map_zero] at hid
  change (0 : ZMod 4) = 1 at hid
  exact (by decide : (0 : ZMod 4) ≠ 1) hid

private theorem coefficient_not_flat : ¬ Module.Flat ℤ (ZMod 4) := by
  intro hflat
  letI : Module.Flat ℤ (ZMod 4) := hflat
  have hregular : IsRegular (4 : ℤ) := IsRegular.of_ne_zero (by norm_num)
  have hinj : IsSMulRegular (ZMod 4) (4 : ℤ) :=
    Module.Flat.isSMulRegular_of_isRegular hregular
  have hfour : (4 : ℤ) • (1 : ZMod 4) = (4 : ℤ) • (0 : ZMod 4) := by
    decide
  have hzero : (1 : ZMod 4) = 0 := hinj hfour
  exact (by decide : (1 : ZMod 4) ≠ 0) hzero

private theorem ambient_not_flat : ¬ Module.Flat K M := by
  intro hflat
  letI : Module.Flat K M := hflat
  have hregular : IsRegular ((4 : ℤ), (4 : ℤ)) := by
    constructor
    · intro x y h
      apply Prod.ext
      · exact mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num)
          (congrArg Prod.fst h)
      · exact mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num)
          (congrArg Prod.snd h)
    · intro x y h
      apply Prod.ext
      · exact mul_right_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num)
          (congrArg Prod.fst h)
      · exact mul_right_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num)
          (congrArg Prod.snd h)
  have hinj : IsSMulRegular M ((4 : ℤ), (4 : ℤ)) :=
    Module.Flat.isSMulRegular_of_isRegular hregular
  have hfour : ((4 : ℤ) • (1 : ZMod 4), (4 : ℤ) • (3 : ZMod 4)) =
      ((0 : ZMod 4), (0 : ZMod 4)) := by decide
  have hzero : point = 0 := hinj (by
    change ((4 : ℤ) • (1 : ZMod 4), (4 : ℤ) • (3 : ZMod 4)) =
      ((4 : ℤ) • (0 : ZMod 4), (4 : ℤ) • (0 : ZMod 4))
    simpa only [smul_zero] using hfour)
  have hfirst : (1 : ZMod 4) = 0 := by
    have h := congrArg (fun x : M => (x.1 : ZMod 4)) hzero
    change (1 : ZMod 4) = 0 at h
    exact h
  exact (by decide : (1 : ZMod 4) ≠ 0) hfirst

example : ProdIdempotent.e ℤ ℤ • point = firstPoint := first_idempotent_value

example : ProdIdempotent.f ℤ ℤ • point = secondPoint := second_idempotent_value

example : firstClass ≠ 0 := by
  intro h
  have hv := congrArg (fun x : E => ((x : M).1 : ZMod 4)) h
  have hfirst : (1 : ZMod 4) = 0 := by
    change (1 : ZMod 4) = 0 at hv
    exact hv
  exact (by decide : (1 : ZMod 4) ≠ 0) hfirst

example : secondClass ≠ 0 := by
  intro h
  have hv := congrArg (fun x : F => ((x : M).2 : ZMod 4)) h
  have hsecond : (3 : ZMod 4) = 0 := by
    change (3 : ZMod 4) = 0 at hv
    exact hv
  exact (by decide : (3 : ZMod 4) ≠ 0) hsecond

example : rawDecomposition point = (firstClass, secondClass) := raw_decomposition_value

example : rawDecomposition.symm (firstClass, secondClass) = point := by
  exact (congrArg rawDecomposition.symm raw_decomposition_value).symm.trans
    (rawDecomposition.symm_apply_apply point)

example : categoricalDecomposition.hom.hom point = independentlyFormedBiprodPoint :=
  categorical_decomposition_value

example : categoricalDecomposition.inv.hom independentlyFormedBiprodPoint = point :=
  categorical_reconstruction_value

example : coefficientMap point = ((3 : ZMod 4), (2 : ZMod 4)) := coefficient_value

example : coefficientMap ≠ LinearMap.id := by
  intro h
  have hv := LinearMap.congr_fun h point
  have hvalues : ((3 : ZMod 4), (2 : ZMod 4)) =
      ((1 : ZMod 4), (3 : ZMod 4)) := by
    have hM : (((3 : ZMod 4), (2 : ZMod 4)) : M) = point :=
      coefficient_value.symm.trans hv
    change ((3 : ZMod 4), (2 : ZMod 4)) = ((1 : ZMod 4), (3 : ZMod 4)) at hM
    exact hM
  have hfirst : (3 : ZMod 4) = 1 := congrArg Prod.fst hvalues
  exact (by decide : (3 : ZMod 4) ≠ 1) hfirst

example : (ProdIdempotent.map_eSubmodule coefficientMap firstClass : M).1 =
    (3 : ZMod 4) := by
  have h : (3 : ℤ) • (1 : ZMod 4) = (3 : ZMod 4) := by decide
  change (3 : ℤ) • (1 : ZMod 4) = (3 : ZMod 4)
  exact h

example : (ProdIdempotent.map_fSubmodule coefficientMap secondClass : M).2 =
    (2 : ZMod 4) := by
  have h : (2 : ℤ) • (3 : ZMod 4) = (2 : ZMod 4) := by decide
  change (2 : ℤ) • (3 : ZMod 4) = (2 : ZMod 4)
  exact h

example : (ProdIdempotent.eComponentFunctor.map coefficientHom).hom firstClass =
    ProdIdempotent.map_eSubmodule_R coefficientMap firstClass := rfl

example : (ProdIdempotent.fComponentFunctor.map coefficientHom).hom secondClass =
    ProdIdempotent.map_fSubmodule_S coefficientMap secondClass := rfl

example :
    (ProdIdempotent.decomp (R := ℤ) (S := ℤ) (M := M)).comp coefficientMap =
      (LinearMap.prodMap (ProdIdempotent.map_eSubmodule coefficientMap)
          (ProdIdempotent.map_fSubmodule coefficientMap)).comp
        (ProdIdempotent.decomp (R := ℤ) (S := ℤ) (M := M)) :=
  ProdIdempotent.decomp_natural coefficientMap

example : Function.Surjective reduction := reduction_surjective

example : ¬ ∃ s : ZMod 4 →ₗ[ℤ] ℤ, reduction.comp s = LinearMap.id :=
  reduction_has_no_section

example : ¬ Module.Flat ℤ (ZMod 4) := coefficient_not_flat

example : ¬ Module.Flat K M := ambient_not_flat

/-! The ambient submodule functors and embedding comparisons act on independently
formed classes. The coefficient maps retain the distinct values `3` and `2`. -/

private def firstEmbeddedClass :
    ProdIdempotent.eSubmoduleAsModuleCat (R := ℤ) (S := ℤ) A :=
  ⟨(1 : ZMod 4), by
    rw [ProdIdempotent.eSubmodule_prodEmbeddingFst_eq_top (R := ℤ) (S := ℤ) Q]
    trivial⟩

private def secondEmbeddedClass :
    ProdIdempotent.fSubmoduleAsModuleCat (R := ℤ) (S := ℤ) B :=
  ⟨(3 : ZMod 4), by
    rw [ProdIdempotent.fSubmodule_prodEmbeddingSnd_eq_top (R := ℤ) (S := ℤ) Q]
    trivial⟩

private def firstCoefficient : Q ⟶ Q :=
  ModuleCat.ofHom ((3 : ℤ) • (LinearMap.id : ZMod 4 →ₗ[ℤ] ZMod 4))

private def secondCoefficient : Q ⟶ Q :=
  ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ZMod 4 →ₗ[ℤ] ZMod 4))

/- The bundled component objects hide their subtype carriers from coercion search.
These file-local dictionaries use only the native subtype projections. -/
private def eEmbeddedCarrierCoe :
    Coe (ProdIdempotent.eSubmoduleAsModuleCat (R := ℤ) (S := ℤ) A) Q :=
  ⟨fun x => (show ProdIdempotent.eSubmodule (R := ℤ) (S := ℤ) (M := A) from x).val⟩

private def fEmbeddedCarrierCoe :
    Coe (ProdIdempotent.fSubmoduleAsModuleCat (R := ℤ) (S := ℤ) B) Q :=
  ⟨fun x => (show ProdIdempotent.fSubmodule (R := ℤ) (S := ℤ) (M := B) from x).val⟩

private def zeroFCarrierCoe :
    Coe (ProdIdempotent.fSubmoduleAsModuleCat (R := ℤ) (S := ℤ) A) Q :=
  ⟨fun x => (show ProdIdempotent.fSubmodule (R := ℤ) (S := ℤ) (M := A) from x).val⟩

private def zeroECarrierCoe :
    Coe (ProdIdempotent.eSubmoduleAsModuleCat (R := ℤ) (S := ℤ) B) Q :=
  ⟨fun x => (show ProdIdempotent.eSubmodule (R := ℤ) (S := ℤ) (M := B) from x).val⟩

private def eAmbientFunctorCoe : Coe (ProdIdempotent.eSubmoduleFunctor.obj M) M :=
  ⟨fun x => (show E from x).val⟩

private def fAmbientFunctorCoe : Coe (ProdIdempotent.fSubmoduleFunctor.obj M) M :=
  ⟨fun x => (show F from x).val⟩

private def eAmbientComparisonCoe :
    Coe ((ProdIdempotent.eComponentFunctor ⋙ ModuleCat.prodEmbeddingFst ℤ ℤ).obj M) M :=
  ⟨fun x => (show E from x).val⟩

private def fAmbientComparisonCoe :
    Coe ((ProdIdempotent.fComponentFunctor ⋙ ModuleCat.prodEmbeddingSnd ℤ ℤ).obj M) M :=
  ⟨fun x => (show F from x).val⟩

private def identityCoefficientNumerals (n : ℕ) :
    OfNat ((𝟭 (ModuleCat.{0} ℤ)).obj Q) n := by
  change OfNat (ZMod 4) n
  infer_instance

private def firstEmbeddingNumerals (n : ℕ) : OfNat A n := by
  change OfNat (ZMod 4) n
  infer_instance

private def secondEmbeddingNumerals (n : ℕ) : OfNat B n := by
  change OfNat (ZMod 4) n
  infer_instance

attribute [local instance] eEmbeddedCarrierCoe fEmbeddedCarrierCoe zeroFCarrierCoe
  zeroECarrierCoe eAmbientFunctorCoe fAmbientFunctorCoe eAmbientComparisonCoe
  fAmbientComparisonCoe identityCoefficientNumerals
  firstEmbeddingNumerals secondEmbeddingNumerals

example : firstEmbeddedClass ≠ 0 := by
  intro h
  have hv := congrArg (fun x : ProdIdempotent.eSubmoduleAsModuleCat
      (R := ℤ) (S := ℤ) A => (x : Q)) h
  change (1 : ZMod 4) = 0 at hv
  exact (by decide : (1 : ZMod 4) ≠ 0) hv

example : secondEmbeddedClass ≠ 0 := by
  intro h
  have hv := congrArg (fun x : ProdIdempotent.fSubmoduleAsModuleCat
      (R := ℤ) (S := ℤ) B => (x : Q)) h
  change (3 : ZMod 4) = 0 at hv
  exact (by decide : (3 : ZMod 4) ≠ 0) hv

example : (ProdIdempotent.eSubmoduleFunctor.map coefficientHom).hom firstClass =
    ProdIdempotent.map_eSubmodule coefficientMap firstClass := rfl

example : (ProdIdempotent.fSubmoduleFunctor.map coefficientHom).hom secondClass =
    ProdIdempotent.map_fSubmodule coefficientMap secondClass := rfl

example : (((ProdIdempotent.eSubmoduleFunctor.map coefficientHom).hom
    firstClass : M).1 : ZMod 4) = 3 := by
  change (3 : ℤ) • (1 : ZMod 4) = (3 : ZMod 4)
  decide

example : (((ProdIdempotent.fSubmoduleFunctor.map coefficientHom).hom
    secondClass : M).2 : ZMod 4) = 2 := by
  change (2 : ℤ) • (3 : ZMod 4) = (2 : ZMod 4)
  decide

example : ((ProdIdempotent.eSubmoduleNatIsoEmbeddingFst
    (R := ℤ) (S := ℤ)).hom.app M).hom firstClass = firstClass := by
  apply Subtype.ext
  rfl

example : ((ProdIdempotent.eSubmoduleNatIsoEmbeddingFst
    (R := ℤ) (S := ℤ)).inv.app M).hom firstClass = firstClass := by
  apply Subtype.ext
  rfl

example : ((ProdIdempotent.fSubmoduleNatIsoEmbeddingSnd
    (R := ℤ) (S := ℤ)).hom.app M).hom secondClass = secondClass := by
  apply Subtype.ext
  rfl

example : ((ProdIdempotent.fSubmoduleNatIsoEmbeddingSnd
    (R := ℤ) (S := ℤ)).inv.app M).hom secondClass = secondClass := by
  apply Subtype.ext
  rfl

example : (((ProdIdempotent.eSubmoduleFunctor.map coefficientHom ≫
    (ProdIdempotent.eSubmoduleNatIsoEmbeddingFst (R := ℤ) (S := ℤ)).hom.app M).hom
      firstClass : M).1 : ZMod 4) = 3 := by
  change (3 : ℤ) • (1 : ZMod 4) = (3 : ZMod 4)
  decide

example : (((ProdIdempotent.fSubmoduleFunctor.map coefficientHom ≫
    (ProdIdempotent.fSubmoduleNatIsoEmbeddingSnd (R := ℤ) (S := ℤ)).hom.app M).hom
      secondClass : M).2 : ZMod 4) = 2 := by
  change (2 : ℤ) • (3 : ZMod 4) = (2 : ZMod 4)
  decide

example :
    (ProdIdempotent.eSubmoduleFunctor.map coefficientHom ≫
      (ProdIdempotent.eSubmoduleNatIsoEmbeddingFst (R := ℤ) (S := ℤ)).hom.app M).hom
        firstClass =
    ((ProdIdempotent.eSubmoduleNatIsoEmbeddingFst (R := ℤ) (S := ℤ)).hom.app M ≫
      (ProdIdempotent.eComponentFunctor ⋙ ModuleCat.prodEmbeddingFst ℤ ℤ).map
        coefficientHom).hom firstClass := by
  exact congrArg (fun g :
      (ProdIdempotent.eSubmoduleFunctor (R := ℤ) (S := ℤ)).obj M ⟶
        (ProdIdempotent.eComponentFunctor ⋙ ModuleCat.prodEmbeddingFst ℤ ℤ).obj M =>
      g.hom firstClass)
    ((ProdIdempotent.eSubmoduleNatIsoEmbeddingFst (R := ℤ) (S := ℤ)).hom.naturality
      coefficientHom)

example :
    (ProdIdempotent.fSubmoduleFunctor.map coefficientHom ≫
      (ProdIdempotent.fSubmoduleNatIsoEmbeddingSnd (R := ℤ) (S := ℤ)).hom.app M).hom
        secondClass =
    ((ProdIdempotent.fSubmoduleNatIsoEmbeddingSnd (R := ℤ) (S := ℤ)).hom.app M ≫
      (ProdIdempotent.fComponentFunctor ⋙ ModuleCat.prodEmbeddingSnd ℤ ℤ).map
        coefficientHom).hom secondClass := by
  exact congrArg (fun g :
      (ProdIdempotent.fSubmoduleFunctor (R := ℤ) (S := ℤ)).obj M ⟶
        (ProdIdempotent.fComponentFunctor ⋙ ModuleCat.prodEmbeddingSnd ℤ ℤ).obj M =>
      g.hom secondClass)
    ((ProdIdempotent.fSubmoduleNatIsoEmbeddingSnd (R := ℤ) (S := ℤ)).hom.naturality
      coefficientHom)

example : (ProdIdempotent.prodEmbeddingFst_eComponentIso (R := ℤ) (S := ℤ) Q).hom.hom
    firstEmbeddedClass = (1 : ZMod 4) := rfl

example : (ProdIdempotent.prodEmbeddingFst_eComponentIso (R := ℤ) (S := ℤ) Q).inv.hom
    (1 : ZMod 4) = firstEmbeddedClass := by
  apply Subtype.ext
  rfl

example : (ProdIdempotent.prodEmbeddingSnd_fComponentIso (R := ℤ) (S := ℤ) Q).hom.hom
    secondEmbeddedClass = (3 : ZMod 4) := rfl

example : (ProdIdempotent.prodEmbeddingSnd_fComponentIso (R := ℤ) (S := ℤ) Q).inv.hom
    (3 : ZMod 4) = secondEmbeddedClass := by
  apply Subtype.ext
  rfl

example : (ProdIdempotent.prodEmbeddingFst_fComponentZeroIso (R := ℤ) (S := ℤ) Q).hom.hom
    0 = PUnit.unit := rfl

example : ((ProdIdempotent.prodEmbeddingFst_fComponentZeroIso
    (R := ℤ) (S := ℤ) Q).inv.hom PUnit.unit : Q) = 0 := rfl

example : (ProdIdempotent.prodEmbeddingSnd_eComponentZeroIso (R := ℤ) (S := ℤ) Q).hom.hom
    0 = PUnit.unit := rfl

example : ((ProdIdempotent.prodEmbeddingSnd_eComponentZeroIso
    (R := ℤ) (S := ℤ) Q).inv.hom PUnit.unit : Q) = 0 := rfl

example : ((ProdIdempotent.eComponentEmbeddingFstNatIso
    (R := ℤ) (S := ℤ)).hom.app Q).hom firstEmbeddedClass = (1 : ZMod 4) := rfl

example : ((ProdIdempotent.eComponentEmbeddingFstNatIso
    (R := ℤ) (S := ℤ)).inv.app Q).hom (1 : ZMod 4) = firstEmbeddedClass := by
  apply Subtype.ext
  rfl

example : ((ProdIdempotent.fComponentEmbeddingSndNatIso
    (R := ℤ) (S := ℤ)).hom.app Q).hom secondEmbeddedClass = (3 : ZMod 4) := rfl

example : ((ProdIdempotent.fComponentEmbeddingSndNatIso
    (R := ℤ) (S := ℤ)).inv.app Q).hom (3 : ZMod 4) = secondEmbeddedClass := by
  apply Subtype.ext
  rfl

example : (((ModuleCat.prodEmbeddingFst ℤ ℤ ⋙ ProdIdempotent.eComponentFunctor).map
    firstCoefficient ≫
      (ProdIdempotent.eComponentEmbeddingFstNatIso (R := ℤ) (S := ℤ)).hom.app Q).hom
        firstEmbeddedClass : ZMod 4) = 3 := by
  change (3 : ℤ) • (1 : ZMod 4) = (3 : ZMod 4)
  decide

example : (((ProdIdempotent.eComponentEmbeddingFstNatIso (R := ℤ) (S := ℤ)).hom.app Q ≫
    firstCoefficient).hom firstEmbeddedClass : ZMod 4) = 3 := by
  change (3 : ℤ) • (1 : ZMod 4) = (3 : ZMod 4)
  decide

example : (((ModuleCat.prodEmbeddingSnd ℤ ℤ ⋙ ProdIdempotent.fComponentFunctor).map
    secondCoefficient ≫
      (ProdIdempotent.fComponentEmbeddingSndNatIso (R := ℤ) (S := ℤ)).hom.app Q).hom
        secondEmbeddedClass : ZMod 4) = 2 := by
  change (2 : ℤ) • (3 : ZMod 4) = (2 : ZMod 4)
  decide

example : (((ProdIdempotent.fComponentEmbeddingSndNatIso (R := ℤ) (S := ℤ)).hom.app Q ≫
    secondCoefficient).hom secondEmbeddedClass : ZMod 4) = 2 := by
  change (2 : ℤ) • (3 : ZMod 4) = (2 : ZMod 4)
  decide


private def firstComponentAmbientCoe :
    Coe (ProdIdempotent.eComponentFunctor.obj M) M := by
  change Coe E M
  exact ⟨fun x => x.1⟩

private def secondComponentAmbientCoe :
    Coe (ProdIdempotent.fComponentFunctor.obj M) M := by
  change Coe F M
  exact ⟨fun x => x.1⟩

attribute [local instance] firstComponentAmbientCoe secondComponentAmbientCoe

/-! The component functors' additive instances act on the sum of the nonidentity
coefficient map and the identity. The resulting coordinates are zero and one. -/

example : ProdIdempotent.eComponentFunctor.map (coefficientHom + 𝟙 M) =
    ProdIdempotent.eComponentFunctor.map coefficientHom +
      ProdIdempotent.eComponentFunctor.map (𝟙 M) :=
  (ProdIdempotent.eComponentFunctor (R := ℤ) (S := ℤ)).map_add

example : ProdIdempotent.fComponentFunctor.map (coefficientHom + 𝟙 M) =
    ProdIdempotent.fComponentFunctor.map coefficientHom +
      ProdIdempotent.fComponentFunctor.map (𝟙 M) :=
  (ProdIdempotent.fComponentFunctor (R := ℤ) (S := ℤ)).map_add

example : ((ProdIdempotent.eComponentFunctor.map (coefficientHom + 𝟙 M)).hom
    firstClass : M).1 = (0 : ZMod 4) := by
  rw [(ProdIdempotent.eComponentFunctor (R := ℤ) (S := ℤ)).map_add]
  change (3 : ℤ) • (1 : ZMod 4) + (1 : ZMod 4) = (0 : ZMod 4)
  decide

example : ((ProdIdempotent.fComponentFunctor.map (coefficientHom + 𝟙 M)).hom
    secondClass : M).2 = (1 : ZMod 4) := by
  rw [(ProdIdempotent.fComponentFunctor (R := ℤ) (S := ℤ)).map_add]
  change (2 : ℤ) • (3 : ZMod 4) + (3 : ZMod 4) = (1 : ZMod 4)
  decide

end MathlibExtTest.ModuleCat.ProductDecomposition
