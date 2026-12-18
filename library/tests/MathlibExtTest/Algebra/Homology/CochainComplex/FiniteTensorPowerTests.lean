/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua, Codex
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.TensorPowerMaps
public import MathlibExt.Algebra.Homology.ModelCategory.IntMonoidalPreservesColimits
public meta import Mathlib.Tactic.NormNum

/-!
# Finite cochain tensor-power coordinates

The complex has two nonzero terms, both ℤ, in degrees zero and one, with differential
multiplication by two. In its tensor square the (0,1) and (1,0) summands have opposite
degree-one boundaries. Actual coproduct readers distinguish their values +2 and -2.

The public power starts at the tensor unit. The native unitor identifies its second
power with this square; the tests use that chain isomorphism to read the actual power
map and differential. Multiplication by two on each factor acts by four, and its
commuting square with the differential has a nonzero coordinate eight.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open ZeroObject

namespace MathlibExtTest.FiniteTensorPower

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ

private instance gradedTensor (X Y : GradedObject ℤ C) :
    GradedObject.HasTensor X Y := inferInstance

private def term (i : ℤ) : C := if i = 0 ∨ i = 1 then Z else 0

private def differential (i j : ℤ) : term i ⟶ term j :=
  if hi : i = 0 then
    if hj : j = 1 then
      eqToHom (by simp [term, hi]) ≫ ((2 : ℕ) • 𝟙 Z) ≫
        eqToHom (by simp [term, hj])
    else 0
  else 0

private def K : CochainComplex C ℤ where
  X := term
  d := differential
  shape i j hij := by
    by_cases hi : i = 0
    · by_cases hj : j = 1
      · subst i
        subst j
        exact (hij rfl).elim
      · simp only [differential, dif_pos hi, dif_neg hj]
    · simp only [differential, dif_neg hi]
  d_comp_d' i j k _ _ := by
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 1
      · subst j
        simp [differential]
      · simp [differential, hj]
    · simp [differential, hi]

private def times (a : ℕ) : K ⟶ K where
  f i := a • 𝟙 (K.X i)
  comm' i j _ := by
    simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul,
      Category.id_comp, Category.comp_id]

private abbrev square := HomologicalComplex.tensorObj K K

private def termReader (i : ℤ) : K.X i ⟶ Z :=
  if h : i = 0 ∨ i = 1 then eqToHom (by simp [K, term, h]) else 0

private def coordinate (p q n : ℤ) : square.X n ⟶ Z :=
  HomologicalComplex.mapBifunctorDesc
    (K₁ := K) (K₂ := K) (F := curriedTensor C) (c := ComplexShape.up ℤ)
    (fun i j _ => if i = p ∧ j = q then
      (termReader i ⊗ₘ termReader j) ≫ (λ_ Z).hom else 0)

private lemma coordinate_ι (p q i j n : ℤ) (h : i + j = n) :
    HomologicalComplex.ιTensorObj K K i j n h ≫ coordinate p q n =
      if i = p ∧ j = q then
        (termReader i ⊗ₘ termReader j) ≫ (λ_ Z).hom else 0 := by
  simp only [coordinate, HomologicalComplex.ι_mapBifunctorDesc]

private def x00 : square.X 0 :=
  (HomologicalComplex.ιTensorObj K K 0 0 0 rfl).hom
    ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))

private def x01 : square.X 1 :=
  (HomologicalComplex.ιTensorObj K K 0 1 1 rfl).hom
    ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))

private def x10 : square.X 1 :=
  (HomologicalComplex.ιTensorObj K K 1 0 1 rfl).hom
    ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))

private lemma tensor_ι_d (p q n : ℤ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj K K p q n h ≫ square.d n (n + 1) =
      (K.d p (p + 1) ▷ K.X q) ≫
        HomologicalComplex.ιTensorObj K K (p + 1) q (n + 1)
          (by simpa only [add_right_comm] using congrArg (fun z : ℤ => z + 1) h) +
      p.negOnePow • ((K.X p ◁ K.d q (q + 1)) ≫
        HomologicalComplex.ιTensorObj K K p (q + 1) (n + 1)
          (by rw [← add_assoc, h])) := by
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂]
  rw [HomologicalComplex.mapBifunctor.d₁_eq K K (curriedTensor C)
      (ComplexShape.up ℤ) (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl)
      q (n + 1)
      (by
        change (p + 1) + q = n + 1
        simpa only [add_right_comm] using congrArg (fun z : ℤ => z + 1) h),
    HomologicalComplex.mapBifunctor.d₂_eq K K (curriedTensor C)
      (ComplexShape.up ℤ) p (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl)
      (n + 1) (by change p + (q + 1) = n + 1; rw [← add_assoc, h])]
  change (1 : ℤˣ) • _ + p.negOnePow • _ = _
  rw [one_smul]

private lemma differential_zero_first :
    (coordinate 1 0 1).hom ((square.d 0 1).hom x00) = 2 := by
  have h := congrArg
    (fun f : K.X 0 ⊗ K.X 0 ⟶ Z => f.hom ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)))
    (congrArg (fun f => f ≫ coordinate 1 0 1) (tensor_ι_d 0 0 0 rfl))
  simpa [Preadditive.add_comp, Units.smul_def, Preadditive.zsmul_comp, Category.assoc,
    coordinate_ι, K, differential, termReader, term, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, nsmul_eq_mul, x00] using h

private lemma differential_zero_second :
    (coordinate 0 1 1).hom ((square.d 0 1).hom x00) = 2 := by
  have h := congrArg
    (fun f : K.X 0 ⊗ K.X 0 ⟶ Z => f.hom ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)))
    (congrArg (fun f => f ≫ coordinate 0 1 1) (tensor_ι_d 0 0 0 rfl))
  simpa [Preadditive.add_comp, Units.smul_def, Preadditive.zsmul_comp, Category.assoc,
    coordinate_ι, K, differential, termReader, term, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, nsmul_eq_mul, x00] using h

private lemma differential_one_positive :
    (coordinate 1 1 2).hom ((square.d 1 2).hom x01) = 2 := by
  have h := congrArg
    (fun f : K.X 0 ⊗ K.X 1 ⟶ Z => f.hom ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)))
    (congrArg (fun f => f ≫ coordinate 1 1 2) (tensor_ι_d 0 1 1 rfl))
  simpa [Preadditive.add_comp, Units.smul_def, Preadditive.zsmul_comp, Category.assoc,
    coordinate_ι, K, differential, termReader, term, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, nsmul_eq_mul, x01] using h

private lemma differential_one_negative :
    (coordinate 1 1 2).hom ((square.d 1 2).hom x10) = -2 := by
  have h := congrArg
    (fun f : K.X 1 ⊗ K.X 0 ⟶ Z => f.hom ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)))
    (congrArg (fun f => f ≫ coordinate 1 1 2) (tensor_ι_d 1 0 1 rfl))
  simpa [Preadditive.add_comp, Units.smul_def, Preadditive.zsmul_comp, Category.assoc,
    coordinate_ι, K, differential, termReader, term, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, nsmul_eq_mul, x10] using h

private def powerTwoIso : CochainComplex.tensorPowObj K 2 ≅ square :=
  MonoidalCategory.tensorIso (λ_ K) (Iso.refl K)

private lemma powerTwoIso_map (f : K ⟶ K) :
    CochainComplex.tensorPowMap f 2 ≫ powerTwoIso.hom =
      powerTwoIso.hom ≫ HomologicalComplex.tensorHom f f := by
  have h₁ : CochainComplex.tensorPowMap f 1 ≫ (λ_ K).hom = (λ_ K).hom ≫ f := by
    rw [CochainComplex.tensorPowMap_succ, CochainComplex.tensorPowMap_zero]
    change (𝟙_ (CochainComplex C ℤ) ◁ f) ≫ (λ_ K).hom = _
    exact MonoidalCategory.leftUnitor_naturality f
  rw [CochainComplex.tensorPowMap_succ]
  change (CochainComplex.tensorPowMap f 1 ⊗ₘ f) ≫ ((λ_ K).hom ⊗ₘ 𝟙 K) =
    ((λ_ K).hom ⊗ₘ 𝟙 K) ≫ (f ⊗ₘ f)
  simp only [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id,
    Category.id_comp, h₁]

private lemma powerTwo_map_value (a : ℕ) (n : ℤ) (x : square.X n) :
    (powerTwoIso.hom.f n).hom
      (((CochainComplex.tensorPowMap (times a) 2).f n).hom
        ((powerTwoIso.inv.f n).hom x)) =
      ((HomologicalComplex.tensorHom (times a) (times a)).f n).hom x := by
  have h : powerTwoIso.inv ≫ CochainComplex.tensorPowMap (times a) 2 ≫
      powerTwoIso.hom = HomologicalComplex.tensorHom (times a) (times a) := by
    rw [powerTwoIso_map, ← Category.assoc, powerTwoIso.inv_hom_id, Category.id_comp]
  simpa only [HomologicalComplex.comp_f, ModuleCat.comp_apply] using
    congrArg (fun f : square ⟶ square => (f.f n).hom x) h

private lemma powerTwo_d_value (i j : ℤ) (x : square.X i) :
    (powerTwoIso.hom.f j).hom
      (((CochainComplex.tensorPowObj K 2).d i j).hom
        ((powerTwoIso.inv.f i).hom x)) = (square.d i j).hom x := by
  have h : powerTwoIso.inv.f i ≫ (CochainComplex.tensorPowObj K 2).d i j ≫
      powerTwoIso.hom.f j = square.d i j := by
    rw [powerTwoIso.inv.comm_assoc]
    change square.d i j ≫ (powerTwoIso.inv ≫ powerTwoIso.hom).f j = _
    simp only [powerTwoIso.inv_hom_id, HomologicalComplex.id_f, Category.comp_id]
  simpa only [ModuleCat.comp_apply] using
    congrArg (fun f : square.X i ⟶ square.X j => f.hom x) h

private lemma square_ι_map (a : ℕ) (p q n : ℤ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj K K p q n h ≫
        (HomologicalComplex.tensorHom (times a) (times a)).f n =
      ((times a).f p ⊗ₘ (times a).f q) ≫
        HomologicalComplex.ιTensorObj K K p q n h := by
  simpa only [MonoidalCategory.tensorHom_def, Category.assoc] using
    (HomologicalComplex.ι_mapBifunctorMap (times a) (times a)
      (curriedTensor C) (ComplexShape.up ℤ) p q n h)

private lemma map_zero_four :
    (coordinate 0 0 0).hom
      (((HomologicalComplex.tensorHom (times 2) (times 2)).f 0).hom x00) = 4 := by
  have h := congrArg
    (fun f : K.X 0 ⊗ K.X 0 ⟶ Z => f.hom ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)))
    (congrArg (fun f => f ≫ coordinate 0 0 0) (square_ι_map 2 0 0 0 rfl))
  simpa [Category.assoc, coordinate_ι, times, termReader, term, K,
    ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul, nsmul_eq_mul, x00] using h

private lemma map_one_four :
    (coordinate 0 1 1).hom
      (((HomologicalComplex.tensorHom (times 2) (times 2)).f 1).hom x01) = 4 := by
  have h := congrArg
    (fun f : K.X 0 ⊗ K.X 1 ⟶ Z => f.hom ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)))
    (congrArg (fun f => f ≫ coordinate 0 1 1) (square_ι_map 2 0 1 1 rfl))
  simpa [Category.assoc, coordinate_ι, times, termReader, term, K,
    ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul, nsmul_eq_mul, x01] using h

private lemma map_zero_vector :
    ((HomologicalComplex.tensorHom (times 2) (times 2)).f 0).hom x00 =
      (4 : ℤ) • x00 := by
  have ht : ((2 : ℤ) ⊗ₜ[ℤ] (2 : ℤ)) =
      (4 : ℤ) • ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) := by
    calc
      _ = ((2 : ℤ) • (1 : ℤ)) ⊗ₜ[ℤ] ((2 : ℤ) • (1 : ℤ)) := by simp
      _ = _ := by
        simpa using
          (TensorProduct.smul_tmul_smul (2 : ℤ) (2 : ℤ) (1 : ℤ) (1 : ℤ))
  have h := congrArg
    (fun f : K.X 0 ⊗ K.X 0 ⟶ square.X 0 =>
      f.hom ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))) (square_ι_map 2 0 0 0 rfl)
  have hm : ((HomologicalComplex.tensorHom (times 2) (times 2)).f 0).hom x00 =
      (HomologicalComplex.ιTensorObj K K 0 0 0 rfl).hom
        ((2 : ℤ) ⊗ₜ[ℤ] (2 : ℤ)) := by
    simpa [x00, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul, times,
      nsmul_eq_mul] using h
  rw [ht] at hm
  simpa only [LinearMap.map_smul, RingHom.id_apply, x00] using hm

private lemma power_map_then_d_eight :
    (coordinate 1 0 1).hom ((powerTwoIso.hom.f 1).hom
      (((CochainComplex.tensorPowObj K 2).d 0 1).hom
        (((CochainComplex.tensorPowMap (times 2) 2).f 0).hom
          ((powerTwoIso.inv.f 0).hom x00)))) = 8 := by
  have h := congrArg
    (fun f : (CochainComplex.tensorPowObj K 2).X 0 ⟶ square.X 1 =>
      f.hom (((CochainComplex.tensorPowMap (times 2) 2).f 0).hom
        ((powerTwoIso.inv.f 0).hom x00))) (powerTwoIso.hom.comm 0 1)
  have hc : (powerTwoIso.hom.f 1).hom
      (((CochainComplex.tensorPowObj K 2).d 0 1).hom
        (((CochainComplex.tensorPowMap (times 2) 2).f 0).hom
          ((powerTwoIso.inv.f 0).hom x00))) =
      (square.d 0 1).hom
        (((HomologicalComplex.tensorHom (times 2) (times 2)).f 0).hom x00) := by
    simpa only [ModuleCat.comp_apply, powerTwo_map_value] using h.symm
  rw [hc, map_zero_vector]
  norm_num [LinearMap.map_smul, differential_zero_first]

private lemma power_d_then_map_eight :
    (coordinate 1 0 1).hom ((powerTwoIso.hom.f 1).hom
      (((CochainComplex.tensorPowMap (times 2) 2).f 1).hom
        (((CochainComplex.tensorPowObj K 2).d 0 1).hom
          ((powerTwoIso.inv.f 0).hom x00)))) = 8 := by
  have h := congrArg
    (fun f : (CochainComplex.tensorPowObj K 2).X 0 ⟶
        (CochainComplex.tensorPowObj K 2).X 1 =>
      (coordinate 1 0 1).hom ((powerTwoIso.hom.f 1).hom
        (f.hom ((powerTwoIso.inv.f 0).hom x00))))
    ((CochainComplex.tensorPowMap (times 2) 2).comm 0 1)
  have hc : (coordinate 1 0 1).hom ((powerTwoIso.hom.f 1).hom
      (((CochainComplex.tensorPowMap (times 2) 2).f 1).hom
        (((CochainComplex.tensorPowObj K 2).d 0 1).hom
          ((powerTwoIso.inv.f 0).hom x00)))) =
      (coordinate 1 0 1).hom ((powerTwoIso.hom.f 1).hom
        (((CochainComplex.tensorPowObj K 2).d 0 1).hom
          (((CochainComplex.tensorPowMap (times 2) 2).f 0).hom
            ((powerTwoIso.inv.f 0).hom x00)))) := by
    simpa only [ModuleCat.comp_apply] using h.symm
  exact hc.trans power_map_then_d_eight

example : (K.d 0 1).hom (1 : ℤ) = (2 : ℤ) := by
  norm_num [K, differential, term]

example : (times 2).f 0 (1 : ℤ) = (2 : ℤ) := by norm_num [times, K, term]

example : K.X (-1) = 0 ∧ K.X 2 = 0 := by norm_num [K, term]

example : CochainComplex.tensorPowMap (times 2) 0 = 𝟙 _ :=
  CochainComplex.tensorPowMap_zero _

example : CochainComplex.tensorPowMap (times 2) 2 =
    HomologicalComplex.tensorHom (CochainComplex.tensorPowMap (times 2) 1) (times 2) :=
  CochainComplex.tensorPowMap_succ _ 1

example : CochainComplex.tensorPowMap (𝟙 K) 2 = 𝟙 _ :=
  CochainComplex.tensorPowMap_id K 2

example : CochainComplex.tensorPowMap (times 2 ≫ times 3) 2 =
    CochainComplex.tensorPowMap (times 2) 2 ≫ CochainComplex.tensorPowMap (times 3) 2 :=
  CochainComplex.tensorPowMap_comp _ _ 2

example : (coordinate 1 0 1).hom ((square.d 0 1).hom x00) = 2 :=
  differential_zero_first

example : (coordinate 0 1 1).hom ((square.d 0 1).hom x00) = 2 :=
  differential_zero_second

example : (coordinate 1 1 2).hom ((square.d 1 2).hom x01) = 2 :=
  differential_one_positive

example : (coordinate 1 1 2).hom ((square.d 1 2).hom x10) = -2 :=
  differential_one_negative

example : (coordinate 0 0 0).hom ((powerTwoIso.hom.f 0).hom
    (((CochainComplex.tensorPowMap (times 2) 2).f 0).hom
      ((powerTwoIso.inv.f 0).hom x00))) = 4 := by
  rw [powerTwo_map_value]
  exact map_zero_four

example : (coordinate 0 1 1).hom ((powerTwoIso.hom.f 1).hom
    (((CochainComplex.tensorPowMap (times 2) 2).f 1).hom
      ((powerTwoIso.inv.f 1).hom x01))) = 4 := by
  rw [powerTwo_map_value]
  exact map_one_four

example : (coordinate 1 0 1).hom ((powerTwoIso.hom.f 1).hom
    (((CochainComplex.tensorPowObj K 2).d 0 1).hom
      ((powerTwoIso.inv.f 0).hom x00))) = 2 := by
  rw [powerTwo_d_value]
  exact differential_zero_first

example : (coordinate 1 1 2).hom ((powerTwoIso.hom.f 2).hom
    (((CochainComplex.tensorPowObj K 2).d 1 2).hom
      ((powerTwoIso.inv.f 1).hom x10))) = -2 := by
  rw [powerTwo_d_value]
  exact differential_one_negative

example : (coordinate 1 0 1).hom ((powerTwoIso.hom.f 1).hom
    (((CochainComplex.tensorPowObj K 2).d 0 1).hom
      (((CochainComplex.tensorPowMap (times 2) 2).f 0).hom
        ((powerTwoIso.inv.f 0).hom x00)))) = 8 := power_map_then_d_eight

example : (coordinate 1 0 1).hom ((powerTwoIso.hom.f 1).hom
    (((CochainComplex.tensorPowMap (times 2) 2).f 1).hom
      (((CochainComplex.tensorPowObj K 2).d 0 1).hom
        ((powerTwoIso.inv.f 0).hom x00)))) = 8 := power_d_then_map_eight

end MathlibExtTest.FiniteTensorPower

end
