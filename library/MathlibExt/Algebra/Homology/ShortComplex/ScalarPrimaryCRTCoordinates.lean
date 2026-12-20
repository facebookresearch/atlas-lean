/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarTorsionMaps

/-!
# Normalized primary-power CRT coordinates

The published scalar-product splitting supplies the two native biproduct charts.
The torsion chart is normalized on its second endpoint by the inverse of the
first scalar; the coinvariant chart is normalized on its first endpoint by the
second scalar. Thus the quotient chart has the two original quotient projections,
while the torsion chart records complementary Bezout projectors into the object.
All normalization maps are existing native scalar-annihilator isomorphisms.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (M : C) (n m a b : ℤ)

/-- The native product torsion chart has its original first projected inclusion. -/
@[reassoc] theorem scalarProductKernelBiproductIso_fst_ι (h : a * n + b * m = 1) :
    (scalarProductKernelBiproductIso n m a b M h).hom ≫ biprod.fst ≫
      kernel.ι (n • 𝟙 M) = (b * m) • kernel.ι ((n * m) • 𝟙 M) := by
  let S := scalarProductKernelRow M n m
  let hS := scalarProductKernelRow_shortExact_of_coprime M n m a b h
  let σ := scalarProductKernelRow_coprimeSplitting M n m a b h
  have hr : σ.r ≫ S.f = (b * m) • 𝟙 S.X₂ := by
    change (b • coprimeScalarRetractionBase S hS m (scalarKernel_annihilator M m)) ≫
      S.f = (b * m) • 𝟙 S.X₂
    rw [Preadditive.zsmul_comp, coprimeScalarRetractionBase_f]
    simp [mul_smul]
  change (biprod.lift σ.r S.g) ≫ biprod.fst ≫ kernel.ι (n • 𝟙 M) = _
  rw [biprod.lift_fst_assoc, ← scalarProductKernelFirst_ι M n m,
    ← Category.assoc, hr]
  simp [Preadditive.zsmul_comp]

/-- The native product torsion chart retains the second original kernel map. -/
@[reassoc] theorem scalarProductKernelBiproductIso_snd_ι (h : a * n + b * m = 1) :
    (scalarProductKernelBiproductIso n m a b M h).hom ≫ biprod.snd ≫
      kernel.ι (m • 𝟙 M) = kernel.ι ((n * m) • 𝟙 M) ≫ (n • 𝟙 M) := by
  change (biprod.lift _ (scalarProductKernelSecond M n m)) ≫ biprod.snd ≫
    kernel.ι (m • 𝟙 M) = _
  simp only [biprod.lift_snd_assoc, scalarProductKernelSecond_ι]

/-- The first native coinvariant coordinate contains the chosen Bezout coefficient. -/
@[reassoc] theorem scalarProductCokernelBiproductIso_π_fst (h : a * n + b * m = 1) :
    cokernel.π ((n * m) • 𝟙 M) ≫
      (scalarProductCokernelBiproductIso n m a b M h).hom ≫ biprod.fst =
        b • cokernel.π (n • 𝟙 M) := by
  let S := scalarProductCokernelRow M n m
  let hS := scalarProductCokernelRow_shortExact_of_coprime M n m a b h
  let R := coprimeScalarRetractionBase S hS m (scalarCokernel_annihilator M m)
  letI := hS.mono_f
  have hR : cokernel.π ((n * m) • 𝟙 M) ≫ R = cokernel.π (n • 𝟙 M) := by
    apply (cancel_mono S.f).1
    simp only [Category.assoc, coprimeScalarRetractionBase_f,
      Preadditive.comp_zsmul, Category.comp_id, scalarProductCokernelFirst_π]
    simp [Preadditive.zsmul_comp]
  change cokernel.π ((n * m) • 𝟙 M) ≫ (biprod.lift (b • R) S.g) ≫ biprod.fst = _
  rw [biprod.lift_fst, Preadditive.comp_zsmul, hR]

/-- The second native coinvariant coordinate is the original target quotient projection. -/
@[reassoc] theorem scalarProductCokernelBiproductIso_π_snd (h : a * n + b * m = 1) :
    cokernel.π ((n * m) • 𝟙 M) ≫
      (scalarProductCokernelBiproductIso n m a b M h).hom ≫ biprod.snd =
        cokernel.π (m • 𝟙 M) := by
  change cokernel.π ((n * m) • 𝟙 M) ≫
    (biprod.lift _ (scalarProductCokernelSecond M n m)) ≫ biprod.snd = _
  simp only [biprod.lift_snd, scalarProductCokernelSecond_π]

/-- Normalize the native torsion chart by the actual scalar inverse on its second endpoint. -/
def scalarTorsionCRT (h : a * n + b * m = 1) :
    kernel ((n * m) • 𝟙 M) ≅ kernel (n • 𝟙 M) ⊞ kernel (m • 𝟙 M) :=
  scalarProductKernelBiproductIso n m a b M h ≪≫
    biprod.mapIso (Iso.refl _) (scalarKernelBezoutIso M m n a b h).symm

/-- Normalize the native quotient chart to the two original quotient projections. -/
def scalarCoinvariantCRT (h : a * n + b * m = 1) :
    cokernel ((n * m) • 𝟙 M) ≅ cokernel (n • 𝟙 M) ⊞ cokernel (m • 𝟙 M) :=
  scalarProductCokernelBiproductIso n m a b M h ≪≫
    biprod.mapIso (scalarCokernelBezoutIso M n m b a ((add_comm _ _).trans h)) (Iso.refl _)

/-- The first normalized torsion coordinate is the original complementary projector. -/
@[reassoc] theorem scalarTorsionCRT_fst_ι (h : a * n + b * m = 1) :
    (scalarTorsionCRT M n m a b h).hom ≫ biprod.fst ≫ kernel.ι (n • 𝟙 M) =
      (b * m) • kernel.ι ((n * m) • 𝟙 M) := by
  simp only [scalarTorsionCRT, Iso.trans_hom, biprod.mapIso_hom,
    Category.assoc, biprod.map_fst_assoc, Iso.refl_hom, Category.id_comp]
  exact scalarProductKernelBiproductIso_fst_ι M n m a b h

/-- The second normalized torsion coordinate is the other complementary projector. -/
@[reassoc] theorem scalarTorsionCRT_snd_ι (h : a * n + b * m = 1) :
    (scalarTorsionCRT M n m a b h).hom ≫ biprod.snd ≫ kernel.ι (m • 𝟙 M) =
      (a * n) • kernel.ι ((n * m) • 𝟙 M) := by
  change (scalarProductKernelBiproductIso n m a b M h).hom ≫
    biprod.map (𝟙 _) (a • 𝟙 _) ≫ biprod.snd ≫ kernel.ι (m • 𝟙 M) = _
  simp only [biprod.map_snd_assoc, Preadditive.zsmul_comp, Category.id_comp,
    Preadditive.comp_zsmul, scalarProductKernelBiproductIso_snd_ι]
  simp [Preadditive.comp_zsmul, mul_smul, mul_comm a n]

/-- The first normalized quotient coordinate is exactly its original projection. -/
@[reassoc] theorem scalarCoinvariantCRT_π_fst (h : a * n + b * m = 1) :
    cokernel.π ((n * m) • 𝟙 M) ≫ (scalarCoinvariantCRT M n m a b h).hom ≫ biprod.fst =
      cokernel.π (n • 𝟙 M) := by
  change cokernel.π ((n * m) • 𝟙 M) ≫
    (scalarProductCokernelBiproductIso n m a b M h).hom ≫
      biprod.map (m • 𝟙 _) (𝟙 _) ≫ biprod.fst = _
  simp only [Category.assoc, biprod.map_fst,
    scalarProductCokernelBiproductIso_π_fst_assoc]
  have H := scalarAnnihilatorBezout_identity (cokernel (n • 𝟙 M)) n m b a
    (scalarCokernel_annihilator M n) ((add_comm _ _).trans h)
  calc
    (b • cokernel.π (n • 𝟙 M)) ≫ (m • 𝟙 _) =
        cokernel.π (n • 𝟙 M) ≫ ((b * m) • 𝟙 _) := by
      simp [Preadditive.zsmul_comp, Preadditive.comp_zsmul, mul_smul]
    _ = cokernel.π (n • 𝟙 M) := by rw [H, Category.comp_id]

/-- The second normalized quotient coordinate remains its original projection. -/
@[reassoc] theorem scalarCoinvariantCRT_π_snd (h : a * n + b * m = 1) :
    cokernel.π ((n * m) • 𝟙 M) ≫ (scalarCoinvariantCRT M n m a b h).hom ≫ biprod.snd =
      cokernel.π (m • 𝟙 M) := by
  simp only [scalarCoinvariantCRT, Iso.trans_hom, biprod.mapIso_hom,
    Category.assoc, biprod.map_snd, Iso.refl_hom, Category.comp_id]
  exact scalarProductCokernelBiproductIso_π_snd M n m a b h

/-- Original coefficient maps commute with the normalized torsion CRT chart. -/
@[reassoc] theorem scalarTorsionCRT_naturality {N : C} (u : M ⟶ N)
    (h : a * n + b * m = 1) :
    scalarTorsionMap (n * m) u ≫ (scalarTorsionCRT N n m a b h).hom =
      (scalarTorsionCRT M n m a b h).hom ≫
        biprod.map (scalarTorsionMap n u) (scalarTorsionMap m u) := by
  apply biprod.hom_ext
  · apply (cancel_mono (kernel.ι (n • 𝟙 N))).1
    simp [Category.assoc, scalarTorsionCRT_fst_ι, Preadditive.comp_zsmul,
      Preadditive.zsmul_comp]
  · apply (cancel_mono (kernel.ι (m • 𝟙 N))).1
    simp [Category.assoc, scalarTorsionCRT_snd_ι, Preadditive.comp_zsmul,
      Preadditive.zsmul_comp]

/-- Original coefficient maps commute with the two unscaled quotient coordinates. -/
@[reassoc] theorem scalarCoinvariantCRT_naturality {N : C} (u : M ⟶ N)
    (h : a * n + b * m = 1) :
    scalarCoinvariantMap (n * m) u ≫ (scalarCoinvariantCRT N n m a b h).hom =
      (scalarCoinvariantCRT M n m a b h).hom ≫
        biprod.map (scalarCoinvariantMap n u) (scalarCoinvariantMap m u) := by
  apply biprod.hom_ext
  · apply (cancel_epi (cokernel.π ((n * m) • 𝟙 M))).1
    simp [Category.assoc, scalarCoinvariantCRT_π_fst]
  · apply (cancel_epi (cokernel.π ((n * m) • 𝟙 M))).1
    simp [Category.assoc, scalarCoinvariantCRT_π_snd]

/-- The first normalized torsion summand returns to its original inclusion. -/
@[reassoc] theorem scalarTorsionCRT_inl_inv_ι (h : a * n + b * m = 1) :
    biprod.inl ≫ (scalarTorsionCRT M n m a b h).inv ≫
      kernel.ι ((n * m) • 𝟙 M) = kernel.ι (n • 𝟙 M) := by
  change biprod.inl ≫ biprod.map (𝟙 _) (n • 𝟙 _) ≫
    (biprod.desc (scalarProductKernelFirst M n m) _) ≫ kernel.ι ((n * m) • 𝟙 M) = _
  simp [Category.assoc, scalarProductKernelFirst_ι]

/-- The second normalized torsion summand also returns to its original inclusion. -/
@[reassoc] theorem scalarTorsionCRT_inr_inv_ι (h : a * n + b * m = 1) :
    biprod.inr ≫ (scalarTorsionCRT M n m a b h).inv ≫
      kernel.ι ((n * m) • 𝟙 M) = kernel.ι (m • 𝟙 M) := by
  let σ := scalarProductKernelRow_coprimeSplitting M n m a b h
  change biprod.inr ≫ biprod.map (𝟙 _) (n • 𝟙 _) ≫
    (biprod.desc (scalarProductKernelFirst M n m) σ.s) ≫
      kernel.ι ((n * m) • 𝟙 M) = _
  simp only [biprod.inr_map_assoc, biprod.inr_desc_assoc]
  calc
    (n • 𝟙 _) ≫ σ.s ≫ kernel.ι ((n * m) • 𝟙 M) =
        σ.s ≫ kernel.ι ((n * m) • 𝟙 M) ≫ (n • 𝟙 M) := by
      simp [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
    _ = σ.s ≫ scalarProductKernelSecond M n m ≫ kernel.ι (m • 𝟙 M) := by
      rw [scalarProductKernelSecond_ι]
    _ = kernel.ι (m • 𝟙 M) := by
      rw [← Category.assoc, σ.s_g, Category.id_comp]

/-- The first original quotient lifts back by its complementary Bezout coefficient. -/
@[reassoc] theorem scalarCoinvariantCRT_π_inl_inv (h : a * n + b * m = 1) :
    cokernel.π (n • 𝟙 M) ≫ biprod.inl ≫ (scalarCoinvariantCRT M n m a b h).inv =
      (b * m) • cokernel.π ((n * m) • 𝟙 M) := by
  change cokernel.π (n • 𝟙 M) ≫ biprod.inl ≫ biprod.map (b • 𝟙 _) (𝟙 _) ≫
    (biprod.desc (scalarProductCokernelFirst M n m) _) = _
  simp [Category.assoc, scalarProductCokernelFirst_π,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, mul_smul]

/-- The second original quotient lifts back by the other complementary coefficient. -/
@[reassoc] theorem scalarCoinvariantCRT_π_inr_inv (h : a * n + b * m = 1) :
    cokernel.π (m • 𝟙 M) ≫ biprod.inr ≫ (scalarCoinvariantCRT M n m a b h).inv =
      (a * n) • cokernel.π ((n * m) • 𝟙 M) := by
  let S := scalarProductCokernelRow M n m
  let hS := scalarProductCokernelRow_shortExact_of_coprime M n m a b h
  let L := coprimeScalarSectionBase S hS n (scalarCokernel_annihilator M n)
  change cokernel.π (m • 𝟙 M) ≫ biprod.inr ≫ biprod.map (b • 𝟙 _) (𝟙 _) ≫
    (biprod.desc S.f (a • L)) = _
  simp only [biprod.inr_map_assoc, Category.id_comp, biprod.inr_desc]
  rw [← scalarProductCokernelSecond_π M n m, Category.assoc,
    Preadditive.comp_zsmul, coprimeScalarSectionBase_g]
  simp [Preadditive.comp_zsmul, mul_smul]

end CategoryTheory.ShortComplex
