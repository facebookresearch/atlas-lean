/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DownIntSignedTotalDefectReadout
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologyColumnDefect
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Integral checks for signed total raising and the split homology flag

On zero-differential integer rows the raising has its genuine horizontal
and vertical maps. At horizontal degree one the vertical component has
negative sign. The detector sends that component to ℤ and kills the
horizontal summand, and the zero differentials leave the identity defect
on the total. A separate test uses the split homology flag in ModuleCat ℤ.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section
namespace MathlibExtTest.IntegralSignedTotalRaising

private abbrev Z : ModuleCat ℤ := ModuleCat.of ℤ ℤ

private def zeroComplex : ChainComplex (ModuleCat ℤ) ℤ where
  X _ := Z
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

private def B : HomologicalComplex₂ (ModuleCat ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ) where
  X _ := zeroComplex
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

local instance BHasTotal : B.HasTotal (ComplexShape.down ℤ) := fun _ => inferInstance

private def s (p p' q : ℤ) : (B.X p).X q ⟶ (B.X p').X q := 𝟙 Z

private def u (p q q' : ℤ) : (B.X p).X q ⟶ (B.X p).X q' := 𝟙 Z

private def detect (p q : ℤ) : (B.X p).X q ⟶ Z := if p = 1 then 𝟙 Z else 0

private def detector : (B.total (ComplexShape.down ℤ)).X 2 ⟶ Z :=
  B.totalDesc (c₁₂ := ComplexShape.down ℤ) (fun p q _ => detect p q)

private lemma raising_readout :
    B.ιTotal (ComplexShape.down ℤ) 1 0 1 rfl ≫
        B.downIntTotalRaising s u 1 2 rfl =
      (show Z ⟶ (B.total (ComplexShape.down ℤ)).X 2 from
        B.ιTotal (ComplexShape.down ℤ) 2 0 2 rfl) -
      (show Z ⟶ (B.total (ComplexShape.down ℤ)).X 2 from
        B.ιTotal (ComplexShape.down ℤ) 1 1 2 rfl) := by
  let j₂ : Z ⟶ (B.total (ComplexShape.down ℤ)).X 2 :=
    B.ιTotal (ComplexShape.down ℤ) 2 0 2 rfl
  let j₁ : Z ⟶ (B.total (ComplexShape.down ℤ)).X 2 :=
    B.ιTotal (ComplexShape.down ℤ) 1 1 2 rfl
  have sign : (1 : ℤ).negOnePow • (𝟙 Z : Z ⟶ Z) = -(𝟙 Z : Z ⟶ Z) := by
    rw [Int.negOnePow_one, Units.smul_def, Units.coe_neg_one, neg_one_zsmul]
  have h := B.ι_downIntTotalRaising s u 1 2 0 1 1 2 rfl rfl rfl rfl rfl rfl
  change _ = (𝟙 Z : Z ⟶ Z) ≫ j₂ +
    ((1 : ℤ).negOnePow • (𝟙 Z : Z ⟶ Z)) ≫ j₁ at h
  change _ = j₂ - j₁
  exact h.trans (by rw [sign, Category.id_comp, Preadditive.neg_comp, Category.id_comp,
    sub_eq_add_neg])

example :
    (B.ιTotal (ComplexShape.down ℤ) 1 0 1 rfl ≫
      B.downIntTotalRaising s u 1 2 rfl ≫ detector).hom (1 : ℤ) = -1 := by
  let j : Z ⟶ (B.total (ComplexShape.down ℤ)).X 1 :=
    B.ιTotal (ComplexShape.down ℤ) 1 0 1 rfl
  let j₂ : Z ⟶ (B.total (ComplexShape.down ℤ)).X 2 :=
    B.ιTotal (ComplexShape.down ℤ) 2 0 2 rfl
  let j₁ : Z ⟶ (B.total (ComplexShape.down ℤ)).X 2 :=
    B.ιTotal (ComplexShape.down ℤ) 1 1 2 rfl
  have h₂ : j₂ ≫ detector = 0 := B.ι_totalDesc (fun p q _ => detect p q) 2 0 rfl
  have h₁ : j₁ ≫ detector = 𝟙 Z := B.ι_totalDesc (fun p q _ => detect p q) 1 1 rfl
  have hR : j ≫ B.downIntTotalRaising s u 1 2 rfl = j₂ - j₁ := raising_readout
  have h : j ≫ B.downIntTotalRaising s u 1 2 rfl ≫ detector = -(𝟙 Z : Z ⟶ Z) := by
    rw [← Category.assoc, hR, Preadditive.sub_comp, h₂, h₁, zero_sub]
  change (j ≫ B.downIntTotalRaising s u 1 2 rfl ≫ detector).hom (1 : ℤ) = -1
  exact (congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) h).trans rfl

example :
    B.ιTotal (ComplexShape.down ℤ) 1 0 1 rfl ≫
        (B.downIntTotalContractionDefect s u).f 1 =
      B.ιTotal (ComplexShape.down ℤ) 1 0 1 rfl := by
  have h₁ (p q : ℤ) :
      (B.d p (p - 1)).f q ≫ ((p - 1).negOnePow • u (p - 1) q (q + 1)) = 0 := by
    change (0 : Z ⟶ Z) ≫ _ = 0
    exact zero_comp
  have h₂ (p q : ℤ) :
      (p.negOnePow • u p q (q + 1)) ≫ (B.d p (p - 1)).f (q + 1) = 0 := by
    change _ ≫ (0 : Z ⟶ Z) = 0
    exact comp_zero
  let j : Z ⟶ (B.total (ComplexShape.down ℤ)).X 1 :=
    B.ιTotal (ComplexShape.down ℤ) 1 0 1 rfl
  let j' : Z ⟶ (B.total (ComplexShape.down ℤ)).X 1 :=
    B.ιTotal (ComplexShape.down ℤ) (1 + 1) (0 - 1) 1 rfl
  let a : Z ⟶ Z := B.downIntTotalDefectDiagonal s u 1 0
  let b : Z ⟶ Z := B.downIntTotalDefectLower s 1 0
  have hd : a = 𝟙 Z := by
    let zeroZ : Z ⟶ Z := 0
    let idZ : Z ⟶ Z := 𝟙 Z
    let zeroThenId : Z ⟶ Z := zeroZ ≫ idZ
    let idThenZero : Z ⟶ Z := idZ ≫ zeroZ
    let incoming : Z ⟶ Z := zeroThenId + zeroThenId
    let outgoing : Z ⟶ Z := idThenZero + idThenZero
    let diagonal : Z ⟶ Z := idZ - (incoming + outgoing)
    have hin : zeroThenId = zeroZ := zero_comp
    have hout : idThenZero = zeroZ := comp_zero
    have hIn : incoming = zeroZ :=
      (congrArg₂ (fun f g : Z ⟶ Z => f + g) hin hin).trans (zero_add zeroZ)
    have hOut : outgoing = zeroZ :=
      (congrArg₂ (fun f g : Z ⟶ Z => f + g) hout hout).trans (zero_add zeroZ)
    have hBoth : (incoming + outgoing : Z ⟶ Z) = zeroZ :=
      (congrArg₂ (fun f g : Z ⟶ Z => f + g) hIn hOut).trans (zero_add zeroZ)
    change diagonal = idZ
    exact (congrArg (fun f : Z ⟶ Z => idZ - f) hBoth).trans (sub_zero idZ)
  have hl : b = 0 := by
    change -(((1 : ℤ).negOnePow • (0 : Z ⟶ Z)) ≫ 𝟙 Z +
      (𝟙 Z : Z ⟶ Z) ≫ ((1 + 1 : ℤ).negOnePow • (0 : Z ⟶ Z))) = 0
    simp only [smul_zero, zero_comp, comp_zero, add_zero, neg_zero]
  have h : j ≫ (B.downIntTotalContractionDefect s u).f 1 = a ≫ j + b ≫ j' :=
    B.ι_downIntTotalContractionDefect s u h₁ h₂ 1 0 1 rfl rfl
  have hSum : a ≫ j + b ≫ j' = j := by
    rw [hd, hl, Category.id_comp, zero_comp, add_zero]
  exact h.trans hSum

private def split : Splitting zeroComplex := Splitting.ofZero (fun _ _ => rfl)

private def columnDefect : Z ⟶ Z :=
  split.homologyColumnDefect split split (𝟙 zeroComplex) 0 0 (𝟙 _) 0

example : columnDefect ≫ columnDefect ≫ columnDefect = 0 := by
  exact split.homologyColumnDefect_cube_zero split split (𝟙 zeroComplex) 0 0 (𝟙 _) 0 (by
    rw [zero_comp, add_zero, Category.comp_id, HomologicalComplex.homologyMap_id])

end MathlibExtTest.IntegralSignedTotalRaising
