/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.LinearYonedaCochainPairingNaturality
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Tactic.NormNum

/-!
# Two-input naturality of the linear Yoneda pairing

The integer cases apply both scalar maps to the original degree-one and degree-three
representatives and read the transported values.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

universe u

namespace HomologicalComplex

variable (R : Type u) [CommRing R]

/-- The monoidal structure on chain complexes of `R`-modules. -/
noncomputable local instance crossEvaluationTestMonoidalCategory :
    MonoidalCategory (ChainComplex (ModuleCat.{u} R) ℕ) :=
  HomologicalComplex.monoidalCategory
    (ModuleCat.{u} R) (ComplexShape.down ℕ)

section

-- The monoidal linear instance uses the module scalar action.
attribute [local instance 1100] ModuleCat.instLinear

/-- The linear Hom-cochain functor over `ℤ` uses `ModuleCat.instLinear`.
Its comparison and cycle descent use the same linear structure, which may
differ from the `Linear.preadditiveIntLinear` instance selected by synthesis. -/
private abbrev LHFℤ (M : ModuleCat ℤ) :=
  @linearHomCochainComplexFunctor ℤ _ (ModuleCat ℤ) _ _
    ModuleCat.instLinear M


private abbrev A2 : ModuleCat ℤ := ModuleCat.of ℤ (ℤ × ℤ)

private abbrev Z1 : ModuleCat ℤ := ModuleCat.of ℤ ℤ

/-- `(a, b) ↦ a + 2b`. -/
private noncomputable def phiLin1 : (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.fst ℤ ℤ ℤ + 2 • LinearMap.snd ℤ ℤ ℤ

/-- `(a, b) ↦ 3a + b`. -/
private noncomputable def phiLin2 : (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  3 • LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ

/-- The single chain complex with `ℤ × ℤ` in degree `1`. -/
private abbrev K1 : ChainComplex (ModuleCat ℤ) ℕ :=
  (HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.down ℕ) 1).obj A2

/-- The single chain complex with `ℤ × ℤ` in degree `3`. -/
private abbrev K2 : ChainComplex (ModuleCat ℤ) ℕ :=
  (HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.down ℕ) 3).obj A2

/-- The degree-`1` cochain given by `phiLin1`. -/
private abbrev phi1 : K1.X 1 ⟶ Z1 :=
  (singleObjXSelf (ComplexShape.down ℕ) 1 A2).hom ≫ ModuleCat.ofHom phiLin1

/-- The degree-`3` cochain given by `phiLin2`. -/
private abbrev psi2 : K2.X 3 ⟶ Z1 :=
  (singleObjXSelf (ComplexShape.down ℕ) 3 A2).hom ≫ ModuleCat.ofHom phiLin2

/-- The degree-`1` chain cycle given by `(1, 1)`. -/
private abbrev x1 : K1.cycles 1 :=
  (singleObjCyclesSelfIso (ComplexShape.down ℕ) 1 A2).inv.hom (1, 1)

/-- The degree-`3` chain cycle given by `(1, 0)`. -/
private abbrev y2 : K2.cycles 3 :=
  (singleObjCyclesSelfIso (ComplexShape.down ℕ) 3 A2).inv.hom (1, 0)

/-- The Hom-cochain complex of `K1` with coefficients `ℤ`. -/
private abbrev D1 : CochainComplex (ModuleCat ℤ) ℕ :=
  (LHFℤ Z1).obj (op K1)

/-- The Hom-cochain complex of `K2` with coefficients `ℤ`. -/
private abbrev D2 : CochainComplex (ModuleCat ℤ) ℕ :=
  (LHFℤ Z1).obj (op K2)

private lemma phi1_x1 : phi1.hom ((K1.iCycles 1).hom x1) = 3 := by
  rw [show (K1.iCycles 1).hom x1 =
    (singleObjXSelf (ComplexShape.down ℕ) 1 A2).inv.hom (1, 1) from
    ConcreteCategory.congr_hom
      (singleObjCyclesSelfIso_inv_iCycles (ComplexShape.down ℕ) 1 A2) (1, 1)]
  change ((singleObjXSelf (ComplexShape.down ℕ) 1 A2).hom ≫
      ModuleCat.ofHom phiLin1).hom
    ((singleObjXSelf (ComplexShape.down ℕ) 1 A2).inv.hom (1, 1)) = 3
  rw [ModuleCat.comp_apply]
  rw [show (singleObjXSelf (ComplexShape.down ℕ) 1 A2).hom.hom
      ((singleObjXSelf (ComplexShape.down ℕ) 1 A2).inv.hom (1, 1)) = (1, 1) from
    ConcreteCategory.congr_hom
      (singleObjXSelf (ComplexShape.down ℕ) 1 A2).inv_hom_id (1, 1)]
  rfl

private lemma psi2_y2 : psi2.hom ((K2.iCycles 3).hom y2) = 3 := by
  rw [show (K2.iCycles 3).hom y2 =
    (singleObjXSelf (ComplexShape.down ℕ) 3 A2).inv.hom (1, 0) from
    ConcreteCategory.congr_hom
      (singleObjCyclesSelfIso_inv_iCycles (ComplexShape.down ℕ) 3 A2) (1, 0)]
  change ((singleObjXSelf (ComplexShape.down ℕ) 3 A2).hom ≫
      ModuleCat.ofHom phiLin2).hom
    ((singleObjXSelf (ComplexShape.down ℕ) 3 A2).inv.hom (1, 0)) = 3
  rw [ModuleCat.comp_apply]
  rw [show (singleObjXSelf (ComplexShape.down ℕ) 3 A2).hom.hom
      ((singleObjXSelf (ComplexShape.down ℕ) 3 A2).inv.hom (1, 0)) = (1, 0) from
    ConcreteCategory.congr_hom
      (singleObjXSelf (ComplexShape.down ℕ) 3 A2).inv_hom_id (1, 0)]
  rfl

/-- Multiplication `ℤ ⊗ ℤ ⟶ ℤ`. -/
private abbrev muZ : Z1 ⊗ Z1 ⟶ Z1 := ModuleCat.ofHom (TensorProduct.lid ℤ ℤ)

private lemma muZ_tensorHom_tmul {A B : ModuleCat ℤ} (f : A ⟶ Z1) (g : B ⟶ Z1)
    (x : A) (y : B) :
    ((f ⊗ₘ g) ≫ muZ).hom (x ⊗ₜ[ℤ] y) = muZ.hom (f.hom x ⊗ₜ[ℤ] g.hom y) := by
  calc
    _ = muZ.hom ((TensorProduct.map (σ₁₂ := RingHom.id ℤ) f.hom g.hom) (x ⊗ₜ[ℤ] y)) := by
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_tensorHom]
    _ = _ := congrArg muZ.hom (TensorProduct.map_tmul
      (R := ℤ) (R₂ := ℤ) (σ₁₂ := RingHom.id ℤ)
      (M := (A : Type)) (M₂ := (Z1 : Type)) (N := (B : Type)) (N₂ := (Z1 : Type))
      f.hom g.hom x y)


/- Author of the two-input importing client: @toskua and Codex. -/

private abbrev twoInputMap₁ (a : ℤ) : K1 ⟶ K1 := a • 𝟙 K1
private abbrev twoInputMap₂ (b : ℤ) : K2 ⟶ K2 := b • 𝟙 K2
private abbrev twoInputMap₃ (a b : ℤ) : tensorObj K1 K2 ⟶ tensorObj K1 K2 :=
  tensorHom (twoInputMap₁ a) (twoInputMap₂ b)

private abbrev twoInputPair :=
  (linearYonedaCochainGradedPairing ℤ (ModuleCat.{0} ℤ)
    (𝟙 (tensorObj K1 K2)) muZ).pair 1 3

private abbrev twoInputLeft (a b : ℤ) :=
  twoInputPair ≫ ((LHFℤ Z1).map (twoInputMap₃ a b).op).f (1 + 3)

private abbrev twoInputRight (a b : ℤ) :=
  (((LHFℤ Z1).map (twoInputMap₁ a).op).f 1 ⊗ₘ
    ((LHFℤ Z1).map (twoInputMap₂ b).op).f 3) ≫ twoInputPair

private abbrev twoInputCochainPoint : (D1.X 1 ⊗ D2.X 3 : ModuleCat ℤ) :=
  phi1 ⊗ₜ[ℤ] psi2
private abbrev twoInputChainTensor : (K1.X 1 ⊗ K2.X 3 : ModuleCat ℤ) :=
  (K1.iCycles 1).hom x1 ⊗ₜ[ℤ] (K2.iCycles 3).hom y2
private abbrev twoInputChainPoint : (tensorObj K1 K2).X (1 + 3) :=
  (ιTensorObj K1 K2 1 3 (1 + 3) rfl).hom twoInputChainTensor

private lemma twoInputMap₁_eval (a : ℤ) :
    ((twoInputMap₁ a).f 1 ≫ phi1).hom ((K1.iCycles 1).hom x1) = a * 3 := by
  have hComponent : (twoInputMap₁ a).f 1 = a • 𝟙 (K1.X 1) :=
    HomologicalComplex.zsmul_f_apply a (𝟙 K1) 1
  rw [hComponent]
  change phi1.hom (a • (K1.iCycles 1).hom x1) = a * 3
  exact (phi1.hom.map_smul a ((K1.iCycles 1).hom x1)).trans
    ((congrArg (fun z : Z1 => a • z) phi1_x1).trans (smul_eq_mul a (3 : ℤ)))

private lemma twoInputMap₂_eval (b : ℤ) :
    ((twoInputMap₂ b).f 3 ≫ psi2).hom ((K2.iCycles 3).hom y2) = b * 3 := by
  have hComponent : (twoInputMap₂ b).f 3 = b • 𝟙 (K2.X 3) :=
    HomologicalComplex.zsmul_f_apply b (𝟙 K2) 3
  rw [hComponent]
  change psi2.hom (b • (K2.iCycles 3).hom y2) = b * 3
  exact (psi2.hom.map_smul b ((K2.iCycles 3).hom y2)).trans
    ((congrArg (fun z : Z1 => b • z) psi2_y2).trans (smul_eq_mul b (3 : ℤ)))

private lemma twoInputDesc_eval (phi : K1.X 1 ⟶ Z1) (psi : K2.X 3 ⟶ Z1) :
    (linearYonedaPairingDesc (ModuleCat.{0} ℤ) muZ 1 3 phi psi).hom
        twoInputChainPoint =
      phi.hom ((K1.iCycles 1).hom x1) * psi.hom ((K2.iCycles 3).hom y2) := by
  have h := congrArg
    (fun f : K1.X 1 ⊗ K2.X 3 ⟶ Z1 => f.hom twoInputChainTensor)
    (ιTensorObj_comp_linearYonedaPairingDesc (ModuleCat.{0} ℤ) muZ 1 3 phi psi)
  change (linearYonedaPairingDesc (ModuleCat.{0} ℤ) muZ 1 3 phi psi).hom twoInputChainPoint =
    ((phi ⊗ₘ psi) ≫ muZ).hom twoInputChainTensor at h
  refine (h.trans (muZ_tensorHom_tmul phi psi ((K1.iCycles 1).hom x1)
    ((K2.iCycles 3).hom y2))).trans ?_
  change TensorProduct.lid ℤ ℤ
      (phi.hom ((K1.iCycles 1).hom x1) ⊗ₜ[ℤ]
        psi.hom ((K2.iCycles 3).hom y2)) = _
  simp only [TensorProduct.lid_tmul, smul_eq_mul]

private lemma twoInputPair_tmul (phi : K1.X 1 ⟶ Z1) (psi : K2.X 3 ⟶ Z1) :
    twoInputPair.hom (phi ⊗ₜ[ℤ] psi) =
      linearYonedaPairingDesc (ModuleCat.{0} ℤ) muZ 1 3 phi psi := by
  have hPair := congrArg
    (fun f : D1.X 1 ⊗ D2.X 3 ⟶ ((LHFℤ Z1).obj (op (tensorObj K1 K2))).X (1 + 3) =>
      f.hom (phi ⊗ₜ[ℤ] psi))
    (linearYonedaCochainGradedPairing_pair ℤ (ModuleCat.{0} ℤ) (𝟙 (tensorObj K1 K2)) muZ 1 3)
  have hEval := linearYonedaCochainPair_tmul ℤ (ModuleCat.{0} ℤ)
    (𝟙 (tensorObj K1 K2)) muZ 1 3 phi psi
  simp only [HomologicalComplex.id_f, Category.id_comp] at hEval
  exact hPair.trans hEval

private lemma twoInputRight_eval (a b : ℤ) :
    ((twoInputRight a b).hom twoInputCochainPoint).hom twoInputChainPoint =
      (a * 3) * (b * 3) := by
  let f₁ := ((LHFℤ Z1).map (twoInputMap₁ a).op).f 1
  let f₂ := ((LHFℤ Z1).map (twoInputMap₂ b).op).f 3
  let phi := (twoInputMap₁ a).f 1 ≫ phi1
  let psi := (twoInputMap₂ b).f 3 ≫ psi2
  have hTensor : (f₁ ⊗ₘ f₂).hom twoInputCochainPoint = phi ⊗ₜ[ℤ] psi :=
    ModuleCat.MonoidalCategory.tensorHom_tmul f₁ f₂ (phi1 : D1.X 1) (psi2 : D2.X 3)
  change (twoInputPair.hom ((f₁ ⊗ₘ f₂).hom twoInputCochainPoint)).hom twoInputChainPoint = _
  refine (congrArg (fun x : (D1.X 1 ⊗ D2.X 3 : ModuleCat ℤ) =>
    (twoInputPair.hom x).hom twoInputChainPoint) hTensor).trans ?_
  refine (congrArg (fun f : (tensorObj K1 K2).X (1 + 3) ⟶ Z1 =>
    f.hom twoInputChainPoint) (twoInputPair_tmul phi psi)).trans ?_
  exact (twoInputDesc_eval phi psi).trans
    (congrArg₂ (fun (m n : ℤ) => m * n) (twoInputMap₁_eval a) (twoInputMap₂_eval b))

private lemma twoInputLeft_eval (a b : ℤ) :
    ((twoInputLeft a b).hom twoInputCochainPoint).hom twoInputChainPoint =
      (a * 3) * (b * 3) := by
  change ((((LHFℤ Z1).map (twoInputMap₃ a b).op).f (1 + 3)).hom
    (twoInputPair.hom (phi1 ⊗ₜ[ℤ] psi2))).hom twoInputChainPoint = _
  refine (congrArg (fun f : (tensorObj K1 K2).X (1 + 3) ⟶ Z1 =>
    ((((LHFℤ Z1).map (twoInputMap₃ a b).op).f (1 + 3)).hom f).hom twoInputChainPoint)
    (twoInputPair_tmul phi1 psi2)).trans ?_
  change ((twoInputMap₃ a b).f (1 + 3) ≫
      linearYonedaPairingDesc (ModuleCat.{0} ℤ) muZ 1 3 phi1 psi2).hom
    twoInputChainPoint = _
  have h : ιTensorObj K1 K2 1 3 (1 + 3) rfl ≫
        ((twoInputMap₃ a b).f (1 + 3) ≫
          linearYonedaPairingDesc (ModuleCat.{0} ℤ) muZ 1 3 phi1 psi2) =
      (((twoInputMap₁ a).f 1 ≫ phi1) ⊗ₘ
        ((twoInputMap₂ b).f 3 ≫ psi2)) ≫ muZ := by
    rw [← Category.assoc, ι_mapBifunctorMap]
    simp only [Category.assoc]
    change ((twoInputMap₁ a).f 1 ▷ K2.X 3) ≫
        (K1.X 1 ◁ (twoInputMap₂ b).f 3) ≫
        ιTensorObj K1 K2 1 3 (1 + 3) rfl ≫
        linearYonedaPairingDesc (ModuleCat.{0} ℤ) muZ 1 3 phi1 psi2 = _
    rw [ιTensorObj_comp_linearYonedaPairingDesc,
      ← MonoidalCategory.tensorHom_def_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  have he : ((twoInputMap₃ a b).f (1 + 3) ≫
        linearYonedaPairingDesc (ModuleCat.{0} ℤ) muZ 1 3 phi1 psi2).hom
        twoInputChainPoint =
      muZ.hom (((twoInputMap₁ a).f 1 ≫ phi1).hom ((K1.iCycles 1).hom x1) ⊗ₜ[ℤ]
        ((twoInputMap₂ b).f 3 ≫ psi2).hom ((K2.iCycles 3).hom y2)) := by
    have hv := congrArg
      (fun f : K1.X 1 ⊗ K2.X 3 ⟶ Z1 => f.hom twoInputChainTensor) h
    exact hv.trans (muZ_tensorHom_tmul ((twoInputMap₁ a).f 1 ≫ phi1)
      ((twoInputMap₂ b).f 3 ≫ psi2) ((K1.iCycles 1).hom x1) ((K2.iCycles 3).hom y2))
  refine he.trans ?_
  rw [twoInputMap₁_eval, twoInputMap₂_eval]
  change TensorProduct.lid ℤ ℤ ((a * 3) ⊗ₜ[ℤ] (b * 3)) = _
  simp only [TensorProduct.lid_tmul, smul_eq_mul]

/-- Both nonidentity input maps participate in the actual cochain square. -/
example : twoInputLeft 2 3 = twoInputRight 2 3 := by
  exact linearYonedaCochainGradedPairing_naturality ℤ (ModuleCat.{0} ℤ)
    (𝟙 (tensorObj K1 K2)) (𝟙 (tensorObj K1 K2))
    (twoInputMap₁ 2) (twoInputMap₂ 3) (twoInputMap₃ 2 3)
    (by simp only [Category.comp_id, Category.id_comp]) muZ 1 3

/-- The output-precomposition route independently reads54. -/
example : ((twoInputLeft 2 3).hom twoInputCochainPoint).hom twoInputChainPoint = 54 := by
  simpa using twoInputLeft_eval 2 3

/-- The two input-precomposition route independently reads54. -/
example : ((twoInputRight 2 3).hom twoInputCochainPoint).hom twoInputChainPoint = 54 := by
  simpa using twoInputRight_eval 2 3

/-- Omitting the first transport gives27, which differs from54. -/
example : ((twoInputRight 1 3).hom twoInputCochainPoint).hom twoInputChainPoint = 27 ∧
    ((twoInputRight 1 3).hom twoInputCochainPoint).hom twoInputChainPoint ≠ 54 := by
  have h : ((twoInputRight 1 3).hom twoInputCochainPoint).hom twoInputChainPoint = 27 := by
    simpa using twoInputRight_eval 1 3
  exact ⟨h, by rw [h]; norm_num⟩

/-- Omitting the second transport gives18, which differs from54. -/
example : ((twoInputRight 2 1).hom twoInputCochainPoint).hom twoInputChainPoint = 18 ∧
    ((twoInputRight 2 1).hom twoInputCochainPoint).hom twoInputChainPoint ≠ 54 := by
  have h : ((twoInputRight 2 1).hom twoInputCochainPoint).hom twoInputChainPoint = 18 := by
    simpa using twoInputRight_eval 2 1
  exact ⟨h, by rw [h]; norm_num⟩

/-- The cochain input is an actual nonzero pure tensor. -/
example : twoInputCochainPoint ≠ 0 := by
  intro h
  have hZero : (twoInputRight 2 3).hom twoInputCochainPoint = 0 :=
    (congrArg (twoInputRight 2 3).hom h).trans (twoInputRight 2 3).hom.map_zero
  have e := twoInputRight_eval 2 3
  rw [hZero] at e
  change (0 : ℤ) = (2 * 3) * (3 * 3) at e
  norm_num at e

/-- The included pure tensor of chain cycles is also nonzero. -/
example : twoInputChainPoint ≠ 0 := by
  intro h
  have e := twoInputRight_eval 2 3
  simp [h] at e

end

end HomologicalComplex

end
