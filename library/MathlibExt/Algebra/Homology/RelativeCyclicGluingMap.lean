/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.RelativeCyclicGluing

/-!
# The relative negative-cyclic gluing map is a cochain map

`RelativeCyclicGluing` fixes the degreewise gluing maps `gluingDegree` from the compatible-class
complex of two cospans to the relative complex of the composed cospan. This file proves that they
commute with the differentials and assembles them as the cochain map
`relative_negative_cyclic_gluing`, keeping the full name of the wanted definition it provides
(hence `nolint defsWithUnderscore` on it).

The exterior blocks commute because the projections are cochain maps and the first cone
projection anticommutes with the differentials. The interior block uses the compatibility
coefficient: its differential is `-(b + b') + d β` (`compatibilityDegree_d`), and the common
`B` square `f ≫ i = g ≫ j` cancels the two boundary terms. Each step is stated for arbitrary
morphisms of a preadditive category and instantiated with the cone identities.
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.RelativeCyclicGluingMap

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.RelativeCyclicGluing
open CochainComplex.HomComplex

universe u

private theorem comp_id_aux {V : Type*} [Category V] {P Q R : V} (x : P ⟶ Q) (p : Q ⟶ R) :
    ((x ≫ 𝟙 Q) ≫ p) ≫ 𝟙 R = x ≫ p := by
  simp

section Preadditive

variable {V : Type*} [Category V] [Preadditive V]

private theorem chain_three_aux {P P' Q Q' R R' S S' : V} (dP : P ⟶ P') (p : P ⟶ Q)
    (p' : P' ⟶ Q') (dQ : Q ⟶ Q') (a : Q ⟶ R) (a' : Q' ⟶ R') (dR : R ⟶ R') (b : R ⟶ S)
    (b' : R' ⟶ S') (dS : S ⟶ S') (h₁ : p ≫ dQ = dP ≫ p') (h₂ : dQ ≫ a' = -(a ≫ dR))
    (h₃ : b ≫ dS = dR ≫ b') :
    dP ≫ p' ≫ a' ≫ b' = -((p ≫ a ≫ b) ≫ dS) := by
  rw [← Category.assoc, ← h₁, Category.assoc, ← Category.assoc dQ, h₂]
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc, h₃]

private theorem compat_aux {S₀ S₁ Dm Dr Fr B1m B1r Bp Bq RX RY UX UY : V}
    (dS : S₀ ⟶ S₁) (c₁ : S₁ ⟶ Bq) (iS₁ : S₁ ⟶ Dr) (snd₁ : Dr ⟶ B1r) (iB₁ : B1r ⟶ Bq)
    (iS₀ : S₀ ⟶ Dm) (dD : Dm ⟶ Dr) (fstD : Dm ⟶ Fr) (bd : Fr ⟶ B1r) (snd₀ : Dm ⟶ B1m)
    (dB1 : B1m ⟶ B1r) (c₀ : S₀ ⟶ Bp) (iB₀ : B1m ⟶ Bp) (dB : Bp ⟶ Bq) (proj : S₀ ⟶ Fr)
    (pX : S₀ ⟶ RX) (sX : RX ⟶ B1r) (pY : S₀ ⟶ RY) (bY : RY ⟶ B1r) (uX : RX ⟶ UX)
    (vX : UX ⟶ Bq) (uY : RY ⟶ UY) (vY : UY ⟶ Bq)
    (h₀ : c₁ = iS₁ ≫ snd₁ ≫ iB₁) (h₀' : c₀ = iS₀ ≫ snd₀ ≫ iB₀)
    (h₁ : dS ≫ iS₁ = -(iS₀ ≫ dD)) (h₂ : dD ≫ snd₁ = fstD ≫ bd + snd₀ ≫ dB1)
    (h₃ : dB1 ≫ iB₁ = -(iB₀ ≫ dB)) (h₄ : proj = iS₀ ≫ fstD)
    (h₅ : proj ≫ bd = pX ≫ sX + pY ≫ bY) (h₆ : sX ≫ iB₁ = uX ≫ vX)
    (h₇ : bY ≫ iB₁ = uY ≫ vY) :
    dS ≫ c₁ = -(pX ≫ uX ≫ vX + pY ≫ uY ≫ vY) + c₀ ≫ dB := by
  have e₁ : iS₀ ≫ fstD ≫ bd ≫ iB₁ = pX ≫ uX ≫ vX + pY ≫ uY ≫ vY := by
    rw [← Category.assoc, ← Category.assoc, ← h₄, ← Category.assoc, h₅,
      Preadditive.add_comp, Category.assoc, Category.assoc, h₆, h₇]
    simp only [Category.assoc]
  rw [h₀, h₀', ← Category.assoc dS, h₁, Preadditive.neg_comp, Category.assoc,
    ← Category.assoc dD, h₂, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
    Category.assoc, Category.assoc, h₃, e₁]
  simp only [Preadditive.comp_neg, neg_add_rev, neg_neg, Category.assoc]
  abel

private theorem fst_component_aux {S₀ S₁ Q₀ Q₁ A₁ A₂ C₁ C₂ W₀ W₁ : V}
    (G₀ : S₀ ⟶ W₀) (G₁ : S₁ ⟶ W₁) (dW : W₀ ⟶ W₁) (dS : S₀ ⟶ S₁) (φ₀ : W₀ ⟶ Q₀)
    (φ₁ : W₁ ⟶ Q₁) (dQ : Q₀ ⟶ Q₁) (pA₀ : Q₀ ⟶ A₁) (pA₁ : Q₁ ⟶ A₂) (pC₀ : Q₀ ⟶ C₁)
    (pC₁ : Q₁ ⟶ C₂) (iA : A₂ ⟶ Q₁) (iC : C₂ ⟶ Q₁) (dA : A₁ ⟶ A₂) (dC : C₁ ⟶ C₂)
    (xA₀ : S₀ ⟶ A₁) (xA₁ : S₁ ⟶ A₂) (xC₀ : S₀ ⟶ C₁) (xC₁ : S₁ ⟶ C₂)
    (h₁ : dW ≫ φ₁ = -(φ₀ ≫ dQ)) (hA₀ : G₀ ≫ φ₀ ≫ pA₀ = xA₀) (hA₁ : G₁ ≫ φ₁ ≫ pA₁ = xA₁)
    (hC₀ : G₀ ≫ φ₀ ≫ pC₀ = xC₀) (hC₁ : G₁ ≫ φ₁ ≫ pC₁ = xC₁) (hdA : pA₀ ≫ dA = dQ ≫ pA₁)
    (hdC : pC₀ ≫ dC = dQ ≫ pC₁) (hxA : dS ≫ xA₁ = -(xA₀ ≫ dA))
    (hxC : dS ≫ xC₁ = -(xC₀ ≫ dC)) (htot : pA₁ ≫ iA + pC₁ ≫ iC = 𝟙 Q₁) :
    (G₀ ≫ dW) ≫ φ₁ = (dS ≫ G₁) ≫ φ₁ := by
  have key : ∀ (x y : S₀ ⟶ Q₁), x ≫ pA₁ = y ≫ pA₁ → x ≫ pC₁ = y ≫ pC₁ → x = y := by
    intro x y hA hC
    rw [← Category.comp_id x, ← Category.comp_id y, ← htot]
    simp only [Preadditive.comp_add, ← Category.assoc, hA, hC]
  apply key
  · rw [Category.assoc, Category.assoc, ← Category.assoc dW, h₁, Preadditive.neg_comp,
      Category.assoc, ← hdA, Category.assoc, Category.assoc, hA₁, hxA, ← hA₀]
    simp only [Preadditive.comp_neg, Category.assoc]
  · rw [Category.assoc, Category.assoc, ← Category.assoc dW, h₁, Preadditive.neg_comp,
      Category.assoc, ← hdC, Category.assoc, Category.assoc, hC₁, hxC, ← hC₀]
    simp only [Preadditive.comp_neg, Category.assoc]

private theorem snd_component_aux
    {S₀ S₁ W₀ W₁ Q₀ Z₀ Z₁ RX₀ RX₁ RY₀ RY₁ ABq BCq A₁ C₁ B₀ B₁ X₀ X₁ Y₀ Y₁ : V}
    {G₀ : S₀ ⟶ W₀} {G₁ : S₁ ⟶ W₁} {dW : W₀ ⟶ W₁} {dS : S₀ ⟶ S₁} {σ₀ : W₀ ⟶ Z₀}
    {σ₁ : W₁ ⟶ Z₁} {φ₀ : W₀ ⟶ Q₀} {ψ₁ : Q₀ ⟶ Z₁} {dZ : Z₀ ⟶ Z₁} {qA : Q₀ ⟶ A₁}
    {qC : Q₀ ⟶ C₁} {pX₀ : S₀ ⟶ RX₀} {pX₁ : S₁ ⟶ RX₁} {pY₀ : S₀ ⟶ RY₀} {pY₁ : S₁ ⟶ RY₁}
    {uX : RX₀ ⟶ ABq} {uY : RY₀ ⟶ BCq} {vA : ABq ⟶ A₁} {vB : ABq ⟶ B₁} {wB : BCq ⟶ B₁}
    {wC : BCq ⟶ C₁} {sX₀ : RX₀ ⟶ X₀} {sX₁ : RX₁ ⟶ X₁} {sY₀ : RY₀ ⟶ Y₀} {sY₁ : RY₁ ⟶ Y₁}
    {i₀ : X₀ ⟶ Z₀} {i₁ : X₁ ⟶ Z₁} {j₀ : Y₀ ⟶ Z₀} {j₁ : Y₁ ⟶ Z₁} {c₀ : S₀ ⟶ B₀}
    {c₁ : S₁ ⟶ B₁} {f₀ : B₀ ⟶ X₀} {f₁ : B₁ ⟶ X₁} {e₁ : A₁ ⟶ X₁} {g₁ : B₁ ⟶ Y₁}
    {h₁ : C₁ ⟶ Y₁} {dRX : RX₀ ⟶ RX₁} {dRY : RY₀ ⟶ RY₁} {dX : X₀ ⟶ X₁} {dY : Y₀ ⟶ Y₁}
    {dB : B₀ ⟶ B₁} {dEF : ABq ⟶ X₁} {dGH : BCq ⟶ Y₁}
    (hb₁ : dW ≫ σ₁ = φ₀ ≫ ψ₁ + σ₀ ≫ dZ)
    (hz₀ : G₀ ≫ σ₀ = pX₀ ≫ sX₀ ≫ i₀ + pY₀ ≫ sY₀ ≫ j₀ + c₀ ≫ f₀ ≫ i₀)
    (hz₁ : G₁ ≫ σ₁ = pX₁ ≫ sX₁ ≫ i₁ + pY₁ ≫ sY₁ ≫ j₁ + c₁ ≫ f₁ ≫ i₁)
    (hψ : ψ₁ = qA ≫ e₁ ≫ i₁ + qC ≫ h₁ ≫ j₁)
    (hxA : G₀ ≫ φ₀ ≫ qA = pX₀ ≫ uX ≫ vA) (hxC : G₀ ≫ φ₀ ≫ qC = pY₀ ≫ uY ≫ wC)
    (hpX : pX₀ ≫ dRX = dS ≫ pX₁) (hpY : pY₀ ≫ dRY = dS ≫ pY₁)
    (hsX : dRX ≫ sX₁ = uX ≫ dEF + sX₀ ≫ dX) (hsY : dRY ≫ sY₁ = uY ≫ dGH + sY₀ ≫ dY)
    (hEF : dEF = vA ≫ e₁ + vB ≫ f₁) (hGH : dGH = wB ≫ g₁ + wC ≫ h₁)
    (hc : dS ≫ c₁ = -(pX₀ ≫ uX ≫ vB + pY₀ ≫ uY ≫ wB) + c₀ ≫ dB)
    (hcomm : g₁ ≫ j₁ = f₁ ≫ i₁) (hi : i₀ ≫ dZ = dX ≫ i₁) (hj : j₀ ≫ dZ = dY ≫ j₁)
    (hf : f₀ ≫ dX = dB ≫ f₁) :
    (G₀ ≫ dW) ≫ σ₁ = (dS ≫ G₁) ≫ σ₁ := by
  have hf' : f₀ ≫ dX ≫ i₁ = dB ≫ f₁ ≫ i₁ := by rw [← Category.assoc, hf, Category.assoc]
  have hl : (G₀ ≫ dW) ≫ σ₁ = (G₀ ≫ φ₀ ≫ qA) ≫ e₁ ≫ i₁ + (G₀ ≫ φ₀ ≫ qC) ≫ h₁ ≫ j₁ +
      (G₀ ≫ σ₀) ≫ dZ := by
    rw [Category.assoc, hb₁, hψ]
    simp only [Preadditive.comp_add, Category.assoc]
  have hr : (dS ≫ G₁) ≫ σ₁ = (pX₀ ≫ dRX) ≫ sX₁ ≫ i₁ + (pY₀ ≫ dRY) ≫ sY₁ ≫ j₁ +
      (dS ≫ c₁) ≫ f₁ ≫ i₁ := by
    rw [Category.assoc, hz₁, hpX, hpY]
    simp only [Preadditive.comp_add, Category.assoc]
  have eX : (pX₀ ≫ dRX) ≫ sX₁ ≫ i₁ = pX₀ ≫ (uX ≫ dEF + sX₀ ≫ dX) ≫ i₁ := by
    rw [Category.assoc, ← Category.assoc dRX, hsX]
  have eY : (pY₀ ≫ dRY) ≫ sY₁ ≫ j₁ = pY₀ ≫ (uY ≫ dGH + sY₀ ≫ dY) ≫ j₁ := by
    rw [Category.assoc, ← Category.assoc dRY, hsY]
  rw [hl, hr, hxA, hxC, hz₀, hc, eX, eY, hEF, hGH]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Preadditive.neg_comp,
    Category.assoc, hcomm, hi, hj, hf']
  abel

end Preadditive

variable {k : Type u} [CommRing k]

private theorem shift_neg_one_d (D : Cochains k) (r r' a a' : ℤ) (hr' : r' = r + 1)
    (ha : a = r + -1) (ha' : a' = r) (h₁ : a = r + -1) (h₂ : a' = r' + -1) :
    (D⟦(-1 : ℤ)⟧).d r r' ≫ (D.shiftFunctorObjXIso (-1) r' a' h₂).hom =
      -((D.shiftFunctorObjXIso (-1) r a h₁).hom ≫ D.d a a') := by
  subst hr' ha ha'
  rw [CochainComplex.shiftFunctor_obj_d']
  simp only [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
  erw [Category.id_comp]
  simp only [Int.reduceNeg, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul,
    Preadditive.neg_comp]
  erw [HomologicalComplex.d_comp_XIsoOfEq_hom]

private theorem shift_one_d (B : Cochains k) (a r r' : ℤ) (hr : r = a + 1) (hr' : r' = r + 1)
    (h₁ : r = a + 1) (h₂ : r' = r + 1) :
    (B⟦(1 : ℤ)⟧).d a r ≫ (B.shiftFunctorObjXIso 1 r r' h₂).hom =
      -((B.shiftFunctorObjXIso 1 a r h₁).hom ≫ B.d r r') := by
  subst hr hr'
  rw [CochainComplex.shiftFunctor_obj_d']
  simp only [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
  erw [Category.id_comp, Category.comp_id]
  simp only [Int.negOnePow_one, Units.neg_smul, one_smul]

/-- The cone boundary is the first cone projection followed by the shift identification. -/
theorem coneBoundary_f {F G : Cochains k} (φ : F ⟶ G) (r : ℤ) :
    (coneBoundary φ).f r = (CochainComplex.mappingCone.fst φ : Cochain _ _ 1).v r (r + 1) rfl ≫
      (F.shiftFunctorObjXIso 1 r (r + 1) rfl).inv := by
  rw [coneBoundary, Cocycle.homOf_f, Cocycle.rightShift_coe,
    Cochain.rightShift_v _ 1 0 _ r r _ (r + 1) rfl]

private theorem boundary_aux {F G H : Cochains k} (φ : F ⟶ G) (p : F ⟶ H) (r : ℤ) :
    (coneBoundary φ ≫ p⟦(1 : ℤ)⟧').f r ≫ (H.shiftFunctorObjXIso 1 r (r + 1) rfl).hom =
      (CochainComplex.mappingCone.fst φ : Cochain _ _ 1).v r (r + 1) rfl ≫ p.f (r + 1) := by
  rw [HomologicalComplex.comp_f, coneBoundary_f, CochainComplex.shiftFunctor_map_f']
  simp only [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
    Iso.refl_inv]
  exact comp_id_aux _ _

variable {A B C X Y Z : Cochains k}
  (e : A ⟶ X) (f : B ⟶ X) (g : B ⟶ Y) (h : C ⟶ Y) (i : X ⟶ Z) (j : Y ⟶ Z)

private theorem signed_boundary_aux (r : ℤ) :
    (-signedBoundaryX e f).f r ≫ (B.shiftFunctorObjXIso 1 r (r + 1) rfl).hom =
      (CochainComplex.mappingCone.fst (biprod.desc e f) :
          Cochain (CochainComplex.mappingCone (biprod.desc e f)) (A ⊞ B) 1).v r (r + 1) rfl ≫
        (biprod.snd : A ⊞ B ⟶ B).f (r + 1) := by
  change (-(-(coneBoundary (biprod.desc e f) ≫ (biprod.snd : A ⊞ B ⟶ B)⟦(1 : ℤ)⟧'))).f r ≫
    (B.shiftFunctorObjXIso 1 r (r + 1) rfl).hom = _
  rw [neg_neg]
  exact boundary_aux (biprod.desc e f) biprod.snd r

/-- The compatibility coefficient in degree `r`, with the intermediate degree named `m`. -/
theorem compatibilityDegree_eq (r m : ℤ) (hm : m = r - 1) :
    compatibilityDegree e f g h r =
      ((CochainComplex.mappingCone (boundaryDifference e f g h)).shiftFunctorObjXIso (-1) r m
        (by omega)).hom ≫
        (CochainComplex.mappingCone.snd (boundaryDifference e f g h)).v m m (by omega) ≫
          (B.shiftFunctorObjXIso 1 m r (by omega)).hom := by
  subst hm
  rfl

/-- The joint projection followed by the boundary difference splits into its two blocks. -/
theorem projection_boundaryDifference (r : ℤ) :
    (compatibleProjection e f g h).f r ≫ (boundaryDifference e f g h).f r =
      (projectionX e f g h).f r ≫ (-signedBoundaryX e f).f r +
        (projectionY e f g h).f r ≫ (boundaryY g h).f r := by
  rw [← HomologicalComplex.comp_f, boundaryDifference, biprod.desc_eq, Preadditive.comp_add,
    HomologicalComplex.add_f_apply, ← Category.assoc, ← Category.assoc,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  rfl

/-- The differential of the compatibility coefficient: `-(b + b') + d β` in degree `r`. -/
theorem compatibilityDegree_d (r : ℤ) :
    (compatibleComplex e f g h).d r (r + 1) ≫ compatibilityDegree e f g h (r + 1) =
      -((projectionX e f g h).f r ≫
          (CochainComplex.mappingCone.fst (biprod.desc e f) :
            Cochain (CochainComplex.mappingCone (biprod.desc e f)) (A ⊞ B) 1).v r (r + 1) rfl ≫
            (biprod.snd : A ⊞ B ⟶ B).f (r + 1) +
        (projectionY e f g h).f r ≫
          (CochainComplex.mappingCone.fst (biprod.desc g h) :
            Cochain (CochainComplex.mappingCone (biprod.desc g h)) (B ⊞ C) 1).v r (r + 1) rfl ≫
            (biprod.fst : B ⊞ C ⟶ B).f (r + 1)) +
      compatibilityDegree e f g h r ≫ B.d r (r + 1) :=
  compat_aux _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (compatibilityDegree_eq e f g h (r + 1) r (by omega))
    (compatibilityDegree_eq e f g h r (r - 1) rfl)
    (shift_neg_one_d _ r (r + 1) (r - 1) r rfl (by omega) rfl (by omega) (by omega))
    (CochainComplex.mappingCone.d_snd_v _ (r - 1) r (by omega))
    (shift_one_d B (r - 1) r (r + 1) (by omega) rfl (by omega) rfl)
    (compatibleProjection_f e f g h r) (projection_boundaryDifference e f g h r)
    (signed_boundary_aux e f r) (boundary_aux (biprod.desc g h) biprod.fst r)

/-- The exterior `A` block anticommutes with the differentials. -/
theorem exteriorA_d (r : ℤ) :
    (compatibleComplex e f g h).d r (r + 1) ≫ exteriorA e f g h (r + 1) =
      -(exteriorA e f g h r ≫ A.d (r + 1) (r + 1 + 1)) :=
  chain_three_aux _ _ _ _ _ _ _ _ _ _ ((projectionX e f g h).comm r (r + 1))
    (CochainComplex.mappingCone.d_fst_v _ r (r + 1) (r + 1 + 1) rfl rfl)
    ((biprod.fst : A ⊞ B ⟶ A).comm (r + 1) (r + 1 + 1))

/-- The exterior `C` block anticommutes with the differentials. -/
theorem exteriorC_d (r : ℤ) :
    (compatibleComplex e f g h).d r (r + 1) ≫ exteriorC e f g h (r + 1) =
      -(exteriorC e f g h r ≫ C.d (r + 1) (r + 1 + 1)) :=
  chain_three_aux _ _ _ _ _ _ _ _ _ _ ((projectionY e f g h).comm r (r + 1))
    (CochainComplex.mappingCone.d_fst_v _ r (r + 1) (r + 1 + 1) rfl rfl)
    ((biprod.snd : B ⊞ C ⟶ C).comm (r + 1) (r + 1 + 1))

private theorem biprod_total_f (K L : Cochains k) (n : ℤ) :
    (biprod.fst : K ⊞ L ⟶ K).f n ≫ (biprod.inl : K ⟶ K ⊞ L).f n +
      (biprod.snd : K ⊞ L ⟶ L).f n ≫ (biprod.inr : L ⟶ K ⊞ L).f n = 𝟙 _ := by
  rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f,
    ← HomologicalComplex.add_f_apply, biprod.total]
  rfl

private theorem biprod_desc_f {K L T : Cochains k} (a : K ⟶ T) (b : L ⟶ T) (n : ℤ) :
    (biprod.desc a b).f n = (biprod.fst : K ⊞ L ⟶ K).f n ≫ a.f n +
      (biprod.snd : K ⊞ L ⟶ L).f n ≫ b.f n := by
  rw [biprod.desc_eq, HomologicalComplex.add_f_apply, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f]

/-- The fixed gluing degree maps commute with the differentials, given the common `B` square. -/
theorem gluingDegree_comm (comm : f ≫ i = g ≫ j) (r : ℤ) :
    gluingDegree e f g h i j r ≫ (compositeRelative e h i j).d r (r + 1) =
      (compatibleComplex e f g h).d r (r + 1) ≫ gluingDegree e f g h i j (r + 1) := by
  apply CochainComplex.mappingCone.ext_to (biprod.desc (e ≫ i) (h ≫ j)) (r + 1) (r + 1 + 1) rfl
  · exact fst_component_aux _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (CochainComplex.mappingCone.d_fst_v _ r (r + 1) (r + 1 + 1) rfl rfl)
      (gluingDegree_exteriorA e f g h i j r) (gluingDegree_exteriorA e f g h i j (r + 1))
      (gluingDegree_exteriorC e f g h i j r) (gluingDegree_exteriorC e f g h i j (r + 1))
      ((biprod.fst : A ⊞ C ⟶ A).comm (r + 1) (r + 1 + 1))
      ((biprod.snd : A ⊞ C ⟶ C).comm (r + 1) (r + 1 + 1))
      (exteriorA_d e f g h r) (exteriorC_d e f g h r) (biprod_total_f A C (r + 1 + 1))
  · exact snd_component_aux (CochainComplex.mappingCone.d_snd_v _ r (r + 1) rfl)
      (gluingDegree_interiorZ e f g h i j r) (gluingDegree_interiorZ e f g h i j (r + 1))
      (biprod_desc_f (e ≫ i) (h ≫ j) (r + 1))
      (gluingDegree_exteriorA e f g h i j r) (gluingDegree_exteriorC e f g h i j r)
      ((projectionX e f g h).comm r (r + 1)) ((projectionY e f g h).comm r (r + 1))
      (CochainComplex.mappingCone.d_snd_v _ r (r + 1) rfl)
      (CochainComplex.mappingCone.d_snd_v _ r (r + 1) rfl)
      (biprod_desc_f e f (r + 1)) (biprod_desc_f g h (r + 1))
      (compatibilityDegree_d e f g h r) (congrArg (fun φ => φ.f (r + 1)) comm.symm)
      (i.comm r (r + 1)) (j.comm r (r + 1)) (f.comm r (r + 1))

end MathlibExt.Algebra.Homology.RelativeCyclicGluingMap

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

open _root_.CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.RelativeCyclicGluing

universe u

/-- The source coefficient gluing map is assembled from its fixed signed cone-degree blocks. -/
@[nolint defsWithUnderscore]
def relative_negative_cyclic_gluing (k : Type u) [Field k]
    (A B C X Y Z : Cochains k) (e : A ⟶ X) (f : B ⟶ X) (g : B ⟶ Y) (h : C ⟶ Y)
    (i : X ⟶ Z) (j : Y ⟶ Z) (comm : f ≫ i = g ≫ j) : CochainGluingModel e f g h i j comm where
  map :=
    { f := gluingDegree e f g h i j
      comm' := by
        rintro r _ rfl
        exact MathlibExt.Algebra.Homology.RelativeCyclicGluingMap.gluingDegree_comm
          e f g h i j comm r }
  normalized _ := rfl

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
