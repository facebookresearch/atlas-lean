/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberShiftHomology
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Tactic

/-! The connecting map of the actual native cofiber sequence is the original map on homology. -/

set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {F G : ChainComplex C ℤ} (φ : F ⟶ G)

private lemma cofiberConnecting_rel (i : ℤ) :
    (ComplexShape.down ℤ).Rel i (i - 1) := by
  simp only [ComplexShape.down_Rel]
  omega

@[reassoc] lemma cofiberSequence_δ (i : ℤ) :
    (cofiberSequence_shortExact φ).δ i (i - 1) (by exact cofiberConnecting_rel i) =
      (cofiberShiftHomologyIso F i).hom ≫ homologyMap φ (i - 1) := by
  let Z := cofiberShift F
  let H := homotopyCofiber φ
  let j : ℤ := i - 1
  have hij : (ComplexShape.down ℤ).Rel i j := cofiberConnecting_rel i
  have hj : (ComplexShape.down ℤ).Rel j (j - 1) := cofiberConnecting_rel j
  have hNext₃ : (ComplexShape.down ℤ).next i = j := ComplexShape.next_eq' _ hij
  have hNext₁ : (ComplexShape.down ℤ).next j = j - 1 := ComplexShape.next_eq' _ hj
  let inl : F.X j ⟶ H.X i := homotopyCofiber.inlX φ j i hij
  let inlNext : F.X (j - 1) ⟶ H.X j := homotopyCofiber.inlX φ (j - 1) j hj
  let inr : G.X j ⟶ H.X j := homotopyCofiber.inrX φ j
  let projection : H.X i ⟶ F.X j := homotopyCofiber.fstX φ i j hij
  let dF : F.X j ⟶ F.X (j - 1) := F.d j (j - 1)
  let dH : H.X i ⟶ H.X j := homotopyCofiber.d φ i j
  let x₃ : Z.cycles i ⟶ F.X j := Z.iCycles i
  let x₂ : Z.cycles i ⟶ H.X i := x₃ ≫ inl
  let x₁ : Z.cycles i ⟶ G.X j := x₃ ≫ φ.f j
  let cycle : Z.cycles i ⟶ F.cycles j := cofiberShiftCycleMap F i
  have hCycle : cycle ≫ F.iCycles j = x₃ := cofiberShiftCycleMap_i F i
  have hx₃ : x₃ ≫ (cofiberSequence φ).X₃.d i j = 0 := by
    change x₃ ≫ (-dF) = 0
    exact Z.iCycles_d i j
  have hx₂ : x₂ ≫ (cofiberSequence φ).g.f i = x₃ := by
    have hProjection : inl ≫ projection = 𝟙 (F.X j) :=
      homotopyCofiber.inlX_fstX φ j i hij
    change (x₃ ≫ inl) ≫ projection = x₃
    exact Eq.trans (Category.assoc x₃ inl projection) <|
      Eq.trans (congrArg (fun f => x₃ ≫ f) hProjection) (Category.comp_id x₃)
  have hF : x₃ ≫ dF = 0 :=
    Eq.trans (congrArg (fun f => f ≫ dF) hCycle.symm) <|
      Eq.trans (Category.assoc cycle (F.iCycles j) dF) <|
      Eq.trans (congrArg (fun f => cycle ≫ f) (F.iCycles_d j (j - 1)))
        (by apply Limits.comp_zero)
  have hx₁ : x₁ ≫ (cofiberSequence φ).f.f j = x₂ ≫ (cofiberSequence φ).X₂.d i j := by
    let signed : F.X j ⟶ H.X j := -(dF ≫ inlNext)
    let cross : F.X j ⟶ H.X j := φ.f j ≫ inr
    have hNative : inl ≫ dH = signed + cross :=
      homotopyCofiber.inlX_d φ i j (j - 1) hij hj
    have hNeg : x₃ ≫ signed = 0 := by
      change x₃ ≫ (-(dF ≫ inlNext)) = 0
      rw [Preadditive.comp_neg, ← Category.assoc x₃ dF inlNext,
        hF, Limits.zero_comp, neg_zero]
    have hSum : x₃ ≫ (signed + cross) = x₃ ≫ cross := by
      rw [Preadditive.comp_add, hNeg, zero_add]
    change (x₃ ≫ φ.f j) ≫ inr = (x₃ ≫ inl) ≫ dH
    exact Eq.trans (Category.assoc x₃ (φ.f j) inr) <|
      Eq.trans hSum.symm <|
      Eq.trans (congrArg (fun f => x₃ ≫ f) hNative.symm)
        (Category.assoc x₃ inl dH).symm
  have hx₁Zero : x₁ ≫ (cofiberSequence φ).X₁.d j (j - 1) = 0 := by
    change (x₃ ≫ φ.f j) ≫ G.d j (j - 1) = 0
    exact Eq.trans (Category.assoc x₃ (φ.f j) (G.d j (j - 1))) <|
      Eq.trans (congrArg (fun f => x₃ ≫ f) (φ.comm j (j - 1))) <|
      Eq.trans (Category.assoc x₃ dF (φ.f (j - 1))).symm <|
      Eq.trans (congrArg (fun f => f ≫ φ.f (j - 1)) hF) (by apply Limits.zero_comp)
  let lift₃ := (cofiberSequence φ).X₃.liftCycles (i := i) x₃ j hNext₃ hx₃
  let lift₁ := (cofiberSequence φ).X₁.liftCycles (i := j) x₁ (j - 1) hNext₁ hx₁Zero
  have hLift₃ : lift₃ = 𝟙 ((cofiberSequence φ).X₃.cycles i) := by
    let inclusion : (cofiberSequence φ).X₃.cycles i ⟶ F.X j :=
      (cofiberSequence φ).X₃.iCycles i
    apply (cancel_mono ((cofiberSequence φ).X₃.iCycles i)).1
    have hRead : lift₃ ≫ inclusion = x₃ :=
      (cofiberSequence φ).X₃.liftCycles_i x₃ j hNext₃ hx₃
    exact hRead.trans (Category.id_comp inclusion).symm
  have hLift₁ : lift₁ = cycle ≫ cyclesMap φ j := by
    apply (cancel_mono ((cofiberSequence φ).X₁.iCycles j)).1
    have hRead : lift₁ ≫ G.iCycles j = x₁ :=
      (cofiberSequence φ).X₁.liftCycles_i x₁ (j - 1) hNext₁ hx₁Zero
    have hTarget : (cycle ≫ cyclesMap φ j) ≫ G.iCycles j = x₁ :=
      Eq.trans (Category.assoc cycle (cyclesMap φ j) (G.iCycles j)) <|
        Eq.trans (congrArg (fun f => cycle ≫ f) (HomologicalComplex.cyclesMap_i φ j)) <|
        Eq.trans (Category.assoc cycle (F.iCycles j) (φ.f j)).symm
          (congrArg (fun f => f ≫ φ.f j) hCycle)
    exact hRead.trans hTarget.symm
  let δ := (cofiberSequence_shortExact φ).δ i j hij
  let π₃ := (cofiberSequence φ).X₃.homologyπ i
  let π₁ := (cofiberSequence φ).X₁.homologyπ j
  have hNative : lift₃ ≫ π₃ ≫ δ = lift₁ ≫ π₁ :=
    (cofiberSequence_shortExact φ).δ_eq i j hij x₃ hx₃ x₂ hx₂ x₁ hx₁ (j - 1) hNext₁
  have hRead₃ : lift₃ ≫ π₃ ≫ δ = π₃ ≫ δ :=
    Eq.trans (congrArg (fun f => f ≫ π₃ ≫ δ) hLift₃) (Category.id_comp (π₃ ≫ δ))
  have hCycleHomology : (cycle ≫ cyclesMap φ j) ≫ π₁ =
      (cycle ≫ F.homologyπ j) ≫ homologyMap φ j :=
    Eq.trans (Category.assoc cycle (cyclesMap φ j) π₁) <|
      Eq.trans (congrArg (fun f => cycle ≫ f) (HomologicalComplex.homologyπ_naturality φ j).symm)
        (Category.assoc cycle (F.homologyπ j) (homologyMap φ j)).symm
  have hIso : π₃ ≫ (cofiberShiftHomologyIso F i).hom = cycle ≫ F.homologyπ j :=
    cofiberShiftHomologyIso_π F i
  have hπ : π₃ ≫ δ = π₃ ≫ ((cofiberShiftHomologyIso F i).hom ≫ homologyMap φ j) :=
    Eq.trans hRead₃.symm <|
      Eq.trans hNative <|
      Eq.trans (congrArg (fun f => f ≫ π₁) hLift₁) <|
      Eq.trans hCycleHomology <|
      Eq.trans (congrArg (fun f => f ≫ homologyMap φ j) hIso.symm)
        (Category.assoc π₃ (cofiberShiftHomologyIso F i).hom (homologyMap φ j))
  exact (cancel_epi π₃).1 hπ

end HomologicalComplex
