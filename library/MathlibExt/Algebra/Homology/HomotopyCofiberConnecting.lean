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

/-! The connecting map of the cofiber sequence is induced by the given chain map. -/

@[expose] public noncomputable section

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
  let j : ℤ := i - 1
  have hij : (ComplexShape.down ℤ).Rel i j := cofiberConnecting_rel i
  have hj : (ComplexShape.down ℤ).Rel j (j - 1) := cofiberConnecting_rel j
  let x₃ : Z.cycles i ⟶ F.X j := Z.iCycles i
  let x₂ : Z.cycles i ⟶ (homotopyCofiber φ).X i :=
    x₃ ≫ homotopyCofiber.inlX φ j i hij
  let x₁ : Z.cycles i ⟶ G.X j := x₃ ≫ φ.f j
  have hx₃ : x₃ ≫ Z.d i j = 0 := by
    change Z.iCycles i ≫ Z.d i j = 0
    exact Z.iCycles_d i j
  have hx₃_read : x₃ = cofiberShiftCycleMap F i ≫ F.iCycles j := by
    change (cofiberShift F).iCycles i =
      cofiberShiftCycleMap F i ≫ F.iCycles (i - 1)
    exact (cofiberShiftCycleMap_i F i).symm
  have hx₂ : x₂ ≫ (cofiberSequence φ).g.f i = x₃ := by
    change (x₃ ≫ homotopyCofiber.inlX φ j i hij) ≫
      homotopyCofiber.fstX φ i j hij = x₃
    rw [Category.assoc, homotopyCofiber.inlX_fstX, Category.comp_id]
  have hF : x₃ ≫ F.d j (j - 1) = 0 := by
    rw [hx₃_read, Category.assoc, F.iCycles_d, Limits.comp_zero]
  have hx₁ : x₁ ≫ (cofiberSequence φ).f.f j =
      x₂ ≫ (cofiberSequence φ).X₂.d i j := by
    have hneg : x₃ ≫ (-F.d j (j - 1) ≫
        homotopyCofiber.inlX φ (j - 1) j hj) = 0 := by
      rw [Preadditive.neg_comp, Preadditive.comp_neg, ← Category.assoc,
        hF, Limits.zero_comp, neg_zero]
    change x₁ ≫ homotopyCofiber.inrX φ j =
      x₂ ≫ homotopyCofiber.d φ i j
    calc
      x₁ ≫ homotopyCofiber.inrX φ j =
          x₃ ≫ (φ.f j ≫ homotopyCofiber.inrX φ j) := Category.assoc _ _ _
      _ = x₃ ≫ (-F.d j (j - 1) ≫ homotopyCofiber.inlX φ (j - 1) j hj +
          φ.f j ≫ homotopyCofiber.inrX φ j) := by
        rw [Preadditive.comp_add, hneg, zero_add]
      _ = x₂ ≫ homotopyCofiber.d φ i j := by
        change x₃ ≫ (-F.d j (j - 1) ≫ homotopyCofiber.inlX φ (j - 1) j hj +
          φ.f j ≫ homotopyCofiber.inrX φ j) =
            (x₃ ≫ homotopyCofiber.inlX φ j i hij) ≫ homotopyCofiber.d φ i j
        rw [Category.assoc, homotopyCofiber.inlX_d φ i j (j - 1) hij hj]
  have hlift₃ (hz : x₃ ≫ Z.d i j = 0) :
      Z.liftCycles (i := i) x₃ j (ComplexShape.next_eq' (ComplexShape.down ℤ) hij) hz =
        𝟙 (Z.cycles i) := by
    apply (cancel_mono (Z.iCycles i)).1
    rw [Z.liftCycles_i, Category.id_comp]
  have hlift₁ (hz : x₁ ≫ G.d j (j - 1) = 0) :
      G.liftCycles (i := j) x₁ (j - 1)
        (ComplexShape.next_eq' (ComplexShape.down ℤ) hj) hz =
          cofiberShiftCycleMap F i ≫ cyclesMap φ j := by
    apply (cancel_mono (G.iCycles j)).1
    rw [G.liftCycles_i]
    change x₃ ≫ φ.f j =
      (cofiberShiftCycleMap F i ≫ cyclesMap φ j) ≫ G.iCycles j
    rw [Category.assoc, HomologicalComplex.cyclesMap_i,
      ← Category.assoc, ← hx₃_read]
  have hx₁_zero : x₁ ≫ G.d j (j - 1) = 0 := by
    change (x₃ ≫ φ.f j) ≫ G.d j (j - 1) = 0
    rw [Category.assoc, φ.comm j (j - 1), ← Category.assoc,
      hF, Limits.zero_comp]
  have h := (cofiberSequence_shortExact φ).δ_eq i j hij x₃ hx₃ x₂ hx₂ x₁ hx₁
    (j - 1) (ComplexShape.next_eq' (ComplexShape.down ℤ) hj)
  change Z.liftCycles (i := i) x₃ j
      (ComplexShape.next_eq' (ComplexShape.down ℤ) hij) hx₃ ≫
      Z.homologyπ i ≫ (cofiberSequence_shortExact φ).δ i j hij =
    G.liftCycles (i := j) x₁ (j - 1)
      (ComplexShape.next_eq' (ComplexShape.down ℤ) hj) hx₁_zero ≫ G.homologyπ j at h
  rw [hlift₃, Category.id_comp, hlift₁] at h
  have hπ : Z.homologyπ i ≫ (cofiberSequence_shortExact φ).δ i j hij =
      Z.homologyπ i ≫ ((cofiberShiftHomologyIso F i).hom ≫ homologyMap φ j) := by
    calc
      Z.homologyπ i ≫ (cofiberSequence_shortExact φ).δ i j hij =
          (cofiberShiftCycleMap F i ≫ cyclesMap φ j) ≫ G.homologyπ j := by
        simpa only [Category.assoc] using h
      _ = (cofiberShiftCycleMap F i ≫ F.homologyπ j) ≫ homologyMap φ j := by
        rw [Category.assoc, ← HomologicalComplex.homologyπ_naturality φ j,
          ← Category.assoc]
      _ = Z.homologyπ i ≫ ((cofiberShiftHomologyIso F i).hom ≫ homologyMap φ j) := by
        rw [← cofiberShiftHomologyIso_π F i, Category.assoc]
  apply (cancel_epi (Z.homologyπ i)).1
  exact hπ

end HomologicalComplex
