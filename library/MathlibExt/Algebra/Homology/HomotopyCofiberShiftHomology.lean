/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberSequence
public import Mathlib.Algebra.Homology.ShortComplex.Homology
public import Mathlib.Tactic

/-! The signed shift of a chain complex has homology isomorphic to its shifted homology. -/

@[expose] public noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

private lemma cofiberShift_rel (i : ℤ) :
    (ComplexShape.down ℤ).Rel i (i - 1) := by
  simp only [ComplexShape.down_Rel]
  omega

/-- Negation is an involutive isomorphism of an object in an abelian category. -/
noncomputable def cofiberNegSelfIso (X : C) : X ≅ X where
  hom := -𝟙 X
  inv := -𝟙 X
  hom_inv_id := by
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.id_comp]
  inv_hom_id := by
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.id_comp]

private lemma cofiber_cast_d (F : ChainComplex C ℤ) {a b c : ℤ} (h : a = b) :
    eqToHom (congrArg F.X h) ≫ F.d b c = F.d a c := by
  subst b
  simp

/-- The negative-shift adjacent complex has its two signed endpoint charts.

The three terms use degrees \(i+1,i,i-1\) in the shift and
\(i,i-1,i-2\) in the source, with negation at the two endpoints. -/
noncomputable def cofiberShiftExplicitShortComplexIso
    (F : ChainComplex C ℤ) (i : ℤ) :
    (cofiberShift F).sc' (i + 1) i (i - 1) ≅
      F.sc' i (i - 1) ((i - 1) - 1) := by
  refine ShortComplex.isoMk
    ((eqToIso (congrArg F.X (by omega : (i + 1) - 1 = i))) ≪≫
      cofiberNegSelfIso (F.X i))
    (Iso.refl (F.X (i - 1)))
    (cofiberNegSelfIso (F.X ((i - 1) - 1))) ?_ ?_
  · change (eqToHom (congrArg F.X (by omega : (i + 1) - 1 = i)) ≫
      (-𝟙 (F.X i))) ≫ F.d i (i - 1) =
        (-F.d ((i + 1) - 1) (i - 1)) ≫ 𝟙 (F.X (i - 1))
    have hcast := F.XIsoOfEq_hom_comp_d
      (by omega : (i + 1) - 1 = i) (i - 1)
    simpa only [HomologicalComplex.XIsoOfEq, eqToIso.hom,
      Preadditive.comp_neg, Category.comp_id, Preadditive.neg_comp] using
      congrArg (fun f : F.X ((i + 1) - 1) ⟶ F.X (i - 1) => -f) hcast
  · change 𝟙 (F.X (i - 1)) ≫ F.d (i - 1) ((i - 1) - 1) =
      (-F.d (i - 1) ((i - 1) - 1)) ≫ (-𝟙 (F.X ((i - 1) - 1)))
    simp only [Category.id_comp, Preadditive.comp_neg, Preadditive.neg_comp,
      Category.comp_id, neg_neg]

noncomputable def cofiberShiftShortComplexIso (F : ChainComplex C ℤ) (i : ℤ) :
    (cofiberShift F).sc i ≅ F.sc (i - 1) := by
  have h₁ : (ComplexShape.down ℤ).Rel (i + 1) i := by
    simp only [ComplexShape.down_Rel]
  have h₂ : (ComplexShape.down ℤ).Rel i (i - 1) := by
    simp only [ComplexShape.down_Rel]
    omega
  have h₃ : (ComplexShape.down ℤ).Rel (i - 1) ((i - 1) - 1) := by
    simp only [ComplexShape.down_Rel]
    omega
  exact (((cofiberShift F).isoSc' (i + 1) i (i - 1)
      (ComplexShape.prev_eq' (ComplexShape.down ℤ) h₁)
      (ComplexShape.next_eq' (ComplexShape.down ℤ) h₂)) ≪≫
    cofiberShiftExplicitShortComplexIso F i) ≪≫
    (F.isoSc' i (i - 1) ((i - 1) - 1)
      (ComplexShape.prev_eq' (ComplexShape.down ℤ) h₂)
      (ComplexShape.next_eq' (ComplexShape.down ℤ) h₃)).symm

lemma cofiberShiftShortComplexIso_middle (F : ChainComplex C ℤ) (i : ℤ) :
    (cofiberShiftShortComplexIso F i).hom.τ₂ = 𝟙 (F.X (i - 1)) := by
  dsimp only [cofiberShiftShortComplexIso, cofiberShift, HomologicalComplex.isoSc',
    HomologicalComplex.natIsoSc', cofiberShiftExplicitShortComplexIso,
    Iso.trans, Iso.symm, NatIso.ofComponents, ShortComplex.isoMk,
    ShortComplex.homMk, Iso.refl]
  simp only [Category.id_comp]

noncomputable def cofiberShiftHomologyIso (F : ChainComplex C ℤ) (i : ℤ) :
    (cofiberShift F).homology i ≅ F.homology (i - 1) :=
  ShortComplex.homologyMapIso (cofiberShiftShortComplexIso F i)

noncomputable def cofiberShiftCycleMap (F : ChainComplex C ℤ) (i : ℤ) :
    (cofiberShift F).cycles i ⟶ F.cycles (i - 1) :=
  ShortComplex.cyclesMap (cofiberShiftShortComplexIso F i).hom

@[reassoc] lemma cofiberShiftCycleMap_i (F : ChainComplex C ℤ) (i : ℤ) :
    cofiberShiftCycleMap F i ≫ F.iCycles (i - 1) = (cofiberShift F).iCycles i := by
  have h := ShortComplex.cyclesMap_i (cofiberShiftShortComplexIso F i).hom
  change cofiberShiftCycleMap F i ≫ F.iCycles (i - 1) =
    (cofiberShift F).iCycles i ≫ (cofiberShiftShortComplexIso F i).hom.τ₂ at h
  rw [cofiberShiftShortComplexIso_middle, Category.comp_id] at h
  exact h

@[reassoc] lemma cofiberShiftHomologyIso_π (F : ChainComplex C ℤ) (i : ℤ) :
    (cofiberShift F).homologyπ i ≫ (cofiberShiftHomologyIso F i).hom =
      cofiberShiftCycleMap F i ≫ F.homologyπ (i - 1) := by
  exact ShortComplex.homologyπ_naturality (cofiberShiftShortComplexIso F i).hom

end HomologicalComplex
