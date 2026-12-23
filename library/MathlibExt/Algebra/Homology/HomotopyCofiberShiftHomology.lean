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

/-! The signed shift in the actual cofiber sequence has a constructed homology comparison. -/

set_option backward.privateInPublic true

@[expose] public section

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
  have hDegree : (i + 1) - 1 = i := by omega
  refine ShortComplex.isoMk
    ((eqToIso (congrArg F.X hDegree)) ≪≫ cofiberNegSelfIso (F.X i))
    (Iso.refl (F.X (i - 1)))
    (cofiberNegSelfIso (F.X ((i - 1) - 1))) ?_ ?_
  · change (eqToHom (congrArg F.X hDegree) ≫ (-𝟙 (F.X i))) ≫ F.d i (i - 1) =
      (-F.d ((i + 1) - 1) (i - 1)) ≫ 𝟙 (F.X (i - 1))
    simp only [Preadditive.comp_neg, Category.comp_id, Preadditive.neg_comp]
    exact congrArg (fun d : F.X ((i + 1) - 1) ⟶ F.X (i - 1) => -d)
      (cofiber_cast_d F (c := i - 1) hDegree)
  · change 𝟙 (F.X (i - 1)) ≫ F.d (i - 1) ((i - 1) - 1) =
      (-F.d (i - 1) ((i - 1) - 1)) ≫ (-𝟙 (F.X ((i - 1) - 1)))
    simp only [Category.id_comp, Preadditive.comp_neg, Category.comp_id, neg_neg]

noncomputable def cofiberShiftShortComplexIso (F : ChainComplex C ℤ) (i : ℤ) :
    (cofiberShift F).sc i ≅ F.sc (i - 1) := by
  have h₁ : (ComplexShape.down ℤ).Rel (i + 1) i := by
    simp only [ComplexShape.down_Rel]
  have h₂ := cofiberShift_rel i
  have h₃ := cofiberShift_rel (i - 1)
  exact (((cofiberShift F).isoSc' (i + 1) i (i - 1)
      (ComplexShape.prev_eq' (ComplexShape.down ℤ) h₁)
      (ComplexShape.next_eq' (ComplexShape.down ℤ) h₂)) ≪≫
    cofiberShiftExplicitShortComplexIso F i) ≪≫
    (F.isoSc' i (i - 1) ((i - 1) - 1)
      (ComplexShape.prev_eq' (ComplexShape.down ℤ) h₂)
      (ComplexShape.next_eq' (ComplexShape.down ℤ) h₃)).symm

lemma cofiberShiftShortComplexIso_middle (F : ChainComplex C ℤ) (i : ℤ) :
    (cofiberShiftShortComplexIso F i).hom.τ₂ = 𝟙 (F.X (i - 1)) := by
  let X := F.X (i - 1)
  change (𝟙 X ≫ 𝟙 X) ≫ 𝟙 X = 𝟙 X
  exact Eq.trans (Category.comp_id (𝟙 X ≫ 𝟙 X)) (Category.comp_id (𝟙 X))

noncomputable def cofiberShiftHomologyIso (F : ChainComplex C ℤ) (i : ℤ) :
    (cofiberShift F).homology i ≅ F.homology (i - 1) :=
  ShortComplex.homologyMapIso (cofiberShiftShortComplexIso F i)

noncomputable def cofiberShiftCycleMap (F : ChainComplex C ℤ) (i : ℤ) :
    (cofiberShift F).cycles i ⟶ F.cycles (i - 1) :=
  ShortComplex.cyclesMap (cofiberShiftShortComplexIso F i).hom

@[reassoc] lemma cofiberShiftCycleMap_i (F : ChainComplex C ℤ) (i : ℤ) :
    cofiberShiftCycleMap F i ≫ F.iCycles (i - 1) = (cofiberShift F).iCycles i := by
  let e := cofiberShiftShortComplexIso F i
  let inclusion : (cofiberShift F).cycles i ⟶ F.X (i - 1) := (cofiberShift F).iCycles i
  have h : cofiberShiftCycleMap F i ≫ F.iCycles (i - 1) = inclusion ≫ e.hom.τ₂ :=
    ShortComplex.cyclesMap_i e.hom
  have hMiddle : e.hom.τ₂ = 𝟙 (F.X (i - 1)) := cofiberShiftShortComplexIso_middle F i
  exact Eq.trans h <|
    Eq.trans (congrArg (fun f => inclusion ≫ f) hMiddle) (Category.comp_id inclusion)

@[reassoc] lemma cofiberShiftHomologyIso_π (F : ChainComplex C ℤ) (i : ℤ) :
    (cofiberShift F).homologyπ i ≫ (cofiberShiftHomologyIso F i).hom =
      cofiberShiftCycleMap F i ≫ F.homologyπ (i - 1) := by
  exact ShortComplex.homologyπ_naturality (cofiberShiftShortComplexIso F i).hom

end HomologicalComplex
