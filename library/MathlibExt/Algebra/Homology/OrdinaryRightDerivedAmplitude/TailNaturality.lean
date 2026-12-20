/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.TailComputation

/-!
# Naturality of the actual injective cycle-tail computation

An actual cochain map restricts to an unsigned tail map. Its zero-degree
augmentation square is the native cycles square, and its positive
cohomology square is the restriction comparison square. Thus the ordinary
right-derived comparison is natural in the original cochain map; it does
not depend on a new comparison map between chosen models.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Category Limits HomologicalComplex

universe u v u' v'

namespace CochainComplex.OrdinaryRightDerivedAmplitude

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I J : CochainComplex C ℤ} (φ : I ⟶ J)

/-- The actual cochain map restricted to the same unsigned tail. -/
def cycleTailMap (i : ℤ) : cycleTail I i ⟶ cycleTail J i :=
  HomologicalComplex.restrictionMap φ (ComplexShape.embeddingUpIntGE i)

/-- The tail map retains the original cochain component in its original
integer-degree chart. -/
lemma cycleTailMap_original_component (i : ℤ) (p : ℕ) :
    (cycleTailMap φ i).f p ≫
        (J.restrictionXIso (ComplexShape.embeddingUpIntGE i)
          (i := p) (i' := i + (p : ℤ)) (by simp [ComplexShape.embeddingUpIntGE])).hom =
      (I.restrictionXIso (ComplexShape.embeddingUpIntGE i)
          (i := p) (i' := i + (p : ℤ)) (by simp [ComplexShape.embeddingUpIntGE])).hom ≫
        φ.f (i + (p : ℤ)) := by
  dsimp only [cycleTailMap]
  rw [HomologicalComplex.restrictionMap_f' φ
    (ComplexShape.embeddingUpIntGE i) (by simp [ComplexShape.embeddingUpIntGE])]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The original zero-degree cycles map agrees with the actual cycles
map of the unsigned tails. -/
lemma cycleTailCyclesIso_naturality (i : ℤ) :
    cyclesMap (cycleTailMap φ i) 0 ≫ (cycleTailCyclesIso J i).hom =
      (cycleTailCyclesIso I i).hom ≫ cyclesMap φ i := by
  apply (cancel_mono (J.iCycles i)).1
  simp only [Category.assoc, cycleTailCyclesIso,
    HomologicalComplex.restrictionCyclesIso_hom_iCycles,
    HomologicalComplex.cyclesMap_i_assoc, HomologicalComplex.cyclesMap_i]
  simpa only [Int.add_zero] using congrArg
    (fun f => (cycleTail I i).iCycles 0 ≫ f)
    (cycleTailMap_original_component φ i 0)

/-- The constructed tail augmentations intertwine the actual original
cycles map and the actual restricted cochain map. -/
lemma cycleTailAugmentation_naturality (i : ℤ) :
    (CochainComplex.single₀ C).map (cyclesMap φ i) ≫ cycleTailAugmentation J i =
      cycleTailAugmentation I i ≫ cycleTailMap φ i := by
  apply HomologicalComplex.from_single_hom_ext
  change ((CochainComplex.single₀ C).map (cyclesMap φ i) ≫
    cycleTailAugmentation J i).f 0 =
      (cycleTailAugmentation I i ≫ cycleTailMap φ i).f 0
  simp only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero]
  apply (cancel_mono (J.restrictionXIso (ComplexShape.embeddingUpIntGE i)
    (i := 0) (i' := i) (by simp [ComplexShape.embeddingUpIntGE])).hom).1
  rw [Category.assoc, cycleTailAugmentation_original_inclusion]
  have hcomp := cycleTailMap_original_component φ i 0
  simp only [Int.add_zero] at hcomp
  rw [Category.assoc, hcomp]
  rw [← Category.assoc, cycleTailAugmentation_original_inclusion]
  exact (HomologicalComplex.cyclesMap_i φ i)

private def positiveTailCyclesIso (K : CochainComplex C ℤ) (i : ℤ) (p : ℕ) :
    (cycleTail K i).cycles (p + 1) ≅ K.cycles (i + (p : ℤ) + 1) :=
  K.restrictionCyclesIso (ComplexShape.embeddingUpIntGE i) (p + 1) (p + 2)
    (by simp; omega) (by simp [ComplexShape.embeddingUpIntGE]; omega)
    (by simp [ComplexShape.embeddingUpIntGE]; omega) (by simp; omega)

private lemma positiveTailCyclesIso_naturality (i : ℤ) (p : ℕ) :
    cyclesMap (cycleTailMap φ i) (p + 1) ≫ (positiveTailCyclesIso J i p).hom =
      (positiveTailCyclesIso I i p).hom ≫ cyclesMap φ (i + (p : ℤ) + 1) := by
  apply (cancel_mono (J.iCycles (i + (p : ℤ) + 1))).1
  simp only [Category.assoc, positiveTailCyclesIso,
    HomologicalComplex.restrictionCyclesIso_hom_iCycles,
    HomologicalComplex.cyclesMap_i_assoc, HomologicalComplex.cyclesMap_i]
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using congrArg
    (fun f => (cycleTail I i).iCycles (p + 1) ≫ f)
    (cycleTailMap_original_component φ i (p + 1))

/-- The positive tail cohomology chart intertwines the actual original
and restricted cochain maps in the displayed integer degree. -/
lemma cycleTailPositiveHomologyIso_naturality (i : ℤ) (p : ℕ) :
    homologyMap (cycleTailMap φ i) (p + 1) ≫
        (cycleTailPositiveHomologyIso J i p).hom =
      (cycleTailPositiveHomologyIso I i p).hom ≫
        homologyMap φ (i + (p : ℤ) + 1) := by
  apply (cancel_epi ((cycleTail I i).homologyπ (p + 1))).1
  have hπI : (cycleTail I i).homologyπ (p + 1) ≫
      (cycleTailPositiveHomologyIso I i p).hom =
        (positiveTailCyclesIso I i p).hom ≫ I.homologyπ (i + (p : ℤ) + 1) := by
    dsimp only [cycleTailPositiveHomologyIso, positiveTailCyclesIso]
    apply HomologicalComplex.homologyπ_restrictionHomologyIso_hom
  have hπJ : (cycleTail J i).homologyπ (p + 1) ≫
      (cycleTailPositiveHomologyIso J i p).hom =
        (positiveTailCyclesIso J i p).hom ≫ J.homologyπ (i + (p : ℤ) + 1) := by
    dsimp only [cycleTailPositiveHomologyIso, positiveTailCyclesIso]
    apply HomologicalComplex.homologyπ_restrictionHomologyIso_hom
  rw [← Category.assoc, HomologicalComplex.homologyπ_naturality,
    Category.assoc, hπJ, ← Category.assoc,
    positiveTailCyclesIso_naturality, Category.assoc,
    ← HomologicalComplex.homologyπ_naturality, ← Category.assoc, ← hπI,
    Category.assoc]

variable {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- Applying the coefficient functor commutes with the actual tail map,
with the identity-component tail charts retained. -/
lemma mapCycleTailIso_naturality (i : ℤ) :
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).map (cycleTailMap φ i) ≫
        (mapCycleTailIso F J i).hom =
      (mapCycleTailIso F I i).hom ≫
        cycleTailMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) i := by
  apply HomologicalComplex.hom_ext
  intro p
  change F.map (φ.f (i + (p : ℤ))) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (φ.f (i + (p : ℤ)))
  simp only [Category.comp_id, Category.id_comp]

/-- The mapped positive tail chart is natural in an actual cochain map. -/
lemma mapCycleTailPositiveHomologyIso_naturality (i : ℤ) (p : ℕ) :
    homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
        (cycleTailMap φ i)) (p + 1) ≫ (mapCycleTailPositiveHomologyIso F J i p).hom =
      (mapCycleTailPositiveHomologyIso F I i p).hom ≫
        homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)
          (i + (p : ℤ) + 1) := by
  have h := congrArg (fun f => homologyMap f (p + 1))
    (mapCycleTailIso_naturality φ F i)
  simp only [HomologicalComplex.homologyMap_comp] at h
  dsimp only [mapCycleTailPositiveHomologyIso, Iso.trans_hom]
  rw [← Category.assoc, h, Category.assoc,
    cycleTailPositiveHomologyIso_naturality]

variable [HasInjectiveResolutions C]
  [∀ j : ℤ, Injective (I.X j)] [∀ j : ℤ, Injective (J.X j)]

/-- Native ordinary right-derived computation on the actual cycle-tail
resolutions is natural in the original cochain map. No comparison between
unrelated resolutions or presumed homology square is supplied as input. -/
lemma rightDerivedCycleTailIso_naturality (a : ℤ)
    (hI : ∀ j : ℤ, a < j → IsZero (I.homology j))
    (hJ : ∀ j : ℤ, a < j → IsZero (J.homology j))
    (i : ℤ) (hi : a ≤ i) (p : ℕ) :
    (F.rightDerived (p + 1)).map (cyclesMap φ i) ≫
        (rightDerivedCycleTailIso F J a hJ i hi p).hom =
      (rightDerivedCycleTailIso F I a hI i hi p).hom ≫
        homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)
          (i + (p : ℤ) + 1) := by
  have haug : (cycleTailAugmentation I i).f 0 ≫ (cycleTailMap φ i).f 0 =
      cyclesMap φ i ≫ (cycleTailAugmentation J i).f 0 := by
    have h := congrArg (fun f => f.f 0) (cycleTailAugmentation_naturality φ i)
    simpa only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero] using h.symm
  have h := InjectiveResolution.isoRightDerivedObj_hom_naturality
    (cyclesMap φ i) (cycleTailInjectiveResolution I a hI i hi)
    (cycleTailInjectiveResolution J a hJ i hi) (cycleTailMap φ i) haug F (p + 1)
  dsimp only [rightDerivedCycleTailIso, Iso.trans_hom]
  rw [← Category.assoc, h, Category.assoc,
    mapCycleTailPositiveHomologyIso_naturality]

end CochainComplex.OrdinaryRightDerivedAmplitude
