/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyCokernelComparison

/-!
# Homology comparison when both short-complex maps are zero

Native invertibility of the cycle inclusion and cycle-class projection
identifies homology with the actual middle object when both differentials
vanish. The local cokernel comparison has the corresponding explicit chart
formula. Its invertibility is a consequence of these actual zero maps,
without a kernel-preservation or comparison-isomorphism premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (S : ShortComplex C) (hf : S.f = 0) (hg : S.g = 0)

/-- Native cycle and homology charts identify zero-map homology with its actual middle object. -/
def homologyMiddleIsoOfZeros : S.homology ≅ S.X₂ := by
  letI := S.isIso_iCycles hg
  exact (S.asIsoHomologyπ hf).symm ≪≫ asIso S.iCycles

/-- The zero-map homology chart retains the original cycle inclusion. -/
@[reassoc (attr := simp)]
lemma homologyπ_homologyMiddleIsoOfZeros_hom :
    S.homologyπ ≫ (homologyMiddleIsoOfZeros S hf hg).hom = S.iCycles := by
  simp only [homologyMiddleIsoOfZeros, Iso.trans_hom, Iso.symm_hom,
    asIsoHomologyπ_hom, Category.assoc, Iso.hom_inv_id_assoc, asIso_hom]

/-- The inverse zero-map chart sends the native cycle inclusion to its original class. -/
@[reassoc (attr := simp)]
lemma iCycles_homologyMiddleIsoOfZeros_inv :
    S.iCycles ≫ (homologyMiddleIsoOfZeros S hf hg).inv = S.homologyπ := by
  rw [← homologyπ_homologyMiddleIsoOfZeros_hom S hf hg, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- The two zero-map charts give the actual identity on the middle object. -/
lemma homologyMiddleIsoOfZeros_inv_hom :
    (homologyMiddleIsoOfZeros S hf hg).inv ≫
      (homologyMiddleIsoOfZeros S hf hg).hom = 𝟙 S.X₂ :=
  (homologyMiddleIsoOfZeros S hf hg).inv_hom_id

variable (F : C ⥤ D) [F.Additive]
  [PreservesColimit (parallelPair S.toCycles 0) F]

include hf in
/-- The mapped first differential is zero because it is the image of the actual zero map. -/
lemma map_f_eq_zero : (S.map F).f = 0 := by
  change F.map S.f = 0
  rw [hf, Functor.map_zero]

include hg in
/-- The mapped second differential is zero for the same actual coefficient reason. -/
lemma map_g_eq_zero : (S.map F).g = 0 := by
  change F.map S.g = 0
  rw [hg, Functor.map_zero]

/-- The zero-map image homology chart uses the mapped actual middle object. -/
def mappedHomologyMiddleIsoOfZeros : (S.map F).homology ≅ F.obj S.X₂ :=
  homologyMiddleIsoOfZeros (S.map F) (map_f_eq_zero S hf F) (map_g_eq_zero S hg F)

/-- The zero-map comparison is the transported identity of the actual middle-object charts. -/
lemma homologyCokernelComparison_of_zero_maps :
    homologyCokernelComparison S F =
      F.map (homologyMiddleIsoOfZeros S hf hg).hom ≫
        (mappedHomologyMiddleIsoOfZeros S hf hg F).inv := by
  symm
  apply homologyCokernelComparison_unique S F
  calc
    _ = F.map (S.homologyπ ≫ (homologyMiddleIsoOfZeros S hf hg).hom) ≫
        (mappedHomologyMiddleIsoOfZeros S hf hg F).inv := by
      rw [Functor.map_comp, Category.assoc]
    _ = F.map S.iCycles ≫ (mappedHomologyMiddleIsoOfZeros S hf hg F).inv := by
      rw [homologyπ_homologyMiddleIsoOfZeros_hom]
    _ = homologyCyclesComparison S F ≫ (S.map F).iCycles ≫
        (mappedHomologyMiddleIsoOfZeros S hf hg F).inv := by
      rw [← homologyCyclesComparison_i, Category.assoc]
    _ = _ := by
      rw [mappedHomologyMiddleIsoOfZeros, iCycles_homologyMiddleIsoOfZeros_inv]

include hf hg in
/-- Actual zero differentials earn an invertible homology comparison under the local condition. -/
theorem homologyCokernelComparison_isIso_of_zero_maps :
    IsIso (homologyCokernelComparison S F) := by
  rw [homologyCokernelComparison_of_zero_maps S hf hg F]
  infer_instance

/-- The native mapped middle-object chart calibrates the zero-map comparison. -/
@[reassoc]
lemma homologyCokernelComparison_mapped_middle_hom :
    homologyCokernelComparison S F ≫ (mappedHomologyMiddleIsoOfZeros S hf hg F).hom =
      F.map (homologyMiddleIsoOfZeros S hf hg).hom := by
  rw [homologyCokernelComparison_of_zero_maps S hf hg F, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The inverse zero-map comparison is the image of the original inverse middle chart. -/
lemma homologyCokernelComparison_inv_of_zero_maps :
    letI := homologyCokernelComparison_isIso_of_zero_maps S hf hg F
    inv (homologyCokernelComparison S F) =
      (mappedHomologyMiddleIsoOfZeros S hf hg F).hom ≫
        F.map (homologyMiddleIsoOfZeros S hf hg).inv := by
  letI := homologyCokernelComparison_isIso_of_zero_maps S hf hg F
  apply (cancel_mono (homologyCokernelComparison S F)).mp
  rw [IsIso.inv_hom_id, homologyCokernelComparison_of_zero_maps S hf hg F]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    Functor.map_id, Category.id_comp, Iso.hom_inv_id]

end CategoryTheory.ShortComplex
