/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.LocalAcyclicCriterion
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Lean.Elab.Tactic.Omega

/-!
# Tensor coefficients preserve the cofiber sequence but create homology

Put integer doubling in the complexes concentrated in degree zero and tensor by
ℤ/2. The original degree-one cofiber homology is zero because doubling is monic.
Its tensor image is the zero arrow on a nonzero degree-zero homology object, so
the mapped cofiber has nonzero degree-one homology. The full cofiber short exact
sequence still has the additive coefficient isomorphism. This separates its
chain-level comparison from local preservation of cofiber homology.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace CofiberIntegerTensorLocalLoss

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open HomologicalComplex.CofiberCoefficients

/-- The abelian category is the category of integer modules. -/
abbrev C := ModuleCat.{0} ℤ

/-- The original module is the rank-one free integer module. -/
abbrev Z : C := ModuleCat.of ℤ ℤ

/-- The tensor coefficient is the nonzero integer module ℤ/2. -/
abbrev T : C := ModuleCat.of ℤ (ZMod 2)

/-- Coefficients are the native right-tensor functor. -/
abbrev H : C ⥤ C := tensorRight T

/-- The original integer endomorphism is doubling. -/
def two : Z ⟶ Z := 𝟙 Z + 𝟙 Z

/-- Integer doubling is monic before tensoring. -/
instance two_mono : Mono two := by
  apply (ModuleCat.mono_iff_injective _).2
  change Function.Injective (fun x : ℤ => x + x)
  intro x y h
  change x + x = y + y at h
  omega

/-- Native tensor coefficients kill doubling through the unit isomorphism. -/
theorem mapped_two_zero : H.map two = 0 := by
  rw [two, H.map_add, H.map_id]
  apply (cancel_mono (λ_ T).hom).1
  simp only [Preadditive.add_comp, Category.id_comp, Limits.zero_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (λ_ T).hom.hom x + (λ_ T).hom.hom x = 0
  rw [← two_mul, show (2 : ZMod 2) = 0 from by decide, zero_mul]

/-- The integer complex is concentrated in degree zero. -/
abbrev K : ChainComplex C ℤ := (single C (.down ℤ) 0).obj Z

/-- The original chain map is the native single-complex map of doubling. -/
def arrow : K ⟶ K := (single C (.down ℤ) 0).map two

/-- The source degree-zero homology chart is the native single-complex chart. -/
def sourceHomologyIso : K.homology 0 ≅ Z :=
  singleObjHomologySelfIso (.down ℤ) 0 Z

/-- The original degree-zero homology map is conjugate to the actual doubling. -/
theorem arrow_homology_zero_chart :
    homologyMap arrow 0 ≫ sourceHomologyIso.hom = sourceHomologyIso.hom ≫ two :=
  singleObjHomologySelfIso_hom_naturality (.down ℤ) 0 two

/-- The original degree-zero homology map is monic. -/
instance arrow_homology_zero_mono : Mono (homologyMap arrow 0) := by
  haveI : Mono (homologyMap arrow 0 ≫ sourceHomologyIso.hom) := by
    rw [arrow_homology_zero_chart]
    infer_instance
  exact mono_of_mono _ sourceHomologyIso.hom

/-- The original target complex has zero degree-one homology. -/
theorem target_homology_one_zero : IsZero (K.homology 1) :=
  isZero_single_obj_homology (.down ℤ) 0 Z 1 (by decide)

/-- The next cofiber connecting map is epic because its target degree is zero. -/
theorem next_connecting_epi :
    Epi ((cofiberSequence_shortExact arrow).δ 2 1 (by simp [ComplexShape.down_Rel])) :=
  target_homology_one_zero.epi _

/-- The original cofiber has zero degree-one homology. -/
theorem original_cofiber_homology_one_zero : IsZero ((homotopyCofiber arrow).homology 1) := by
  refine isZero_homology_of_adjacent arrow 1 next_connecting_epi ?_
  exact Eq.mpr
    (congrArg (fun n : ℤ => Mono (homologyMap arrow n)) (show (1 : ℤ) - 1 = 0 by decide))
    arrow_homology_zero_mono

/-- The native single-complex coefficient comparison identifies the mapped complex. -/
def mappedSingleIso :
    (H.mapHomologicalComplex (.down ℤ)).obj K ≅
      (single C (.down ℤ) 0).obj (H.obj Z) :=
  (singleMapHomologicalComplex H (.down ℤ) 0).app Z

/-- The mapped degree-zero homology is the nonzero tensor coefficient via native charts. -/
def mappedHomologyIso :
    ((H.mapHomologicalComplex (.down ℤ)).obj K).homology 0 ≅ T :=
  homologyMapIso mappedSingleIso 0 ≪≫
    singleObjHomologySelfIso (.down ℤ) 0 (H.obj Z) ≪≫ λ_ T

/-- The tensor coefficient's residue unit is nonzero. -/
theorem coefficient_one_nonzero : (1 : ZMod 2) ≠ 0 := by decide

/-- The mapped degree-zero homology object is nonzero. -/
theorem mapped_homology_zero_not_isZero :
    ¬ IsZero (((H.mapHomologicalComplex (.down ℤ)).obj K).homology 0) := by
  intro hz
  have hT : IsZero T := hz.of_iso mappedHomologyIso.symm
  have h : (𝟙 T : T ⟶ T) = 0 := hT.eq_of_src _ _
  have h1 := congrArg (fun f : T ⟶ T => f.hom (1 : ZMod 2)) h
  exact coefficient_one_nonzero h1

/-- The mapped original chain map is zero, by naturality of the single-complex comparison. -/
theorem mapped_arrow_zero : (H.mapHomologicalComplex (.down ℤ)).map arrow = 0 := by
  apply (cancel_mono mappedSingleIso.hom).1
  have h := (singleMapHomologicalComplex H (.down ℤ) 0).hom.naturality two
  rw [Functor.comp_map, Functor.comp_map, mapped_two_zero, Functor.map_zero,
    Limits.comp_zero] at h
  change (H.mapHomologicalComplex (.down ℤ)).map arrow ≫ mappedSingleIso.hom =
    (0 : (H.mapHomologicalComplex (.down ℤ)).obj K ⟶
      (single C (.down ℤ) 0).obj (H.obj Z)) at h
  simpa only [Limits.zero_comp] using h

/-- The mapped degree-zero homology map is zero. -/
theorem mapped_homologyMap_zero :
    homologyMap ((H.mapHomologicalComplex (.down ℤ)).map arrow) 0 = 0 := by
  rw [mapped_arrow_zero, homologyMap_zero]

/-- This mapped homology map is not monic on its nonzero source. -/
theorem mapped_homologyMap_not_mono :
    ¬ Mono (homologyMap ((H.mapHomologicalComplex (.down ℤ)).map arrow) 0) := by
  intro hm
  haveI := hm
  apply mapped_homology_zero_not_isZero
  apply (IsZero.iff_id_eq_zero _).2
  apply (cancel_mono (homologyMap ((H.mapHomologicalComplex (.down ℤ)).map arrow) 0)).1
  rw [Category.id_comp, mapped_homologyMap_zero, Limits.zero_comp]

/-- The mapped cofiber has nonzero degree-one homology. -/
theorem mapped_cofiber_homology_one_not_isZero :
    ¬ IsZero ((homotopyCofiber
      ((H.mapHomologicalComplex (.down ℤ)).map arrow)).homology 1) :=
  not_isZero_homology_of_not_mono ((H.mapHomologicalComplex (.down ℤ)).map arrow) 1
    mapped_homologyMap_not_mono

/-- This example disproves local preservation of the original cofiber homology degree. -/
theorem not_preserves_cofiber_degree_one :
    ¬ H.PreservesLeftHomologyOf ((homotopyCofiber arrow).sc 1) := by
  intro h
  haveI := h
  exact mapped_cofiber_homology_one_not_isZero
    (isZero_mapped_homology_of_isZero H arrow 1 original_cofiber_homology_one_zero)

/-- Additive coefficients still preserve the complete cofiber short exact sequence. -/
example : ((cofiberSequence arrow).map (H.mapHomologicalComplex (.down ℤ))).ShortExact :=
  mappedSequence_shortExact H arrow

/-- The complete sequence comparison survives the same nonflat tensor coefficient. -/
example :
    (cofiberSequence arrow).map (H.mapHomologicalComplex (.down ℤ)) ≅
      cofiberSequence ((H.mapHomologicalComplex (.down ℤ)).map arrow) :=
  sequenceCoefficientIso H arrow

end CofiberIntegerTensorLocalLoss

