/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.F2NonexactUnitTransferDefect
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import Lean.Elab.Tactic.Omega

/-!
# A nonexact coefficient functor loses an original ordinary class

The existing integer-to-modulo-two coefficient functor maps the sum of
two identities on the original free integer module to zero. The original
map is a nonzero monomorphism, and its single-complex cocycle has nonzero
ordinary class. Its actual coefficient-image cocycle is zero.

This supplements the exact faithful nonfull example with an explicit
failure of faithfulness. The existing functor is used; no new coefficient
or cohomology factory is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open CochainComplex.HomComplex
open F2UnitTransferDefect

namespace NonexactCoefficientIdentityClassLoss

private instance coefficientAdditive : F.Additive := by
  dsimp [F]
  infer_instance

/-- The original integer coefficient map is the sum of two identities. -/
def doubleFree : Free ⟶ Free := 𝟙 Free + 𝟙 Free

/-- The original map is nonzero before applying coefficients. -/
lemma doubleFree_ne_zero : doubleFree ≠ 0 := by
  intro h
  have hv := congrArg (fun f : Free ⟶ Free ↦ f.hom (1 : ℤ)) h
  change (1 : ℤ) + 1 = 0 at hv
  omega

/-- The original integer coefficient map is a monomorphism. -/
lemma doubleFree_mono : Mono doubleFree := by
  apply (ModuleCat.mono_iff_injective doubleFree).2
  intro x y h
  change x + x = y + y at h
  omega

/-- The original coefficient functor sends that map to zero. -/
lemma mapped_doubleFree_eq_zero : F.map doubleFree = 0 := by
  change F.map (𝟙 Free + 𝟙 Free) = 0
  rw [Functor.map_add, Functor.map_id]
  apply ModuleCat.hom_ext
  ext x
  change x + x = 0
  have h := congrArg (fun a : S ↦ a • x) (show (2 : S) = 0 by decide)
  simpa only [two_smul, zero_smul] using h

/-- In particular this actual coefficient functor is not faithful. -/
lemma coefficient_not_faithful : ¬ F.Faithful := by
  intro h
  letI : F.Faithful := h
  apply doubleFree_ne_zero
  apply F.map_injective
  simpa only [Functor.map_zero] using mapped_doubleFree_eq_zero

/-- The original free module is placed in a native single complex. -/
abbrev point : CochainComplex C ℤ := (CochainComplex.singleFunctor C 0).obj Free

/-- The original single-complex map is still the actual integer coefficient map. -/
def originalMap : point ⟶ point := (CochainComplex.singleFunctor C 0).map doubleFree

/-- The original map is not null-homotopic. -/
lemma originalMap_not_null_homotopic : ¬ Nonempty (Homotopy originalMap 0) := by
  rintro ⟨H⟩
  have h := H.comm 0
  rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel 0 1 by simp),
    prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)] at h
  have hf : originalMap.f 0 = 0 := by
    simpa only [point, HomologicalComplex.single_obj_d, zero_comp, comp_zero,
      zero_add, HomologicalComplex.zero_f] using h
  rw [originalMap, HomologicalComplex.single_map_f_self] at hf
  have hc := congrArg (fun f ↦
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Free).inv ≫ f ≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Free).hom) hf
  apply doubleFree_ne_zero
  simpa only [assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, id_comp, comp_id,
    comp_zero, zero_comp] using hc

/-- Its original ordinary degree-zero class is nonzero. -/
lemma original_cocycle_class_ne_zero :
    CohomologyClass.mk (Cocycle.ofHom originalMap) ≠ 0 := by
  intro h
  obtain ⟨b, hb⟩ := (mem_coboundaries_iff (Cocycle.ofHom originalMap) (-1) (by omega)).1
    ((CohomologyClass.mk_eq_zero_iff _).1 h)
  change δ (-1) 0 b = Cochain.ofHom originalMap at hb
  apply originalMap_not_null_homotopic
  exact ⟨(Cochain.equivHomotopy originalMap 0).symm
    ⟨b, by simpa only [Cochain.ofHom_zero, add_zero] using hb.symm⟩⟩

/-- The actual mapped single-complex morphism is zero. -/
lemma mapped_originalMap_eq_zero : (F.mapHomologicalComplex (.up ℤ)).map originalMap = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = 0
  · subst i
    simp only [Functor.mapHomologicalComplex_map_f, originalMap,
      HomologicalComplex.single_map_f_self, Functor.map_comp, mapped_doubleFree_eq_zero,
      comp_zero, zero_comp, HomologicalComplex.zero_f]
  · have hf : originalMap.f i = 0 :=
      (HomologicalComplex.isZero_single_obj_X (V := C) (.up ℤ) 0 Free i hi).eq_zero_of_src _
    simp only [Functor.mapHomologicalComplex_map_f, hf, Functor.map_zero,
      HomologicalComplex.zero_f]

/-- Its actual coefficient-image cocycle class is zero. -/
lemma mapped_cocycle_class_eq_zero :
    CohomologyClass.mk (Cocycle.ofHom ((F.mapHomologicalComplex (.up ℤ)).map originalMap)) = 0 := by
  rw [mapped_originalMap_eq_zero]
  have hzero : Cocycle.ofHom (0 : (F.mapHomologicalComplex (.up ℤ)).obj point ⟶
      (F.mapHomologicalComplex (.up ℤ)).obj point) = 0 := by
    apply Subtype.ext
    exact Cochain.ofHom_zero
  rw [hzero, CohomologyClass.mk_zero]

/-- The displayed native coefficient functor is nonexact and loses the original class. -/
lemma nonexact_coefficient_ordinary_class_loss :
    ¬ PreservesFiniteLimits F ∧ ¬ F.Faithful ∧
      CohomologyClass.mk (Cocycle.ofHom originalMap) ≠ 0 ∧
      CohomologyClass.mk (Cocycle.ofHom
        ((F.mapHomologicalComplex (.up ℤ)).map originalMap)) = 0 := by
  exact ⟨source_functor_not_preservesFiniteLimits, coefficient_not_faithful,
    original_cocycle_class_ne_zero, mapped_cocycle_class_eq_zero⟩

end NonexactCoefficientIdentityClassLoss
