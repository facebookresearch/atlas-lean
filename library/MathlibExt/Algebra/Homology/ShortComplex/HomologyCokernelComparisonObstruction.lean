/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyCokernelComparisonNaturality

/-!
# Vanishing and cokernel obstructions of the homology comparison

An additive functor sends an actual zero homology object to zero. Its local
comparison is then zero, and it can be epic only when image homology also
vanishes. The native cokernel of the comparison records the remaining image
classes. Its projection kills precisely the original mapped cycle classes
specified by the defining comparison equation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits ZeroObject

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (S : ShortComplex C) (F : C ⥤ D) [F.Additive]

/-- Additivity sends an actual zero source-homology object to zero. -/
lemma mappedHomology_isZero (hS : IsZero S.homology) : IsZero (F.obj S.homology) := by
  apply IsZero.iff_id_eq_zero.2
  rw [← Functor.map_id, hS.eq_of_src (𝟙 S.homology) 0, Functor.map_zero]

variable [PreservesColimit (parallelPair S.toCycles 0) F]

/-- An actual zero source-homology object forces the canonical comparison to be zero. -/
lemma homologyCokernelComparison_eq_zero_of_source (hS : IsZero S.homology) :
    homologyCokernelComparison S F = 0 :=
  (mappedHomology_isZero S F hS).eq_of_src _ _

/-- Exactness of the original short complex forces the same zero comparison. -/
lemma homologyCokernelComparison_eq_zero_of_exact (hS : S.Exact) :
    homologyCokernelComparison S F = 0 :=
  homologyCokernelComparison_eq_zero_of_source S F hS.isZero_homology

/-- With zero source homology, comparison epimorphy is equivalent to actual image exactness. -/
lemma homologyCokernelComparison_epi_iff_target_zero (hS : IsZero S.homology) :
    Epi (homologyCokernelComparison S F) ↔ IsZero (S.map F).homology := by
  constructor
  · intro h
    letI := h
    apply IsZero.iff_id_eq_zero.2
    apply (cancel_epi (homologyCokernelComparison S F)).mp
    rw [homologyCokernelComparison_eq_zero_of_source S F hS,
      zero_comp, zero_comp]
  · intro h
    exact ⟨fun _ f g _ => h.eq_of_src f g⟩

/-- Nonzero image homology obstructs an epic comparison from an exact original complex. -/
lemma homologyCokernelComparison_not_epi_of_exact
    (hS : S.Exact) (hF : ¬ IsZero (S.map F).homology) :
    ¬ Epi (homologyCokernelComparison S F) := by
  intro h
  exact hF ((homologyCokernelComparison_epi_iff_target_zero S F hS.isZero_homology).1 h)

/-- A zero comparison with nonzero target cannot be an isomorphism. -/
lemma homologyCokernelComparison_not_isIso_of_exact
    (hS : S.Exact) (hF : ¬ IsZero (S.map F).homology) :
    ¬ IsIso (homologyCokernelComparison S F) := by
  intro h
  letI := h
  exact homologyCokernelComparison_not_epi_of_exact S F hS hF inferInstance

/-- The native comparison cokernel projection kills the mapped original cycle classes. -/
@[reassoc]
lemma mapped_cycles_comparison_cokernel_zero :
    homologyCyclesComparison S F ≫ (S.map F).homologyπ ≫
      cokernel.π (homologyCokernelComparison S F) = 0 := by
  rw [← Category.assoc, ← map_homologyπ_homologyCokernelComparison, Category.assoc,
    cokernel.condition, comp_zero]

/-- Every coefficient transformation transports the actual comparison-cokernel square. -/
lemma homologyCokernelComparison_cokernel_coefficient_square
    (G : C ⥤ D) [G.Additive] [PreservesColimit (parallelPair S.toCycles 0) G]
    (τ : F ⟶ G) :
    cokernel.π (homologyCokernelComparison S F) ≫
      cokernel.map (homologyCokernelComparison S F) (homologyCokernelComparison S G)
        (τ.app S.homology) (homologyMap (S.mapNatTrans τ))
        (homologyCokernelComparison_coefficient_naturality S F G τ) =
      homologyMap (S.mapNatTrans τ) ≫ cokernel.π (homologyCokernelComparison S G) := by
  apply cokernel.π_desc

/-- A cycle class represented by the original comparison vanishes in its native cokernel. -/
lemma comparison_represented_class_cokernel_zero {X : D}
    (x : X ⟶ F.obj S.homology) :
    x ≫ homologyCokernelComparison S F ≫ cokernel.π (homologyCokernelComparison S F) = 0 := by
  rw [cokernel.condition, comp_zero]

/-- A nonzero cokernel reading proves a class cannot be represented by the comparison. -/
lemma not_comparison_represented_of_cokernel_ne_zero {X : D}
    (y : X ⟶ (S.map F).homology)
    (hy : y ≫ cokernel.π (homologyCokernelComparison S F) ≠ 0) :
    ¬ ∃ x : X ⟶ F.obj S.homology, x ≫ homologyCokernelComparison S F = y := by
  rintro ⟨x, rfl⟩
  exact hy (comparison_represented_class_cokernel_zero S F x)

end CategoryTheory.ShortComplex
