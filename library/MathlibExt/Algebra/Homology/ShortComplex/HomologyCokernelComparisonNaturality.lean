/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyCokernelComparison

/-!
# Coefficient naturality of the homology cokernel comparison

An arbitrary transformation between additive functors commutes with the
cycle comparison. If both functors preserve the actual homology cokernel,
the corresponding homology comparisons commute with the same coefficient
transformation. The coefficient transformation need not be invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (S : ShortComplex C) (F G : C ⥤ D) [F.Additive] [G.Additive]
  (τ : F ⟶ G)

/-- The cycle comparison commutes with the original coefficient transformation. -/
@[reassoc]
theorem homologyCyclesComparison_coefficient_naturality :
    homologyCyclesComparison S F ≫ cyclesMap (S.mapNatTrans τ) =
      τ.app S.cycles ≫ homologyCyclesComparison S G := by
  apply (S.map G).cycles_ext
  simp only [Category.assoc, cyclesMap_i, homologyCyclesComparison_i_assoc,
    homologyCyclesComparison_i]
  exact τ.naturality S.iCycles

variable [PreservesColimit (parallelPair S.toCycles 0) F]
  [PreservesColimit (parallelPair S.toCycles 0) G]

/-- Local homology cokernel comparisons are natural in an additive coefficient functor. -/
@[reassoc]
theorem homologyCokernelComparison_coefficient_naturality :
    homologyCokernelComparison S F ≫ homologyMap (S.mapNatTrans τ) =
      τ.app S.homology ≫ homologyCokernelComparison S G := by
  letI := map_homologyπ_epi S F
  apply (cancel_epi (F.map S.homologyπ)).mp
  calc
    _ = homologyCyclesComparison S F ≫
        (S.map F).homologyπ ≫ homologyMap (S.mapNatTrans τ) := by
      rw [← Category.assoc, map_homologyπ_homologyCokernelComparison, Category.assoc]
    _ = homologyCyclesComparison S F ≫
        cyclesMap (S.mapNatTrans τ) ≫ (S.map G).homologyπ := by
      rw [homologyπ_naturality]
    _ = τ.app S.cycles ≫ homologyCyclesComparison S G ≫ (S.map G).homologyπ := by
      rw [← Category.assoc, homologyCyclesComparison_coefficient_naturality, Category.assoc]
    _ = τ.app S.cycles ≫ G.map S.homologyπ ≫ homologyCokernelComparison S G := by
      rw [← map_homologyπ_homologyCokernelComparison]
    _ = _ := by
      rw [← Category.assoc, ← τ.naturality S.homologyπ, Category.assoc]

/-- An invertible coefficient transformation gives the same comparison after conjugation. -/
theorem homologyCokernelComparison_coefficient_iso (e : F ≅ G) :
    homologyCokernelComparison S F =
      e.hom.app S.homology ≫ homologyCokernelComparison S G ≫
        homologyMap (S.mapNatTrans e.inv) := by
  have h := congrArg (fun f => f ≫ homologyMap (S.mapNatTrans e.inv))
    (homologyCokernelComparison_coefficient_naturality S F G e.hom)
  have hi : homologyMap (S.mapNatTrans e.hom) ≫
      homologyMap (S.mapNatTrans e.inv) = 𝟙 _ := by
    rw [← homologyMap_comp]
    have hm : S.mapNatTrans e.hom ≫ S.mapNatTrans e.inv = 𝟙 (S.map F) := by
      ext <;> simp
    rw [hm, homologyMap_id]
  simpa only [Category.assoc, hi, Category.comp_id] using h

section Mixed

variable {S} {T : ShortComplex C} (φ : S ⟶ T)
  [PreservesColimit (parallelPair T.toCycles 0) F]
  [PreservesColimit (parallelPair T.toCycles 0) G]

/-- Complex and coefficient maps commute on the source side of the comparison. -/
@[reassoc]
theorem homologyCokernelComparison_source_mixed_square :
    F.map (homologyMap φ) ≫ τ.app T.homology ≫ homologyCokernelComparison T G =
      τ.app S.homology ≫ G.map (homologyMap φ) ≫
        homologyCokernelComparison T G := by
  rw [← Category.assoc, τ.naturality (homologyMap φ), Category.assoc]

/-- The two orders of complex and coefficient transport give the same comparison map. -/
@[reassoc]
theorem homologyCokernelComparison_mixed_naturality :
    F.map (homologyMap φ) ≫ homologyCokernelComparison T F ≫
        homologyMap (T.mapNatTrans τ) =
      τ.app S.homology ≫ homologyCokernelComparison S G ≫
        homologyMap (G.mapShortComplex.map φ) := by
  calc
    _ = F.map (homologyMap φ) ≫ τ.app T.homology ≫
        homologyCokernelComparison T G := by
      rw [Category.assoc, homologyCokernelComparison_coefficient_naturality]
    _ = τ.app S.homology ≫ G.map (homologyMap φ) ≫
        homologyCokernelComparison T G :=
      homologyCokernelComparison_source_mixed_square (S := S) F G τ φ
    _ = _ := by
      rw [Category.assoc, homologyCokernelComparison_naturality]

end Mixed

end CategoryTheory.ShortComplex
