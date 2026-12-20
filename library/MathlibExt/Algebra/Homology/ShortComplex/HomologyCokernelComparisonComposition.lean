/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyCokernelComparisonNaturality

/-!
# Identity and composition laws for homology cokernel comparisons

The cycle comparison is compatible with composition of additive functors.
The homology comparison has the same law whenever the displayed homology
cokernels are preserved. The composite law uses the two actual comparisons,
without requiring either comparison to be an isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD uE vE uJ vJ

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (S : ShortComplex C)

/-- The identity functor has the identity cycle comparison. -/
@[simp]
theorem homologyCyclesComparison_id : homologyCyclesComparison S (𝟭 C) = 𝟙 S.cycles := by
  apply S.cycles_ext
  rw [homologyCyclesComparison_i, Category.id_comp]
  all_goals rfl

/-- The identity functor has the identity homology cokernel comparison. -/
@[simp]
theorem homologyCokernelComparison_id :
    homologyCokernelComparison S (𝟭 C) = 𝟙 S.homology := by
  letI := map_homologyπ_epi S (𝟭 C)
  apply (cancel_epi S.homologyπ).mp
  rw [map_homologyπ_homologyCokernelComparison,
    homologyCyclesComparison_id, Category.id_comp, Category.comp_id]

variable (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]

/-- Composite additive functors have the composite actual cycle comparison. -/
@[reassoc]
theorem homologyCyclesComparison_comp :
    homologyCyclesComparison S (F ⋙ G) =
      G.map (homologyCyclesComparison S F) ≫ homologyCyclesComparison (S.map F) G := by
  apply (S.map (F ⋙ G)).cycles_ext
  rw [homologyCyclesComparison_i, Category.assoc,
    homologyCyclesComparison_i, ← Functor.map_comp, homologyCyclesComparison_i]
  all_goals rfl

section Homology

variable [PreservesColimit (parallelPair S.toCycles 0) F]
  [PreservesColimit (parallelPair (S.map F).toCycles 0) G]
  [PreservesColimit (parallelPair S.toCycles 0) (F ⋙ G)]

/-- Composite homology comparison is the image of the first comparison followed by the second. -/
@[reassoc]
theorem homologyCokernelComparison_comp :
    homologyCokernelComparison S (F ⋙ G) =
      G.map (homologyCokernelComparison S F) ≫ homologyCokernelComparison (S.map F) G := by
  letI := map_homologyπ_epi S (F ⋙ G)
  apply (cancel_epi ((F ⋙ G).map S.homologyπ)).mp
  calc
    _ = homologyCyclesComparison S (F ⋙ G) ≫ (S.map (F ⋙ G)).homologyπ :=
      map_homologyπ_homologyCokernelComparison S (F ⋙ G)
    _ = G.map (homologyCyclesComparison S F) ≫
        homologyCyclesComparison (S.map F) G ≫ (S.map (F ⋙ G)).homologyπ := by
      rw [homologyCyclesComparison_comp, Category.assoc]
    _ = G.map (homologyCyclesComparison S F) ≫
        G.map (S.map F).homologyπ ≫ homologyCokernelComparison (S.map F) G := by
      rw [← map_homologyπ_homologyCokernelComparison]
    _ = G.map (homologyCyclesComparison S F ≫ (S.map F).homologyπ) ≫
        homologyCokernelComparison (S.map F) G := by
      rw [Functor.map_comp, Category.assoc]
    _ = G.map (F.map S.homologyπ ≫ homologyCokernelComparison S F) ≫
        homologyCokernelComparison (S.map F) G := by
      rw [← map_homologyπ_homologyCokernelComparison]
    _ = _ := by
      rw [Functor.map_comp, Category.assoc]
      all_goals rfl

/-- The composite comparison has the original composite cycle-projection characteristic. -/
@[reassoc]
theorem map_homologyπ_composite_comparison :
    G.map (F.map S.homologyπ) ≫ G.map (homologyCokernelComparison S F) ≫
        homologyCokernelComparison (S.map F) G =
      G.map (homologyCyclesComparison S F) ≫
        homologyCyclesComparison (S.map F) G ≫ (S.map (F ⋙ G)).homologyπ := by
  rw [← Category.assoc, ← Functor.map_comp,
    map_homologyπ_homologyCokernelComparison, Functor.map_comp,
    Category.assoc, map_homologyπ_homologyCokernelComparison]

end Homology

section ThreeFunctors

variable {J : Type uJ} [Category.{vJ} J] [Abelian J]
  (H : E ⥤ J) [H.Additive]
  [PreservesColimit (parallelPair S.toCycles 0) F]
  [PreservesColimit (parallelPair (S.map F).toCycles 0) G]
  [PreservesColimit (parallelPair S.toCycles 0) (F ⋙ G)]
  [PreservesColimit (parallelPair (S.map (F ⋙ G)).toCycles 0) H]
  [PreservesColimit (parallelPair S.toCycles 0) ((F ⋙ G) ⋙ H)]

/-- Three-stage comparison is independent of the intermediate association of morphisms. -/
@[reassoc]
theorem homologyCokernelComparison_three :
    homologyCokernelComparison S ((F ⋙ G) ⋙ H) =
      H.map (G.map (homologyCokernelComparison S F)) ≫
        H.map (homologyCokernelComparison (S.map F) G) ≫
          homologyCokernelComparison (S.map (F ⋙ G)) H := by
  rw [homologyCokernelComparison_comp, homologyCokernelComparison_comp,
    Functor.map_comp, Category.assoc]

/-- The three-stage comparison retains the same native projection value. -/
@[reassoc]
theorem map_homologyπ_three_comparison :
    H.map (G.map (F.map S.homologyπ)) ≫
        H.map (G.map (homologyCokernelComparison S F)) ≫
          H.map (homologyCokernelComparison (S.map F) G) ≫
            homologyCokernelComparison (S.map (F ⋙ G)) H =
      homologyCyclesComparison S ((F ⋙ G) ⋙ H) ≫
        (S.map ((F ⋙ G) ⋙ H)).homologyπ := by
  rw [← homologyCokernelComparison_three, map_homologyπ_homologyCokernelComparison]

end ThreeFunctors

end CategoryTheory.ShortComplex
