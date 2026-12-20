/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.KernelComparisonSixTermFunctor

/-!
# Coefficient transformations of the six-term comparison sequence

A natural transformation between the second additive functors induces all six component maps.
Both functors preserve the one first-comparison cokernel. The fourth component is the original
coefficient transformation on that cokernel, and the signed connecting components commute with it.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC vD uD vE uE

namespace CategoryTheory.Functor

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) [F.Additive]
  (G G' : D ⥤ E) [G.Additive] [G'.Additive] (η : G ⟶ G')
  {X Y : C} (f : X ⟶ Y)

local notation "κ" => kernelComparison f F
local notation "a" => G.map κ
local notation "a'" => G'.map κ
local notation "b" => kernelComparison (F.map f) G
local notation "b'" => kernelComparison (F.map f) G'
local notation "c" => kernelComparison f (F ⋙ G)
local notation "c'" => kernelComparison f (F ⋙ G')
local notation "kη" => kernel.map (G.map (F.map f)) (G'.map (F.map f))
  (η.app (F.obj X)) (η.app (F.obj Y)) (η.naturality (F.map f))
local notation "hη" =>
  (kernelComparison_target_naturality (F.map f) G G' η).symm
local notation "hcη" =>
  (kernelComparison_target_naturality f (F ⋙ G) (F ⋙ G') (Functor.whiskerLeft F η)).symm
local notation "u" => kernel.map a a' (η.app (F.obj (kernel f)))
  (η.app (kernel (F.map f))) (η.naturality κ)
local notation "v" => kernel.map c c' (η.app (F.obj (kernel f))) kη hcη
local notation "w" => kernel.map b b' (η.app (kernel (F.map f))) kη hη
local notation "r" => η.app (cokernel κ)
local notation "t" => cokernel.map c c' (η.app (F.obj (kernel f))) kη hcη
local notation "z" => cokernel.map b b' (η.app (kernel (F.map f))) kη hη

/-- The signed connecting map commutes with the coefficient map on the first cokernel. -/
theorem kernelComparisonConnectingMap_coefficient_square :
    F.kernelComparisonConnectingMap G f ≫ r =
      w ≫ F.kernelComparisonConnectingMap G' f := by
  simp only [kernelComparisonConnectingMap, Preadditive.comp_neg, Preadditive.neg_comp,
    Category.assoc, kernel.map, kernel.lift_ι_assoc]
  rw [η.naturality (cokernel.π κ)]

variable [PreservesColimit (parallelPair κ 0) G]
  [PreservesColimit (parallelPair κ 0) G']

/-- Coefficient transformations induce morphisms of the full six-term comparison sequences. -/
def kernelComparisonSixTermCoefficientMap :
    F.kernelComparisonSixTermSequence G f ⟶ F.kernelComparisonSixTermSequence G' f :=
  ComposableArrows.homMk₅ u v w r t z
    (by
      apply (cancel_mono (kernel.ι c')).1
      simp only [kernelComparisonSixTermSequence, Category.assoc,
        kernelComparisonLeftKernelMap, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc,
        Category.id_comp, Category.comp_id])
    (by
      apply (cancel_mono (kernel.ι b')).1
      simp only [kernelComparisonSixTermSequence, Category.assoc,
        kernelComparisonRightKernelMap, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc])
    (F.kernelComparisonConnectingMap_coefficient_square G G' η f)
    (by
      letI : Epi (G.map (cokernel.π κ)) := by
        rw [← π_comp_cokernelComparison κ G]
        infer_instance
      apply (cancel_epi (G.map (cokernel.π κ))).1
      change G.map (cokernel.π κ) ≫ ((F.kernelComparisonErrorComposition G f).f ≫ t) =
        G.map (cokernel.π κ) ≫ (r ≫ (F.kernelComparisonErrorComposition G' f).f)
      rw [← Category.assoc, F.kernelComparisonErrorComposition_f_π, Category.assoc,
        cokernel.π_desc, ← Category.assoc, η.naturality (cokernel.π κ), Category.assoc,
        F.kernelComparisonErrorComposition_f_π, ← Category.assoc,
        kernelComparison_target_naturality (F.map f) G G' η, Category.assoc])
    (by
      apply (cancel_epi (cokernel.π c)).1
      change cokernel.π c ≫ ((F.kernelComparisonErrorComposition G f).g ≫ z) =
        cokernel.π c ≫ (t ≫ (F.kernelComparisonErrorComposition G' f).g)
      rw [← Category.assoc, F.kernelComparisonErrorComposition_g_π, cokernel.π_desc,
        ← Category.assoc, cokernel.π_desc, Category.assoc,
        F.kernelComparisonErrorComposition_g_π])

/-- The fourth component is the coefficient transformation on the original first cokernel. -/
@[simp]
theorem kernelComparisonSixTermCoefficientMap_three :
    (F.kernelComparisonSixTermCoefficientMap G G' η f).app ⟨3, by decide⟩ =
      η.app (cokernel κ) := rfl

/-- The last component is the second-comparison cokernel map of the coefficient square. -/
@[simp]
theorem kernelComparisonSixTermCoefficientMap_five :
    (F.kernelComparisonSixTermCoefficientMap G G' η f).app ⟨5, by decide⟩ = z := rfl

/-- Identity coefficient transformations act identically on the full sequence. -/
theorem kernelComparisonSixTermCoefficientMap_id :
    F.kernelComparisonSixTermCoefficientMap G G (𝟙 G) f = 𝟙 _ := by
  ext i
  fin_cases i <;>
    simp [kernelComparisonSixTermCoefficientMap, kernel.map_id, cokernel.map_id]

variable (G'' : D ⥤ E) [G''.Additive] (θ : G' ⟶ G'')
  [PreservesColimit (parallelPair κ 0) G'']

/-- Composition of coefficients preserves the order of all six sequence component maps. -/
theorem kernelComparisonSixTermCoefficientMap_comp :
    F.kernelComparisonSixTermCoefficientMap G G'' (η ≫ θ) f =
      F.kernelComparisonSixTermCoefficientMap G G' η f ≫
        F.kernelComparisonSixTermCoefficientMap G' G'' θ f := by
  have hk :
      kernel.map (G.map (F.map f)) (G''.map (F.map f))
          ((η ≫ θ).app (F.obj X)) ((η ≫ θ).app (F.obj Y))
          ((η ≫ θ).naturality (F.map f)) =
        kη ≫ kernel.map (G'.map (F.map f)) (G''.map (F.map f))
          (θ.app (F.obj X)) (θ.app (F.obj Y)) (θ.naturality (F.map f)) := by
    apply (cancel_mono (kernel.ι (G''.map (F.map f)))).1
    simp only [Category.assoc, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc,
      NatTrans.comp_app]
  ext i
  fin_cases i
  · apply (cancel_mono (kernel.ι (G''.map κ))).1
    simp only [kernelComparisonSixTermCoefficientMap, Category.assoc, kernel.map,
      kernel.lift_ι, kernel.lift_ι_assoc, NatTrans.comp_app]
  · apply (cancel_mono (kernel.ι (kernelComparison f (F ⋙ G'')))).1
    simp only [kernelComparisonSixTermCoefficientMap, Category.assoc, kernel.map,
      kernel.lift_ι, kernel.lift_ι_assoc, NatTrans.comp_app]
  · apply (cancel_mono (kernel.ι (kernelComparison (F.map f) G''))).1
    simp only [kernelComparisonSixTermCoefficientMap, Category.assoc, kernel.map,
      kernel.lift_ι, kernel.lift_ι_assoc, NatTrans.comp_app]
  · rfl
  · apply (cancel_epi (cokernel.π c)).1
    simp only [kernelComparisonSixTermCoefficientMap, Category.assoc, cokernel.map,
      cokernel.π_desc, cokernel.π_desc_assoc, hk]
  · apply (cancel_epi (cokernel.π b)).1
    simp only [kernelComparisonSixTermCoefficientMap, Category.assoc, cokernel.map,
      cokernel.π_desc, cokernel.π_desc_assoc, hk]

end CategoryTheory.Functor
