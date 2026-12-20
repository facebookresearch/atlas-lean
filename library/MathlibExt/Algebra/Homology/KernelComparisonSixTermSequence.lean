/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.KernelComparisonSixTermMaps

/-!
# The full six-term kernel-comparison composition sequence

The native sequence for `G.map κ` and the second comparison is transported to the composite
comparison. Its fourth object is identified with `G.obj (cokernel κ)` using preservation of that
one defining cokernel. The signed connecting map and all five arrows are retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC vD uD vE uE

namespace CategoryTheory.Functor

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
  {X Y : C} (f : X ⟶ Y)

local notation "κ" => kernelComparison f F
local notation "a" => G.map κ
local notation "b" => kernelComparison (F.map f) G
local notation "c" => kernelComparison f (F ⋙ G)

variable [PreservesColimit (parallelPair κ 0) G]

/-- The five arrows compare both kernel defects and all three comparison-cokernel errors. -/
def kernelComparisonSixTermSequence : ComposableArrows E 5 :=
  .mk₅ (F.kernelComparisonLeftKernelMap G f) (F.kernelComparisonRightKernelMap G f)
    (F.kernelComparisonConnectingMap G f) (F.kernelComparisonErrorComposition G f).f
    (F.kernelComparisonErrorComposition G f).g

/-- The native sequence is identified with the six-term comparison sequence by earned charts. -/
def kernelComparisonSixTermNativeIso :
    kernelCokernelCompSequence a b ≅ F.kernelComparisonSixTermSequence G f :=
  ComposableArrows.isoMk₅ (Iso.refl _)
    (kernelIsoOfEq (kernelComparison_comp_functors f F G).symm) (Iso.refl _)
    (PreservesCokernel.iso G κ).symm
    (cokernelIsoOfEq (kernelComparison_comp_functors f F G).symm) (Iso.refl _)
    (by
      apply (cancel_mono (kernel.ι c)).1
      simp only [kernelComparisonSixTermSequence, kernelCokernelCompSequence,
        Category.assoc, kernelIsoOfEq_hom_comp_ι, kernelComparisonLeftKernelMap,
        kernel.map, kernel.lift_ι,
        Category.comp_id, Category.id_comp])
    (by
      apply (cancel_mono (kernel.ι b)).1
      simp only [kernelComparisonSixTermSequence, kernelCokernelCompSequence,
        Category.assoc, kernelComparisonRightKernelMap, kernel.map, kernel.lift_ι,
        kernelIsoOfEq_hom_comp_ι, kernelIsoOfEq_hom_comp_ι_assoc,
        Category.comp_id, Category.id_comp])
    (by
      change kernelCokernelCompSequence.δ a b ≫ (PreservesCokernel.iso G κ).inv =
        𝟙 _ ≫ F.kernelComparisonConnectingMap G f
      rw [Category.id_comp, F.kernelComparisonConnectingMap_native])
    (by
      apply (cancel_epi (cokernel.π a)).1
      change cokernel.π a ≫
          (cokernel.map a (a ≫ b) (𝟙 _) b (by simp) ≫
            (cokernelIsoOfEq (kernelComparison_comp_functors f F G).symm).hom) =
        cokernel.π a ≫ ((PreservesCokernel.iso G κ).inv ≫
          (F.kernelComparisonErrorComposition G f).f)
      rw [← Category.assoc, cokernel.π_desc, Category.assoc,
        π_comp_cokernelIsoOfEq_hom, ← Category.assoc, PreservesCokernel.iso_inv,
        π_comp_cokernelComparison, F.kernelComparisonErrorComposition_f_π])
    (by
      apply (cancel_epi (cokernel.π (a ≫ b))).1
      change cokernel.π (a ≫ b) ≫
          (cokernel.map (a ≫ b) b a (𝟙 _) (by simp) ≫ 𝟙 _) =
        cokernel.π (a ≫ b) ≫
          ((cokernelIsoOfEq (kernelComparison_comp_functors f F G).symm).hom ≫
            (F.kernelComparisonErrorComposition G f).g)
      rw [Category.comp_id, cokernel.π_desc, Category.id_comp, ← Category.assoc,
        π_comp_cokernelIsoOfEq_hom, F.kernelComparisonErrorComposition_g_π])

/-- The six-term sequence is exact at each of its four interior objects. -/
theorem kernelComparisonSixTermSequence_exact :
    (F.kernelComparisonSixTermSequence G f).Exact :=
  ComposableArrows.exact_of_iso (F.kernelComparisonSixTermNativeIso G f)
    (kernelCokernelCompSequence_exact a b)

/-- The first map of the six-term sequence is monic. -/
instance kernelComparisonSixTermSequence_first_mono :
    Mono ((F.kernelComparisonSixTermSequence G f).map' 0 1) := by
  change Mono (F.kernelComparisonLeftKernelMap G f)
  infer_instance

/-- The last map of the six-term sequence is epic. -/
instance kernelComparisonSixTermSequence_last_epi :
    Epi ((F.kernelComparisonSixTermSequence G f).map' 4 5) := by
  change Epi (F.kernelComparisonErrorComposition G f).g
  exact F.kernelComparisonErrorComposition_epi_g G f

end CategoryTheory.Functor
