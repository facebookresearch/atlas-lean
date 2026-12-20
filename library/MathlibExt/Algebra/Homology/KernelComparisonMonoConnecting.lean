/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.KernelComparisonConnectingCriteria
public import MathlibExt.Algebra.Homology.MappedKernelMonomorphisms

/-!
# The comparison connecting injection at an original monomorphism

For a monomorphism `f`, the first two kernels in the six-term sequence are zero. The connecting
component is therefore monic. The first comparison cokernel is the intermediate kernel, and
under that chart the connecting map is the negative kernel inclusion of the second comparison.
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
  {X Y : C} (f : X ⟶ Y) [Mono f]

local notation "κ" => kernelComparison f F
local notation "a" => G.map κ
local notation "b" => kernelComparison (F.map f) G
local notation "c" => kernelComparison f (F ⋙ G)

/-- The domain of the mapped first comparison is zero at an original monomorphism. -/
theorem kernelComparisonMappedSource_isZero_of_mono : IsZero (G.obj (F.obj (kernel f))) := by
  change IsZero ((F ⋙ G).obj (kernel f))
  exact (F ⋙ G).mappedKernelSource_isZero_of_mono f

/-- The first mapped comparison is monic because its domain is zero. -/
theorem kernelComparisonMapped_mono_of_mono : Mono a := by
  have h := F.kernelComparisonMappedSource_isZero_of_mono G f
  constructor
  intro Z p q _
  exact h.eq_of_tgt p q

/-- The kernel of the first mapped comparison is zero at an original monomorphism. -/
theorem kernelComparisonMappedKernel_isZero_of_mono : IsZero (kernel a) := by
  letI : Mono a := F.kernelComparisonMapped_mono_of_mono G f
  exact isZero_kernel_of_mono a

/-- The kernel of the composite comparison is zero at an original monomorphism. -/
theorem kernelComparisonCompositeKernel_isZero_of_mono : IsZero (kernel c) := by
  letI : Mono c := (F ⋙ G).mono_kernelComparison_of_mono f
  exact isZero_kernel_of_mono c

/-- The middle kernel map is zero because its source is zero. -/
theorem kernelComparisonRightKernelMap_zero_of_mono :
    F.kernelComparisonRightKernelMap G f = 0 :=
  (F.kernelComparisonCompositeKernel_isZero_of_mono G f).eq_of_src _ _

/-- The first comparison cokernel is the intermediate kernel at an original monomorphism. -/
def kernelComparisonMonoCokernelIso : cokernel κ ≅ kernel (F.map f) :=
  cokernelIsoOfEq (F.kernelComparison_eq_zero_of_mono f) ≪≫ cokernelZeroIsoTarget

/-- The original comparison-cokernel projection is the identity under its monic-source chart. -/
@[reassoc]
theorem kernelComparisonMonoCokernelIso_π :
    cokernel.π κ ≫ (F.kernelComparisonMonoCokernelIso f).hom = 𝟙 _ := by
  simp only [kernelComparisonMonoCokernelIso, Iso.trans_hom, Category.assoc,
    π_comp_cokernelIsoOfEq_hom]
  simp

/-- The connecting map becomes the negative kernel inclusion after mapping the monic chart. -/
theorem kernelComparisonConnectingMap_mono_chart :
    F.kernelComparisonConnectingMap G f ≫ G.map (F.kernelComparisonMonoCokernelIso f).hom =
      -kernel.ι b := by
  rw [kernelComparisonConnectingMap, Category.assoc, ← G.map_comp,
    F.kernelComparisonMonoCokernelIso_π, G.map_id, Category.comp_id]

variable [PreservesColimit (parallelPair κ 0) G]

/-- The connecting morphism is monic at every original monomorphism. -/
theorem kernelComparisonConnectingMap_mono_of_mono :
    Mono (F.kernelComparisonConnectingMap G f) :=
  (F.kernelComparisonConnectingMap_mono_iff_right_zero G f).2
    (F.kernelComparisonRightKernelMap_zero_of_mono G f)

/-- The four surviving comparison-error terms retain the signed connecting injection. -/
def kernelComparisonMonoFourTermSequence : ComposableArrows E 3 :=
  .mk₃ (F.kernelComparisonConnectingMap G f) (F.kernelComparisonErrorComposition G f).f
    (F.kernelComparisonErrorComposition G f).g

/-- The four surviving terms are exact at both interior objects. -/
theorem kernelComparisonMonoFourTermSequence_exact :
    (F.kernelComparisonMonoFourTermSequence G f).Exact where
  toIsComplex := {
    zero := by
      intro i hi
      have h : i = 0 ∨ i = 1 := by omega
      rcases h with rfl | rfl
      · exact F.kernelComparisonConnectingMap_comp_cokernel G f
      · exact (F.kernelComparisonErrorComposition G f).zero }
  exact i hi := by
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · exact (F.kernelComparisonSixTermSequence_exact G f).exact' 2 3 4
    · exact F.kernelComparisonErrorComposition_exact G f

/-- The first surviving map is monic, so no exactness defect is discarded on the left. -/
instance kernelComparisonMonoFourTermSequence_first_mono :
    Mono ((F.kernelComparisonMonoFourTermSequence G f).map' 0 1) :=
  F.kernelComparisonConnectingMap_mono_of_mono G f

/-- The last surviving map is epic. -/
instance kernelComparisonMonoFourTermSequence_last_epi :
    Epi ((F.kernelComparisonMonoFourTermSequence G f).map' 2 3) :=
  F.kernelComparisonErrorComposition_epi_g G f

/-- The first cokernel-error map is the second comparison under the two monic charts. -/
theorem kernelComparisonErrorComposition_mono_charts :
    (F.kernelComparisonErrorComposition G f).f ≫
        ((F ⋙ G).kernelComparisonMonoCokernelIso f).hom =
      G.map (F.kernelComparisonMonoCokernelIso f).hom ≫ b := by
  letI : Epi (G.map (cokernel.π κ)) := by
    rw [← π_comp_cokernelComparison κ G]
    infer_instance
  apply (cancel_epi (G.map (cokernel.π κ))).1
  rw [← Category.assoc, F.kernelComparisonErrorComposition_f_π, Category.assoc,
    (F ⋙ G).kernelComparisonMonoCokernelIso_π, Category.comp_id,
    ← Category.assoc, ← G.map_comp, F.kernelComparisonMonoCokernelIso_π,
    G.map_id, Category.id_comp]

end CategoryTheory.Functor
