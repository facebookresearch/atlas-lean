/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.KernelComparisonSixTermSequence

/-!
# The quotient-kernel chart at the connecting boundary

The two exact rows adjacent to the connecting map identify the cokernel of the second kernel
map with the kernel of the first cokernel-error map. The connecting morphism lifts epically to
that kernel. The chart supplies a representative formula and the corresponding unique descent.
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
  [PreservesColimit (parallelPair (kernelComparison f F) 0) G]

local notation "V" => F.kernelComparisonRightKernelMap G f
local notation "δ" => F.kernelComparisonConnectingMap G f
local notation "S" => F.kernelComparisonErrorComposition G f

/-- The connecting morphism factors through the kernel of the first cokernel-error map. -/
def kernelComparisonConnectingLift :
    kernel (kernelComparison (F.map f) G) ⟶ kernel S.f :=
  kernel.lift S.f δ (F.kernelComparisonConnectingMap_comp_cokernel G f)

/-- Inclusion of the connecting lift recovers the signed connecting morphism. -/
@[reassoc]
theorem kernelComparisonConnectingLift_ι :
    F.kernelComparisonConnectingLift G f ≫ kernel.ι S.f = δ :=
  kernel.lift_ι _ _ _

/-- The second kernel map has zero composite with the connecting lift. -/
theorem kernelComparisonRightKernelMap_comp_lift :
    V ≫ F.kernelComparisonConnectingLift G f = 0 := by
  apply (cancel_mono (kernel.ι S.f)).1
  rw [Category.assoc, F.kernelComparisonConnectingLift_ι,
    F.kernelComparisonRightKernelMap_comp_connecting, zero_comp]

/-- The connecting lift is epic by exactness at the mapped first-comparison cokernel. -/
instance kernelComparisonConnectingLift_epi : Epi (F.kernelComparisonConnectingLift G f) :=
  ((F.kernelComparisonSixTermSequence_exact G f).exact' 2 3 4).epi_kernelLift

/-- Factoring the connecting component through its kernel preserves the preceding exact row. -/
theorem kernelComparisonConnectingLiftRow_exact :
    (ShortComplex.mk V (F.kernelComparisonConnectingLift G f)
      (F.kernelComparisonRightKernelMap_comp_lift G f)).Exact := by
  let T := ShortComplex.mk V (F.kernelComparisonConnectingLift G f)
    (F.kernelComparisonRightKernelMap_comp_lift G f)
  have e := F.kernelComparisonSixTermSequence_exact G f
  let U := e.sc' 1 2 3
  let φ : T ⟶ U := {
    τ₁ := 𝟙 _
    τ₂ := 𝟙 _
    τ₃ := kernel.ι S.f
    comm₁₂ := by simp
    comm₂₃ := by rw [Category.id_comp, F.kernelComparisonConnectingLift_ι] }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (e.exact' 1 2 3)

/-- The factored connecting morphism is a limiting cokernel cofork of the second kernel map. -/
def kernelComparisonConnectingLiftIsCokernel :
    IsColimit (CokernelCofork.ofπ (F.kernelComparisonConnectingLift G f)
      (F.kernelComparisonRightKernelMap_comp_lift G f)) :=
  (F.kernelComparisonConnectingLiftRow_exact G f).gIsCokernel

/-- The connecting boundary is canonically both a cokernel and a kernel. -/
def kernelComparisonConnectingBoundaryIso : cokernel V ≅ kernel S.f :=
  (cokernelIsCokernel V).coconePointUniqueUpToIso
    (F.kernelComparisonConnectingLiftIsCokernel G f)

/-- The canonical boundary chart sends the quotient projection to the connecting lift. -/
@[reassoc]
theorem kernelComparisonConnectingBoundaryIso_π :
    cokernel.π V ≫ (F.kernelComparisonConnectingBoundaryIso G f).hom =
      F.kernelComparisonConnectingLift G f :=
  (cokernelIsCokernel V).comp_coconePointUniqueUpToIso_hom
    (F.kernelComparisonConnectingLiftIsCokernel G f) WalkingParallelPair.one

/-- The boundary quotient followed by kernel inclusion is the signed connecting morphism. -/
@[reassoc]
theorem kernelComparisonConnectingBoundaryIso_π_ι :
    cokernel.π V ≫ (F.kernelComparisonConnectingBoundaryIso G f).hom ≫ kernel.ι S.f = δ := by
  rw [← Category.assoc, F.kernelComparisonConnectingBoundaryIso_π,
    F.kernelComparisonConnectingLift_ι]

/-- Maps from the connecting boundary descend from maps annihilating the second kernel map. -/
def kernelComparisonConnectingDesc {T : E}
    (l : kernel (kernelComparison (F.map f) G) ⟶ T) (hl : V ≫ l = 0) :
    kernel S.f ⟶ T :=
  (F.kernelComparisonConnectingBoundaryIso G f).inv ≫ cokernel.desc V l hl

/-- The boundary descent has the prescribed value on every connecting representative. -/
@[reassoc]
theorem kernelComparisonConnectingLift_desc {T : E}
    (l : kernel (kernelComparison (F.map f) G) ⟶ T) (hl : V ≫ l = 0) :
    F.kernelComparisonConnectingLift G f ≫ F.kernelComparisonConnectingDesc G f l hl = l := by
  rw [← F.kernelComparisonConnectingBoundaryIso_π, kernelComparisonConnectingDesc,
    Category.assoc, Iso.hom_inv_id_assoc, cokernel.π_desc]

/-- The boundary descent is unique because the connecting lift is epic. -/
theorem kernelComparisonConnectingDesc_unique {T : E}
    (l : kernel (kernelComparison (F.map f) G) ⟶ T) (hl : V ≫ l = 0)
    (m : kernel S.f ⟶ T) (hm : F.kernelComparisonConnectingLift G f ≫ m = l) :
    m = F.kernelComparisonConnectingDesc G f l hl := by
  apply (cancel_epi (F.kernelComparisonConnectingLift G f)).1
  rw [hm, F.kernelComparisonConnectingLift_desc]

end CategoryTheory.Functor
