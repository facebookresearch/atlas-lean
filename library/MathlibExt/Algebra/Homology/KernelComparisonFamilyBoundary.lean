/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.KernelComparisonFamilySequence
public import MathlibExt.Algebra.Homology.KernelComparisonConnectingBoundary
public import MathlibExt.Algebra.Homology.ExactFourTermBoundary

/-!
# A universal connecting boundary for arbitrary comparison diagrams

The complete family sequence is exact in the functor category. Its connecting morphism
factors epically through the following kernel, and that factor is the cokernel of the
preceding kernel map. The resulting quotient-kernel chart and its universal descent are
natural transformations, rather than separately chosen objectwise maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vJ uJ vC uC vD uD vE uE

namespace CategoryTheory.Functor

open CategoryTheory Limits

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
  [∀ x : Arrow C, PreservesColimit (parallelPair (kernelComparison x.hom F) 0) G]
  (Q : J ⥤ Arrow C)

local notation "S" => F.kernelComparisonFamilySequence G Q
local notation "V" => S.map' 1 2
local notation "δ" => S.map' 2 3
local notation "A" => S.map' 3 4

/-- The four central comparison terms form the exact window containing the signed boundary. -/
def kernelComparisonFamilyMiddleSequence : ComposableArrows (J ⥤ E) 3 := .mk₃ V δ A

/-- Both interior exactness statements are retained from the complete six-term family. -/
theorem kernelComparisonFamilyMiddleSequence_exact :
    (F.kernelComparisonFamilyMiddleSequence G Q).Exact := by
  have h := F.kernelComparisonFamilySequence_exact G Q
  refine { toIsComplex := ?_, exact := ?_ }
  · constructor
    intro i hi
    have he : i = 0 ∨ i = 1 := by omega
    rcases he with rfl | rfl
    · exact h.toIsComplex.zero' 1 2 3
    · exact h.toIsComplex.zero' 2 3 4
  · intro i hi
    have he : i = 0 ∨ i = 1 := by omega
    rcases he with rfl | rfl
    · exact h.exact' 1 2 3
    · exact h.exact' 2 3 4

/-- The global connecting component uses the universal exact-four-term kernel factor. -/
def kernelComparisonFamilyConnectingLift : S.obj' 2 ⟶ kernel A :=
  (F.kernelComparisonFamilyMiddleSequence_exact G Q).fourTermConnectingLift

/-- Inclusion of the global factor recovers the signed family connecting transformation. -/
@[reassoc]
theorem kernelComparisonFamilyConnectingLift_ι :
    F.kernelComparisonFamilyConnectingLift G Q ≫ kernel.ι A = δ :=
  (F.kernelComparisonFamilyMiddleSequence_exact G Q).fourTermConnectingLift_ι

/-- The preceding family map has zero composite with the connecting factor. -/
theorem kernelComparisonFamilyRightKernel_comp_lift :
    V ≫ F.kernelComparisonFamilyConnectingLift G Q = 0 :=
  (F.kernelComparisonFamilyMiddleSequence_exact G Q).fourTermFirst_comp_connectingLift

/-- The global connecting factor is epic by exactness in the functor category. -/
instance kernelComparisonFamilyConnectingLift_epi :
    Epi (F.kernelComparisonFamilyConnectingLift G Q) := by
  dsimp only [kernelComparisonFamilyConnectingLift]
  infer_instance

/-- The factored global connecting row is the universal exact-four-term cokernel row. -/
theorem kernelComparisonFamilyConnectingLiftRow_exact :
    (ShortComplex.mk V (F.kernelComparisonFamilyConnectingLift G Q)
      (F.kernelComparisonFamilyRightKernel_comp_lift G Q)).Exact :=
  (F.kernelComparisonFamilyMiddleSequence_exact G Q).fourTermConnectingLiftRow_exact

/-- The global connecting factor retains the universal cokernel property of the first map. -/
def kernelComparisonFamilyConnectingLiftIsCokernel :
    IsColimit (CokernelCofork.ofπ (F.kernelComparisonFamilyConnectingLift G Q)
      (F.kernelComparisonFamilyRightKernel_comp_lift G Q)) :=
  (F.kernelComparisonFamilyMiddleSequence_exact G Q).fourTermConnectingLiftIsCokernel

/-- The global comparison family reuses the universal exact-four-term boundary chart. -/
def kernelComparisonFamilyBoundaryIso : cokernel V ≅ kernel A :=
  (F.kernelComparisonFamilyMiddleSequence_exact G Q).fourTermBoundaryIso

/-- The global quotient projection becomes the connecting factor under the boundary chart. -/
@[reassoc]
theorem kernelComparisonFamilyBoundaryIso_π :
    cokernel.π V ≫ (F.kernelComparisonFamilyBoundaryIso G Q).hom =
      F.kernelComparisonFamilyConnectingLift G Q :=
  (cokernelIsCokernel V).comp_coconePointUniqueUpToIso_hom
    (F.kernelComparisonFamilyConnectingLiftIsCokernel G Q) WalkingParallelPair.one

/-- The global quotient chart followed by inclusion is the signed connecting family map. -/
@[reassoc]
theorem kernelComparisonFamilyBoundaryIso_π_ι :
    cokernel.π V ≫ (F.kernelComparisonFamilyBoundaryIso G Q).hom ≫ kernel.ι A = δ := by
  rw [← Category.assoc, F.kernelComparisonFamilyBoundaryIso_π,
    F.kernelComparisonFamilyConnectingLift_ι]

/-- Compatible family maps annihilating the preceding arrow descend uniquely from the boundary. -/
def kernelComparisonFamilyBoundaryDesc {T : J ⥤ E}
    (l : S.obj' 2 ⟶ T) (hl : V ≫ l = 0) : kernel A ⟶ T :=
  (F.kernelComparisonFamilyBoundaryIso G Q).inv ≫ cokernel.desc V l hl

/-- The family boundary descent has the prescribed representative values. -/
@[reassoc]
theorem kernelComparisonFamilyConnectingLift_desc {T : J ⥤ E}
    (l : S.obj' 2 ⟶ T) (hl : V ≫ l = 0) :
    F.kernelComparisonFamilyConnectingLift G Q ≫
      F.kernelComparisonFamilyBoundaryDesc G Q l hl = l := by
  rw [← F.kernelComparisonFamilyBoundaryIso_π, kernelComparisonFamilyBoundaryDesc,
    Category.assoc, Iso.hom_inv_id_assoc, cokernel.π_desc]

/-- The family boundary descent is unique as a natural transformation. -/
theorem kernelComparisonFamilyBoundaryDesc_unique {T : J ⥤ E}
    (l : S.obj' 2 ⟶ T) (hl : V ≫ l = 0)
    (m : kernel A ⟶ T) (hm : F.kernelComparisonFamilyConnectingLift G Q ≫ m = l) :
    m = F.kernelComparisonFamilyBoundaryDesc G Q l hl := by
  apply (cancel_epi (F.kernelComparisonFamilyConnectingLift G Q)).1
  rw [hm, F.kernelComparisonFamilyConnectingLift_desc]

/-- Evaluation of the global factor agrees with the pointwise factor after kernel comparison. -/
theorem kernelComparisonFamilyConnectingLift_evaluation (j : J) :
    (F.kernelComparisonFamilyConnectingLift G Q).app j ≫
        (PreservesKernel.iso ((evaluation J E).obj j) A).hom =
      F.kernelComparisonConnectingLift G (Q.obj j).hom := by
  rw [PreservesKernel.iso_hom]
  exact map_lift_kernelComparison A ((evaluation J E).obj j) δ
    ((F.kernelComparisonFamilySequence_exact G Q).toIsComplex.zero' 2 3 4)

/-- The global quotient-kernel chart evaluates to the pointwise comparison boundary chart. -/
theorem kernelComparisonFamilyBoundaryIso_evaluation (j : J) :
    ((F.kernelComparisonFamilyBoundaryIso G Q).hom).app j ≫
        (PreservesKernel.iso ((evaluation J E).obj j) A).hom =
      (PreservesCokernel.iso ((evaluation J E).obj j) V).hom ≫
        (F.kernelComparisonConnectingBoundaryIso G (Q.obj j).hom).hom := by
  apply (cancel_epi ((cokernel.π V).app j)).1
  rw [← Category.assoc, ← NatTrans.comp_app, F.kernelComparisonFamilyBoundaryIso_π,
    F.kernelComparisonFamilyConnectingLift_evaluation,
    ← Category.assoc, PreservesCokernel.π_iso_hom,
    F.kernelComparisonConnectingBoundaryIso_π]

end CategoryTheory.Functor
