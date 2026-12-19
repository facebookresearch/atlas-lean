/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelCoefficientDefectSourceMaps
public import MathlibExt.Algebra.Homology.ShortComplex.KernelCoefficientDefectFibers
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Categorical readout of comparison obstructions

For an additive functor F between abelian categories, put κ : F(ker g) → ker F(g).
The categorical cokernel of κ receives every target kernel difference. On a fixed
source F(P), composition with its cokernel projection kills comparison images and
therefore induces a map from the comparison-defect quotient. When κ is monic,
its own cokernel sequence is short exact, so the map on quotient classes is
injective. No projectivity of the mapped source is assumed. Surjectivity is
separately equivalent to lifting the actual morphisms into coker κ.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.KernelCoefficientDefects

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {S : ShortComplex C} (P : C) (F : C ⥤ D) [F.Additive]

/-- Composition with κ's cokernel projection reads a comparison-defect class as
an actual morphism F(P) → coker κ. -/
def comparisonCokernelReadout : comparisonDefect (S := S) P F →+
    (F.obj P ⟶ cokernel (kernelComparison S.g F)) :=
  QuotientAddGroup.lift
    (Preadditive.rightComp (F.obj P) (kernelComparison S.g F)).range
    (Preadditive.rightComp (F.obj P) (cokernel.π (kernelComparison S.g F))) (by
      rintro z ⟨v, rfl⟩
      change (v ≫ kernelComparison S.g F) ≫ cokernel.π (kernelComparison S.g F) = 0
      rw [Category.assoc, cokernel.condition, Limits.comp_zero])

/-- The categorical readout sends [k] to k ⋆ π, where π is the cokernel projection of κ. -/
@[simp]
theorem comparisonCokernelReadout_mk (k : F.obj P ⟶ kernel (F.map S.g)) :
    comparisonCokernelReadout (S := S) P F (QuotientAddGroup.mk k) =
      k ≫ cokernel.π (kernelComparison S.g F) := by
  rfl

/-- For monic κ, a morphism k killed by π has a genuine intermediate factor
F(P) → F(ker S.g), obtained from the native kernel of π. -/
theorem factor_kernelComparison_of_cokernel_zero [Mono (kernelComparison S.g F)]
    (k : F.obj P ⟶ kernel (F.map S.g))
    (hk : k ≫ cokernel.π (kernelComparison S.g F) = 0) :
    ∃ v : F.obj P ⟶ F.obj (kernel S.g), v ≫ kernelComparison S.g F = k := by
  let q := ShortComplex.cokernelSequence (kernelComparison S.g F)
  have hq : q.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact (kernelComparison S.g F)
      mono_f := inferInstance
      epi_g := inferInstance }
  obtain ⟨v, hv⟩ := KernelFork.IsLimit.lift' hq.fIsKernel k hk
  exact ⟨v, hv⟩

/-- For monic κ, the categorical readout is injective on comparison-defect classes.
This uses the kernel of π, rather than exactness of Hom(F(P),-). -/
theorem comparisonCokernelReadout_injective [Mono (kernelComparison S.g F)] :
    Function.Injective (comparisonCokernelReadout (S := S) P F) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective
    (Preadditive.rightComp (F.obj P) (kernelComparison S.g F)).range x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective
    (Preadditive.rightComp (F.obj P) (kernelComparison S.g F)).range y
  rw [comparisonCokernelReadout_mk, comparisonCokernelReadout_mk] at hxy
  have hab : (a - b) ≫ cokernel.π (kernelComparison S.g F) = 0 := by
    rw [Preadditive.sub_comp, hxy, sub_self]
  obtain ⟨v, hv⟩ := factor_kernelComparison_of_cokernel_zero (S := S) P F (a - b) hab
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact ⟨v, hv⟩

/-- The categorical readout is surjective exactly when every morphism from F(P)
into coker κ lifts through the actual projection π. -/
theorem comparisonCokernelReadout_surjective_iff :
    Function.Surjective (comparisonCokernelReadout (S := S) P F) ↔
      Function.Surjective
        (Preadditive.rightComp (F.obj P) (cokernel.π (kernelComparison S.g F))) := by
  constructor
  · intro h z
    obtain ⟨q, hq⟩ := h z
    obtain ⟨k, rfl⟩ := QuotientAddGroup.mk'_surjective
      (Preadditive.rightComp (F.obj P) (kernelComparison S.g F)).range q
    exact ⟨k, hq⟩
  · intro h z
    obtain ⟨k, hk⟩ := h z
    exact ⟨QuotientAddGroup.mk k, hk⟩

/-- The coefficient quotient has a categorical readout by its comparison class. -/
def coefficientCokernelReadout :
    ((F.obj P ⟶ kernel (F.map S.g)) ⧸
      (kernelFiberCoefficientHomMap (S := S) P F).range) →+
        (F.obj P ⟶ cokernel (kernelComparison S.g F)) :=
  (comparisonCokernelReadout (S := S) P F).comp
    (comparisonDefectMap (S := S) P F)

/-- On the original target kernel representative k, the combined readout is k ⋆ π. -/
@[simp]
theorem coefficientCokernelReadout_mk (k : F.obj P ⟶ kernel (F.map S.g)) :
    coefficientCokernelReadout (S := S) P F (QuotientAddGroup.mk k) =
      k ≫ cokernel.π (kernelComparison S.g F) := by
  rfl

/-- Under monic κ, the categorical readout vanishes precisely on the source-defect
image. This is the exact source-to-categorical obstruction criterion. -/
theorem coefficientCokernelReadout_eq_zero_iff [Mono (kernelComparison S.g F)]
    (z : (F.obj P ⟶ kernel (F.map S.g)) ⧸
      (kernelFiberCoefficientHomMap (S := S) P F).range) :
    coefficientCokernelReadout (S := S) P F z = 0 ↔
      ∃ v : F.obj P ⟶ F.obj (kernel S.g),
        sourceDefectMap (S := S) P F (QuotientAddGroup.mk v) = z := by
  rw [← comparisonDefectMap_eq_zero_iff]
  constructor
  · intro h
    apply comparisonCokernelReadout_injective (S := S) P F
    exact h.trans (map_zero (comparisonCokernelReadout (S := S) P F)).symm
  · intro h
    change comparisonCokernelReadout (S := S) P F
      (comparisonDefectMap (S := S) P F z) = 0
    rw [h, map_zero]

/-- The categorical value of a target fiber element is its actual difference
from F(b) followed by π. -/
theorem comparisonCokernelReadout_obstruction {y : P ⟶ S.X₃} (b : S.endpointFiber y)
    (z : (S.map F).endpointFiber (F.map y)) :
    comparisonCokernelReadout (S := S) P F (comparisonObstruction (S := S) P F b z) =
      kernelFiberDifference z (endpointFiberMap F b) ≫
        cokernel.π (kernelComparison S.g F) := by
  rfl

/-- Original precomposition u : Q → P commutes with the actual categorical readout. -/
theorem comparisonCokernelReadout_precomp {Q : C} (u : Q ⟶ P)
    (z : comparisonDefect (S := S) P F) :
    comparisonCokernelReadout (S := S) Q F
      (comparisonDefectPrecomp (S := S) P F u z) =
      F.map u ≫ comparisonCokernelReadout (S := S) P F z := by
  refine QuotientAddGroup.induction_on z ?_
  intro k
  rw [comparisonDefectPrecomp_mk, comparisonCokernelReadout_mk,
    comparisonCokernelReadout_mk, Category.assoc]

end CategoryTheory.ShortComplex.KernelCoefficientDefects
