/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarCokernelFamilies
public import MathlibExtTest.Algebra.Homology.ScalarCokernelTwoCoordinateActions
public import MathlibExtTest.Algebra.Homology.MorphismSnakeIntegerThirdSign

/-!
# A projected two-stage scalar cokernel boundary diagram

The first projection from the integer pair to the integers induces a two-stage
cokernel-row diagram for multiplication by three. Its quotient transition sends
the first unit class to the nonzero unit class. The second projection sends that
same class to zero. Native boundary naturality retains these two distinct
readouts at the corresponding kernel transitions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace MathlibExtTest.ScalarCokernelProjectedDiagram

open ScalarCokernelTwoCoordinateActions MorphismSnakeIntegerThirdSign
open MathlibExtTest.MorphismSnakeIntegerBoundary

def firstProjection : PairModule ⟶ integerModule := ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)
def secondProjection : PairModule ⟶ integerModule := ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)

abbrev firstDiagram : Fin 2 ⥤ ModuleCat ℤ := ComposableArrows.mk₁ firstProjection
abbrev secondDiagram : Fin 2 ⥤ ModuleCat ℤ := ComposableArrows.mk₁ secondProjection
abbrev step : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

/-- The native scalar-row diagram transition uses the actual first projection. -/
def firstQuotientTransition : cokernel triplePair ⟶ cokernel integerTriple :=
  (scalarCokernelRowFunctor firstDiagram 3).map step |>.τ₃

/-- The second diagram uses the actual second projection on the same two objects. -/
def secondQuotientTransition : cokernel triplePair ⟶ cokernel integerTriple :=
  (scalarCokernelRowFunctor secondDiagram 3).map step |>.τ₃

/-- The first quotient transition retains the original first-coordinate representative. -/
theorem firstQuotientTransition_unit :
    firstQuotientTransition (quotientProjection unitFirst) = tripleProjection (1 : ℤ) := by
  have h := congrArg (fun a : PairModule ⟶ cokernel integerTriple => a unitFirst)
    (scalarCokernelDiagramMap_π firstDiagram 3 step)
  exact h

/-- The second quotient transition kills the same original first-unit representative. -/
theorem secondQuotientTransition_unit :
    secondQuotientTransition (quotientProjection unitFirst) = 0 := by
  have h := congrArg (fun a : PairModule ⟶ cokernel integerTriple => a unitFirst)
    (scalarCokernelDiagramMap_π secondDiagram 3 step)
  simpa only [map_zero] using h

/-- The projected first unit remains nonzero after the first diagram transition. -/
theorem firstQuotientTransition_unit_nonzero :
    firstQuotientTransition (quotientProjection unitFirst) ≠ 0 := by
  rw [firstQuotientTransition_unit]
  intro h
  have hd := tripleDetector_projection (1 : ℤ)
  rw [h, map_zero] at hd
  exact (by decide : (0 : ZMod 3) ≠ 1) hd

/-- The original diagram projection is therefore observable on the quotient class. -/
theorem quotientTransitions_distinguished : firstQuotientTransition ≠ secondQuotientTransition := by
  intro h
  have hp := congrArg (fun a : cokernel triplePair ⟶ cokernel integerTriple =>
    a (quotientProjection unitFirst)) h
  rw [firstQuotientTransition_unit, secondQuotientTransition_unit] at hp
  have hd := tripleDetector_projection (1 : ℤ)
  rw [hp, map_zero] at hd
  exact (by decide : (0 : ZMod 3) ≠ 1) hd

/-- The actual first quotient transition induces the native zero-component kernel map. -/
def firstKernelTransition : kernel ((cokernelSelfSnakeMorphism triplePair).τ₃) ⟶
    kernel ((cokernelSelfSnakeMorphism integerTriple).τ₃) :=
  kernel.map ((cokernelSelfSnakeMorphism triplePair).τ₃)
    ((cokernelSelfSnakeMorphism integerTriple).τ₃) firstQuotientTransition firstQuotientTransition
    (by simp)

/-- The actual second quotient transition induces the corresponding native kernel map. -/
def secondKernelTransition : kernel ((cokernelSelfSnakeMorphism triplePair).τ₃) ⟶
    kernel ((cokernelSelfSnakeMorphism integerTriple).τ₃) :=
  kernel.map ((cokernelSelfSnakeMorphism triplePair).τ₃)
    ((cokernelSelfSnakeMorphism integerTriple).τ₃) secondQuotientTransition secondQuotientTransition
    (by simp)

/-- Native boundary naturality retains the projected nonzero first-coordinate class. -/
theorem firstKernelTransition_boundary :
    tripleBoundary (firstKernelTransition kernelUnit) = tripleProjection (1 : ℤ) := by
  have h := congrArg (fun a : kernel ((cokernelSelfSnakeMorphism triplePair).τ₃) ⟶
      cokernel integerTriple => a kernelUnit)
    (cokernelSelfSnakeBoundary_naturality triplePair integerTriple firstProjection
      (scalarDiagram_square firstDiagram 3 step))
  rw [boundary_unit, firstQuotientTransition_unit] at h
  exact h.symm

/-- The wrong second projection gives a zero boundary readout on the same source unit. -/
theorem secondKernelTransition_boundary : tripleBoundary (secondKernelTransition kernelUnit) = 0
      := by
  have h := congrArg (fun a : kernel ((cokernelSelfSnakeMorphism triplePair).τ₃) ⟶
      cokernel integerTriple => a kernelUnit)
    (cokernelSelfSnakeBoundary_naturality triplePair integerTriple secondProjection
      (scalarDiagram_square secondDiagram 3 step))
  rw [boundary_unit, secondQuotientTransition_unit] at h
  exact h.symm

end MathlibExtTest.ScalarCokernelProjectedDiagram
