/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideJointModuleKernelCharts
public import MathlibExt.Algebra.Homology.WideJointKernelReindex
public import MathlibExt.Algebra.Homology.WideJointCoefficientDifferences
public import MathlibExtTest.Algebra.Homology.ZModEightThirdEquationAndDiagonalData

/-!
# Actual finite wide kernels retain noncommuting ZMod8 equations and coefficients

The original published operators2E01,2E10 and difference-of-coordinates form
a heterogeneous three-equation family. Its native wide point retains the
nonzero original vector(4,4). The original nonidentity scalar coefficient
kills that point, and its difference from identity has value minus that point.

Dropping the third equation misses the original pair vector(4,0). Repeating
an existing equation, in contrast, is actual surjective index coverage.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.WideJointZModEight

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.JointEquations
open MathlibExtTest.ZModEightJointEquations MathlibExtTest.ZModEightThirdJointEquations

/-- The original finite index retains two module equations and one scalar equation. -/
abbrev Index := Bool ⊕ Unit

/-- The actual heterogeneous targets are the original rank-two and scalar modules. -/
def targets : Index → ModuleCat.{0} R
  | .inl _ => U
  | .inr _ => ModuleCat.of R R

/-- The original three equations retain the two noncommuting operators and scalar difference. -/
def equations : (i : Index) → U ⟶ targets i
  | .inl false => b
  | .inl true => c
  | .inr _ => slope

/-- The original individual points are the actual native chosen kernel forks. -/
abbrev kernels (i : Index) : KernelFork (equations i) :=
  KernelFork.ofι (kernel.ι (equations i)) (kernel.condition (equations i))

/-- Each original chosen kernel point retains its native universal property. -/
def kernelLimits (i : Index) : IsLimit (kernels i) := kernelIsKernel (equations i)

/-- The original nonzero diagonal four vector satisfies every actual indexed equation. -/
theorem diagonalFour_mem : kdiag ∈ ⨅ i, (equations i).hom.ker := by
  apply (Submodule.mem_iInf (fun i => (equations i).hom.ker)).mpr
  rintro (i | j)
  · cases i
    · exact kdiag_values.2.1.1
    · exact kdiag_values.2.1.2
  · exact kdiag_values.2.2

/-- The actual native wide point contains the original diagonal four vector. -/
def wideFour : wideJointKernel equations kernels :=
  (wideJointModuleKernelIso equations kernels kernelLimits).inv
    ⟨kdiag, by exact diagonalFour_mem⟩

/-- The original wide inclusion retains the literal diagonal four coordinate. -/
theorem wideFour_value : wideJointKernelι equations kernels wideFour = kdiag :=
  congrArg (fun m => m ⟨kdiag, by exact diagonalFour_mem⟩)
    (wideJointModuleKernelIso_inv_ι equations kernels kernelLimits)

/-- The actual original diagonal-four wide point is nonzero. -/
theorem wideFour_nonzero : wideFour ≠ 0 := by
  intro h
  apply kdiag_values.1
  calc
    kdiag = wideJointKernelι equations kernels wideFour := wideFour_value.symm
    _ = wideJointKernelι equations kernels 0 := congrArg (wideJointKernelι equations kernels) h
    _ = 0 := map_zero _

/-- The original target coefficients retain scalar-two on both kinds of module targets. -/
def targetCoefficient : (i : Index) → targets i ⟶ targets i
  | .inl _ => u
  | .inr _ => t

/-- The original common and target coefficients earn every actual indexed square. -/
theorem coefficientSquares (i : Index) :
    equations i ≫ targetCoefficient i = u ≫ equations i := by
  cases i with
  | inl j =>
    cases j
    · exact coefficient_squares.1
    · exact coefficient_squares.2
  | inr j => exact slope_coefficient_square

/-- The actual original scalar coefficient acts on the native heterogeneous wide kernel. -/
def wideCoefficient : wideJointKernel equations kernels ⟶ wideJointKernel equations kernels :=
  wideJointKernelMap equations kernels equations kernels kernelLimits u
    targetCoefficient coefficientSquares

/-- The original nonidentity coefficient kills the retained nonzero native wide point. -/
theorem wideCoefficient_four_zero : wideCoefficient wideFour = 0 := by
  letI := wideJointKernelι_mono equations kernels kernelLimits
  apply (ModuleCat.mono_iff_injective (wideJointKernelι equations kernels)).mp inferInstance
  have h := congrArg (fun m => m wideFour)
    (wideJointKernelMap_ι equations kernels equations kernels kernelLimits u
      targetCoefficient coefficientSquares)
  change wideJointKernelι equations kernels (wideCoefficient wideFour) =
    u (wideJointKernelι equations kernels wideFour) at h
  simpa only [wideFour_value, u_kdiag_zero, map_zero] using h

/-- The actual original joint coefficient is not monic. -/
theorem wideCoefficient_not_mono : ¬ Mono wideCoefficient := by
  intro h
  have hi := (ModuleCat.mono_iff_injective wideCoefficient).mp h
  exact wideFour_nonzero (hi (wideCoefficient_four_zero.trans (map_zero wideCoefficient).symm))

/-- The original identity component squares remain actual compatible coefficients. -/
theorem identitySquares (i : Index) :
    equations i ≫ 𝟙 (targets i) = (𝟙 U) ≫ equations i := by
  rw [Category.comp_id, Category.id_comp]

/-- The actual coefficient difference uses the original independent differences
in every component. -/
def wideDifference : wideJointKernel equations kernels ⟶ wideJointKernel equations kernels :=
  wideJointKernelMap equations kernels equations kernels kernelLimits (u - 𝟙 U)
    (fun i => targetCoefficient i - 𝟙 (targets i))
    (by intro i; rw [Preadditive.comp_sub, Preadditive.sub_comp,
      coefficientSquares i, identitySquares i])

/-- Original compatible differences give the difference of the actual native joint maps. -/
theorem wideDifference_eq : wideDifference = wideCoefficient - 𝟙 _ := by
  rw [wideDifference, wideJointKernelMap_sub, wideJointKernelMap_id]
  rfl

/-- The actual difference coefficient retains the negative original nonzero wide point. -/
theorem wideDifference_value : wideDifference wideFour = -wideFour := by
  rw [wideDifference_eq]
  change wideCoefficient wideFour - wideFour = -wideFour
  rw [wideCoefficient_four_zero, zero_sub]

/-- The selected pair equations retain the original pair-kernel four vector. -/
theorem pairFour_mem : k4 ∈ ⨅ i : Bool, (equations (.inl i)).hom.ker := by
  apply (Submodule.mem_iInf (fun i : Bool => (equations (.inl i)).hom.ker)).mpr
  intro i
  cases i
  · exact k4_values.2.1
  · exact k4_values.2.2

/-- The actual selected pair wide point contains the retained original(4,0) vector. -/
def pairFour : wideJointKernel (fun i : Bool => equations (.inl i))
    (fun i => kernels (.inl i)) :=
  (wideJointModuleKernelIso _ _ (fun i => kernelLimits (.inl i))).inv
    ⟨k4, by exact pairFour_mem⟩

/-- The actual selected pair inclusion retains its original four-vector coordinate. -/
theorem pairFour_value :
    wideJointKernelι (fun i : Bool => equations (.inl i))
      (fun i => kernels (.inl i)) pairFour = k4 :=
  congrArg (fun m => m ⟨k4, by exact pairFour_mem⟩)
    (wideJointModuleKernelIso_inv_ι _ _ (fun i => kernelLimits (.inl i)))

/-- Dropping the third original equation is not an epic map of the actual wide points. -/
theorem droppingThird_not_epi :
    ¬ Epi (wideJointKernelReindex equations kernels (Sum.inl : Bool → Index) kernelLimits) := by
  intro h
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective _).mp h pairFour
  have hv := congrArg (fun m => m x)
    (wideJointKernelReindex_ι equations kernels (Sum.inl : Bool → Index) kernelLimits)
  change wideJointKernelι _ _ (wideJointKernelReindex equations kernels
    (Sum.inl : Bool → Index) kernelLimits x) = wideJointKernelι equations kernels x at hv
  rw [hx, pairFour_value] at hv
  have hn := congrArg (fun m => m x)
    (wideJointKernelι_component equations kernels (Sum.inr () : Index))
  change slope (wideJointKernelι equations kernels x) = 0 at hn
  rw [← hv] at hn
  exact old_pair_vector_not_third hn

/-- Repetition still covers every original equation and earns an actual native isomorphism. -/
theorem repeatedEquation_isIso :
    IsIso (wideJointKernelReindex equations kernels
      (Sum.elim id (fun _ : Unit => (Sum.inl false : Index))) kernelLimits) := by
  exact inferInstanceAs (IsIso (wideJointKernelCoverIso equations kernels
    (Sum.elim id (fun _ : Unit => (Sum.inl false : Index))) kernelLimits
    (by intro i; exact ⟨Sum.inl i, rfl⟩)).hom)

/-- The actual finite wide family retains noncommutation, nonzero points
and strict equation loss. -/
theorem original_finite_wide_controls :
    b ≫ c ≠ c ≫ b ∧ wideFour ≠ 0 ∧ wideCoefficient wideFour = 0 ∧
      ¬ Epi (wideJointKernelReindex equations kernels (Sum.inl : Bool → Index) kernelLimits) :=
  ⟨operators_noncommute, wideFour_nonzero, wideCoefficient_four_zero, droppingThird_not_epi⟩

end MathlibExtTest.WideJointZModEight

