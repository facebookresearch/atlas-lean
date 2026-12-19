/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideComparisonFiniteAdditivePostcomposition
public import MathlibExt.Algebra.Homology.WideComparisonStructuralLocalHomology
public import MathlibExtTest.Algebra.Homology.NonflatWideComparisonOriginalHomologyClass

/-!
# Actual tensor mapping of an exact original row has nonzero homology

The identity-functor comparison row of the original integer equations
is exact. Tensor-right Z8 maps that actual row to one with a genuine
nonzero two-torsion class. Finite additivity earns the native postcomposition
homology isomorphism to the existing tensor comparison row. The example
therefore separates finite-product preservation from actual local
homology preservation, without assuming a nonzero result.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatWideMappedRow

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.JointEquations
open MathlibExtTest.NonflatHeterogeneousJointCoefficient MathlibExtTest.NonflatWideJoint
open MathlibExtTest.NonflatWideComparisonHomology

/-- The actual original row uses the identity functor on the original integer modules. -/
abbrev originalRow :=
  wideKernelComparisonRow (𝟭 (ModuleCat.{0} ℤ)) equations kernels

/-- Tensor maps the actual original row using the native short-complex map. -/
abbrev mappedOriginalRow := originalRow.map F

/-- Native finite additivity earns the actual postcomposition homology isomorphism. -/
theorem originalPostcompose_homology_isIso :
    IsIso (ShortComplex.homologyMap
      (wideKernelComparisonRowPostcompose (𝟭 (ModuleCat.{0} ℤ)) F equations kernels)) :=
  wideKernelComparisonRowPostcompose_finite_additive_homology_isIso
    (𝟭 (ModuleCat.{0} ℤ)) F equations kernels

/-- The original four-class gives actual mapped-row homology through the earned native map. -/
def mappedOriginalFour : mappedOriginalRow.homology := by
  letI := originalPostcompose_homology_isIso
  exact (asIso (ShortComplex.homologyMap
    (wideKernelComparisonRowPostcompose (𝟭 (ModuleCat.{0} ℤ)) F equations kernels))).inv
      originalHomologyFour

/-- The earned native postcomposition map retains the original nonzero four-class. -/
theorem mappedOriginalFour_value :
    ShortComplex.homologyMap
      (wideKernelComparisonRowPostcompose (𝟭 (ModuleCat.{0} ℤ)) F equations kernels)
      mappedOriginalFour = originalHomologyFour := by
  letI := originalPostcompose_homology_isIso
  change (asIso (ShortComplex.homologyMap
    (wideKernelComparisonRowPostcompose (𝟭 (ModuleCat.{0} ℤ)) F equations kernels))).hom
    ((asIso (ShortComplex.homologyMap
      (wideKernelComparisonRowPostcompose (𝟭 (ModuleCat.{0} ℤ)) F equations kernels))).inv
      originalHomologyFour) = originalHomologyFour
  exact congrArg (fun m => m originalHomologyFour)
    (asIso (ShortComplex.homologyMap
      (wideKernelComparisonRowPostcompose (𝟭 (ModuleCat.{0} ℤ)) F equations kernels))).inv_hom_id

/-- The actual native homology of the mapped original row has a genuine nonzero class. -/
theorem mappedOriginalFour_nonzero : mappedOriginalFour ≠ 0 := by
  intro h
  exact originalHomologyFour_nonzero
    (mappedOriginalFour_value.symm.trans (by rw [h]; exact map_zero _))

/-- The actual mapped original-row class retains the original scalar-two torsion. -/
theorem mappedOriginalFour_two_zero : (2 : ℤ) • mappedOriginalFour = 0 := by
  letI := originalPostcompose_homology_isIso
  let m := ShortComplex.homologyMap
    (wideKernelComparisonRowPostcompose (𝟭 (ModuleCat.{0} ℤ)) F equations kernels)
  have hm : Mono m := inferInstance
  apply (ModuleCat.mono_iff_injective m).mp hm
  change m.hom ((2 : ℤ) • mappedOriginalFour) = m.hom 0
  rw [map_smul, mappedOriginalFour_value, originalHomologyFour_two_zero, map_zero]

/-- Identity-functor native universal properties earn invertibility of the original comparison. -/
theorem originalIdentityComparison_isIso :
    IsIso (wideJointKernelComparison (𝟭 (ModuleCat.{0} ℤ)) equations kernels) :=
  wideJointKernelComparison_isIso (𝟭 (ModuleCat.{0} ℤ)) equations kernels kernelLimits
    (fun _ => inferInstance) inferInstance

/-- The actual original identity-functor comparison row is exact. -/
theorem originalRow_exact : originalRow.Exact := by
  letI := originalIdentityComparison_isIso
  exact (wideKernelComparisonRow_exact_iff_epi
    (𝟭 (ModuleCat.{0} ℤ)) equations kernels).mpr inferInstance

/-- The original exact row has zero native homology before tensor mapping. -/
theorem originalRow_homology_isZero : IsZero originalRow.homology :=
  (ShortComplex.exact_iff_isZero_homology originalRow).mp originalRow_exact

/-- Zero-preserving tensor mapping retains the original zero homology object. -/
theorem tensorOriginalHomology_isZero : IsZero (F.obj originalRow.homology) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  have h : 𝟙 originalRow.homology = 0 := originalRow_homology_isZero.eq_of_src _ _
  simpa only [F.map_id, F.map_zero] using congrArg (fun m => F.map m) h

/-- Tensor mapping of this actual original exact row is not exact, witnessed by its new class. -/
theorem mappedOriginalRow_not_exact : ¬ mappedOriginalRow.Exact := by
  intro h
  have hz := (ShortComplex.exact_iff_isZero_homology mappedOriginalRow).mp h
  have hi : 𝟙 mappedOriginalRow.homology = 0 := hz.eq_of_src _ _
  have hv := congrArg (fun m => m mappedOriginalFour) hi
  change mappedOriginalFour = 0 at hv
  exact mappedOriginalFour_nonzero hv

/-- The actual nonflat tensor does not preserve the original row's local left homology. -/
theorem tensorOriginalRow_not_preservesLeftHomology :
    ¬ F.PreservesLeftHomologyOf originalRow := by
  intro h
  letI := h
  let e := originalRow.mapHomologyIso F
  have hm : e.hom = 0 := tensorOriginalHomology_isZero.eq_of_tgt _ _
  have hv : e.hom mappedOriginalFour = e.hom 0 := by rw [hm]; rfl
  exact mappedOriginalFour_nonzero
    ((ModuleCat.mono_iff_injective e.hom).mp inferInstance hv)

/-- The two original preservation diagrams cannot both hold for the actual nonflat tensor. -/
theorem tensorOriginalRow_structural_pair_fails :
    ¬ (PreservesLimit
        (parallelPair (Pi.lift (fun i => (𝟭 (ModuleCat.{0} ℤ)).map (equations i))) 0) F ∧
      PreservesColimit
        (parallelPair (wideJointKernelComparison (𝟭 (ModuleCat.{0} ℤ)) equations kernels) 0)
        F) := by
  rintro ⟨hk, hc⟩
  letI := hk
  letI := hc
  exact tensorOriginalRow_not_preservesLeftHomology
    (wideKernelComparisonRow_preservesLeftHomologyOf
      (𝟭 (ModuleCat.{0} ℤ)) F equations kernels)

/-- Actual finite-product homology comparison coexists with genuine local homology failure. -/
theorem actual_nonflat_postcomposition_controls :
    originalRow.Exact ∧ ¬ mappedOriginalRow.Exact ∧ mappedOriginalFour ≠ 0 ∧
      (2 : ℤ) • mappedOriginalFour = 0 ∧ ¬ F.PreservesLeftHomologyOf originalRow :=
  ⟨originalRow_exact, mappedOriginalRow_not_exact, mappedOriginalFour_nonzero,
    mappedOriginalFour_two_zero, tensorOriginalRow_not_preservesLeftHomology⟩

end MathlibExtTest.NonflatWideMappedRow
