/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowNativeQuotientFactors
public import MathlibExtTest.CategoryTheory.Abelian.ModFourSplitArrowPolynomialKernels
public import MathlibExtTest.CategoryTheory.Abelian.ModFourTensorSplitHomologyControls
public import MathlibExtTest.CategoryTheory.Abelian.ModFourNonexactSingleHomologyCoefficientTests

/-!
# Actual nonflat readout kernels and nonzero range maps

The native one-/two-coordinate tensor split square kills the original nonzero
inclusion class from the nonprojective quotient source. Its native kernel quotient
therefore kills a genuine original class. On the independent free-source input,
the actual identity readout and coefficient projector give nonzero projection and
inclusion readouts. The explicit range maps retain these nonzero original images.
No isomorphism of the larger mapped cohomology or Hom groups is inferred.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourNonflatReadoutKernelImages

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourDoubleComplexProjective
open MathlibExtTest.ModFourTensorProjectiveObstruction
open MathlibExtTest.ModFourTensorCoefficientMatrix
open MathlibExtTest.ModFourNonprojectiveHomologyComparison
open MathlibExtTest.ModFourNonexactSingleHomologyCoefficient
open MathlibExtTest.ModFourNonexactSplitCoefficientArrows
open MathlibExtTest.ModFourSplitArrowPolynomialKernels

private instance : T.Additive := by infer_instance
private instance : U.Additive := by infer_instance

/-- **The actual nonflat kernel quotient kills a genuine nonzero original class.**
Fix $R=\mathbb Z/4$, quotient $M=\mathbb Z/2$, native nonflat tensor coefficients
$T,U$, split arrows $\pi:U\to T$, $\iota:T\to U$, original unbounded exact
$K^n=R,d_K=2$ and $n\in\mathbb Z$. The published nonzero original
$z_n=[i]\in H^n\operatorname{Hom}(M[0],K)$ becomes zero in the native quotient
by $\ker r_\pi$. The actual nonflat readout kernel, not a source-projectivity
or desired-lift premise, proves this loss of the original class.

Source: derived here. -/
lemma nonflat_original_class_kernel_quotient_zero (n : ℤ) :
    nonprojectiveClass n ≠ 0 ∧
      (QuotientAddGroup.mk (nonprojectiveClass n) :
        CohomologyClass ((CochainComplex.singleFunctor C 0).obj M) doubleComplex n ⧸
          (coefficientHomologyReadout U T projectionCoefficient M doubleComplex n).ker) = 0 := by
  have h := split_nonexact_kills_genuine_class n
  refine ⟨h.1, ?_⟩
  exact (QuotientAddGroup.eq_zero_iff _).2 h.2.1

private lemma unit_projector : projectorCoefficient.app P ≫ vectorUnitIso.hom =
    vectorUnitIso.hom ≫ (coordinateProjection ≫ coordinateInclusion) := by
  change (((tensoringLeft C).map coordinateProjection ≫
      (tensoringLeft C).map coordinateInclusion).app P) ≫ vectorUnitIso.hom = _
  rw [← Functor.map_comp]
  change ((coordinateProjection ≫ coordinateInclusion) ▷ (𝟙_ C)) ≫ (ρ_ V).hom =
    (ρ_ V).hom ≫ (coordinateProjection ≫ coordinateInclusion)
  exact MonoidalCategory.rightUnitor_naturality (coordinateProjection ≫ coordinateInclusion)

private lemma projector_source_ne_zero : projectorCoefficient.app P ≠ 0 := by
  intro h
  have hm : coordinateProjection ≫ coordinateInclusion = 0 := by
    apply (cancel_epi vectorUnitIso.hom).1
    rw [← unit_projector, h, zero_comp, comp_zero]
  have hv := congrArg (fun f : V ⟶ V => f ((1 : M₀), (0 : M₀))) hm
  change ((1 : M₀), (0 : M₀)) = (0 : M₀ × M₀) at hv
  exact (by decide : (1 : M₀) ≠ 0) (congrArg Prod.fst hv)

private lemma projector_homology_ne_zero (n : ℤ) :
    HomologicalComplex.homologyMap
      ((projectorCoefficient.mapHomologicalComplex (.up ℤ)).app zeroComplex) n ≠ 0 := by
  intro h
  have hs := singleSourceHomologyComparison_mapped_natTrans U U P zeroComplex n
    projectorCoefficient (identityClass n)
  change mappedIdentityHomology n ≫ HomologicalComplex.homologyMap
      ((projectorCoefficient.mapHomologicalComplex (.up ℤ)).app zeroComplex) n =
    projectorCoefficient.app P ≫ mappedIdentityHomology n at hs
  rw [h, comp_zero] at hs
  letI : IsIso (mappedIdentityHomology n) := mappedIdentityHomology_isIso n
  apply projector_source_ne_zero
  apply (cancel_mono (mappedIdentityHomology n)).1
  simpa only [zero_comp] using hs.symm

private lemma projection_homology_ne_zero (n : ℤ) :
    HomologicalComplex.homologyMap
      ((projectionCoefficient.mapHomologicalComplex (.up ℤ)).app zeroComplex) n ≠ 0 := by
  intro h
  have hp : (projectorCoefficient.mapHomologicalComplex (.up ℤ)).app zeroComplex =
      (projectionCoefficient.mapHomologicalComplex (.up ℤ)).app zeroComplex ≫
        (inclusionCoefficient.mapHomologicalComplex (.up ℤ)).app zeroComplex := by
    rw [projectorCoefficient, NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app]
  apply projector_homology_ne_zero n
  rw [hp, HomologicalComplex.homologyMap_comp, h, zero_comp]

/-- **The actual free identity class has nonzero nonflat projection readout in every degree.**
For $R=\mathbb Z/4$, free $P=R$, native nonflat $T,U$, actual projection
$\pi:U\to T$, independent original unbounded $Z^n=P,d_Z=0$ and $n\in\mathbb Z$,
$r_{\pi,P,Z,n}([\mathrm{id}_P])\ne0$. The actual invertible $U$-identity readout
and nonzero native homology projection prove the statement, without exactness
or projectivity of the tensor image of $P$.

Source: derived here. -/
lemma nonflat_projection_identity_readout_ne_zero (n : ℤ) :
    coefficientHomologyReadout U T projectionCoefficient P zeroComplex n (identityClass n) ≠ 0 := by
  intro h
  change mappedIdentityHomology n ≫ HomologicalComplex.homologyMap
    ((projectionCoefficient.mapHomologicalComplex (.up ℤ)).app zeroComplex) n = 0 at h
  letI : IsIso (mappedIdentityHomology n) := mappedIdentityHomology_isIso n
  apply projection_homology_ne_zero n
  apply (cancel_epi (mappedIdentityHomology n)).1
  simpa only [comp_zero] using h

/-- **The actual split comparison retains a nonzero nonflat inclusion readout.**
Fix $R=\mathbb Z/4$, free $P=R$, native nonflat $T,U$, actual coefficient
$\iota:T\to U$, independent original $Z^n=P,d=0$ and $n\in\mathbb Z$.
The original identity class has $r_{\iota,P,Z,n}([\mathrm{id}_P])\ne0$.
The actual split-kernel equivalence transfers the preceding projection readout
nonvanishing; no source or mapped-projectivity outcome is supplied.

Source: derived here. -/
lemma nonflat_inclusion_identity_readout_ne_zero (n : ℤ) :
    coefficientHomologyReadout T U inclusionCoefficient P zeroComplex n (identityClass n) ≠ 0 := by
  intro h
  exact nonflat_projection_identity_readout_ne_zero n
    ((split_nonexact_readout_kernels P zeroComplex n (identityClass n)).2 h)

/-- **The native forward range map retains the actual nonzero original identity image.**
For $R=\mathbb Z/4$, native nonflat $T,U$, actual split square $s:\pi\to\iota$,
free $P=R$, independent unbounded $Z^n=P,d=0$ and $n\in\mathbb Z$, the native
forward image of $r_\pi^{\mathrm{range}}([\mathrm{id}_P])$ is nonzero.
Its actual original class characteristic is the nonzero compared range element;
no larger mapped Hom group is identified with the original quotient.

Source: derived here. -/
lemma nonflat_forward_identity_range_ne_zero (n : ℤ) :
    coefficientArrowReadout_forward_range U T T U projectionCoefficient inclusionCoefficient
      splitCoefficientSquare inclusionCoefficient projectionCoefficient
      inclusion_projection_coefficient inclusion_projection_coefficient P zeroComplex n
      ((coefficientHomologyReadout U T projectionCoefficient P zeroComplex n).rangeRestrict
        (identityClass n)) ≠ 0 := by
  intro h
  rw [coefficientArrowReadout_forward_range_original] at h
  exact nonflat_inclusion_identity_readout_ne_zero n
    (congrArg (fun z => z.val) h)

end MathlibExtTest.ModFourNonflatReadoutKernelImages
