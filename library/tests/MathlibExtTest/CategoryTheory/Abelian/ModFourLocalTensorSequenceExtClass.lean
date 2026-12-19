/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.ModFourLocalTensorCoefficientSequence
public import MathlibExt.CategoryTheory.Abelian.Ext.ShortExactSectionCriterion

/-!
# The actual nonsplit local tensor homology sequence has a nonzero Ext class

The coefficient homology short exact sequence already comes from the original
Mod Four inclusion and quotient. Its actual nonsplit projection forces its
native Ext class to be nonzero. The native covariant Ext exact sequence and
degree-zero Hom equivalence produce the contradiction; no new Ext comparison
or chosen injective model is used.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.ModFourLocalTensorSequenceExtClass

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourTensorProjectiveObstruction
open MathlibExtTest.ModFourNonsplitEpicTensorKernel
open MathlibExtTest.ModFourLocalCoefficientKernelImageTests
open MathlibExtTest.ModFourLocalTensorCoefficientSequence

private instance : T.Additive := by infer_instance
private instance : unitTensorCoefficient.Additive := by infer_instance
private instance : localZeroData.IsPreservedBy T :=
  ShortComplex.zeroData_isPreservedBy localZeroShortComplex T rfl rfl
private instance : localZeroData.IsPreservedBy unitTensorCoefficient :=
  ShortComplex.zeroData_isPreservedBy localZeroShortComplex unitTensorCoefficient rfl rfl

/-- **The actual local tensor homology sequence represents a nonzero extension.**
Fix $R=\mathbb Z/4$, $M=\mathbb Z/2$ with reduction action, free $P=R$,
native $T=M\otimes_R-$ and $A=P\otimes_R-$, and $S_0=(P\to^0P\to^0P)$
with its selected zero homology data. The earned short exact sequence
$H(S_0T)\to^{H(i\otimes-)}H(S_0A)\to^{H(p\otimes-)}H(S_0T)$
has nonzero native class in $\operatorname{Ext}^1_R(H(S_0T),H(S_0T))$.
If its class vanished, the native covariant Ext sequence at degree zero would
lift the identity through its projection. The native degree-zero Hom equivalence
turns that lift into a section, contradicting the proved nonsplit projection.
No nonzero class, mapped exactness, flatness or model-comparison outcome is assumed.

Source: derived here. -/
lemma local_tensor_sequence_extClass_ne_zero :
    (tensorCoefficientSequence_local_homology_shortExact.extClass :
      Abelian.Ext.{0} (localZeroShortComplex.map T).homology
        (localZeroShortComplex.map T).homology 1) ≠ 0 := by
  intro hz
  exact tensorCoefficientSequence_local_projection_no_section
    ((ShortComplex.ShortExact.extClass_eq_zero_iff_exists_section
      tensorCoefficientSequence_local_homology_shortExact).1 hz)

/-- **The native local tensor extension class has the original free-unit characteristic.**
Fix $R=\mathbb Z/4$, quotient $M=\mathbb Z/2$, free $P=R$, original
$S=(M\to^iP\to^pM)$ with $i(1)=2$ and reduction $p$, native
$T=M\otimes_R-$ and $A=P\otimes_R-$, and $S_0=(P\to^0P\to^0P)$
with its zero homology data. Let $c_T:H(S_0T)\cong T(P)$ be that native
chart and $\rho_M:T(P)\cong M$ the right unitor. For the earned local
coefficient homology sequence $E$, native Yoneda composition satisfies
$[E];\operatorname{mk}_0(c_T;\rho_M)=
\operatorname{mk}_0(c_T;\rho_M);[S]$ in
$\operatorname{Ext}^1_R(H(S_0T),M)$. The actual three native charts and
unitors give a morphism of the original short exact sequences; the native
extension-class naturality theorem supplies this equation. No equality of
unspecified Ext comparisons or expected extension class is assumed.

Source: derived here. -/
lemma local_tensor_extClass_original_unit_characteristic :
    tensorCoefficientSequence_local_homology_shortExact.extClass.comp
        (Abelian.Ext.mk₀ ((localZeroData.map T).homologyIso.hom ≫
          coefficientUnitIso.hom)) (add_zero 1) =
      (Abelian.Ext.mk₀ ((localZeroData.map T).homologyIso.hom ≫
        coefficientUnitIso.hom)).comp hS.extClass (zero_add 1) := by
  let A := ShortComplex.mk
    (ShortComplex.homologyMap (localZeroShortComplex.mapNatTrans nativeTensorInclusion))
    (ShortComplex.homologyMap (localZeroShortComplex.mapNatTrans quotientTensorCoefficient))
    (ShortComplex.preservedCoefficientHomology_sequence_relation localZeroData T
      unitTensorCoefficient T nativeTensorInclusion quotientTensorCoefficient (by
        exact tensorCoefficientSequence.zero))
  have hi : ((localZeroData.map T).homologyIso.hom ≫ coefficientUnitIso.hom) ≫ i =
      A.f ≫ ((localZeroData.map unitTensorCoefficient).homologyIso.hom ≫
        (CategoryTheory.MonoidalCategory.rightUnitor P).hom) := by
    have hc := ShortComplex.preservedCoefficientHomology_comm localZeroData T
      unitTensorCoefficient nativeTensorInclusion
    have hu := CategoryTheory.MonoidalCategory.rightUnitor_naturality i
    change nativeTensorInclusion.app P ≫ (CategoryTheory.MonoidalCategory.rightUnitor P).hom =
      coefficientUnitIso.hom ≫ i at hu
    calc
      ((localZeroData.map T).homologyIso.hom ≫ coefficientUnitIso.hom) ≫ i =
          (localZeroData.map T).homologyIso.hom ≫ (coefficientUnitIso.hom ≫ i) :=
            Category.assoc _ _ _
      _ = (localZeroData.map T).homologyIso.hom ≫
          (nativeTensorInclusion.app P ≫ (CategoryTheory.MonoidalCategory.rightUnitor P).hom) :=
            by rw [← hu]
      _ = A.f ≫ ((localZeroData.map unitTensorCoefficient).homologyIso.hom ≫
          (CategoryTheory.MonoidalCategory.rightUnitor P).hom) := by
        rw [← Category.assoc, ← hc, Category.assoc]
  have hp : ((localZeroData.map unitTensorCoefficient).homologyIso.hom ≫
      (CategoryTheory.MonoidalCategory.rightUnitor P).hom) ≫ p =
      A.g ≫ ((localZeroData.map T).homologyIso.hom ≫ coefficientUnitIso.hom) := by
    have hc := ShortComplex.preservedCoefficientHomology_comm localZeroData
      unitTensorCoefficient T quotientTensorCoefficient
    have hu := CategoryTheory.MonoidalCategory.rightUnitor_naturality p
    change quotientTensorCoefficient.app P ≫ coefficientUnitIso.hom =
      (CategoryTheory.MonoidalCategory.rightUnitor P).hom ≫ p at hu
    calc
      ((localZeroData.map unitTensorCoefficient).homologyIso.hom ≫
          (CategoryTheory.MonoidalCategory.rightUnitor P).hom) ≫ p =
          (localZeroData.map unitTensorCoefficient).homologyIso.hom ≫
            ((CategoryTheory.MonoidalCategory.rightUnitor P).hom ≫ p) := Category.assoc _ _ _
      _ = (localZeroData.map unitTensorCoefficient).homologyIso.hom ≫
          (quotientTensorCoefficient.app P ≫ coefficientUnitIso.hom) := by rw [← hu]
      _ = A.g ≫ ((localZeroData.map T).homologyIso.hom ≫ coefficientUnitIso.hom) := by
        rw [← Category.assoc, ← hc, Category.assoc]
  let e : A ≅ MathlibExtTest.ModFourAllPositiveExt.S := ShortComplex.isoMk
    ((localZeroData.map T).homologyIso ≪≫ coefficientUnitIso)
    ((localZeroData.map unitTensorCoefficient).homologyIso ≪≫
      CategoryTheory.MonoidalCategory.rightUnitor P)
    ((localZeroData.map T).homologyIso ≪≫ coefficientUnitIso) hi hp
  exact ShortComplex.ShortExact.extClass_naturality
    tensorCoefficientSequence_local_homology_shortExact hS e.hom

end MathlibExtTest.ModFourLocalTensorSequenceExtClass
