/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ZeroDataCoefficientPreservation
public import MathlibExt.Algebra.Homology.ShortComplex.PreservedCoefficientHomologyPolynomials
public import MathlibExtTest.CategoryTheory.Abelian.ModFourNonexactSingleHomologyCoefficientTests

/-!
# Actual nonflat coefficient kernel and image comparisons at native zero homology data

The retained two-coordinate quotient tensor is not globally left exact, but it
preserves the actual zero homology data. Its nonzero noninvertible E12 component
therefore has a nonzero noninvertible native homology map, with actual kernel and
image comparison isomorphisms. The square-zero component yields a square-zero
native homology operator through the proved local polynomial characteristic.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CategoryTheory.MonoidalCategory
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourLocalCoefficientKernelImageTests

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourTensorCoefficientMatrix
open MathlibExtTest.ModFourNonexactSingleHomologyCoefficient

/-- **The actual local original short complex has two zero maps on the free module.**
Fix $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}_R^0$ and free $P=R$.
The original native short complex is $S_0=(P\xrightarrow{0}P\xrightarrow{0}P)$.
Its actual zero maps give the native zero homology data used below.

Source: derived here. -/
def localZeroShortComplex : ShortComplex C := ShortComplex.mk (0 : P ⟶ P) (0 : P ⟶ P) zero_comp

/-- **The selected local homology data is the existing native zero-data choice.**
For $R=\mathbb Z/4$, free $P=R$ and $S_0=(P\xrightarrow{0}P\xrightarrow{0}P)$,
take the native left homology data with $K=H=P$ and identity inclusion/projection.
This is `LeftHomologyData.ofZeros`, without a new comparison factory.

Source: derived here. -/
def localZeroData : localZeroShortComplex.LeftHomologyData :=
  ShortComplex.LeftHomologyData.ofZeros localZeroShortComplex rfl rfl

private instance : tensorVectorCoefficient.Additive := by infer_instance
private instance : localZeroData.IsPreservedBy tensorVectorCoefficient :=
  ShortComplex.zeroData_isPreservedBy localZeroShortComplex tensorVectorCoefficient rfl rfl

/-- **The actual nonflat tensor preserves the selected local data despite failing global finite limits.**
Fix $R=\mathbb Z/4$, $M=\mathbb Z/2$, $V=M^2$, native
$U=V\otimes_R-$, free $P=R$, $S_0=(P\xrightarrow{0}P\xrightarrow{0}P)$
and its native zero data $h_0$. Then $h_0$ is preserved by $U$, while $U$
does not preserve finite limits. Native zero kernel/cokernel preservation and the
retained actual nonflat tensor obstruction prove these distinct properties.

Source: derived here. -/
lemma nonflat_local_data_preserved :
    localZeroData.IsPreservedBy tensorVectorCoefficient ∧
      ¬ PreservesFiniteLimits tensorVectorCoefficient :=
  ⟨inferInstance, tensor_coefficient_not_preservesFiniteLimits⟩

/-- **The actual nonflat E12 coefficient has a nonzero noninvertible local homology map.**
For $R=\mathbb Z/4$, actual nonflat $U=(\mathbb Z/2)^2\otimes_R-$,
retained E12 natural coefficient $a:U\to U$, free $P=R$, native $S_0$ and
zero data $h_0$, one has $H(S_0a)\ne0$ and $H(S_0a)$ is not an isomorphism.
The earned native local charts detect the retained nonzero noninvertible $a_P$.
No global exactness or mapped-source projectivity is imposed.

Source: derived here. -/
lemma nonflat_local_homology_operator_genuine :
    ShortComplex.homologyMap (localZeroShortComplex.mapNatTrans coefficientA) ≠ 0 ∧
      ¬ IsIso (ShortComplex.homologyMap (localZeroShortComplex.mapNatTrans coefficientA)) := by
  refine ⟨?_, ?_⟩
  · intro h
    exact coefficientA_component_ne_zero
      ((ShortComplex.preservedCoefficientHomology_zero_iff localZeroData
        tensorVectorCoefficient tensorVectorCoefficient coefficientA).1 h)
  · intro h
    exact coefficientA_component_not_isIso
      ((ShortComplex.preservedCoefficientHomology_isIso_iff localZeroData
        tensorVectorCoefficient tensorVectorCoefficient coefficientA).1 h)

/-- **The actual nonflat local homology operator has native kernel and image comparison isomorphisms.**
Fix $R=\mathbb Z/4$, actual nonflat $U=(\mathbb Z/2)^2\otimes_R-$,
retained E12 natural coefficient $a$, native $S_0$ and zero data $h_0$.
The native kernel and image maps from $H(S_0a)$ to $a_P$ induced by the earned
chart are isomorphisms. The local preservation proof applies despite the retained
failure of global finite-limit preservation, without another comparison factory.

Source: derived here. -/
lemma nonflat_local_kernel_image_maps :
    IsIso (kernel.map (ShortComplex.homologyMap (localZeroShortComplex.mapNatTrans coefficientA))
      (coefficientA.app P) (localZeroData.map tensorVectorCoefficient).homologyIso.hom
      (localZeroData.map tensorVectorCoefficient).homologyIso.hom
      (ShortComplex.preservedCoefficientHomology_comm localZeroData
        tensorVectorCoefficient tensorVectorCoefficient coefficientA)) ∧
      IsIso (image.map (Arrow.homMk
        (localZeroData.map tensorVectorCoefficient).homologyIso.hom
        (localZeroData.map tensorVectorCoefficient).homologyIso.hom
        (ShortComplex.preservedCoefficientHomology_comm localZeroData
          tensorVectorCoefficient tensorVectorCoefficient coefficientA).symm)) :=
  ⟨ShortComplex.preservedCoefficientHomology_kernel_map_isIso localZeroData
      tensorVectorCoefficient tensorVectorCoefficient coefficientA,
    ShortComplex.preservedCoefficientHomology_image_map_isIso localZeroData
      tensorVectorCoefficient tensorVectorCoefficient coefficientA⟩

private lemma coefficientA_source_square_zero : coefficientA.app P ≫ coefficientA.app P = 0 := by
  have hm : matrixA ≫ matrixA = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    rfl
  change (((tensoringLeft C).map matrixA ≫ (tensoringLeft C).map matrixA).app P) = 0
  rw [← Functor.map_comp, hm, Functor.map_zero, NatTrans.zero_app]

/-- **The actual nonflat local homology operator is square-zero without being zero.**
For $R=\mathbb Z/4$, actual nonflat $U=(\mathbb Z/2)^2\otimes_R-$,
retained E12 natural coefficient $a$, native $S_0$ and zero data $h_0$,
$H(S_0a);H(S_0a)=0$. The actual E12 component squares to zero, and the
native local polynomial characteristic for $t^2$ transfers this calculation.
The earlier nonzero result makes this a genuine nilpotent operator control,
without a nilpotence or global exactness premise.

Source: derived here. -/
lemma nonflat_local_homology_square_zero :
    ShortComplex.homologyMap (localZeroShortComplex.mapNatTrans coefficientA) ≫
      ShortComplex.homologyMap (localZeroShortComplex.mapNatTrans coefficientA) = 0 := by
  have h := (ShortComplex.preservedCoefficient_polynomial_zero_iff localZeroData
      tensorVectorCoefficient coefficientA ({2} : Finset ℕ) (fun _ => 1)).2 (by
    simp only [Finset.sum_singleton, one_zsmul, pow_two, End.mul_asHom,
      coefficientA_source_square_zero])
  simpa only [Finset.sum_singleton, one_zsmul, pow_two, End.mul_asHom] using h

end MathlibExtTest.ModFourLocalCoefficientKernelImageTests
