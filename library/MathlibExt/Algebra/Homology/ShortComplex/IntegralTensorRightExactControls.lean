/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.IntegralTensorHomologyComparison
public import MathlibExt.Algebra.Homology.ShortComplex.HomologyCokernelComparisonZeroRightMap
public import MathlibExt.Algebra.Homology.ShortComplex.HomologyCokernelComparisonExact

/-!
# Scalar-three and cokernel controls for the nonflat tensor comparison

The same right exact tensor coefficient sends scalar three to the identity
of its actual tensor middle object. Its scalar-three comparison is therefore
invertible. A scalar-two incoming boundary followed by zero also has an
invertible comparison by the actual cokernel construction. In contrast,
scalar two as an outgoing differential creates the previously computed
nonzero cycle class. These actual maps prove failure of finite-limit
preservation without supplying a flatness or comparison outcome premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits MonoidalCategory
open scoped ZeroObject

namespace CategoryTheory.ShortComplex.IntegralTensorComparison

local notation "C" => ModuleCat.{0} ℤ

/-- Scalar three on the original integral rank-one object is monic. -/
lemma scalarThree_mono : Mono (scalarShortComplex 3).g := by
  apply (ModuleCat.mono_iff_injective _).2
  intro x y h
  change (3 : ℤ) * x = 3 * y at h
  omega

/-- The actual original scalar-three short complex has zero homology. -/
lemma scalarThree_exact : (scalarShortComplex 3).Exact :=
  (ShortComplex.exact_iff_mono (S := scalarShortComplex 3) rfl).2 scalarThree_mono

/-- Scalar three acts identically on every actual residue in the coefficient module. -/
lemma three_smul_residue (x : ZMod 2) : (3 : ℤ) • x = x := by
  norm_num [zsmul_eq_mul]

/-- The native tensor-unit chart proves that the actual mapped scalar-three map is identity. -/
lemma mapped_scalar_three_last_identity :
    ((scalarShortComplex 3).map tensorTwo).g = 𝟙 (tensorTwo.obj rankOne) := by
  change tensorTwo.map ((3 : ℤ) • 𝟙 rankOne) = _
  rw [Functor.map_zsmul, Functor.map_id]
  apply (cancel_mono (ρ_ residueTwo).hom).mp
  simp only [Preadditive.zsmul_comp, Category.id_comp]
  apply ModuleCat.hom_ext
  intro x
  change (3 : ℤ) • (ρ_ residueTwo).hom x = (ρ_ residueTwo).hom x
  exact three_smul_residue _

/-- The actual mapped scalar-three sequence is exact because its outgoing map is identity. -/
lemma mapped_scalar_three_exact : ((scalarShortComplex 3).map tensorTwo).Exact := by
  apply (ShortComplex.exact_iff_mono
    (S := (scalarShortComplex 3).map tensorTwo) (mapped_scalar_first_zero 3)).2
  rw [mapped_scalar_three_last_identity]
  infer_instance

/-- Scalar-three image homology is genuinely zero, unlike the scalar-two cycle class. -/
lemma mapped_scalar_three_homology_isZero :
    IsZero ((scalarShortComplex 3).map tensorTwo).homology :=
  mapped_scalar_three_exact.isZero_homology

/-- Both actual zero homology objects earn an invertible scalar-three comparison. -/
lemma tensorThree_comparison_isIso :
    IsIso (homologyCokernelComparison (scalarShortComplex 3) tensorTwo) := by
  have hsource := mappedHomology_isZero (scalarShortComplex 3) tensorTwo
    scalarThree_exact.isZero_homology
  have htarget := mapped_scalar_three_homology_isZero
  letI : Mono (homologyCokernelComparison (scalarShortComplex 3) tensorTwo) :=
    ⟨fun _ f g _ => hsource.eq_of_tgt f g⟩
  letI : Epi (homologyCokernelComparison (scalarShortComplex 3) tensorTwo) :=
    ⟨fun _ f g _ => htarget.eq_of_src f g⟩
  exact isIso_of_mono_of_epi _

/-- The actual scalar-two cokernel short complex has a nonzero incoming
boundary and zero outgoing differential. -/
def cokernelTwoShortComplex : ShortComplex C :=
  ShortComplex.mk ((2 : ℤ) • 𝟙 rankOne) (0 : rankOne ⟶ (0 : C)) (by simp)

/-- Right exactness constructs the actual scalar-two cokernel comparison isomorphism. -/
def tensorCokernelTwoHomologyIso :
    tensorTwo.obj cokernelTwoShortComplex.homology ≅
      (cokernelTwoShortComplex.map tensorTwo).homology :=
  homologyCokernelComparisonIsoOfZeroG cokernelTwoShortComplex tensorTwo rfl

/-- The cokernel-control isomorphism keeps the original general comparison as its homomorphism. -/
@[simp]
lemma tensorCokernelTwoHomologyIso_hom :
    tensorCokernelTwoHomologyIso.hom =
      homologyCokernelComparison cokernelTwoShortComplex tensorTwo := rfl

/-- The nonflat coefficient still has invertible comparison on the actual cokernel sequence. -/
lemma tensorCokernelTwo_comparison_isIso :
    IsIso (homologyCokernelComparison cokernelTwoShortComplex tensorTwo) := by
  change IsIso tensorCokernelTwoHomologyIso.hom
  infer_instance

/-- The scalar-two cycle obstruction proves that the actual right exact
functor is not left exact. -/
lemma tensorTwo_not_preservesFiniteLimits : ¬ PreservesFiniteLimits tensorTwo := by
  intro h
  letI := h
  exact tensorTwo_comparison_not_isIso
    (homologyCokernelComparison_isIso_of_exact (scalarShortComplex 2) tensorTwo)

/-- Identity action on the actual image homology retains the nonzero scalar-two unit class. -/
lemma identity_retains_tensorTwo_unit :
    (𝟙 (((scalarShortComplex 2).map tensorTwo).homology)) (tensorTwoHomologyClass 1) ≠ 0 := by
  simpa only [ModuleCat.id_apply] using tensorTwoHomologyClass_one_ne_zero

/-- The actual zero endomorphism kills the same computed nonzero image class. -/
lemma zero_kills_tensorTwo_unit :
    (0 : ((scalarShortComplex 2).map tensorTwo).homology ⟶
      ((scalarShortComplex 2).map tensorTwo).homology) (tensorTwoHomologyClass 1) = 0 :=
  by rfl

end CategoryTheory.ShortComplex.IntegralTensorComparison
