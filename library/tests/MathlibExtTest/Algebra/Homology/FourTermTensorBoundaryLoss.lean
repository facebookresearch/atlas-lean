/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ExactFourTermBoundaryTransport
public import MathlibExt.Algebra.Category.ModuleCat.MixedUniverseRightTensor
public import MathlibExtTest.Algebra.Category.ModuleCat.ModFourModTwoComparisonConnecting

/-!
# Nonflat tensor loss of an exact four-term boundary

The exact row `ZMod 2 → ZMod 4 → ZMod 4 → ZMod 2` uses the order-two inclusion,
multiplication by two and reduction modulo two. Tensoring with `ZMod 2` kills its first
two maps while the last becomes an isomorphism. The mapped boundary is therefore epic
but not monic, and a concrete nonzero quotient class is sent to zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

namespace FourTermTensorBoundaryLoss

abbrev M₂ := ModFourModTwoComparisonConnecting.M₂
abbrev M₄ := ModFourModTwoComparisonConnecting.M₄
abbrev u := ModFourModTwoComparisonConnecting.twoIntoFour
abbrev d := ModFourModTwoComparisonConnecting.fourDouble
abbrev T := ModFourModTwoComparisonConnecting.G

/-- Reduction modulo two is an additive map from modulo four. -/
def quotientAdd : ZMod 4 →+ ZMod 2 where
  toFun x := (x.val : ZMod 2)
  map_zero' := rfl
  map_add' x y := by fin_cases x <;> fin_cases y <;> decide

/-- The quotient is the induced integer-linear module map. -/
def q : M₄ ⟶ M₂ := ModuleCat.ofHom quotientAdd.toIntLinearMap

/-- The quotient is epic by its explicit finite surjectivity. -/
instance q_epi : Epi q := (ModuleCat.epi_iff_surjective q).2 (by decide)

/-- Multiplication by two followed by reduction modulo two is zero. -/
theorem d_q_zero : d ≫ q = 0 := by
  apply ModuleCat.hom_ext
  ext x
  fin_cases x <;> decide

/-- The order-two inclusion followed by the quotient is zero. -/
theorem u_q_zero : u ≫ q = 0 := by
  apply ModuleCat.hom_ext
  ext x
  fin_cases x <;> decide

/-- The second interior row is exact by finite representative calculation. -/
theorem d_q_exact : (ShortComplex.mk d q d_q_zero).Exact :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 (by decide)

/-- The inclusion and quotient form the same exact quotient row. -/
theorem u_q_exact : (ShortComplex.mk u q u_q_zero).Exact :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 (by decide)

/-- The four-term row contains both adjacent exactness statements. -/
def S : ComposableArrows (ModuleCat ℤ) 3 := .mk₃ u d q

/-- The complete original row is exact at its two interior objects. -/
theorem S_exact : S.Exact where
  toIsComplex := {
    zero := by
      intro i hi
      have h : i = 0 ∨ i = 1 := by omega
      rcases h with rfl | rfl
      · exact ModFourModTwoComparisonConnecting.fourKernelRow.zero
      · exact d_q_zero }
  exact i hi := by
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · exact ModFourModTwoComparisonConnecting.fourKernelRow_exact
    · exact d_q_exact

/-- The first mapped arrow is zero by the published order-two tensor calculation. -/
theorem tensor_u_zero : T.map u = 0 :=
  ModFourModTwoComparisonConnecting.tensor_twoIntoFour_zero

/-- Tensoring multiplication by two with modulo two kills the middle arrow. -/
theorem tensor_d_zero : T.map d = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  intro x y
  rw [ModuleCat.rightTensorFunctor_map_tmul]
  change ((2 : ℤ) • x) ⊗ₜ[ℤ] y = 0
  have hy : (2 : ℤ) • y = 0 := by
    rw [← Int.cast_smul_eq_zsmul (ZMod 2) (2 : ℤ) y]
    norm_num
  rw [TensorProduct.smul_tmul, hy, TensorProduct.tmul_zero]

/-- Tensoring the quotient gives an isomorphism, derived from cokernel preservation. -/
theorem tensor_q_isIso : IsIso (T.map q) := by
  let U := ShortComplex.mk u q u_q_zero
  have hU : (U.map T).Exact :=
    u_q_exact.map_of_epi_of_preservesCokernel T inferInstance inferInstance
  letI : Mono (T.map q) := ((U.map T).exact_iff_mono tensor_u_zero).1 hU
  letI : Epi (T.map q) := ModuleCat.rightTensorFunctor_map_epi (Q := ZMod 2) q
  exact isIso_of_mono_of_epi _

/-- A unit elementary tensor in the mapped modulo-four module is nonzero. -/
theorem tensor_unit_ne_zero : (1 : ZMod 4) ⊗ₜ[ℤ] (1 : ZMod 2) ≠ 0 := by
  intro h
  have ht := congrArg (T.map q) h
  have hm : (1 : ZMod 2) ⊗ₜ[ℤ] (1 : ZMod 2) = 0 := by
    simpa [ModuleCat.rightTensorFunctor_map_tmul, q, quotientAdd] using ht
  exact ModFourModTwoComparisonConnecting.tensorModTwo_unit_ne_zero hm

/-- The concrete mapped quotient retains the unit elementary tensor class. -/
def boundaryClass : cokernel (T.map u) :=
  (cokernel.π (T.map u)) ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ZMod 2))

/-- The quotient class is nonzero because the first mapped arrow is zero. -/
theorem boundaryClass_ne_zero : boundaryClass ≠ 0 := by
  let e : cokernel (T.map u) ≅ T.obj M₄ :=
    cokernelIsoOfEq tensor_u_zero ≪≫ cokernelZeroIsoTarget
  intro h
  have he := congrArg e.hom h
  apply tensor_unit_ne_zero
  simpa [boundaryClass, e] using he

/-- The last mapped kernel is zero because the mapped quotient is invertible. -/
theorem mapped_lastKernel_isZero : IsZero (kernel (T.map q)) := by
  letI : IsIso (T.map q) := tensor_q_isIso
  exact isZero_kernel_of_mono _

/-- The actual transported boundary sends the concrete nonzero class to zero. -/
theorem transportedClass_zero : S_exact.fourTermBoundaryTransport T boundaryClass = 0 := by
  have h := mapped_lastKernel_isZero
  exact congrArg (fun f => f boundaryClass)
    (h.eq_of_tgt (S_exact.fourTermBoundaryTransport T) 0)

/-- The transported boundary is epic because its target is zero. -/
theorem boundaryTransport_epi : Epi (S_exact.fourTermBoundaryTransport T) := by
  have h := mapped_lastKernel_isZero
  constructor
  intro Y f g _
  exact h.eq_of_src f g

/-- The transported boundary is not monic, detected by the retained nonzero class. -/
theorem boundaryTransport_not_mono : ¬Mono (S_exact.fourTermBoundaryTransport T) := by
  intro h
  have hinj := (ModuleCat.mono_iff_injective (S_exact.fourTermBoundaryTransport T)).1 h
  apply boundaryClass_ne_zero
  apply hinj
  simpa only [map_zero] using transportedClass_zero

/-- The first mapped interior row is not exact. -/
theorem first_mapped_row_not_exact : ¬((S_exact.sc' 0 1 2).map T).Exact := by
  intro h
  exact boundaryTransport_not_mono ((S_exact.fourTermBoundaryTransport_mono_iff T).2 h)

/-- The second mapped interior row remains exact. -/
theorem second_mapped_row_exact : ((S_exact.sc' 1 2 3).map T).Exact :=
  (S_exact.fourTermBoundaryTransport_epi_iff T).1 boundaryTransport_epi

end FourTermTensorBoundaryLoss
