/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CategoricalFourTermBoundaryLiftFibers
public import MathlibExtTest.Algebra.Homology.TensorEightFourNativeChart
public import MathlibExtTest.Algebra.Category.ModuleCat.ModFourModTwoComparisonConnecting

/-!
# A nonprojective Hom-lift obstruction for a tensor boundary

The exact row `ZMod 2 → ZMod 8 → ZMod 8 → ZMod 2` has maps four, two and reduction.
Tensoring with modulo four kills the first arrow while retaining multiplication by two.
Every map from modulo two into the mapped middle module is killed by this middle arrow,
so a retained order-two kernel class can detect failure of Hom lifting.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

namespace TensorEightFourNonprojectiveBoundary

abbrev M₂ := ModuleCat.of ℤ (ZMod 2)
abbrev M₈ := ModuleCat.of ℤ (ZMod 8)

/-- The order-two subgroup of modulo eight is the image of multiplication by four. -/
def inclusionAdd : ZMod 2 →+ ZMod 8 where
  toFun x := (4 : ZMod 8) * x.val
  map_zero' := rfl
  map_add' x y := by fin_cases x <;> fin_cases y <;> decide

/-- The first arrow is the induced integer-linear order-two inclusion. -/
def u : M₂ ⟶ M₈ := ModuleCat.ofHom inclusionAdd.toIntLinearMap

/-- The original middle arrow is multiplication by two. -/
def d : M₈ ⟶ M₈ := (2 : ℤ) • 𝟙 M₈

/-- The last arrow is canonical reduction modulo two. -/
def q : M₈ ⟶ M₂ := ModuleCat.ofHom
  (ZMod.castHom (show 2 ∣ 8 by decide) (ZMod 2)).toAddMonoidHom.toIntLinearMap

/-- The first adjacent composite is zero by the order-eight calculation. -/
theorem u_d_zero : u ≫ d = 0 := by
  apply ModuleCat.hom_ext
  ext x
  fin_cases x <;> decide

/-- The second adjacent composite is zero by reduction modulo two. -/
theorem d_q_zero : d ≫ q = 0 := by
  apply ModuleCat.hom_ext
  ext x
  fin_cases x <;> decide

/-- The first interior row is exactly the order-two kernel of multiplication by two. -/
theorem u_d_exact : (ShortComplex.mk u d u_d_zero).Exact :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 (by decide)

/-- The second interior row is exactly the even residues killed by reduction. -/
theorem d_q_exact : (ShortComplex.mk d q d_q_zero).Exact :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 (by decide)

/-- The original four-term sequence retains both adjacent exact rows. -/
def S : ComposableArrows (ModuleCat ℤ) 3 := .mk₃ u d q

/-- The complete original sequence is exact at both interior terms. -/
theorem S_exact : S.Exact where
  toIsComplex := {
    zero := by
      intro i hi
      have h : i = 0 ∨ i = 1 := by omega
      rcases h with rfl | rfl
      · exact u_d_zero
      · exact d_q_zero }
  exact i hi := by
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · exact u_d_exact
    · exact d_q_exact

/-- The coefficient functor tensors the original row with modulo four. -/
abbrev T := ModuleCat.rightTensorFunctor (R := ℤ) (Q := ZMod 4)

/-- Tensoring the order-two inclusion kills its image of four. -/
theorem tensor_u_zero : T.map u = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  intro x y
  rw [ModuleCat.rightTensorFunctor_map_tmul]
  fin_cases x
  · simp [u, inclusionAdd]
  · change (4 : ZMod 8) ⊗ₜ[ℤ] y = 0
    have h : (4 : ZMod 8) = (4 : ℤ) • (1 : ZMod 8) := by decide
    have hy : (4 : ℤ) • y = 0 := by
      rw [← Int.cast_smul_eq_zsmul (ZMod 4) (4 : ℤ) y]
      norm_num
    rw [h, TensorProduct.smul_tmul, hy, TensorProduct.tmul_zero]

/-- The tensor middle arrow is still the canonical multiplication-by-two endomorphism. -/
theorem tensor_d_scalar : T.map d = (2 : ℤ) • 𝟙 (T.obj M₈) := by
  change T.map ((2 : ℤ) • 𝟙 M₈) = _
  rw [Functor.map_zsmul, Functor.map_id]

/-- Multiplication by two is zero on the identity of the modulo-two test object. -/
theorem two_id_test_zero : (2 : ℤ) • 𝟙 M₂ = 0 := by
  apply ModuleCat.hom_ext
  ext x
  fin_cases x <;> decide

/-- Every map from the test object into the tensor middle term is killed by its middle arrow. -/
theorem test_map_middle_zero (f : M₂ ⟶ T.obj M₈) : f ≫ T.map d = 0 := by
  rw [tensor_d_scalar, Preadditive.comp_zsmul, Category.comp_id]
  rw [← Category.id_comp f, ← Preadditive.zsmul_comp, two_id_test_zero, zero_comp]

/-- Reduction modulo two is epic by its explicit finite representatives. -/
instance q_epi : Epi q := (ModuleCat.epi_iff_surjective q).2 (by
  intro y
  refine ⟨(y.val : ZMod 8), ?_⟩
  fin_cases y <;> rfl)

/-- The original modulo-two inclusion gives a retained order-two tensor target. -/
def targetRaw : M₂ ⟶ T.obj M₈ :=
  ModFourModTwoComparisonConnecting.twoIntoFour ≫
    TensorEightFourNativeChart.tensorEightFourIso.inv

/-- Its unit value is the doubled elementary tensor in the native carrier chart. -/
theorem targetRaw_unit : targetRaw (1 : ZMod 2) =
    (1 : ZMod 8) ⊗ₜ[ℤ] (2 : ZMod 4) := by
  change TensorEightFourNativeChart.tensorEightFourEquiv.symm
    (ModFourModTwoComparisonConnecting.twoIntoFour (1 : ZMod 2)) = _
  rw [TensorEightFourNativeChart.tensorEightFourEquiv_symm_apply]
  rfl

/-- The retained target is killed by the actual last tensor map. -/
theorem targetRaw_q_zero : targetRaw ≫ T.map q = 0 := by
  apply ModuleCat.hom_ext
  ext x
  fin_cases x
  · simp only [ModuleCat.comp_apply, map_zero]
  · rw [ModuleCat.comp_apply, targetRaw_unit, ModuleCat.rightTensorFunctor_map_tmul]
    change (1 : ZMod 2) ⊗ₜ[ℤ] (2 : ZMod 4) = 0
    have h : (2 : ZMod 4) = (2 : ℤ) • (1 : ZMod 4) := by decide
    have hz : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
    rw [h, ← TensorProduct.smul_tmul, hz, TensorProduct.zero_tmul]

/-- The target is nonzero by its native doubled tensor coordinate. -/
theorem targetRaw_ne_zero : targetRaw ≠ 0 := by
  intro h
  have hu := congrArg (fun f : M₂ ⟶ T.obj M₈ => f (1 : ZMod 2)) h
  change targetRaw (1 : ZMod 2) = 0 at hu
  rw [targetRaw_unit] at hu
  exact TensorEightFourNativeChart.double_ne_zero hu

/-- The target therefore gives a genuine map into the chosen last tensor kernel. -/
def targetKernel : M₂ ⟶ kernel (T.map q) := kernel.lift (T.map q) targetRaw targetRaw_q_zero

/-- Its native kernel inclusion retains the original nonzero target map. -/
@[reassoc]
theorem targetKernel_ι : targetKernel ≫ kernel.ι (T.map q) = targetRaw := kernel.lift_ι _ _ _

/-- The actual tensor boundary is the generic comparison for the original exact row. -/
def boundary : cokernel (T.map u) ⟶ kernel (T.map q) := S_exact.fourTermBoundaryTransport T

/-- The first tensor quotient projection is invertible because the first tensor map is zero. -/
instance tensorFirstProjection_isIso : IsIso (cokernel.π (T.map u)) := by
  rw [tensor_u_zero]
  infer_instance

/-- The second tensor row stays exact by native right-tensor cokernel preservation. -/
theorem second_tensor_row_exact : ((S_exact.sc' 1 2 3).map T).Exact :=
  (S_exact.exact' 1 2 3).map_of_epi_of_preservesCokernel T inferInstance inferInstance

/-- The actual tensor boundary is epic by the retained second interior exactness. -/
instance boundary_epi : Epi boundary :=
  (S_exact.fourTermBoundaryTransport_epi_iff T).2 second_tensor_row_exact

/-- The actual target map has zero cokernel obstruction because the boundary is epic. -/
theorem targetKernel_obstruction_zero : targetKernel ≫ cokernel.π boundary = 0 := by
  rw [cokernel.π_of_epi, comp_zero]

/-- The modulo-two test object cannot lift the retained target through this epic boundary. -/
theorem targetKernel_no_lift : ¬∃ z : M₂ ⟶ cokernel (T.map u), z ≫ boundary = targetKernel := by
  rintro ⟨z, hz⟩
  let f := z ≫ inv (cokernel.π (T.map u))
  have hf : f ≫ T.map d = targetRaw := by
    change z ≫ S_exact.fourTermBoundaryTransport T = targetKernel at hz
    dsimp only [f]
    rw [← S_exact.fourTermBoundaryTransport_π_ι T]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    rw [← Category.assoc, hz, targetKernel_ι]
  have hzero := test_map_middle_zero f
  rw [hf] at hzero
  exact targetRaw_ne_zero hzero

/-- The epic boundary is not split, as its explicit test-object map does not lift. -/
theorem boundary_not_split :
    ¬∃ s : kernel (T.map q) ⟶ cokernel (T.map u), s ≫ boundary = 𝟙 _ := by
  rintro ⟨s, hs⟩
  apply targetKernel_no_lift
  refine ⟨targetKernel ≫ s, ?_⟩
  rw [Category.assoc, hs, Category.comp_id]

/-- This counterexample shows that the test object is not projective. -/
theorem testObject_not_projective : ¬Projective M₂ := by
  intro h
  letI : Projective M₂ := h
  apply targetKernel_no_lift
  exact (S_exact.projectiveBoundaryLift_exists_iff T M₂ targetKernel).2
    targetKernel_obstruction_zero

end TensorEightFourNonprojectiveBoundary
