/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorDual
public import Mathlib.Data.ZMod.Basic

/-!
# The diagonal obstruction in characteristic two

Over `ZMod 2`, a nonzero diagonal basis tensor is annihilated by identity
plus flip but lies outside the signed exterior image. Distinct basis
wedges still give nonzero signed tensors, now equal to their symmetric
off-diagonal sums. Wedge multiplication kills those image tensors,
showing that doubling cannot be cancelled in characteristic two.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uM uI

namespace MathlibExtTest.TwoTensorCharacteristicTwo

open exteriorPower
open scoped TensorProduct

variable {M : Type uM} [AddCommGroup M] [Module (ZMod 2) M]
  {I : Type uI} (b : Module.Basis I (ZMod 2) M)

/-- A diagonal basis tensor has diagonal coordinate one in characteristic two.

\(C_{ii}(b_i\otimes b_i)=1\).

Source: derived here. -/
theorem diagonal_coordinate (i : I) :
    (b.tensorProduct b).repr (b i ⊗ₜ[ZMod 2] b i) (i, i) = 1 := by
  classical
  simp

/-- The characteristic-two diagonal basis tensor is nonzero.

\(b_i\otimes b_i\ne0\).

Source: derived here. -/
theorem diagonal_ne_zero (i : I) : b i ⊗ₜ[ZMod 2] b i ≠ 0 := by
  intro h
  have hc := congrArg (fun t => (b.tensorProduct b).repr t (i, i)) h
  rw [diagonal_coordinate b i, map_zero, Finsupp.zero_apply] at hc
  exact one_ne_zero hc

/-- Identity plus flip annihilates the nonzero diagonal tensor in characteristic two.

\(b_i\otimes b_i\in\ker(1+\tau)\).

Source: derived here. -/
theorem diagonal_mem_ker_add_flip (i : I) :
    b i ⊗ₜ[ZMod 2] b i ∈
      LinearMap.ker (LinearMap.id + (TensorProduct.comm (ZMod 2) M M).toLinearMap) := by
  change b i ⊗ₜ[ZMod 2] b i +
    TensorProduct.comm (ZMod 2) M M (b i ⊗ₜ[ZMod 2] b i) = 0
  rw [TensorProduct.comm_tmul]
  exact ZModModule.add_self _

/-- The same diagonal tensor lies outside the signed exterior image.

\(b_i\otimes b_i\notin\operatorname{im}\delta\).

Source: derived here. -/
theorem diagonal_not_mem_signed_image (i : I) :
    b i ⊗ₜ[ZMod 2] b i ∉ LinearMap.range (twoTensorUnshuffle (ZMod 2) M) := by
  intro h
  have hd := dual_diagonal_eq_zero_of_mem_range_twoTensorUnshuffle (ZMod 2) h (b.coord i)
  have hr : ((TensorProduct.lid (ZMod 2) (ZMod 2)).toLinearMap.comp
      (TensorProduct.map (b.coord i) (b.coord i))) (b i ⊗ₜ[ZMod 2] b i) = 1 := by
    classical
    simp
  rw [hr] at hd
  exact one_ne_zero hd

include b in
/-- Skew symmetry alone does not characterize the characteristic-two signed image.

\(\operatorname{im}\delta\ne\ker(1+\tau)\).

Source: derived here. -/
theorem signed_image_ne_ker_add_flip (i : I) :
    LinearMap.range (twoTensorUnshuffle (ZMod 2) M) ≠
      LinearMap.ker (LinearMap.id + (TensorProduct.comm (ZMod 2) M M).toLinearMap) := by
  intro h
  apply diagonal_not_mem_signed_image b i
  rw [h]
  exact diagonal_mem_ker_add_flip b i

/-- The repeated coordinate form detects the missing diagonal condition.

\(E_{b_i^*,b_i^*}(b_i\otimes b_i)=1\).

Source: derived here. -/
theorem diagonal_quadratic_readout (i : I) :
    ((TensorProduct.lid (ZMod 2) (ZMod 2)).toLinearMap.comp
      (TensorProduct.map (b.coord i) (b.coord i))) (b i ⊗ₜ[ZMod 2] b i) = 1 := by
  classical
  simp

/-- Distinct characteristic-two basis wedges have ordered signed coefficient one.

\(C_{ij}(\delta(b_i\wedge b_j))=1\quad(i\ne j)\).

Source: derived here. -/
theorem signed_coordinate_one (i j : I) (hij : i ≠ j) :
    (b.tensorProduct b).repr
      (twoTensorUnshuffle (ZMod 2) M (ιMulti (ZMod 2) 2 ![b i, b j])) (i, j) = 1 := by
  classical
  rw [twoTensorUnshuffle_coordinate_ιMulti]
  simp [hij, hij.symm]

/-- The signed off-diagonal characteristic-two tensor is nonzero.

\(\delta(b_i\wedge b_j)\ne0\quad(i\ne j)\).

Source: derived here. -/
theorem signed_ne_zero (i j : I) (hij : i ≠ j) :
    twoTensorUnshuffle (ZMod 2) M (ιMulti (ZMod 2) 2 ![b i, b j]) ≠ 0 := by
  intro h
  have hc := congrArg (fun t => (b.tensorProduct b).repr t (i, j)) h
  rw [signed_coordinate_one b i j hij, map_zero, Finsupp.zero_apply] at hc
  exact one_ne_zero hc

/-- The characteristic-two signed tensor equals its symmetric off-diagonal sum.

\(\delta(b_i\wedge b_j)=b_i\otimes b_j+b_j\otimes b_i\).

Source: derived here. -/
theorem signed_eq_symmetric (i j : I) :
    twoTensorUnshuffle (ZMod 2) M (ιMulti (ZMod 2) 2 ![b i, b j]) =
      b i ⊗ₜ[ZMod 2] b j + b j ⊗ₜ[ZMod 2] b i := by
  rw [twoTensorUnshuffle_ιMulti, ZModModule.sub_eq_add]

/-- The symmetric off-diagonal tensor belongs to the signed image in characteristic two.

\(b_i\otimes b_j+b_j\otimes b_i\in\operatorname{im}\delta\).

Source: derived here. -/
theorem symmetric_mem_signed_image (i j : I) :
    b i ⊗ₜ[ZMod 2] b j + b j ⊗ₜ[ZMod 2] b i ∈
      LinearMap.range (twoTensorUnshuffle (ZMod 2) M) := by
  exact ⟨ιMulti (ZMod 2) 2 ![b i, b j], signed_eq_symmetric b i j⟩

/-- Wedge multiplication annihilates every signed-image tensor in characteristic two.

\(\mu\delta=0\quad(R=\mathbf F_2)\).

Source: derived here. -/
theorem wedge_after_signed_eq_zero (a : ⋀[ZMod 2]^2 M) :
    twoTensorWedge (ZMod 2) M (twoTensorUnshuffle (ZMod 2) M a) = 0 := by
  have h := LinearMap.congr_fun (twoTensorWedge_comp_unshuffle (ZMod 2) M) a
  change twoTensorWedge (ZMod 2) M (twoTensorUnshuffle (ZMod 2) M a) =
    (2 : ZMod 2) • a at h
  rw [ZMod.natCast_self, zero_smul] at h
  exact h

include b in
/-- Wedge multiplication is not injective when the characteristic-two basis has two vectors.

\(i\ne j\Longrightarrow\neg\operatorname{Injective}(\mu)\).

Source: derived here. -/
theorem wedge_not_injective (i j : I) (hij : i ≠ j) :
    ¬ Function.Injective (twoTensorWedge (ZMod 2) M) := by
  intro h
  apply signed_ne_zero b i j hij
  apply h
  rw [wedge_after_signed_eq_zero, map_zero]

end MathlibExtTest.TwoTensorCharacteristicTwo
