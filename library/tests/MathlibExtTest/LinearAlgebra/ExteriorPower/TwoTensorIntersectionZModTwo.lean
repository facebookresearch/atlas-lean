/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorCoefficientKernel
public import MathlibExtTest.LinearAlgebra.ExteriorPower.TwoTensorIntegral
public import Mathlib.Data.ZMod.Basic
public import Lean.Elab.Tactic.Omega

/-!
# A nonflat coefficient change enlarges a signed-image intersection

For an integer module with a basis, the signed image and diagonal span
have zero intersection. Tensoring with `ZMod 2` gives a nonzero signed
basis class lying in both extended submodules. A tensor-coordinate
readout proves the class nonzero. Thus extension of scalars does not
preserve this intersection, although the signed inclusion has a split
left inverse before and after scalar extension.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uM uI

namespace MathlibExtTest.TwoTensorIntersectionZModTwo

open exteriorPower
open scoped TensorProduct

variable {M : Type uM} [AddCommGroup M] [Module ℤ M]
  {I : Type uI} (b : Module.Basis I ℤ M)

include b in
private theorem two_smul_exterior_injective :
    Function.Injective fun a : ⋀[ℤ]^2 M => (2 : ℤ) • a := by
  classical
  letI : LinearOrder I := linearOrderOfSTO WellOrderingRel
  intro a c h
  apply twoTensorUnshuffle_injective ℤ b
  apply (b.tensorProduct b).ext_elem
  rintro ⟨i, j⟩
  have he := congrArg (twoTensorUnshuffle ℤ M) h
  rw [map_smul, map_smul] at he
  have hc := congrArg (fun t => (b.tensorProduct b).repr t (i, j)) he
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at hc
  omega

include b in
/-- The integer signed image and diagonal span have zero intersection for a based module.

\(\operatorname{im}\delta_M\cap D_M=0\quad(R=\mathbb Z)\).

Source: derived here. -/
theorem original_intersection_eq_bot :
    LinearMap.range (twoTensorUnshuffle ℤ M) ⊓ twoTensorDiagonalSpan ℤ M = ⊥ := by
  exact range_unshuffle_inf_diagonal_eq_bot_of_two_injective ℤ M
    (two_smul_exterior_injective b)

include b in
/-- Scalar extension of the original zero intersection remains zero.

\(\mathbf F_2\otimes(\operatorname{im}\delta_M\cap D_M)=0\).

Source: derived here. -/
theorem original_intersection_baseChange_eq_bot :
    (LinearMap.range (twoTensorUnshuffle ℤ M) ⊓ twoTensorDiagonalSpan ℤ M).baseChange
      (ZMod 2) = ⊥ := by
  rw [original_intersection_eq_bot b, Submodule.baseChange_bot]

/-- The coefficient signed point is the native pure tensor of the integral signed basis wedge.

\(t_{ij}=1\otimes\delta(b_i\wedge b_j)\).

Source: derived here. -/
def coefficientSigned (i j : I) : (ZMod 2) ⊗[ℤ] (M ⊗[ℤ] M) :=
  (1 : ZMod 2) ⊗ₜ[ℤ] twoTensorUnshuffle ℤ M (ιMulti ℤ 2 ![b i, b j])

/-- A coefficient tensor is read through its native integral tensor coordinate and right unitor.

\(E_{ij}(s\otimes t)=C_{ij}(t)\,s\).

Source: derived here. -/
def coefficientReadout (i j : I) :
    (ZMod 2) ⊗[ℤ] (M ⊗[ℤ] M) →ₗ[ℤ] ZMod 2 :=
  (TensorProduct.rid ℤ (ZMod 2)).toLinearMap.comp
    (TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2)
      ((b.tensorProduct b).coord (i, j)))

/-- The coefficient readout detects the signed basis point by one.

\(E_{ij}(t_{ij})=1\quad(i\ne j)\).

Source: derived here. -/
theorem coefficientReadout_signed (i j : I) (hij : i ≠ j) :
    coefficientReadout b i j (coefficientSigned b i j) = 1 := by
  simp only [coefficientReadout, coefficientSigned, LinearMap.comp_apply,
    TensorProduct.map_tmul, TensorProduct.rid_tmul, LinearMap.id_apply,
    Module.Basis.coord_apply, TwoTensorIntegral.signed_coordinate_one b i j hij,
    one_smul]

/-- The scalar-extension signed point is nonzero for distinct basis indices.

\(t_{ij}\ne0\quad(i\ne j)\).

Source: derived here. -/
theorem coefficientSigned_ne_zero (i j : I) (hij : i ≠ j) :
    coefficientSigned b i j ≠ 0 := by
  intro h
  have hc := congrArg (coefficientReadout b i j) h
  rw [coefficientReadout_signed b i j hij, map_zero] at hc
  exact one_ne_zero hc

/-- The signed coefficient point belongs to the extended signed-image submodule.

\(t_{ij}\in\mathbf F_2\otimes\operatorname{im}\delta_M\).

Source: derived here. -/
theorem coefficientSigned_mem_signed_baseChange (i j : I) :
    coefficientSigned b i j ∈
      (LinearMap.range (twoTensorUnshuffle ℤ M)).baseChange (ZMod 2) := by
  exact Submodule.tmul_mem_baseChange_of_mem (1 : ZMod 2)
    (show twoTensorUnshuffle ℤ M (ιMulti ℤ 2 ![b i, b j]) ∈
      LinearMap.range (twoTensorUnshuffle ℤ M) from ⟨_, rfl⟩)

/-- The same signed coefficient point belongs to the extended diagonal span.

\(t_{ij}\in\mathbf F_2\otimes D_M\).

Source: derived here. -/
theorem coefficientSigned_mem_diagonal_baseChange (i j : I) :
    coefficientSigned b i j ∈ (twoTensorDiagonalSpan ℤ M).baseChange (ZMod 2) := by
  exact baseChange_range_unshuffle_le_diagonal ℤ (ZMod 2) M
    (ZMod.natCast_self 2) (coefficientSigned_mem_signed_baseChange b i j)

/-- The nonzero signed coefficient point belongs to both extended submodules.

\(t_{ij}\in(\mathbf F_2\otimes\operatorname{im}\delta_M)
\cap(\mathbf F_2\otimes D_M)\).

Source: derived here. -/
theorem coefficientSigned_mem_intersection (i j : I) :
    coefficientSigned b i j ∈
      (LinearMap.range (twoTensorUnshuffle ℤ M)).baseChange (ZMod 2) ⊓
        (twoTensorDiagonalSpan ℤ M).baseChange (ZMod 2) :=
  ⟨coefficientSigned_mem_signed_baseChange b i j,
    coefficientSigned_mem_diagonal_baseChange b i j⟩

/-- Extended wedge multiplication kills the nonzero signed coefficient point.

\((\mathbf F_2\otimes\mu_M)(t_{ij})=0\).

Source: derived here. -/
theorem coefficientWedge_kills_signed (i j : I) :
    (twoTensorWedge ℤ M).baseChange (ZMod 2) (coefficientSigned b i j) = 0 := by
  have h := coefficientSigned_mem_diagonal_baseChange b i j
  rw [← ker_twoTensorWedge_baseChange ℤ (ZMod 2) M] at h
  exact h

include b in
/-- The intersection after scalar extension is nonzero when the basis has two distinct indices.

\((\mathbf F_2\otimes\operatorname{im}\delta_M)
\cap(\mathbf F_2\otimes D_M)\ne0\quad(i\ne j)\).

Source: derived here. -/
theorem extended_intersection_ne_bot (i j : I) (hij : i ≠ j) :
    (LinearMap.range (twoTensorUnshuffle ℤ M)).baseChange (ZMod 2) ⊓
      (twoTensorDiagonalSpan ℤ M).baseChange (ZMod 2) ≠ ⊥ := by
  intro h
  have hm := coefficientSigned_mem_intersection b i j
  rw [h] at hm
  exact coefficientSigned_ne_zero b i j hij (by simpa only [Submodule.mem_bot] using hm)

include b in
/-- Tensoring by `ZMod 2` does not preserve the signed-image/diagonal intersection.

\(\mathbf F_2\otimes(\operatorname{im}\delta_M\cap D_M)
\ne(\mathbf F_2\otimes\operatorname{im}\delta_M)\cap(\mathbf F_2\otimes D_M)\).

Source: derived here. -/
theorem baseChange_does_not_preserve_intersection (i j : I) (hij : i ≠ j) :
    (LinearMap.range (twoTensorUnshuffle ℤ M) ⊓ twoTensorDiagonalSpan ℤ M).baseChange
        (ZMod 2) ≠
      (LinearMap.range (twoTensorUnshuffle ℤ M)).baseChange (ZMod 2) ⊓
        (twoTensorDiagonalSpan ℤ M).baseChange (ZMod 2) := by
  rw [original_intersection_baseChange_eq_bot b]
  exact (extended_intersection_ne_bot b i j hij).symm

end MathlibExtTest.TwoTensorIntersectionZModTwo
