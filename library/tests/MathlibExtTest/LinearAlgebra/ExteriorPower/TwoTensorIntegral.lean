/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorDual
public import Mathlib.Tactic.NormNum

/-!
# Integral coefficients detect the degree-two sign

For two distinct vectors in an integer basis, signed unshuffle has
ordered coefficient one and reversed coefficient minus one. The signed
tensor is nonzero, and its difference from the symmetric sum has reversed
coefficient minus two. Thus the minus sign is detected over the integers.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uM uI

namespace MathlibExtTest.TwoTensorIntegral

open exteriorPower
open scoped TensorProduct

variable {M : Type uM} [AddCommGroup M] [Module ℤ M]
  {I : Type uI} (b : Module.Basis I ℤ M)
  (i j : I) (hij : i ≠ j)

include hij in
/-- The ordered tensor coefficient of a distinct integral basis wedge is one.

\(C_{ij}(\delta(b_i\wedge b_j))=1\).

Source: derived here. -/
theorem signed_coordinate_one :
    (b.tensorProduct b).repr
      (twoTensorUnshuffle ℤ M (ιMulti ℤ 2 ![b i, b j])) (i, j) = 1 := by
  classical
  rw [twoTensorUnshuffle_coordinate_ιMulti]
  simp [hij, hij.symm]

include hij in
/-- The reversed tensor coefficient of the same integral wedge is minus one.

\(C_{ji}(\delta(b_i\wedge b_j))=-1\).

Source: derived here. -/
theorem signed_reverse_minus_one :
    (b.tensorProduct b).repr
      (twoTensorUnshuffle ℤ M (ιMulti ℤ 2 ![b i, b j])) (j, i) = -1 := by
  classical
  rw [twoTensorUnshuffle_coordinate_ιMulti]
  simp [hij, hij.symm]

include hij in
/-- The signed integral tensor of two distinct basis vectors is nonzero.

\(\delta(b_i\wedge b_j)\ne0\).

Source: derived here. -/
theorem signed_ne_zero : twoTensorUnshuffle ℤ M (ιMulti ℤ 2 ![b i, b j]) ≠ 0 := by
  intro h
  have hc := congrArg (fun t => (b.tensorProduct b).repr t (i, j)) h
  rw [signed_coordinate_one b i j hij, map_zero, Finsupp.zero_apply] at hc
  exact one_ne_zero hc

include hij in
/-- The distinct integral basis wedge itself is nonzero.

\(b_i\wedge b_j\ne0\).

Source: derived here. -/
theorem wedge_ne_zero : ιMulti ℤ 2 ![b i, b j] ≠ 0 := by
  intro h
  apply signed_ne_zero b i j hij
  rw [h, map_zero]

include hij in
/-- The reversed coefficient detects the difference from the symmetric tensor.

\(C_{ji}(\delta(b_i\wedge b_j)-(b_i\otimes b_j+b_j\otimes b_i))=-2\).

Source: derived here. -/
theorem signed_minus_symmetric_reverse :
    (b.tensorProduct b).repr
      (twoTensorUnshuffle ℤ M (ιMulti ℤ 2 ![b i, b j]) -
        (b i ⊗ₜ[ℤ] b j + b j ⊗ₜ[ℤ] b i)) (j, i) = -2 := by
  classical
  simp only [map_sub, Finsupp.sub_apply, map_add, Finsupp.add_apply]
  rw [signed_reverse_minus_one b i j hij]
  norm_num [Module.Basis.tensorProduct_repr_tmul_apply, hij, hij.symm]

include hij in
/-- The signed integral tensor differs nontrivially from the symmetric sum.

\(\delta(b_i\wedge b_j)-(b_i\otimes b_j+b_j\otimes b_i)\ne0\).

Source: derived here. -/
theorem signed_minus_symmetric_ne_zero :
    twoTensorUnshuffle ℤ M (ιMulti ℤ 2 ![b i, b j]) -
      (b i ⊗ₜ[ℤ] b j + b j ⊗ₜ[ℤ] b i) ≠ 0 := by
  intro h
  have hc := congrArg (fun t => (b.tensorProduct b).repr t (j, i)) h
  rw [signed_minus_symmetric_reverse b i j hij, map_zero, Finsupp.zero_apply] at hc
  norm_num at hc

include hij in
/-- Replacing the minus sign by a plus sign changes the integral tensor.

\(\delta(b_i\wedge b_j)\ne b_i\otimes b_j+b_j\otimes b_i\).

Source: derived here. -/
theorem signed_ne_symmetric :
    twoTensorUnshuffle ℤ M (ιMulti ℤ 2 ![b i, b j]) ≠
      b i ⊗ₜ[ℤ] b j + b j ⊗ₜ[ℤ] b i := by
  intro h
  apply signed_minus_symmetric_ne_zero b i j hij
  rw [h, sub_self]

include hij in
/-- Doubling the integral exterior generator still has a nonzero signed tensor coefficient.

\(C_{ij}(\delta(2(b_i\wedge b_j)))=2\).

Source: derived here. -/
theorem doubled_signed_coordinate :
    (b.tensorProduct b).repr
      (twoTensorUnshuffle ℤ M ((2 : ℤ) • ιMulti ℤ 2 ![b i, b j])) (i, j) = 2 := by
  rw [map_smul, map_smul, Finsupp.smul_apply, signed_coordinate_one b i j hij]
  simp only [smul_eq_mul, mul_one]

include hij in
/-- The reverse composite of wedge and unshuffle is nonzero on the integral generator.

\(\mu(\delta(b_i\wedge b_j))\ne0\).

Source: derived here. -/
theorem wedge_after_signed_ne_zero :
    twoTensorWedge ℤ M (twoTensorUnshuffle ℤ M (ιMulti ℤ 2 ![b i, b j])) ≠ 0 := by
  have hmul := LinearMap.congr_fun (twoTensorWedge_comp_unshuffle ℤ M)
    (ιMulti ℤ 2 ![b i, b j])
  change twoTensorWedge ℤ M (twoTensorUnshuffle ℤ M (ιMulti ℤ 2 ![b i, b j])) =
    (2 : ℤ) • ιMulti ℤ 2 ![b i, b j] at hmul
  rw [hmul]
  intro h
  have hc := congrArg (fun a => (b.tensorProduct b).repr (twoTensorUnshuffle ℤ M a)
    (i, j)) h
  rw [doubled_signed_coordinate b i j hij, map_zero, map_zero,
    Finsupp.zero_apply] at hc
  norm_num at hc

end MathlibExtTest.TwoTensorIntegral
