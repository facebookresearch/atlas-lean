/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.RingTheory.UpperTriangularIdealNativeLowDegreeVanishing
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Original upper-triangular F3 low-degree vanishing coexists with nonflat coefficients

The actual strict-upper ideal is nonzero and killed by integer three. Its
epsilon tensor is nonzero by the native tensor unitor, while tensoring the
original injective integer-three map kills it. The earlier original central
operator still gives native H0 and H1 vanishing, with no flatness hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.UpperTriangularIdealDifference

open scoped TensorProduct

/-- **The original upper-triangular ring is concretely noncommutative.**
Use the native \(UT_2(\mathbb Z/3)\), original \(D=\operatorname{diag}(1,2)\),
and original \(\varepsilon=E_{12}\). Then
\[D\varepsilon\ne\varepsilon D,\]
since the original \((0,1)\) entries are one and two.

Source: derived here.
-/
theorem upperTriangular_original_noncommutative :
    diagonalUnit.val * upperEpsilon.val ≠ upperEpsilon.val * diagonalUnit.val := by
  intro h
  have h01 := congrArg (fun M : UT => M.val 0 1) h
  have hleft : (diagonalUnit.val * upperEpsilon.val).val 0 1 = (1 : ZMod 3) := by decide
  have hright : (upperEpsilon.val * diagonalUnit.val).val 0 1 = (2 : ZMod 3) := by decide
  rw [hleft, hright] at h01
  exact (by decide : (1 : ZMod 3) ≠ 2) h01

/-- **The actual original ideal coefficient is killed by integer three.**
Use \(UT_2(\mathbb Z/3)\), its original strict-upper ideal \(I\), and
\(\varepsilon=E_{12}\in I\). Then
\[3\varepsilon=0\quad\text{in }I.\]
The calculation is in the original matrix coordinates, with integer scalar coefficients.

Source: derived here.
-/
theorem upperEpsilon_three_zsmul : (3 : ℤ) • upperEpsilon = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change (3 : ℤ) • (Matrix.stdBasisMatrix 0 1 (1 : ZMod 3) i j) = 0
  rw [zsmul_eq_mul]
  norm_num

/-- **The original epsilon tensor is nonzero by the actual native right unitor.**
Use the original integral module \(I\) and nonzero \(\varepsilon=E_{12}\).
In the original tensor product,
\[\varepsilon\otimes1\ne0\quad\text{in }I\otimes_{\mathbb Z}\mathbb Z.\]
The existing native right unitor sends this tensor to the original epsilon coefficient.

Source: derived here.
-/
theorem upperEpsilon_tensor_one_nonzero :
    upperEpsilon ⊗ₜ[ℤ] (1 : ℤ) ≠ 0 := by
  intro h
  have hu := congrArg (TensorProduct.rid ℤ strictUpperIdeal) h
  apply upperEpsilon_nonzero
  simpa only [TensorProduct.rid_tmul, one_smul, map_zero] using hu

/-- **Tensoring the actual integer-three map kills the original nonzero epsilon tensor.**
Use \(I,\varepsilon\) above and the original integer map \([3]:\mathbb Z\to\mathbb Z\).
Then
\[(1_I\otimes[3])(\varepsilon\otimes1)=0.\]
The value follows from the original coefficient \(3\varepsilon=0\), not a tensor-exactness premise.

Source: derived here.
-/
theorem integerThree_upperEpsilon_tensor_zero :
    (((3 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor strictUpperIdeal)
      (upperEpsilon ⊗ₜ[ℤ] (1 : ℤ)) = 0 := by
  change upperEpsilon ⊗ₜ[ℤ] (3 : ℤ) = 0
  rw [show (3 : ℤ) = (3 : ℤ) • (1 : ℤ) from rfl,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul, upperEpsilon_three_zsmul,
    TensorProduct.zero_tmul]

/-- **The original integer-three map is injective before tensoring.**
For the actual original integer endomorphism \([3]\),
\[3x=3y\implies x=y\quad(x,y\in\mathbb Z).\]
The statement concerns the original integer domain before the nonflat tensor operation.

Source: derived here.
-/
theorem integerThree_original_injective :
    Function.Injective ((3 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := by
  intro x y h
  change (3 : ℤ) * x = 3 * y at h
  exact mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) h

/-- **The actual original tensor operation loses integer-three monicity.**
Use \(I,\varepsilon\) above. The original integer map \([3]\) is injective,
but its actual tensor map on \(I\) satisfies
\[1_I\otimes[3]\quad\text{is not injective}.\]
The nonzero original tensor \(\varepsilon\otimes1\) maps to zero.

Source: derived here.
-/
theorem integerThree_original_ideal_tensor_not_injective :
    ¬ Function.Injective
      (((3 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor strictUpperIdeal) := by
  intro hinj
  have h := hinj (integerThree_upperEpsilon_tensor_zero.trans (map_zero _).symm)
  exact upperEpsilon_tensor_one_nonzero h

end MathlibExtTest.UpperTriangularIdealDifference
