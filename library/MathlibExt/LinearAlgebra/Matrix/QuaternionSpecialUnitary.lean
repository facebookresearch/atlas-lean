/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Algebra.Star.StarAlgHom
public import MathlibExt.LinearAlgebra.Matrix.SpecialUnitaryFinTwo

/-!
# Unit quaternions as special unitary matrices of size two

The Pauli representation sends the Hamilton units $i,j,k$ to $-i$ times the three Pauli matrices
in that order. Its determinant on an arbitrary quaternion is the squared quaternion norm.
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Quaternion

/-- **Complex matrix representation of the Hamilton quaternions.** The unital real algebra map
sends $a+bi+cj+dk$ to the matrix with rows $(a-di,-c-bi)$ and $(c-bi,a+di)$. Quaternion
conjugation maps to conjugate transpose.

Source: P. Woit, *Quantum Theory, Groups and Representations: An Introduction*, revised online
version (20 October 2025), §6.2.4, p. 71
(https://www.math.columbia.edu/~woit/QM/qmbook.pdf#page=88), for the matrix representation in
these coordinates.

Source: K. Conrad, *Quaternion Algebras*, §2, (2.6), p. 5
(https://kconrad.math.uconn.edu/blurbs/ringtheory/quaternionalg.pdf#page=5), for the conjugate
transpose law in a different choice of coordinates. Its expression in the Pauli coordinates
above is derived here. -/
noncomputable def pauliMatrix : ℍ →⋆ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun q := !![(⟨q.re, -q.imK⟩ : ℂ), ⟨-q.imJ, -q.imI⟩; ⟨q.imJ, -q.imI⟩, ⟨q.re, q.imK⟩]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp
  map_add' p q := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [add_comm]
  map_mul' p q := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring
  commutes' r := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]
  map_star' q := by ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp

/-- **Determinant of the complex matrix of a quaternion.** The determinant of the Pauli matrix
of $q$ is the nonnegative real number $|q|^2$, viewed as a complex number.

Source: P. Woit, *Quantum Theory, Groups and Representations: An Introduction*, revised online
version (20 October 2025), §6.2.4, p. 71
(https://www.math.columbia.edu/~woit/QM/qmbook.pdf#page=88), for the determinant formula. -/
theorem det_pauliMatrix (q : ℍ) : (pauliMatrix q).det = ↑(normSq q) := by
  rw [Matrix.det_fin_two]
  apply Complex.ext <;>
    simp [pauliMatrix, normSq_def', pow_two, Complex.mul_re, Complex.mul_im] <;> ring

/-- **Unit quaternions and the special unitary group of degree two.** Restricting the Pauli
matrix representation to unit quaternions gives a group isomorphism from $\mathrm{Sp}(1)$ to
$\mathrm{SU}(2)$. Its inverse recovers all four real coordinates from the first row.

Source: P. Woit, *Quantum Theory, Groups and Representations: An Introduction*, revised online
version (20 October 2025), §6.2.4, pp. 70–71
(https://www.math.columbia.edu/~woit/QM/qmbook.pdf#page=87), for the unit-quaternion group
identification in this Pauli basis. The inverse formula recovering the coordinates from the
first row is derived here. -/
noncomputable def unitaryEquivSpecialUnitaryFinTwo :
    unitary ℍ ≃* Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hunit (q : ℍ) : q ∈ unitary ℍ ↔ normSq q = 1 := by
    rw [Unitary.mem_iff, star_mul_self, self_mul_star, and_self, ← Quaternion.coe_one, coe_inj]
  let f : unitary ℍ →* Matrix.specialUnitaryGroup (Fin 2) ℂ := {
    toFun u := ⟨pauliMatrix u.val, by
      apply Matrix.mem_specialUnitaryGroup_iff.mpr
      refine ⟨?_, ?_⟩
      · exact ⟨by rw [← map_star, ← map_mul, u.property.1, map_one],
          by rw [← map_star, ← map_mul, u.property.2, map_one]⟩
      · rw [det_pauliMatrix, (hunit u.val).mp u.property, Complex.ofReal_one]⟩
    map_one' := Subtype.ext (map_one pauliMatrix)
    map_mul' u v := Subtype.ext (map_mul pauliMatrix u.val v.val) }
  apply MulEquiv.ofBijective f
  constructor
  · intro u v h
    exact Subtype.ext (pauliMatrix.toAlgHom.injective (congrArg Subtype.val h))
  · intro M
    obtain ⟨α, β, hM, hnorm⟩ := Matrix.mem_specialUnitaryGroup_fin_two_iff.mp M.property
    let q : ℍ := ⟨α.re, -β.im, -β.re, -α.im⟩
    have hq : q ∈ unitary ℍ := (hunit q).mpr (by
      simpa [q, normSq_def', Complex.normSq_apply, pow_two, add_assoc, add_comm, add_left_comm]
        using hnorm)
    refine ⟨⟨q, hq⟩, Subtype.ext ?_⟩
    change pauliMatrix q = M.val
    rw [hM]
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [pauliMatrix, q]

end Quaternion
