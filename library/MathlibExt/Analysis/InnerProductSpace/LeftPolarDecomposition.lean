/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Positive
import MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar

/-! # Left polar decomposition of a complex linear operator -/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace LeftPolar

/-- **Left polar decomposition on a complex Euclidean space.** Every linear endomorphism $Z$
of a finite-dimensional complex inner product space $H$ is a composition $Z=PW$, where $P$
is positive semidefinite and $W$ is unitary: $W^*W=WW^*=I_H$. Here $*$ denotes the adjoint,
$I_H$ is the identity and $W$ acts first. This includes singular $Z$ and the zero-dimensional
space.

Source: ATLAS, `Matrix.exists_unitaryGroup_posSemidef` in
`MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar` (square matrices, with the unitary
factor on the left) (not read; unverified).

Source: [J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018
(author's copy of 21 March 2019), Chapter 1, equation (1.158), p. 30][watrous2018theory]
(not read; unverified). -/
lemma decomposition {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (Z : H →ₗ[ℂ] H) :
    ∃ P W : H →ₗ[ℂ] H, P.IsPositive ∧ LinearMap.adjoint W * W = 1 ∧
      W * LinearMap.adjoint W = 1 ∧ Z = P * W := by
  let b := stdOrthonormalBasis ℂ H
  let e := LinearMap.toMatrixOrthonormal b
  obtain ⟨U, A, hA, -, hZ⟩ := Matrix.exists_unitaryGroup_posSemidef (e Z)ᴴ
  have hleft : e Z = A * star U.val := by
    rw [← conjTranspose_conjTranspose (e Z), hZ, conjTranspose_mul, hA.isHermitian.eq]
    rfl
  have hW := Unitary.map_mem e.symm (Unitary.star_mem U.property)
  refine ⟨e.symm A, e.symm (star U.val), ?_, hW.1, hW.2, ?_⟩
  · apply (LinearMap.posSemidef_toMatrix_iff b).mp
    change (e (e.symm A)).PosSemidef
    rwa [e.apply_symm_apply]
  · rw [← map_mul, ← hleft, e.symm_apply_apply]

end LeftPolar
