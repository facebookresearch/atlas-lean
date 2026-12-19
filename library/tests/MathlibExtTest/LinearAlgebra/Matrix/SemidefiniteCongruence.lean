/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SemidefiniteCongruence
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.SemidefiniteCongruence

-- Two positive semidefinite matrices, possibly with a common kernel, are always SDC.
example {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ P : Matrix n n ℝ, IsUnit P ∧ (Pᵀ * A * P).IsDiag ∧ (Pᵀ * B * P).IsDiag := by
  apply (exists_congr_isDiag_iff_restricted_radical hA hB.isHermitian.isSymm).mpr
  apply le_antisymm
  · rintro x ⟨hx, ho⟩; refine ⟨hx, ?_⟩
    have h : B.toBilin' x x = 0 := ho x hx
    change B *ᵥ x = 0
    apply hB.dotProduct_mulVec_zero_iff.mp
    simpa only [star_trivial, Matrix.toBilin'_apply'] using h
  · rintro x ⟨hx, hz⟩; refine ⟨hx, fun y _ ↦ ?_⟩
    change B *ᵥ x = 0 at hz
    rw [Matrix.toBilin'_apply', hz, dotProduct_zero]

-- In dimension two the off-diagonal coupling must vanish exactly when the restriction to
-- ker A vanishes. Taking (b,c,d) = (0,1,0) gives the antidiagonal obstruction; d ≠ 0 works
-- regardless of c, without requiring the two matrices to commute.
example (b c d : ℝ) :
    let A := diagonal (![1, 0] : Fin 2 → ℝ)
    let B := !![b, c; c, d]
    (∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P ∧ (Pᵀ * A * P).IsDiag ∧ (Pᵀ * B * P).IsDiag) ↔
      d ≠ 0 ∨ c = 0 := by
  intro A B
  have hA : A.PosSemidef := PosSemidef.diagonal (by intro i; fin_cases i <;> norm_num)
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  let K := A.mulVecLin.ker
  have hk (x : Fin 2 → ℝ) : x ∈ K ↔ x 0 = 0 := by
    change A *ᵥ x = 0 ↔ _
    constructor
    · intro h; simpa [A, mulVec_diagonal] using congrFun h 0
    · intro h; funext i; fin_cases i <;> simp [A, mulVec_diagonal, h]
  have hBx (x : Fin 2 → ℝ) (hx : x ∈ K) : B *ᵥ x = ![c * x 1, d * x 1] := by
    funext i; fin_cases i <;> simp [B, mulVec, vecHead, vecTail, (hk x).mp hx]
  let u : Fin 2 → ℝ := ![0, 1]
  have hu : u ∈ K := (hk u).mpr rfl
  rw [exists_congr_isDiag_iff_restricted_radical hA hB]
  change K ⊓ B.toBilin'.orthogonal K = K ⊓ B.mulVecLin.ker ↔ _
  constructor
  · intro h
    by_cases hd : d = 0
    · right
      have hr : u ∈ K ⊓ B.toBilin'.orthogonal K := by
        refine ⟨hu, fun y hy ↦ ?_⟩
        simp [toBilin'_apply', hBx u hu, u, vecHead, (hk y).mp hy, hd]
      have hz : B *ᵥ u = 0 := ((h ▸ hr) : u ∈ K ⊓ B.mulVecLin.ker).2
      simpa [hBx u hu, u] using congrFun hz 0
    · exact Or.inl hd
  · intro hh; apply le_antisymm
    · rintro x ⟨hx, ho⟩; refine ⟨hx, ?_⟩
      have hd : d * x 1 = 0 := by
        have h : B.toBilin' u x = 0 := ho u hu
        simpa [toBilin'_apply', hBx x hx, vec2_dotProduct, u] using h
      change B *ᵥ x = 0
      rw [hBx x hx]
      rcases hh with hn | hc
      · have h := (mul_eq_zero.mp hd).resolve_left hn
        ext i; fin_cases i <;> simp [h]
      · ext i; fin_cases i <;> simp [hc, hd]
    · rintro x ⟨hx, hz⟩; refine ⟨hx, fun y _ ↦ ?_⟩
      change B *ᵥ x = 0 at hz
      rw [toBilin'_apply', hz, dotProduct_zero]

end MathlibExtTest.LinearAlgebra.Matrix.SemidefiniteCongruence
