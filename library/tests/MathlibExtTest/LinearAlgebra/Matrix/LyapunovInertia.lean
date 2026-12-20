/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.LyapunovInertia
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix Polynomial
open scoped ComplexOrder

namespace MathlibExtTest.LinearAlgebra.Matrix.LyapunovInertia

-- A defective Jordan block at 1+i contributes twice, not once. The third eigenvalue is -1.
-- Exhibit a strict certificate so that the assertion about every certificate is nonvacuous.
example : let z : ℂ := 1 + Complex.I
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![z, 1, 0; 0, z, 0; 0, 0, -1]
    (∃ H : Matrix (Fin 3) (Fin 3) ℂ, H.IsHermitian ∧ (Aᴴ * H + H * A).PosDef) ∧
    ∀ H : Matrix (Fin 3) (Fin 3) ℂ, ∀ hH : H.IsHermitian, (Aᴴ * H + H * A).PosDef →
      (Finset.univ.filter (fun i ↦ 0 < hH.eigenvalues i)).card = 2 ∧
      (Finset.univ.filter (fun i ↦ hH.eigenvalues i < 0)).card = 1 := by
  intro z A
  constructor
  · let H : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, 1, -1]
    let R : Matrix (Fin 3) (Fin 3) ℂ := !![1, 1, 0; 0, 0, 0; 0, 0, 1]
    have hh : H.IsHermitian := by
      apply isHermitian_diagonal_of_self_adjoint
      funext i; fin_cases i <;> simp
    have he : Aᴴ * H + H * A = 1 + Rᴴ * R := by
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
        conjTranspose_apply]
      fin_cases i <;> fin_cases j <;> norm_num [A, H, R, z, Matrix.one_apply, diagonal_apply] <;>
        ring
    refine ⟨H, hh, ?_⟩
    rw [he]; exact PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self R)
  · intro H hH hp
    have htri : A.IsUpperTriangular := by
      intro i j h
      change j.val < i.val at h
      fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h
    let s : Multiset ℂ := z ::ₘ z ::ₘ (-1) ::ₘ 0
    have hpoly : A.charpoly = (s.map fun x ↦ X - C x).prod := by
      rw [A.charpoly_of_isUpperTriangular htri]; simp [s, A, Fin.prod_univ_succ]
    have hroots : A.charpoly.roots = s := hpoly ▸ Polynomial.roots_multiset_prod_X_sub_C s
    obtain ⟨_, _, hpos, hneg⟩ := lyapunov_inertia hH hp
    rw [hroots] at hpos hneg
    simp only [s, Multiset.countP_cons, Multiset.countP_zero] at hpos hneg
    norm_num [z] at hpos hneg
    exact ⟨hpos, hneg⟩

-- An imaginary eigenvalue rules out strict dissipation even if the certificate is indefinite.
example {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (r : ℝ)
    (hr : A.charpoly.IsRoot (r * Complex.I)) :
    ¬∃ H : Matrix n n ℂ, H.IsHermitian ∧ (Aᴴ * H + H * A).PosDef := by
  rintro ⟨H, hH, hp⟩
  have h := (lyapunov_inertia hH hp).2.1 _ ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr hr)
  simp at h

end MathlibExtTest.LinearAlgebra.Matrix.LyapunovInertia
