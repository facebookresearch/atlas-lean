/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.InverseRankOneInterlacing
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positive rank-one inverse interlacing: strict and tied spectra -/

open Matrix Polynomial Finset

private abbrev A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
private abbrev a : Fin 2 → ℝ := ![3, 1]
private abbrev b : Fin 2 → ℝ := ![4, 2]

-- The input is not diagonal. Checking the determinant forces the product of the two
-- coordinates of the update to be -1/2, not the product in a diagonal eigenbasis.
example : ∃ v : Fin 2 → ℝ, (A + vecMulVec v v).charpoly = ∏ i, (X - C (b i)) ∧
    v 0 ^ 2 + v 1 ^ 2 = 2 ∧ v 0 * v 1 = -(1 / 2) := by
  have hA : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have he : A.charpoly = ∏ i, (X - C (a i)) := by
    rw [charpoly, det_fin_two]; simp [A, a, Fin.prod_univ_two, map_ofNat]; ring
  obtain ⟨v, hp, hv⟩ := exists_vecMulVec_add_of_interlacing A hA a b he
    (by intro i; fin_cases i <;> norm_num [a, b])
    (by intro i j h; fin_cases i <;> fin_cases j <;> norm_num [a, b] at *)
  have norm : v 0 ^ 2 + v 1 ^ 2 = 2 := by norm_num [Fin.sum_univ_two, a, b] at hv; exact hv
  have eq := congrArg (Polynomial.eval 0) hp
  rw [charpoly, det_fin_two] at eq
  norm_num [A, b, Fin.prod_univ_two, vecMulVec_apply, Matrix.add_apply] at eq
  exact ⟨v, hp, norm, by nlinarith [eq]⟩

-- The repeated old eigenvalue 3 is also repeated in the prescribed spectrum.
example : let x : Fin 3 → ℝ := ![3, 3, 1]
    let y : Fin 3 → ℝ := ![5, 3, 3]
    ∃ v : Fin 3 → ℝ, (diagonal x + vecMulVec v v).charpoly = ∏ i, (X - C (y i)) ∧
      ∑ i, v i ^ 2 = 4 := by
  intro x y
  obtain ⟨v, hp, hv⟩ := exists_vecMulVec_add_of_interlacing (diagonal x) (isSymm_diagonal _) x y
    (charpoly_diagonal _) (by intro i; fin_cases i <;> norm_num [x, y])
    (by intro i j h; fin_cases i <;> fin_cases j <;> norm_num [x, y] at *)
  refine ⟨v, hp, ?_⟩
  rw [show (∑ i, y i) - ∑ i, x i = 4 by norm_num [x, y, Fin.sum_univ_three]] at hv
  exact hv

-- For unchanged eigenvalues, the trace constraint forces the witness to vanish.
example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hs : A.IsSymm) (x : Fin n → ℝ)
    (hx : A.charpoly = ∏ i, (X - C (x i))) (h : Antitone x) :
    ∃ v : Fin n → ℝ, (A + vecMulVec v v).charpoly = A.charpoly ∧ v = 0 := by
  obtain ⟨v, hp, hv⟩ := exists_vecMulVec_add_of_interlacing A hs x x hx (fun _ ↦ le_rfl)
    (fun _ _ hij ↦ h hij.le)
  rw [sub_self] at hv
  refine ⟨v, hp.trans hx.symm, ?_⟩
  ext i
  have hz := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (v j))).mp hv i (mem_univ _)
  simpa using hz

/-! # Endpoint spectra for a two-dimensional rank-one update

For `diag(0, 2) + v vᵀ`, evaluating the characteristic polynomial at the two
old eigenvalues recovers both squared coordinates of `v`. In particular the
double eigenvalue `2` determines a unique nonnegative updating vector.
-/

namespace Matrix.RankOneEndpoint

open Polynomial

/- The rank-one update of the real diagonal matrix with entries `0, 2`. -/
private noncomputable def update (v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal ![0, 2] + vecMulVec v v

/- The characteristic polynomial, with the quartic terms in the determinant cancelled. -/
private theorem charpoly_update (v : Fin 2 → ℝ) :
    (update v).charpoly = X ^ 2 - C (2 + v 0 ^ 2 + v 1 ^ 2) * X + C (2 * v 0 ^ 2) := by
  rw [charpoly_fin_two, trace_fin_two, det_fin_two]
  congr 2 <;> norm_num [update, diagonal_apply, vecMulVec_apply] <;> ring

/- Endpoint evaluations recover the squared coordinates, even when a root is repeated. -/
private theorem eval_charpoly_endpoints (v : Fin 2 → ℝ) :
    (update v).charpoly.eval 0 = 2 * v 0 ^ 2 ∧
    (update v).charpoly.eval 2 = -(2 * v 1 ^ 2) := by
  rw [charpoly_update]
  constructor <;> simp
  ring

/- The vector `(0, 1)` leaves the first diagonal entry untouched. -/
private theorem update_lower : update ![0, 1] = diagonal ![0, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [update, diagonal_apply, vecMulVec_apply]

/- The lower endpoint is attained: the ordered spectrum is `(0, 3)`. -/
private theorem charpoly_lower : (update ![0, 1]).charpoly = (X - C 0) * (X - C 3) := by
  simp [update_lower, charpoly_diagonal, Fin.prod_univ_two]

/- The vector `(2, 0)` moves the original lowest diagonal entry past `2`. -/
private theorem update_upper : update ![2, 0] = diagonal ![4, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [update, diagonal_apply, vecMulVec_apply]

/- The upper endpoint is attained with distinct eigenvalues, in sorted order `(2, 4)`. -/
private theorem charpoly_upper : (update ![2, 0]).charpoly = (X - C 2) * (X - C 4) := by
  simp [update_upper, charpoly_diagonal, Fin.prod_univ_two, mul_comm]

/- The vector `(√2, 0)` brings the two diagonal entries together. -/
private theorem update_double : update ![Real.sqrt 2, 0] = diagonal ![2, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [update, diagonal_apply, vecMulVec_apply, ← sq, Real.sq_sqrt]

/- Both copies of `2` occur in the characteristic polynomial. -/
private theorem charpoly_double : (update ![Real.sqrt 2, 0]).charpoly = (X - C 2) ^ 2 := by
  simp [update_double, charpoly_diagonal, Fin.prod_univ_two, sq]

/- In multiset form, the double endpoint has algebraic multiplicity two. -/
private theorem roots_double : (update ![Real.sqrt 2, 0]).charpoly.roots = {2, 2} := by
  simp [charpoly_double, Polynomial.roots_pow, two_smul]

/- Among nonnegative updating vectors, `(√2, 0)` is the only one giving spectrum `(2, 2)`. -/
private theorem charpoly_double_iff (v : Fin 2 → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (update v).charpoly = (X - C 2) ^ 2 ↔ v = ![Real.sqrt 2, 0] := by
  constructor
  · intro h
    obtain ⟨h₀, h₁⟩ := eval_charpoly_endpoints v
    rw [h] at h₀ h₁
    norm_num at h₀ h₁
    funext i
    fin_cases i
    · change v 0 = Real.sqrt 2
      rw [← Real.sqrt_sq (hv 0)]
      congr 1
      linarith
    · change v 1 = 0
      nlinarith
  · rintro rfl
    exact charpoly_double

/- The repeated endpoint is realized by exactly one componentwise nonnegative vector. -/
private theorem existsUnique_nonneg_double : ∃! v : Fin 2 → ℝ,
    (∀ i, 0 ≤ v i) ∧ (update v).charpoly = (X - C 2) ^ 2 := by
  refine ⟨![Real.sqrt 2, 0], ⟨?_, charpoly_double⟩, ?_⟩
  · intro i
    fin_cases i <;> simp [Real.sqrt_nonneg]
  · rintro v ⟨hv, h⟩
    exact (charpoly_double_iff v hv).mp h

/- With the integral vector `(1, 1)`, the characteristic polynomial is `X² - 4X + 2`. -/
private theorem charpoly_interior : (update ![1, 1]).charpoly = X ^ 2 - 4 * X + 2 := by
  norm_num [charpoly_update, C_ofNat]

/- The two exact real roots, including their multiplicities. -/
private theorem charpoly_interior_factored : (update ![1, 1]).charpoly =
    (X - C (2 - Real.sqrt 2)) * (X - C (2 + Real.sqrt 2)) := by
  have hs : (C (Real.sqrt 2)) ^ 2 = (2 : ℝ[X]) := by
    rw [← map_pow, Real.sq_sqrt (by norm_num), C_ofNat]
  rw [charpoly_interior, map_sub, map_add, C_ofNat]
  calc
    X ^ 2 - 4 * X + 2 = (X - 2) ^ 2 - (C (Real.sqrt 2)) ^ 2 := by rw [hs]; ring
    _ = _ := by ring

/- The roots lie strictly inside both interlacing intervals. -/
private theorem interior_order : 0 < 2 - Real.sqrt 2 ∧ 2 - Real.sqrt 2 < 2 ∧
    2 < 2 + Real.sqrt 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
  exact ⟨by nlinarith, by linarith, by linarith⟩

/- Changing the global sign of the vector does not even change the matrix. -/
private theorem update_neg (v : Fin 2 → ℝ) : update (-v) = update v := by
  simp [update]

/- Without the nonnegativity condition, distinct vectors realize the same interior spectrum. -/
private theorem interior_sign_ambiguity :
    (![-1, -1] : Fin 2 → ℝ) ≠ ![1, 1] ∧
    (update ![-1, -1]).charpoly = (update ![1, 1]).charpoly := by
  constructor
  · intro h
    have := congrFun h 0
    norm_num at this
  · have h : (![-1, -1] : Fin 2 → ℝ) = -![1, 1] := by
      funext i
      fin_cases i <;> rfl
    rw [h, update_neg]

-- Invoke the general theorem at a repeated upper endpoint, including its uniqueness conclusion.
example : ∃! v : Fin 2 → ℝ, (∀ i, 0 ≤ v i) ∧ (update v).charpoly = (X - C 2) ^ 2 := by
  have h := existsUnique_nonneg_rankOne_of_interlacing (![0, 2] : Fin 2 → ℝ) (fun _ ↦ 2)
    (by intro i j hij; fin_cases i <;> fin_cases j <;> first | exact (by norm_num : (0 : ℝ) < 2) |
          exact absurd hij (by decide))
    (by intro i; fin_cases i <;> norm_num)
    (by intro i j hj; fin_cases i <;> fin_cases j <;> first | exact (by norm_num : (2:ℝ) ≤ 2) |
          exact absurd hj (by decide))
  simpa only [update, Fin.prod_univ_two, ← sq] using h

end Matrix.RankOneEndpoint
