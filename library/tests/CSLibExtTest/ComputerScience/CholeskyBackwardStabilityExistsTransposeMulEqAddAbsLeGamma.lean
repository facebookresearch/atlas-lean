/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.CholeskyBackwardStabilityExistsTransposeMulEqAddAbsLeGamma

/-!
# Tests for the backward stability of floating-point Cholesky factorization

The main instance is `A = !![3, 1; 1, 2]` with `4`-bit significands, so `u = 1/16`, `3 u < 1/2` and
`γ₃ = 3/13`. All five operations of the factorization are inexact, one of them a tie, and the factor
is `R = !![7/4, 9/16; 0, 11/8]`. The backward error `Rᵀ R - A = !![1/16, -1/64; -1/64, 53/256]` has
no zero entry. A corollary for every `n` and the empty case `n = 0` follow.
-/

public section

set_option autoImplicit false

namespace CSLibExtTest.ComputerScience.CholeskyBackwardStabilityExistsTransposeMulEqAddAbsLeGamma

open Matrix Cslib.Algorithms.Lean.FloatingPoint Cslib.Algorithms.Lean.FloatingPoint.DotProductError
  Cslib.Algorithms.Lean.FloatingPoint.LUBackwardError
  Cslib.Algorithms.Lean.FloatingPoint.CholeskyBackwardError

/-- Rounding to `4` bits: scale `x` to `[8, 16)`, round to the integer `k`, and scale back. -/
private theorem fl_four_eq {x : ℝ} (e k : ℤ) (hlo : 8 * 2 ^ e ≤ x) (hhi : x < 16 * 2 ^ e)
    (hk : rne (x / 2 ^ e) = k) : fl 4 x = k * 2 ^ e := by
  have h2 : (0 : ℝ) < 2 ^ e := two_zpow_pos _
  have hx : 0 < x := by linarith
  have h1 : e + 3 ≤ Int.log 2 x := by
    rw [← Int.zpow_le_iff_le_log one_lt_two hx, Nat.cast_ofNat, zpow_add₀ two_ne_zero]
    norm_num
    linarith
  have h3 : Int.log 2 x < e + 4 := by
    rw [← Int.lt_zpow_iff_log_lt one_lt_two hx, Nat.cast_ofNat, zpow_add₀ two_ne_zero]
    norm_num
    linarith
  have he : ulpExp 4 x = e := by
    rw [ulpExp, abs_of_pos hx]
    push_cast
    omega
  rw [fl, he, hk]

/-- `√3 = 1.73…` rounds up to `7/4`. -/
private theorem fl_sqrt_three : fl 4 √(3 : ℝ) = 7 / 4 := by
  have h1 : (55 / 32 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √(3 : ℝ) < 7 / 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  generalize √(3 : ℝ) = r at h1 h2 ⊢
  rw [fl_four_eq (-3) 14 (by norm_num; linarith) (by norm_num; linarith)]
  · norm_num
  have hf : ⌊r / 2 ^ (-3 : ℤ)⌋ = 13 := by
    rw [Int.floor_eq_iff]
    constructor <;> norm_num <;> linarith
  rw [rne, hf, ite_eq_right (by norm_num; linarith), ite_eq_left (by norm_num; linarith)]
  rfl

/-- `1 / (7/4) = 0.571…` rounds down to `9/16`. -/
private theorem fl_one_div : fl 4 (1 / (7 / 4) : ℝ) = 9 / 16 := by
  rw [fl_four_eq (-4) 9 (by norm_num) (by norm_num)]
  · norm_num
  have hf : ⌊(1 / (7 / 4) : ℝ) / 2 ^ (-4 : ℤ)⌋ = 9 := by
    rw [Int.floor_eq_iff]
    norm_num
  rw [rne, hf, ite_eq_left (by norm_num)]

/-- `(9/16)² = 81/256` rounds down to `5/16`. -/
private theorem fl_mul_self : fl 4 (9 / 16 * (9 / 16) : ℝ) = 5 / 16 := by
  rw [fl_four_eq (-5) 10 (by norm_num) (by norm_num)]
  · norm_num
  have hf : ⌊(9 / 16 * (9 / 16) : ℝ) / 2 ^ (-5 : ℤ)⌋ = 10 := by
    rw [Int.floor_eq_iff]
    norm_num
  rw [rne, hf, ite_eq_left (by norm_num)]

/-- `2 - 5/16 = 27/16` is halfway between `13/8` and `7/4`, and rounds to the even `7/4`. -/
private theorem fl_two_sub : fl 4 (2 - 5 / 16 : ℝ) = 7 / 4 := by
  rw [fl_four_eq (-3) 14 (by norm_num) (by norm_num)]
  · norm_num
  have hf : ⌊(2 - 5 / 16 : ℝ) / 2 ^ (-3 : ℤ)⌋ = 13 := by
    rw [Int.floor_eq_iff]
    norm_num
  rw [rne, hf, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by decide)]
  rfl

/-- `√(7/4) = 1.32…` rounds up to `11/8`. -/
private theorem fl_sqrt_seven_div_four : fl 4 √(7 / 4 : ℝ) = 11 / 8 := by
  have h1 : (21 / 16 : ℝ) < √(7 / 4) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √(7 / 4 : ℝ) < 11 / 8 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  generalize √(7 / 4 : ℝ) = r at h1 h2 ⊢
  rw [fl_four_eq (-3) 11 (by norm_num; linarith) (by norm_num; linarith)]
  · norm_num
  have hf : ⌊r / 2 ^ (-3 : ℤ)⌋ = 10 := by
    rw [Int.floor_eq_iff]
    constructor <;> norm_num <;> linarith
  rw [rne, hf, ite_eq_right (by norm_num; linarith), ite_eq_left (by norm_num; linarith)]
  rfl

/-- The second pivot of the `4`-bit factorization of `!![3, 1; 1, 2]` is `7/4`. -/
private theorem subDotFl_second_pivot :
    subDotFl 4 (!![(3 : ℝ), 1; 1, 2] 1 1) (colSeq !![(7 / 4 : ℝ), 9 / 16; 0, 11 / 8] 1)
      (colSeq !![(7 / 4 : ℝ), 9 / 16; 0, 11 / 8] 1) (1 : Fin 2) = 7 / 4 := by
  simp [subDotFl, colSeq, fl_mul_self, fl_two_sub]

/-- The factor that `4`-bit Cholesky factorization computes from `!![3, 1; 1, 2]`. -/
private theorem isFlCholesky_two :
    IsFlCholesky 4 !![(3 : ℝ), 1; 1, 2] !![(7 / 4 : ℝ), 9 / 16; 0, 11 / 8] where
  isUpperTriangular i j h := by
    fin_cases i <;> fin_cases j <;> simp_all
  pivot_pos := Fin.forall_fin_two.2
    ⟨by simp [subDotFl], by rw [subDotFl_second_pivot]; norm_num⟩
  diag_eq := Fin.forall_fin_two.2
    ⟨by simp [subDotFl, fl_sqrt_three],
      by rw [subDotFl_second_pivot, fl_sqrt_seven_div_four]; rfl⟩
  apply_eq_of_lt i j h := by
    fin_cases i <;> fin_cases j <;> simp_all [subDotFl]
    simpa using fl_one_div.symm

/-- The matrix `!![3, 1; 1, 2]` is positive definite. -/
private theorem posDef_two : (!![(3 : ℝ), 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h
      exact hx (by ext i; fin_cases i <;> simp [h])
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    rcases hne with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0 + x 1),
      sq_nonneg (x 0), sq_nonneg (x 1)]

/-- `γ₃ = 3/13` for `4`-bit significands. -/
private theorem gamma_four_three : (gamma 4 (2 + 1) : ℝ) = 3 / 13 := by
  norm_num [gamma]

/-- The product `|Rᵀ| |R|` for the factor of the `2 × 2` instance. -/
private theorem abs_mul_abs_two :
    !![(7 / 4 : ℝ), 9 / 16; 0, 11 / 8]ᵀ.map abs * !![(7 / 4 : ℝ), 9 / 16; 0, 11 / 8].map abs =
      !![49 / 16, 63 / 64; 63 / 64, 565 / 256] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, abs_of_pos]

/-- The theorem on the `2 × 2` instance. The equation `Rᵀ R = A + ΔA` determines `ΔA`, so the
theorem bounds the explicit backward error: entrywise by `(3/13) |Rᵀ| |R|`, and in the operator norm
by `(3/10) tr A = 3/2`. -/
theorem backward_error_two_by_two :
    (∀ i j, |(!![1 / 16, -1 / 64; -1 / 64, 53 / 256] : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤
      3 / 13 * (!![49 / 16, 63 / 64; 63 / 64, 565 / 256] : Matrix (Fin 2) (Fin 2) ℝ) i j) ∧
    ‖toEuclideanCLM (𝕜 := ℝ) !![1 / 16, -1 / 64; -1 / 64, 53 / 256]‖ ≤ 3 / 2 := by
  obtain ⟨-, -, ΔA, -, hmul, hentry, -, -, -, hnorm, -⟩ :=
    exists_transpose_mul_eq_add_abs_le_gamma posDef_two (by norm_num) isFlCholesky_two
  have hΔ : ΔA = !![1 / 16, -1 / 64; -1 / 64, 53 / 256] := by
    rw [← sub_eq_iff_eq_add'] at hmul
    rw [← hmul]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  rw [gamma_four_three, abs_mul_abs_two, hΔ] at hentry
  rw [gamma_four_three, hΔ] at hnorm
  refine ⟨hentry, hnorm.trans ?_⟩
  norm_num [trace_fin_two]

open scoped Matrix.Norms.Frobenius in
/-- On the `2 × 2` instance, the bounds by the trace say that `|Rᵀ| |R|` has Frobenius norm at most
`tr A / (1 - 3/13) = 13/2`, and that `A` has operator norm at least `tr A / 2 = 5/2`. -/
theorem trace_bounds_two_by_two :
    ‖(!![49 / 16, 63 / 64; 63 / 64, 565 / 256] : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 13 / 2 ∧
    5 / 2 ≤ ‖toEuclideanCLM (𝕜 := ℝ) !![(3 : ℝ), 1; 1, 2]‖ := by
  obtain ⟨-, -, ΔA, -, -, -, -, hF, htr, -⟩ :=
    exists_transpose_mul_eq_add_abs_le_gamma posDef_two (by norm_num) isFlCholesky_two
  rw [gamma_four_three, abs_mul_abs_two] at hF
  rw [gamma_four_three] at htr
  norm_num [trace_fin_two] at hF htr
  exact ⟨hF, by linarith⟩

/-- The columns of the computed factor on the `2 × 2` instance: the theorem bounds the sum of the
squares of the second column, `565/256`, by `2 / (1 - 3/13) = 13/5`. The sum exceeds the diagonal
entry `2` of `A`, so the bound fails if the multiplier is replaced by `1`. -/
theorem column_bound_two_by_two :
    2 < ∑ k, !![(7 / 4 : ℝ), 9 / 16; 0, 11 / 8] k 1 ^ 2 ∧
      ∑ k, !![(7 / 4 : ℝ), 9 / 16; 0, 11 / 8] k 1 ^ 2 ≤ 2 / (1 - 3 / 13) := by
  obtain ⟨-, -, ΔA, -, -, -, hcol, -⟩ :=
    exists_transpose_mul_eq_add_abs_le_gamma posDef_two (by norm_num) isFlCholesky_two
  have h := hcol 1
  rw [gamma_four_three] at h
  exact ⟨by norm_num [Fin.sum_univ_two], h⟩

/-- **Relative backward error.** Let `A` be a real symmetric positive definite `n × n` matrix, let
`(n + 1) u < 1/2` for `u = 2^(-p)`, and let `R` be the factor that `p`-bit Cholesky factorization
computes from `A` with every pivot positive. Then `Rᵀ R` is symmetric and its distance to `A` in the
operator norm is at most `n γ / (1 - γ) ‖A‖` for `γ = γ_{n+1}`. -/
theorem isSymm_and_norm_sub_le {n p : ℕ} {A R : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hu : ((n : ℝ) + 1) * 2 ^ (-(p : ℤ)) < 1 / 2) (hR : IsFlCholesky p A R) :
    (Rᵀ * R).IsSymm ∧ ‖toEuclideanCLM (𝕜 := ℝ) (Rᵀ * R) - toEuclideanCLM (𝕜 := ℝ) A‖ ≤
      n * gamma p (n + 1) / (1 - gamma p (n + 1)) * ‖toEuclideanCLM (𝕜 := ℝ) A‖ := by
  obtain ⟨-, -, ΔA, hsymm, hmul, -, -, -, -, h1, h2⟩ :=
    exists_transpose_mul_eq_add_abs_le_gamma hA hu hR
  have hAs : A.IsSymm := by simpa using hA.isHermitian
  refine ⟨hmul ▸ hAs.add hsymm, ?_⟩
  rw [← map_sub, hmul, add_sub_cancel_left]
  exact h1.trans h2

/-- The empty case `n = 0` with `2`-bit significands: `γ₁ = 1/3`, the hypotheses hold, and
the theorem applies. -/
theorem empty_matrix : (gamma 2 (0 + 1) : ℝ) = 1 / 3 ∧ ∃ ΔA : Matrix (Fin 0) (Fin 0) ℝ,
    ΔA.IsSymm ∧ (1 : Matrix (Fin 0) (Fin 0) ℝ)ᵀ * 1 = 1 + ΔA := by
  have hR : IsFlCholesky 2 (1 : Matrix (Fin 0) (Fin 0) ℝ) 1 :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨-, -, ΔA, hsymm, hmul, -⟩ :=
    exists_transpose_mul_eq_add_abs_le_gamma
      (.of_dotProduct_mulVec_pos isHermitian_one fun x hx => absurd (Subsingleton.elim x 0) hx)
      (by norm_num) hR
  exact ⟨by norm_num [gamma], ΔA, hsymm, hmul⟩

end CSLibExtTest.ComputerScience.CholeskyBackwardStabilityExistsTransposeMulEqAddAbsLeGamma
