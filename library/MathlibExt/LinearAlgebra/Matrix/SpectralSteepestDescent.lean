/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar
public import MathlibExt.LinearAlgebra.Matrix.LowRankRecovery
import Mathlib.Analysis.Matrix.Order
import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIterationTendstoPolarNewtonSchulzIterateOfCompactSvd

/-!
# Linear minimization and steepest descent under the spectral norm

For a real `m × n` matrix `G`, with the spectral norm (Mathlib's `ℓ²` operator norm,
`Matrix.Norms.L2Operator`) and the trace pairing `⟨A, B⟩ = trace (Aᵀ * B)`:

* `Matrix.exists_compact_svd`: `G = U * diagonal s * Vᵀ`, where `U` and `V` have `rank G`
  orthonormal columns and the weights `s` are positive;
* `MathlibExt.LinearAlgebra.Matrix.LowRankRecovery.nuclearNorm_mul_diagonal_mul_transpose`: the
  nuclear norm of `U * diagonal σ * Vᵀ`, with orthonormal columns and `σ ≥ 0`, is `∑ i, σ i`;
* `Matrix.spectral_ball_linear_minimization`: for `ρ ≥ 0`, `-ρ • G.polarFactor` minimizes the
  pairing with `G` over the spectral-norm ball of radius `ρ`, uniquely when `G` has rank
  `min m n`;
* `Matrix.steepest_descent_spectral_norm`: steepest descent under the spectral norm with sharpness
  `s > 0` takes the step `-(‖G‖_* / s) • (U * Vᵀ)` for a reduced singular value decomposition
  `G = U * diagonal σ * Vᵀ`, the only one when `G` has rank `min m n`.

## References

* [J. Bernstein and L. Newhouse, *Old Optimizer, New Norm: An Anthology*][bernstein2024oldoptimizer]
* [T. Pethick, W. Xie, K. Antonakopoulos, Z. Zhu, A. Silveti-Falls and V. Cevher, *Training Deep
  Learning Models with Norm-Constrained LMOs*][pethick2025training]
-/

public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Matrix

variable {m n : ℕ}

/-! ### Compact factorizations -/

/-- Orthonormal frames on both sides keep the rank of the diagonal factor. -/
private theorem rank_frame {r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (d : Fin r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    (U * diagonal d * Vᵀ).rank = (diagonal d).rank := by
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · have h : Uᵀ * (U * diagonal d * Vᵀ) * V = diagonal d := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul, hV,
        Matrix.mul_one]
    calc (diagonal d).rank = (Uᵀ * (U * diagonal d * Vᵀ) * V).rank := by rw [h]
      _ ≤ (U * diagonal d * Vᵀ).rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- A thin factorization of rank `k` has no zero diagonal entry. -/
private theorem pos_of_rank_eq {k : ℕ} (U : Matrix (Fin m) (Fin k) ℝ) (V : Matrix (Fin n) (Fin k) ℝ)
    (d : Fin k → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hd : ∀ i, 0 ≤ d i)
    (hrank : (U * diagonal d * Vᵀ).rank = k) (i : Fin k) : 0 < d i := by
  classical
  refine lt_of_le_of_ne (hd i) fun h => ?_
  have hlt := Fintype.card_subtype_lt (p := fun j => d j ≠ 0) (x := i) (by simp [← h])
  rw [← rank_diagonal, ← rank_frame U V d hU hV, hrank, Fintype.card_fin] at hlt
  exact lt_irrefl k hlt

/-- **Compact singular value decomposition of a real matrix.** Every real $m \times n$ matrix $G$
factors as $G = U \operatorname{diag}(s) V^{\mathsf T}$, where $r = \operatorname{rank} G$, the
matrices $U$ ($m \times r$) and $V$ ($n \times r$) have orthonormal columns
($U^{\mathsf T} U = I_r$ and $V^{\mathsf T} V = I_r$), and the weights $s_1, \dots, s_r$ are
positive. For the zero matrix, $r = 0$.

Source: derived here from the real singular value decomposition
(`MathlibExt.LinearAlgebra.Matrix.RealSVDWanted.real_singular_value_decomposition`), by keeping the
slots with positive singular values. -/
theorem exists_compact_svd (G : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (r : ℕ) (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ),
      G.rank = r ∧ Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 < s i) ∧ G = U * diagonal s * Vᵀ := by
  obtain ⟨U, V, σ, hσ, hzero, hU, hV, hG⟩ :=
    MathlibExt.LinearAlgebra.Matrix.RealSVDWanted.real_singular_value_decomposition m n G
  have hUU : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hVV : Vᵀ * V = 1 := (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  set S := {j : Fin n // 0 < σ j}
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  have hlt (k : Fin (Fintype.card S)) : ((e k : Fin n) : ℕ) < m := by
    by_contra h
    exact (lt_irrefl (0 : ℝ)) ((e k).2.trans_eq (hzero (e k) (not_lt.mp h)))
  let ι : Fin (Fintype.card S) → Fin m := fun k => ⟨(e k : Fin n), hlt k⟩
  let κ : Fin (Fintype.card S) → Fin n := fun k => (e k : Fin n)
  have hκ : Function.Injective κ := fun k l h => e.injective (Subtype.ext h)
  have hι : Function.Injective ι := fun k l h =>
    hκ (Fin.ext (by simpa [ι] using congrArg Fin.val h))
  have hU' : (U.submatrix id ι)ᵀ * U.submatrix id ι = 1 := by
    rw [transpose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hUU,
      submatrix_one _ hι]
  have hV' : (V.submatrix id κ)ᵀ * V.submatrix id κ = 1 := by
    rw [transpose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hVV,
      submatrix_one _ hκ]
  have hpos : ∀ k, 0 < σ (κ k) := fun k => (e k).2
  have hG' : G = U.submatrix id ι * diagonal (fun k => σ (κ k)) * (V.submatrix id κ)ᵀ := by
    let D : Matrix (Fin m) (Fin n) ℝ := of fun i j => if i.val = j.val then σ j else 0
    have hD : G = U * D * Vᵀ := hG
    rw [hD]
    refine Matrix.ext fun a b => ?_
    simp only [D, Matrix.mul_apply, of_apply, transpose_apply, submatrix_apply, id_eq]
    have hrow (l : Fin n) : (∑ i : Fin m, U a i * (if i.val = l.val then σ l else 0)) =
        if h : l.val < m then U a ⟨l.val, h⟩ * σ l else 0 := by
      split_ifs with h
      · rw [Finset.sum_eq_single (⟨l.val, h⟩ : Fin m)]
        · simp
        · intro i _ hi
          have : i.val ≠ l.val := fun he => hi (Fin.ext he)
          simp [this]
        · simp
      · apply Finset.sum_eq_zero
        intro i _
        have : i.val ≠ l.val := fun he => h (he ▸ i.isLt)
        simp [this]
    simp_rw [hrow]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l : Fin n => 0 < σ l)]
    have hrest : ∑ l : {l : Fin n // ¬ 0 < σ l},
        (if h : (l : Fin n).val < m then U a ⟨(l : Fin n).val, h⟩ * σ l else 0) * V b l = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      have h0 : σ l = 0 := le_antisymm (not_lt.mp l.2) (hσ l)
      split_ifs <;> simp [h0]
    rw [hrest, add_zero, ← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k (fun x _ hx => by simp [diagonal_apply_ne _ hx]) (by simp)]
    simp [κ, ι, hlt k]
  refine ⟨Fintype.card S, U.submatrix id ι, V.submatrix id κ, fun k => σ (κ k), ?_, hU', hV',
    hpos, hG'⟩
  classical
  rw [hG', rank_frame _ _ _ hU' hV', rank_diagonal]
  simp [(hpos _).ne']

/-! ### The spectral norm against orthonormal vectors -/

private theorem norm_toLp_sq (v : Fin n → ℝ) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ ^ 2 = v ⬝ᵥ v := by
  rw [← real_inner_self_eq_norm_sq]
  change inner ℝ (WithLp.toLp 2 v) (WithLp.toLp 2 v) = _
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial]

private theorem mulVec_dot_self_le (T : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ)
    (hv : v ⬝ᵥ v = 1) : (T *ᵥ v) ⬝ᵥ (T *ᵥ v) ≤ ‖T‖ ^ 2 := by
  have h : ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (T *ᵥ v)‖ ≤
      ‖T‖ * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ := by
    simpa using T.l2_opNorm_mulVec ((EuclideanSpace.equiv (Fin n) ℝ).symm v)
  have hv' : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ = 1 := by
    have h1 := norm_toLp_sq v
    rw [hv] at h1
    have h0 : 0 ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ - 1)]
  rw [hv', mul_one] at h
  rw [← norm_toLp_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

private theorem dot_sq_le (u w : Fin m → ℝ) : (u ⬝ᵥ w) ^ 2 ≤ (u ⬝ᵥ u) * (w ⬝ᵥ w) := by
  have h := real_inner_mul_inner_self_le (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin m))
    (WithLp.toLp 2 w)
  simp only [EuclideanSpace.inner_toLp_toLp, star_trivial] at h
  rw [dotProduct_comm w u] at h
  nlinarith [h]

private theorem abs_dot_mulVec_le (T : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) : |u ⬝ᵥ (T *ᵥ v)| ≤ ‖T‖ := by
  have h2 := dot_sq_le u (T *ᵥ v)
  rw [hu, one_mul] at h2
  exact (sq_le_sq.mp (h2.trans (mulVec_dot_self_le T v hv))).trans_eq
    (abs_of_nonneg (norm_nonneg T))

private theorem col_dot_col {r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) (hU : Uᵀ * U = 1)
    (k : Fin r) : (fun a => U a k) ⬝ᵥ (fun a => U a k) = 1 := by
  have h := congrFun (congrFun hU k) k
  simpa [Matrix.mul_apply, dotProduct] using h

private theorem frame_entry {r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (T : Matrix (Fin m) (Fin n) ℝ) (k : Fin r) :
    (Uᵀ * T * V) k k = (fun a => U a k) ⬝ᵥ (T *ᵥ fun b => V b k) := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem trace_frame_mul {r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ) (T : Matrix (Fin m) (Fin n) ℝ) :
    ((U * diagonal s * Vᵀ)ᵀ * T).trace =
      ∑ k, s k * ((fun a => U a k) ⬝ᵥ (T *ᵥ fun b => V b k)) := by
  rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
  have h : V * (diagonal s * Uᵀ) * T = V * (diagonal s * (Uᵀ * T)) := by
    simp only [Matrix.mul_assoc]
  rw [h, trace_mul_comm, Matrix.mul_assoc]
  simp only [trace, diag, diagonal_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [frame_entry]

private theorem trace_frame_mul_frame {r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ((U * diagonal s * Vᵀ)ᵀ * (U * Vᵀ)).trace = ∑ k, s k := by
  rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
  have h : V * (diagonal s * Uᵀ) * (U * Vᵀ) = V * (diagonal s * Vᵀ) := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
  rw [h, trace_mul_comm, Matrix.mul_assoc, hV, Matrix.mul_one, trace_diagonal]

private theorem norm_frame_le_one {r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) : ‖U * Vᵀ‖ ≤ 1 := by
  have hAA : (U * Vᵀ)ᴴ * (U * Vᵀ) = V * Vᵀ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
  have hPP : (V * Vᵀ)ᴴ * (V * Vᵀ) = V * Vᵀ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul]
  have h1 : ‖U * Vᵀ‖ * ‖U * Vᵀ‖ = ‖V * Vᵀ‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, hAA]
  have h2 : ‖V * Vᵀ‖ * ‖V * Vᵀ‖ = ‖V * Vᵀ‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, hPP]
  have hP1 : ‖V * Vᵀ‖ ≤ 1 := by
    rcases eq_or_ne ‖V * Vᵀ‖ 0 with h | h
    · rw [h]
      exact zero_le_one
    · have := mul_right_cancel₀ h (h2.trans (one_mul _).symm)
      linarith
  nlinarith [norm_nonneg (U * Vᵀ)]

/-- The trace pairing with `U * diagonal s * Vᵀ` is at least `-‖T‖ ∑ sₖ`. -/
private theorem neg_le_trace_frame {r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hs : ∀ i, 0 ≤ s i) (T : Matrix (Fin m) (Fin n) ℝ) :
    -(‖T‖ * ∑ k, s k) ≤ ((U * diagonal s * Vᵀ)ᵀ * T).trace := by
  rw [trace_frame_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := abs_le.mp (abs_dot_mulVec_le T (fun a => U a k) (fun b => V b k)
    (col_dot_col U hU k) (col_dot_col V hV k))
  nlinarith [hs k, h.1]

/-- Equality in the lower bound forces `T vₖ = -ρ uₖ` and `Tᵀ uₖ = -ρ vₖ` for every slot. -/
private theorem mul_eq_of_trace_le {r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hs : ∀ i, 0 < s i) {ρ : ℝ} (T : Matrix (Fin m) (Fin n) ℝ) (hT : ‖T‖ ≤ ρ)
    (hmin : ((U * diagonal s * Vᵀ)ᵀ * T).trace ≤ -(ρ * ∑ k, s k)) :
    T * V = -ρ • U ∧ Tᵀ * U = -ρ • V := by
  set c : Fin r → ℝ := fun k => (fun a => U a k) ⬝ᵥ (T *ᵥ fun b => V b k) with hc
  have hlow (k : Fin r) : -ρ ≤ c k := by
    have h := abs_le.mp (abs_dot_mulVec_le T (fun a => U a k) (fun b => V b k)
      (col_dot_col U hU k) (col_dot_col V hV k))
    linarith [h.1]
  have hsum : ∑ k, s k * (c k + ρ) = 0 := by
    apply le_antisymm
    · have := trace_frame_mul U V s T
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [← this]
      linarith
    · exact Finset.sum_nonneg fun k _ => mul_nonneg (hs k).le (by linarith [hlow k])
  have hck (k : Fin r) : c k = -ρ := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hs k).le
      (by linarith [hlow k]))).mp hsum k (Finset.mem_univ k)
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (hs k).ne'
    · linarith
  have hcol (k : Fin r) : (T *ᵥ fun b => V b k) = -ρ • fun a => U a k := by
    set u : Fin m → ℝ := fun a => U a k
    set v : Fin n → ℝ := fun b => V b k
    have hw : (T *ᵥ v + ρ • u) ⬝ᵥ (T *ᵥ v + ρ • u) ≤ 0 := by
      have h1 := mulVec_dot_self_le T v (col_dot_col V hV k)
      have h2 : ‖T‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg T) hT 2
      have h3 : u ⬝ᵥ (T *ᵥ v) = -ρ := hck k
      have h4 : u ⬝ᵥ u = 1 := col_dot_col U hU k
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, dotProduct_comm (T *ᵥ v) u, h3, h4] at *
      nlinarith
    have hw0 : T *ᵥ v + ρ • u = 0 := dotProduct_self_eq_zero.mp (le_antisymm hw
      (Finset.sum_nonneg fun i _ => mul_self_nonneg _))
    rw [← sub_eq_zero, sub_eq_add_neg, neg_smul, neg_neg]
    exact hw0
  have hrow (k : Fin r) : (Tᵀ *ᵥ fun a => U a k) = -ρ • fun b => V b k := by
    set u : Fin m → ℝ := fun a => U a k
    set v : Fin n → ℝ := fun b => V b k
    have hTt : ‖Tᵀ‖ = ‖T‖ := by
      rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    have hw : (Tᵀ *ᵥ u + ρ • v) ⬝ᵥ (Tᵀ *ᵥ u + ρ • v) ≤ 0 := by
      have h1 := mulVec_dot_self_le Tᵀ u (col_dot_col U hU k)
      have h2 : ‖Tᵀ‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hTt.trans_le hT) 2
      have h3 : v ⬝ᵥ (Tᵀ *ᵥ u) = -ρ := by
        rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
        exact hck k
      have h4 : v ⬝ᵥ v = 1 := col_dot_col V hV k
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, dotProduct_comm (Tᵀ *ᵥ u) v, h3, h4] at *
      nlinarith
    have hw0 : Tᵀ *ᵥ u + ρ • v = 0 := dotProduct_self_eq_zero.mp (le_antisymm hw
      (Finset.sum_nonneg fun i _ => mul_self_nonneg _))
    rw [← sub_eq_zero, sub_eq_add_neg, neg_smul, neg_neg]
    exact hw0
  constructor
  · ext a k
    have := congrFun (hcol k) a
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this
  · ext b k
    have := congrFun (hrow k) b
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this

/-- With `r = m` or `r = n` columns, the frame equations determine `T`. -/
private theorem eq_of_mul_eq {r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hr : r = m ∨ r = n)
    {ρ : ℝ} (T : Matrix (Fin m) (Fin n) ℝ) (h1 : T * V = -ρ • U) (h2 : Tᵀ * U = -ρ • V) :
    T = -ρ • (U * Vᵀ) := by
  rcases hr with rfl | rfl
  · have hUU : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
    have hTt : Tᵀ = -ρ • (V * Uᵀ) := by
      calc Tᵀ = Tᵀ * (U * Uᵀ) := by rw [hUU, Matrix.mul_one]
        _ = Tᵀ * U * Uᵀ := (Matrix.mul_assoc _ _ _).symm
        _ = -ρ • (V * Uᵀ) := by rw [h2, Matrix.smul_mul]
    calc T = Tᵀᵀ := (transpose_transpose T).symm
      _ = -ρ • (U * Vᵀ) := by rw [hTt, transpose_smul, transpose_mul, transpose_transpose]
  · have hVV : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
    calc T = T * (V * Vᵀ) := by rw [hVV, Matrix.mul_one]
      _ = T * V * Vᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = -ρ • (U * Vᵀ) := by rw [h1, Matrix.smul_mul]

/-! ### Linear minimization over the spectral-norm ball -/

/-- **Linear minimization over the spectral-norm ball.** Let $G$ be a real $m \times n$ matrix and
$\rho \ge 0$. Write $\|T\|_2$ for the spectral norm (the `ℓ²` operator norm),
$\langle A, B \rangle = \operatorname{tr}(A^{\mathsf T} B)$, and $P(G)$ for the canonical polar
factor `Matrix.polarFactor`. Then $-\rho P(G)$ lies in the ball $\|T\|_2 \le \rho$ and minimizes
$\langle G, T \rangle$ over it. If $G$ has rank $\min(m, n)$, every minimizer of
$\langle G, T \rangle$ over the ball is $-\rho P(G)$. For $\rho = 0$ the ball is $\{0\}$.

Source: [T. Pethick, W. Xie, K. Antonakopoulos, Z. Zhu, A. Silveti-Falls and V. Cevher, *Training
Deep Learning Models with Norm-Constrained LMOs* (eq. (2); Table 1)][pethick2025training], for the
minimizer $-\rho U V^{\mathsf T}$ over the spectral-norm ball. The uniqueness at full rank is
derived here. -/
theorem spectral_ball_linear_minimization (G : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ‖-ρ • G.polarFactor‖ ≤ ρ ∧
      (∀ T : Matrix (Fin m) (Fin n) ℝ, ‖T‖ ≤ ρ →
        (Gᵀ * (-ρ • G.polarFactor)).trace ≤ (Gᵀ * T).trace) ∧
      (G.rank = min m n → ∀ T : Matrix (Fin m) (Fin n) ℝ, ‖T‖ ≤ ρ →
        (∀ T' : Matrix (Fin m) (Fin n) ℝ, ‖T'‖ ≤ ρ → (Gᵀ * T).trace ≤ (Gᵀ * T').trace) →
        T = -ρ • G.polarFactor) := by
  obtain ⟨r, U, V, s, hr, hU, hV, hs, rfl⟩ := exists_compact_svd G
  rw [polarFactor_compact_svd U V s hU hV hs]
  have hsum : 0 ≤ ∑ k, s k := Finset.sum_nonneg fun k _ => (hs k).le
  have hball : ‖-ρ • (U * Vᵀ)‖ ≤ ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hρ]
    exact (mul_le_mul_of_nonneg_left (norm_frame_le_one U V hU hV) hρ).trans_eq (mul_one ρ)
  have hval : ((U * diagonal s * Vᵀ)ᵀ * (-ρ • (U * Vᵀ))).trace = -(ρ * ∑ k, s k) := by
    rw [Matrix.mul_smul, trace_smul, trace_frame_mul_frame U V s hU hV, smul_eq_mul, neg_mul]
  refine ⟨hball, fun T hT => ?_, fun hrank T hT hmin => ?_⟩
  · rw [hval]
    have := neg_le_trace_frame U V s hU hV (fun k => (hs k).le) T
    nlinarith [mul_le_mul_of_nonneg_right hT hsum]
  · rcases hρ.eq_or_lt with h0 | hpos
    · subst h0
      rw [norm_le_zero_iff.mp hT, neg_zero, zero_smul]
    · have hle := hmin _ hball
      rw [hval] at hle
      obtain ⟨h1, h2⟩ := mul_eq_of_trace_le U V s hU hV hs T hT hle
      refine eq_of_mul_eq U V hU hV ?_ T h1 h2
      rw [← hr, hrank]
      exact min_choice m n

end Matrix

/-! ### The nuclear norm of a thin factorization

These lemmas follow private lemmas of `Domains/Biology/Omics/ZINBWaVENuclearNorm.lean`, which
`MathlibExt` may not import. -/

namespace MathlibExt.LinearAlgebra.Matrix.LowRankRecovery

variable {m n : ℕ}

private theorem nuclearNorm_eq_sum (R : Matrix (Fin m) (Fin n) ℝ) :
    nuclearNorm R = ∑ i : Fin n, (toEuclideanLin R).singularValues i := by
  have hs : (toEuclideanLin R).singularValues.support ⊆ Finset.range n := by
    rw [LinearMap.support_singularValues]
    apply Finset.range_mono
    exact (toEuclideanLin R).finrank_range_le.trans_eq
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  calc
    _ = ∑ i ∈ Finset.range n, (toEuclideanLin R).singularValues i :=
      Finsupp.sum_of_support_subset _ hs (fun _ s => s) (by simp)
    _ = _ := (Fin.sum_univ_eq_sum_range _ n).symm

private theorem trace_sqrt (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) :
    trace (CFC.sqrt A) = ∑ i, Real.sqrt (hA.isHermitian.eigenvalues i) := by
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ A hA.nonneg, hA.isHermitian.cfc_eq]
  simp only [IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [trace_mul_cycle]
  simp only [Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal, Function.comp_apply,
    Real.coe_sqrt, Real.coe_toNNReal']
  exact Finset.sum_congr rfl fun i _ => congrArg Real.sqrt
    (max_eq_left (hA.eigenvalues_nonneg i))

private theorem toEuclideanLin_gram (R : Matrix (Fin m) (Fin n) ℝ) :
    toEuclideanLin (Rᵀ * R) = (toEuclideanLin R).adjoint ∘ₗ toEuclideanLin R := by
  change toLpLin 2 2 (Rᵀ * R) = _
  rw [toLpLin_mul_same]
  change toEuclideanLin Rᵀ ∘ₗ toEuclideanLin R = _
  rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint]

private theorem nuclearNorm_eq_trace_sqrt (R : Matrix (Fin m) (Fin n) ℝ) :
    nuclearNorm R = trace (CFC.sqrt (Rᵀ * R)) := by
  have hG : (Rᵀ * R).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self R
  have hN : nuclearNorm R = ∑ i : Fin (Fintype.card (Fin n)),
      (toEuclideanLin R).singularValues i := by
    rw [Fintype.card_fin]
    exact nuclearNorm_eq_sum R
  rw [hN, trace_sqrt _ hG]
  simp only [IsHermitian.eigenvalues, IsHermitian.eigenvalues₀, toEuclideanLin_gram]
  simp only [LinearMap.singularValues_fin (toEuclideanLin R)
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin n))]
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  exact (Equiv.sum_comp e.symm
    (fun i => Real.sqrt ((toEuclideanLin R).isSymmetric_adjoint_comp_self.eigenvalues
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin n)) i))).symm

/-- **Nuclear norm of a thin factorization.** Let $U$ ($m \times k$) and $V$ ($n \times k$) be real
matrices with orthonormal columns ($U^{\mathsf T} U = I_k$ and $V^{\mathsf T} V = I_k$), and let
$\sigma_1, \dots, \sigma_k \ge 0$. Then the nuclear norm `nuclearNorm` (the sum of the singular
values) of $U \operatorname{diag}(\sigma) V^{\mathsf T}$ is $\sigma_1 + \dots + \sigma_k$.

Source: derived here. -/
theorem nuclearNorm_mul_diagonal_mul_transpose {k : ℕ} (U : Matrix (Fin m) (Fin k) ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) (σ : Fin k → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ : ∀ i, 0 ≤ σ i) : nuclearNorm (U * diagonal σ * Vᵀ) = ∑ i, σ i := by
  have hsq : (V * diagonal σ * Vᵀ) * (V * diagonal σ * Vᵀ) =
      (U * diagonal σ * Vᵀ)ᵀ * (U * diagonal σ * Vᵀ) := by
    rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V, ← Matrix.mul_assoc Uᵀ U, hU, hV,
      Matrix.one_mul]
  have hpos : 0 ≤ V * diagonal σ * Vᵀ := by
    apply PosSemidef.nonneg
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (PosSemidef.diagonal hσ).mul_mul_conjTranspose_same V
  rw [nuclearNorm_eq_trace_sqrt, CFC.sqrt_unique hsq hpos, trace_mul_comm, ← Matrix.mul_assoc,
    hV, Matrix.one_mul, trace_diagonal]

end MathlibExt.LinearAlgebra.Matrix.LowRankRecovery

namespace Matrix

open MathlibExt.LinearAlgebra.Matrix.LowRankRecovery
  (nuclearNorm nuclearNorm_mul_diagonal_mul_transpose)

variable {m n : ℕ}

/-! ### Steepest descent under the spectral norm -/

/-- **Steepest descent under the spectral norm.** Let $s > 0$ (the sharpness) and let $G$ be a
real $m \times n$ matrix with a reduced singular value decomposition $G = U \Sigma V^{\mathsf T}$:
$U$ and $V$ have $\min(m, n)$ orthonormal columns and $\Sigma$ is diagonal with nonnegative entries
(zero entries allowed). Write $\|T\|_2$ for the spectral norm (the `ℓ²` operator norm), $\|G\|_*$
for the nuclear norm `nuclearNorm G` (the sum of the singular values of $G$),
$\langle A, B \rangle = \operatorname{tr}(A^{\mathsf T} B)$, and let
$f(T) = \langle G, T \rangle + \frac{s}{2} \|T\|_2^2$. Then
$\Delta = -(\|G\|_* / s) \, U V^{\mathsf T}$ minimizes $f$ over all real $m \times n$ matrices, and
so does $-(\|G\|_* / s) \, P(G)$, where $P$ is the canonical polar factor `Matrix.polarFactor`. If
$G$ has rank $\min(m, n)$, every minimizer of $f$ is $\Delta$.

Source: [J. Bernstein and L. Newhouse, *Old Optimizer, New Norm: An Anthology* (Proposition 5,
equations (18)–(19))][bernstein2024oldoptimizer], for one layer. The minimizer
$-(\|G\|_* / s) \, P(G)$ is derived here. -/
theorem steepest_descent_spectral_norm (s : ℝ) (hs : 0 < s)
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin (min m n)) ℝ)
    (V : Matrix (Fin n) (Fin (min m n)) ℝ) (σ : Fin (min m n) → ℝ) (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i) (hG : G = U * diagonal σ * Vᵀ) :
    let f : Matrix (Fin m) (Fin n) ℝ → ℝ := fun T => (Gᵀ * T).trace + s / 2 * ‖T‖ ^ 2
    let Δ : Matrix (Fin m) (Fin n) ℝ := -(nuclearNorm G / s) • (U * Vᵀ)
    (∀ T, f Δ ≤ f T) ∧ (∀ T, f (-(nuclearNorm G / s) • G.polarFactor) ≤ f T) ∧
      (G.rank = min m n → ∀ T, (∀ T', f T ≤ f T') → T = Δ) := by
  intro f Δ
  set N := nuclearNorm G with hN
  have hNsum : N = ∑ i, σ i := by
    rw [hN, hG]
    exact nuclearNorm_mul_diagonal_mul_transpose U V σ hU hV hσ
  have hN0 : 0 ≤ N := hNsum ▸ Finset.sum_nonneg fun i _ => hσ i
  have hNs : 0 ≤ N / s := div_nonneg hN0 hs.le
  have hpair (T : Matrix (Fin m) (Fin n) ℝ) : -(‖T‖ * N) ≤ (Gᵀ * T).trace := by
    rw [hNsum, hG]
    exact neg_le_trace_frame U V σ hU hV hσ T
  have hsq (T : Matrix (Fin m) (Fin n) ℝ) :
      s / 2 * (‖T‖ - N / s) ^ 2 = s / 2 * ‖T‖ ^ 2 - ‖T‖ * N + N ^ 2 / (2 * s) := by
    field_simp
    ring
  have hlow (T : Matrix (Fin m) (Fin n) ℝ) : -(N ^ 2 / (2 * s)) ≤ f T := by
    have h1 := hpair T
    have h2 : 0 ≤ s / 2 * (‖T‖ - N / s) ^ 2 := by positivity
    simp only [f]
    linarith [hsq T]
  have hval (A : Matrix (Fin m) (Fin n) ℝ) (hA : ‖A‖ ≤ 1) (htr : (Gᵀ * A).trace = N) :
      f (-(N / s) • A) ≤ -(N ^ 2 / (2 * s)) := by
    simp only [f, Matrix.mul_smul, trace_smul, htr, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hNs, smul_eq_mul]
    have hA2 : (N / s * ‖A‖) ^ 2 ≤ (N / s) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hNs (norm_nonneg A))
        ((mul_le_mul_of_nonneg_left hA hNs).trans_eq (mul_one _)) 2
    have hid : -(N / s) * N + s / 2 * (N / s) ^ 2 = -(N ^ 2 / (2 * s)) := by
      field_simp
      ring
    nlinarith [hA2, hs]
  have hΔ : f Δ ≤ -(N ^ 2 / (2 * s)) :=
    hval _ (norm_frame_le_one U V hU hV)
      (by rw [hNsum, hG]; exact trace_frame_mul_frame U V σ hU hV)
  obtain ⟨r, U', V', s', -, hU', hV', hs', hG'⟩ := exists_compact_svd G
  have hP : G.polarFactor = U' * V'ᵀ := by
    rw [hG']
    exact polarFactor_compact_svd U' V' s' hU' hV' hs'
  have hNsum' : N = ∑ i, s' i := by
    rw [hN, hG']
    exact nuclearNorm_mul_diagonal_mul_transpose U' V' s' hU' hV' fun i => (hs' i).le
  have hPval : f (-(N / s) • G.polarFactor) ≤ -(N ^ 2 / (2 * s)) :=
    hval _ (hP ▸ norm_frame_le_one U' V' hU' hV')
      (by rw [hP, hNsum', hG']; exact trace_frame_mul_frame U' V' s' hU' hV')
  refine ⟨fun T => hΔ.trans (hlow T), fun T => hPval.trans (hlow T), fun hrank T hT => ?_⟩
  -- A minimizer `T` has norm `N / s` and minimizes the pairing over the ball of that radius.
  have hfT : (Gᵀ * T).trace + s / 2 * ‖T‖ ^ 2 ≤ -(N ^ 2 / (2 * s)) := (hT Δ).trans hΔ
  have hnorm : ‖T‖ = N / s := by
    have h0 : s / 2 * (‖T‖ - N / s) ^ 2 ≤ 0 := by linarith [hsq T, hpair T]
    have h2 : (‖T‖ - N / s) ^ 2 = 0 :=
      le_antisymm (by nlinarith [hs]) (sq_nonneg _)
    linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp h2]
  have htr : (Gᵀ * T).trace ≤ -(N / s * N) := by
    rw [hnorm] at hfT
    have hid : s / 2 * (N / s) ^ 2 = N ^ 2 / (2 * s) := by
      field_simp
    have hid2 : N / s * N = N ^ 2 / (2 * s) + N ^ 2 / (2 * s) := by
      field_simp
      ring
    linarith
  have hmin (T' : Matrix (Fin m) (Fin n) ℝ) (hT' : ‖T'‖ ≤ N / s) :
      (Gᵀ * T).trace ≤ (Gᵀ * T').trace := by
    linarith [mul_le_mul_of_nonneg_right hT' hN0, hpair T']
  have hTP := (spectral_ball_linear_minimization G (N / s) hNs).2.2 hrank T hnorm.le hmin
  -- At full rank every weight of the reduced decomposition is positive, so `P(G) = U * Vᵀ`.
  have hpos : ∀ i, 0 < σ i := pos_of_rank_eq U V σ hU hV hσ (hG ▸ hrank)
  have hUV : G.polarFactor = U * Vᵀ := by
    rw [hG]
    exact polarFactor_compact_svd U V σ hU hV hpos
  rw [hTP, hUV]

end Matrix
