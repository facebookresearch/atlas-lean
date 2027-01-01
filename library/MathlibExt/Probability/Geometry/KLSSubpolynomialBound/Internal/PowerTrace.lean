/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef

/-!
# Trace inequalities for powers of a positive semidefinite matrix

Two inequalities for traces of words in a positive semidefinite real matrix and symmetric
matrices, used to bound the growth of traces of powers of a covariance matrix.
-/

open Finset Matrix

public section
namespace MathlibExt.Probability.ThinShell

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

/-- For a positive semidefinite real matrix `A` there are an orthogonal matrix `U` and numbers
`l p ≥ 0` such that, for every `m`, the power `A ^ m` is the product of `U`, the diagonal matrix
with entries `l p ^ m`, and the transpose of `U`. -/
lemma exists_diag (hA : A.PosSemidef) : ∃ (U : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ),
    U * Uᵀ = 1 ∧ (∀ p, 0 ≤ l p) ∧ ∀ m : ℕ, A ^ m = U * diagonal (fun p => l p ^ m) * Uᵀ := by
  obtain ⟨U, l, hU, hl, hsp⟩ : ∃ (U : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ),
      Uᵀ * U = 1 ∧ (∀ p, 0 ≤ l p) ∧ A = U * diagonal l * Uᵀ := by
    refine ⟨hA.isHermitian.eigenvectorUnitary, hA.isHermitian.eigenvalues, ?_,
      hA.eigenvalues_nonneg, ?_⟩
    · have := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
      rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
    · have h := hA.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] at h
      exact h
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  refine ⟨U, l, hU', hl, fun m => ?_⟩
  induction m with
  | zero => simp [hU']
  | succ m ih =>
    calc A ^ (m + 1) = U * diagonal (fun p => l p ^ m) * Uᵀ * (U * diagonal l * Uᵀ) := by
          rw [pow_succ, ih, ← hsp]
      _ = U * diagonal (fun p => l p ^ m) * (Uᵀ * U) * diagonal l * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun p => l p ^ m) * diagonal l) * Uᵀ := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [diagonal_mul_diagonal]; simp only [pow_succ]

/-- If `A ^ m` is the product of `U`, the diagonal matrix with entries `l p ^ m`, and the transpose
of `U`, then the trace of `A ^ m * M` is the sum over `p` of `l p ^ m` times the `p`-th diagonal
entry of `Uᵀ * M * U`. -/
lemma trace_pow_mul {U : Matrix (Fin n) (Fin n) ℝ} {l : Fin n → ℝ} {m : ℕ}
    (hp : A ^ m = U * diagonal (fun p => l p ^ m) * Uᵀ) (M : Matrix (Fin n) (Fin n) ℝ) :
    trace (A ^ m * M) = ∑ p, l p ^ m * (Uᵀ * M * U) p p := by
  rw [hp, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [trace, Matrix.diag_apply, Matrix.diagonal_mul]

private lemma trace_word {U : Matrix (Fin n) (Fin n) ℝ} {l : Fin n → ℝ}
    (hp : ∀ m : ℕ, A ^ m = U * diagonal (fun p => l p ^ m) * Uᵀ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (a b : ℕ) :
    trace (A ^ a * H * A ^ b * H) =
      ∑ p, ∑ r, l p ^ a * l r ^ b * (Uᵀ * H * U) p r ^ 2 := by
  have hs : (Uᵀ * H * U).IsSymm := by
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hH, Matrix.mul_assoc]
  have e : Uᵀ * (H * A ^ b * H) * U =
      (Uᵀ * H * U) * diagonal (fun p => l p ^ b) * (Uᵀ * H * U) := by
    rw [hp b]
    simp only [Matrix.mul_assoc]
  rw [show A ^ a * H * A ^ b * H = A ^ a * (H * A ^ b * H) by simp only [Matrix.mul_assoc],
    trace_pow_mul (hp a), e]
  refine sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_diagonal, show (Uᵀ * H * U) r p = (Uᵀ * H * U) p r from hs.apply p r]
  ring

/-- For a positive semidefinite matrix `A` and a symmetric matrix `H`, the trace of
`A ^ a * H * A ^ b * H` is at most the trace of `A ^ (a + b) * H * H`. -/
lemma trace_pow_mul_pow_mul_le (hA : A.PosSemidef) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (a b : ℕ) : trace (A ^ a * H * A ^ b * H) ≤ trace (A ^ (a + b) * H * H) := by
  obtain ⟨U, l, _, hl, hp⟩ := exists_diag hA
  have hs : (Uᵀ * H * U).IsSymm := by
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hH, Matrix.mul_assoc]
  have h0 := trace_word hp hH (a + b) 0
  rw [pow_zero, Matrix.mul_one] at h0
  rw [trace_word hp hH, h0]
  set G := Uᵀ * H * U
  simp only [pow_zero, mul_one]
  have hsw (u : Fin n → Fin n → ℝ) : (∑ p, ∑ r, u p r) = ∑ p, ∑ r, (u p r + u r p) / 2 := by
    have h1 : (∑ p, ∑ r, u r p) = ∑ p, ∑ r, u p r := sum_comm
    simp_rw [← sum_div, sum_add_distrib]
    rw [h1]
    ring
  rw [hsw fun p r => l p ^ a * l r ^ b * G p r ^ 2, hsw fun p r => l p ^ (a + b) * G p r ^ 2]
  refine sum_le_sum fun p _ => sum_le_sum fun r _ => ?_
  rw [show G r p = G p r from hs.apply p r]
  have hmono : 0 ≤ (l p ^ a - l r ^ a) * (l p ^ b - l r ^ b) := by
    rcases le_total (l p) (l r) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ (hl p) h a))
        (sub_nonpos.mpr (pow_le_pow_left₀ (hl p) h b))
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hl r) h a))
        (sub_nonneg.mpr (pow_le_pow_left₀ (hl r) h b))
  have := mul_nonneg hmono (sq_nonneg (G p r))
  rw [pow_add, pow_add]
  linarith

section

variable {U : Matrix (Fin n) (Fin n) ℝ} {H : Fin n → Matrix (Fin n) (Fin n) ℝ}

private lemma comb_apply (hH : ∀ i j k, H k i j = H i j k) (hs : ∀ k, (H k).IsSymm)
    (p j k : Fin n) :
    (∑ i, U i p • H i) k j = (Uᵀ * H k) p j ∧ (∑ i, U i p • H i) j k = (H k * U) j p := by
  have h1 (i j k : Fin n) : H i k j = H k i j := ((hs i).apply j k).trans (hH i j k).symm
  constructor
  · rw [Matrix.sum_apply, Matrix.mul_apply]
    exact sum_congr rfl fun i _ => by rw [Matrix.smul_apply, transpose_apply, smul_eq_mul, h1]
  · rw [Matrix.sum_apply, Matrix.mul_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, mul_comm, ((hs k).apply i j).trans (hH i j k)]

/-- The word sum in terms of the matrices `∑ i, U i p • H i`. -/
private lemma sum_word (hH : ∀ i j k, H k i j = H i j k) (hs : ∀ k, (H k).IsSymm)
    (M : Matrix (Fin n) (Fin n) ℝ) (p : Fin n) :
    trace ((∑ i, U i p • H i) * M * (∑ i, U i p • H i)) =
      ∑ k, (Uᵀ * (H k * M * H k) * U) p p := by
  rw [trace]
  refine sum_congr rfl fun k _ => ?_
  rw [show Uᵀ * (H k * M * H k) * U = Uᵀ * H k * M * (H k * U) by simp only [Matrix.mul_assoc],
    Matrix.diag_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, (comb_apply hH hs p j k).2]
  congr 1
  exact sum_congr rfl fun i _ => by rw [(comb_apply hH hs p i k).1]

/-- Let `A` be positive semidefinite, let `P ≥ 0`, and let `H k` be the slices of a symmetric tensor
such that the square of `∑ᵢ θᵢ ∑ⱼₖ Bⱼₖ (H i)ⱼₖ` is at most `P` times the product of the quadratic
form of `A` at `θ` and the trace of `B * A * B`, for all vectors `θ` and symmetric matrices `B`.
Then the sum over `k` of the traces of `A ^ m * H k * H k` is at most `P` times the trace of
`A ^ (m + 2)`, for `m ≥ 1`. -/
lemma sum_trace_pow_mul_le (hA : A.PosSemidef) (hH : ∀ i j k, H k i j = H i j k)
    (hs : ∀ k, (H k).IsSymm) {P : ℝ} (hP : 0 ≤ P)
    (hcs : ∀ (θ : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ), B.IsSymm →
      (∑ i, θ i * ∑ j, ∑ k, B j k * H i j k) ^ 2 ≤
        (∑ i, θ i * ∑ j, A i j * θ j) * (P * trace (B * A * B))) {m : ℕ} (hm : 1 ≤ m) :
    ∑ k, trace (A ^ m * H k * H k) ≤ P * trace (A ^ (m + 2)) := by
  obtain ⟨U, l, hU, hl, hp⟩ := exists_diag hA
  have hU' : Uᵀ * U = 1 := mul_eq_one_comm.mp hU
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  let B (p : Fin n) := ∑ i, U i p • H i
  have hBs (p : Fin n) : (B p).IsSymm := by
    unfold B
    rw [Matrix.IsSymm, transpose_sum]
    exact sum_congr rfl fun i _ => by rw [transpose_smul, hs i]
  let Z (p : Fin n) := trace (B p * 1 * B p)
  let Y (p : Fin n) := trace (B p * A * B p)
  have hZ (p : Fin n) : Z p = ∑ i, U i p * ∑ j, ∑ k, B p j k * H i j k := by
    unfold Z
    rw [Matrix.mul_one, trace]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [show B p k j = B p j k from (hBs p).apply j k]
    nth_rw 2 [show B p j k = ∑ i, U i p * H i j k by
      unfold B
      rw [Matrix.sum_apply]
      exact sum_congr rfl fun i _ => by rw [Matrix.smul_apply, smul_eq_mul]]
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hl' (p : Fin n) : (∑ i, U i p * ∑ j, A i j * U j p) = l p := by
    have h1 : (Uᵀ * A * U) p p = l p := by
      have h2 := hp 1
      simp only [pow_one] at h2
      rw [h2, show Uᵀ * (U * diagonal l * Uᵀ) * U = (Uᵀ * U) * diagonal l * (Uᵀ * U) by
        simp only [Matrix.mul_assoc], hU', Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_apply_eq]
    rw [← h1, Matrix.mul_assoc, Matrix.mul_apply]
    exact sum_congr rfl fun i _ => by rw [transpose_apply, Matrix.mul_apply]
  have hZY (p : Fin n) : Z p ^ 2 ≤ l p * (P * Y p) := by
    have h := hcs (fun i => U i p) (B p) (hBs p)
    rwa [← hZ, hl'] at h
  have hY0 (p : Fin n) : 0 ≤ Y p := by
    unfold Y
    have h := (hA.mul_mul_conjTranspose_same (B p)).trace_nonneg
    rwa [conjTranspose_eq_transpose_of_trivial, hBs p] at h
  have hX (a : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
      ∑ k, trace (A ^ a * (H k * M * H k)) = ∑ p, l p ^ a * trace (B p * M * B p) := by
    simp_rw [trace_pow_mul (hp a), B, sum_word hH hs M, mul_sum]
    exact sum_comm
  have hX1 : ∑ k, trace (A ^ (r + 1) * H k * H k) = ∑ p, l p ^ (r + 1) * Z p := by
    rw [← hX (r + 1) 1]
    exact sum_congr rfl fun k _ => by rw [Matrix.mul_one, Matrix.mul_assoc]
  have hX2 : ∑ p, l p ^ r * Y p ≤ ∑ k, trace (A ^ (r + 1) * H k * H k) := by
    rw [← hX r A]
    refine sum_le_sum fun k _ => ?_
    have h := trace_pow_mul_pow_mul_le hA (hs k) r 1
    rwa [pow_one, show A ^ r * H k * A * H k = A ^ r * (H k * A * H k) by
      simp only [Matrix.mul_assoc]] at h
  have hT : trace (A ^ (r + 1 + 2)) = ∑ p, l p ^ (r + 1 + 2) := by
    have h := trace_pow_mul (hp (r + 1 + 2)) 1
    rw [Matrix.mul_one, Matrix.mul_one, hU'] at h
    rw [h]
    exact sum_congr rfl fun p _ => by rw [Matrix.one_apply_eq, mul_one]
  have hterm (p : Fin n) : l p ^ (r + 1) * Z p ≤ (P * l p ^ (r + 1 + 2) + l p ^ r * Y p) / 2 := by
    have h0 : 0 ≤ P * l p ^ (r + 1 + 2) := mul_nonneg hP (pow_nonneg (hl p) _)
    have h1 : 0 ≤ l p ^ r * Y p := mul_nonneg (pow_nonneg (hl p) _) (hY0 p)
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h2 : (l p ^ (r + 1) * Z p) ^ 2 ≤ P * l p ^ (r + 1 + 2) * (l p ^ r * Y p) := by
      have h3 := mul_le_mul_of_nonneg_left (hZY p) (sq_nonneg (l p ^ (r + 1)))
      refine le_trans (le_of_eq (by ring)) (h3.trans (le_of_eq ?_))
      ring
    nlinarith [sq_nonneg (P * l p ^ (r + 1 + 2) - l p ^ r * Y p)]
  have hsum := sum_le_sum fun p (_ : p ∈ univ) => hterm p
  rw [← hX1, ← sum_div, sum_add_distrib, ← mul_sum, ← hT] at hsum
  linarith

end

end MathlibExt.Probability.ThinShell
