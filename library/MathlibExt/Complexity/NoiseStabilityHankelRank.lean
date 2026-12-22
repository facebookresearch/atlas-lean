/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Matrix

/-- **Geometric noise-stability samples count the occupied Fourier levels.**
Fix $0<r<1$ on the uniform $n$-cube. Let $W_k$ be the Walsh energy at degree $k$ and
$H_{ij}=\mathrm{Stab}_{r^{i+j}}[f]$ for $0\le i,j\le n$. Its real rank equals the number
of degrees with nonzero energy. Its determinant is the product of all $W_k$ times the
square of the Vandermonde determinant on the nodes $1,r,\ldots,r^n$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, which gives noise stability as the generating
polynomial of the squared Walsh coefficients by degree. The rank and determinant formulas for a
matrix sampled at geometric correlations are proved here; no recovery in the presence of
measurement error is asserted. -/
theorem noise_stability_hankel_rank {n : ℕ} (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (f : BoolCube n → ℝ) :
    let W := fun k : Fin (n+1) => ∑ S : Finset (Fin n) with S.card = k.val,
      boolFourierCoeff n f S ^ 2
    let H := Matrix.of fun i j : Fin (n+1) => boolNoiseStab (r ^ (i.val+j.val)) f
    let V := vandermonde (fun k : Fin (n+1) => r ^ k.val)
    H.rank = Fintype.card {k // W k ≠ 0} ∧ H.det = (∏ k, W k) * V.det ^ 2 := by
  classical
  intro W H V
  have vd : V.det ≠ 0 := det_vandermonde_ne_zero_iff.mpr fun i j h =>
    Fin.ext ((pow_right_injective₀ hr.1 hr.2.ne) h)
  have factor : H = V.transpose * diagonal W * V := by
    ext i j
    rw [Matrix.mul_apply]; simp only [H, Matrix.of_apply, Matrix.mul_diagonal,
      Matrix.transpose_apply, V, vandermonde_apply]
    rw [boolNoiseStab_eq_sum]; dsimp only [W]; simp_rw [sum_filter,mul_sum,sum_mul]
    rw [sum_comm]; apply sum_congr rfl; intro S _
    let k : Fin (n+1) := ⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ)⟩
    rw [sum_eq_single k]
    · simp only [k,ite_true, ← pow_mul, pow_add, Nat.mul_comm S.card]; ring
    · intro a _ ne; have h : S.card ≠ a.val := fun eq => ne (Fin.ext eq.symm)
      simp [h]
    · simp
  rw [factor, rank_mul_eq_left_of_det_ne_zero V _ vd,
    rank_mul_eq_right_of_det_ne_zero V.transpose _ (by simpa using vd),rank_diagonal,
    det_mul,det_mul,det_transpose,det_diagonal]; exact ⟨rfl,by ring⟩

end BooleanCube
