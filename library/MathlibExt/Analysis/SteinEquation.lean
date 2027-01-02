/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ExponentialStabilityLinearDifferenceEquations
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# The Stein equation

This module proves that the Stein equation `X = Mᵀ * X * N + W` has the series
`∑ k, (Mᵀ) ^ k * W * N ^ k` as its unique solution when every eigenvalue of `M` and of `N`
has modulus less than one. The powers of `M` and `N` decay geometrically in the Frobenius
norm, by the exponential stability of linear difference equations; submultiplicativity of
the Frobenius norm then bounds the terms by a geometric series. Uniqueness follows by
iterating the homogeneous equation satisfied by the difference of two solutions.

Source for the single-generator case: B. D. O. Anderson and J. B. Moore, *Optimal Filtering*,
Prentice-Hall, 1979, §4.2, Lemma 2.1 and the proof of Theorem 2.1, pp. 64–65. The lemma states
convergence for a square middle factor; the theorem uses symmetric nonnegative forcing and
complete reachability. The two-generator rectangular result and absolute Frobenius-norm
convergence are proved in this module.
-/

@[expose] public section

open Filter
open scoped Matrix Matrix.Norms.Frobenius Topology

namespace MathlibExt.Analysis.SteinEquation

open MathlibExt.Analysis.ExponentialStabilityLinearDifferenceEquations

private theorem frobenius_pow_bound {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ)
    (hA : ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) μ → ‖μ‖ < 1) :
    ∃ C r : ℝ, 0 < C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ k : ℕ, ‖A ^ k‖ ≤ C * r ^ k := by
  have hmap : A.map (RCLike.map ℂ ℂ) = A := by ext i j; simp
  have h := exponential_stability_linear_difference_equations A
    (normSeminorm ℝ (Matrix n n ℂ)) (fun B hB => norm_eq_zero.mp hB)
  dsimp only at h
  have hA' : ∀ μ : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' (A.map (RCLike.map ℂ ℂ))) μ → ‖μ‖ < 1 := by
    rwa [hmap]
  simpa using h.1.1 hA'

/-- **The Stein equation: series solution and uniqueness.** Let `M` and `N` be finite square
complex matrices whose eigenvalues all have modulus less than one, and let `W` be a rectangular
complex matrix of the corresponding dimensions. The series `∑ k, (Mᵀ) ^ k * W * N ^ k`
converges absolutely, and its sum is the unique solution of `X = Mᵀ * X * N + W`.

Absolute convergence means summability of the Frobenius norms of the terms. The finite index
types may be empty. The transpose `Mᵀ` is ordinary transpose, without complex conjugation.

Source: generalising B. D. O. Anderson and J. B. Moore, *Optimal Filtering*, Prentice-Hall,
1979, Section 4.2, Lemma 2.1 and the existence and uniqueness argument in the proof of
Theorem 2.1, pp. 64–65, https://users.cecs.anu.edu.au/~john/papers/BOOK/B02.PDF, which treat
the case `M = N = Fᵀ`, `W = Q` of a single square matrix `F` (convergence of the series, and
in Theorem 2.1 a symmetric nonnegative definite `Q`), not two matrices, a rectangular `W` or
absolute convergence. -/
public theorem stein_equation_series_solution_unique
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (M : Matrix n n ℂ) (N : Matrix m m ℂ) (W : Matrix n m ℂ)
    (hM : ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' M) μ → ‖μ‖ < 1)
    (hN : ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' N) μ → ‖μ‖ < 1) :
    let term : ℕ → Matrix n m ℂ := fun k => (Mᵀ) ^ k * W * N ^ k
    let S : Matrix n m ℂ := ∑' k : ℕ, term k
    Summable (fun k : ℕ => ‖term k‖) ∧
      HasSum term S ∧
      S = Mᵀ * S * N + W ∧
      ∀ X : Matrix n m ℂ, X = Mᵀ * X * N + W → X = S := by
  intro term S
  obtain ⟨C₁, r₁, hC₁, hr₁, hr₁', hb₁⟩ := frobenius_pow_bound M hM
  obtain ⟨C₂, r₂, hC₂, hr₂, hr₂', hb₂⟩ := frobenius_pow_bound N hN
  have hsand (X : Matrix n m ℂ) (k : ℕ) :
      ‖(Mᵀ) ^ k * X * N ^ k‖ ≤ C₁ * C₂ * ‖X‖ * (r₁ * r₂) ^ k := by
    calc ‖(Mᵀ) ^ k * X * N ^ k‖ ≤ ‖(Mᵀ) ^ k‖ * ‖X‖ * ‖N ^ k‖ :=
          (Matrix.frobenius_norm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
      _ = ‖M ^ k‖ * ‖X‖ * ‖N ^ k‖ := by
          rw [← Matrix.transpose_pow, Matrix.frobenius_norm_transpose]
      _ ≤ (C₁ * r₁ ^ k) * ‖X‖ * (C₂ * r₂ ^ k) := by
          gcongr
          · exact hb₁ k
          · exact hb₂ k
      _ = C₁ * C₂ * ‖X‖ * (r₁ * r₂) ^ k := by ring
  have hr0 : 0 ≤ r₁ * r₂ := mul_nonneg hr₁ hr₂
  have hr1 : r₁ * r₂ < 1 :=
    (mul_le_of_le_one_right hr₁ hr₂'.le).trans_lt hr₁'
  have hgeom : Summable (fun k : ℕ => C₁ * C₂ * ‖W‖ * (r₁ * r₂) ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hnorm : Summable (fun k : ℕ => ‖term k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => hsand W k) hgeom
  have hsum : HasSum term S := (Summable.of_norm hnorm).hasSum
  let L : Matrix n m ℂ →+ Matrix n m ℂ :=
    { toFun := fun X => Mᵀ * X * N
      map_zero' := by simp
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul] }
  have hL : Continuous L :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hshift : HasSum (fun k => term (k + 1)) (Mᵀ * S * N) := by
    have h := hsum.map L hL
    convert h using 1
    funext k
    change (Mᵀ) ^ (k + 1) * W * N ^ (k + 1) = Mᵀ * ((Mᵀ) ^ k * W * N ^ k) * N
    rw [pow_succ' (Mᵀ), pow_succ N]
    simp only [Matrix.mul_assoc]
  have hfix : S = Mᵀ * S * N + W := by
    have h := (hasSum_nat_add_iff 1).mp hshift
    have h0 : term 0 = W := by simp [term]
    rw [Finset.sum_range_one, h0] at h
    exact hsum.unique h
  refine ⟨hnorm, hsum, hfix, fun X hX => ?_⟩
  set D := X - S with hD
  have hDfix : D = Mᵀ * D * N := by
    calc D = (Mᵀ * X * N + W) - (Mᵀ * S * N + W) := by rw [← hX, ← hfix]
      _ = Mᵀ * D * N := by rw [hD, Matrix.mul_sub, Matrix.sub_mul]; abel
  have hiter (k : ℕ) : D = (Mᵀ) ^ k * D * N ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc D = (Mᵀ) ^ k * D * N ^ k := ih
        _ = (Mᵀ) ^ k * (Mᵀ * D * N) * N ^ k := by rw [← hDfix]
        _ = (Mᵀ) ^ (k + 1) * D * N ^ (k + 1) := by
          rw [pow_succ (Mᵀ), pow_succ' N]
          simp only [Matrix.mul_assoc]
  have hlim : Tendsto (fun k : ℕ => C₁ * C₂ * ‖D‖ * (r₁ * r₂) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (C₁ * C₂ * ‖D‖)
  have hle : ‖D‖ ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall fun k =>
    calc ‖D‖ = ‖(Mᵀ) ^ k * D * N ^ k‖ := by rw [← hiter k]
      _ ≤ C₁ * C₂ * ‖D‖ * (r₁ * r₂) ^ k := hsand D k)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end MathlibExt.Analysis.SteinEquation
