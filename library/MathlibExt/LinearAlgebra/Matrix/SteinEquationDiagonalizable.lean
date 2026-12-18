/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Explicit solution of the Stein equation for diagonalizable `A`

Let `A = T D S` with `S T = T S = 1` and `D = diag σ`, where `|σ i σ̄ j| < 1` for all `i, j`. For any
`Q`, put `B = S Q Sᴴ`, `Y i j = B i j / (1 - σ i σ̄ j)` and `X = T Y Tᴴ`. Then `X` solves the discrete
Lyapunov (Stein) equation `X = A X Aᴴ + Q`.

## Main declarations

* `Matrix.stein_equation_of_diagonalizable`
-/

@[expose] public section

namespace Matrix

/-- For `A = T diag(σ) S` with `S = T⁻¹` and `|σ i σ̄ j| < 1`, the matrix
`X = T (S Q Sᴴ ⊙ (1 - σ i σ̄ j)⁻¹) Tᴴ` satisfies `X = A X Aᴴ + Q`. -/
theorem stein_equation_of_diagonalizable
    {n : Type} [Fintype n] [DecidableEq n]
    (σ : n → ℂ) (S T Q : Matrix n n ℂ)
    (hST : S * T = 1) (hTS : T * S = 1)
    (hstable : ∀ i j, 1 > ‖σ i * star (σ j)‖) :
    let D : Matrix n n ℂ := Matrix.diagonal σ
    let M : Matrix n n ℂ := fun i j => (1 - σ i * star (σ j))⁻¹
    let A : Matrix n n ℂ := T * D * S
    let B : Matrix n n ℂ := S * Q * Matrix.conjTranspose S
    let Y : Matrix n n ℂ := fun i j => B i j * M i j
    let X : Matrix n n ℂ := T * Y * Matrix.conjTranspose T
    X = A * X * Matrix.conjTranspose A + Q := by
  let D : Matrix n n ℂ := Matrix.diagonal σ
  let M : Matrix n n ℂ := fun i j => (1 - σ i * star (σ j))⁻¹
  let B : Matrix n n ℂ := S * Q * Matrix.conjTranspose S
  let Y : Matrix n n ℂ := fun i j => B i j * M i j
  change
    T * Y * Matrix.conjTranspose T =
      (T * D * S) * (T * Y * Matrix.conjTranspose T) *
          Matrix.conjTranspose (T * D * S) + Q
  have hden (i j : n) : 1 - σ i * star (σ j) ≠ 0 := by
    intro hij
    have hz : σ i * star (σ j) = 1 := (sub_eq_zero.mp hij).symm
    have hh := hstable i j
    rw [hz] at hh
    norm_num at hh
  have hinv_formula (s t b : ℂ) (h : 1 - s * t ≠ 0) :
      b * (1 - s * t)⁻¹ =
        s * (b * (1 - s * t)⁻¹) * t + b := by
    field_simp [h]
    ring
  have hscalar (i j : n) :
      B i j * M i j =
        σ i * (B i j * M i j) * star (σ j) + B i j := by
    dsimp [M]
    exact hinv_formula (σ i) (star (σ j)) (B i j) (hden i j)
  have hdiag_left (Z : Matrix n n ℂ) (i j : n) :
      (D * Z) i j = σ i * Z i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [D]
    · intro b _ hbi
      have hib : i ≠ b := Ne.symm hbi
      simp [D, hib]
    · simp
  have hdiag_right (Z : Matrix n n ℂ) (i j : n) :
      (Z * Matrix.conjTranspose D) i j =
        Z i j * star (σ j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [D]
    · intro b _ hbj
      have hjb : j ≠ b := Ne.symm hbj
      simp [D, hjb]
    · simp
  have hY : Y = D * Y * Matrix.conjTranspose D + B := by
    ext i j
    change
      Y i j =
        (D * Y * Matrix.conjTranspose D) i j + B i j
    rw [hdiag_right, hdiag_left]
    simpa [Y] using hscalar i j
  have hSTc :
      Matrix.conjTranspose T * Matrix.conjTranspose S =
        (1 : Matrix n n ℂ) := by
    simpa using
      (congrArg (fun Z : Matrix n n ℂ => Matrix.conjTranspose Z) hST)
  have hTSc :
      Matrix.conjTranspose S * Matrix.conjTranspose T =
        (1 : Matrix n n ℂ) := by
    simpa using
      (congrArg (fun Z : Matrix n n ℂ => Matrix.conjTranspose Z) hTS)
  have hAdj :
      Matrix.conjTranspose (T * D * S) =
        Matrix.conjTranspose S * Matrix.conjTranspose D *
          Matrix.conjTranspose T := by
    simp only [Matrix.conjTranspose_mul]
    noncomm_ring
  have hAXA :
      (T * D * S) * (T * Y * Matrix.conjTranspose T) *
          Matrix.conjTranspose (T * D * S) =
        T * D * Y * Matrix.conjTranspose D * Matrix.conjTranspose T := by
    rw [hAdj]
    calc
      (T * D * S) * (T * Y * Matrix.conjTranspose T) *
            (Matrix.conjTranspose S * Matrix.conjTranspose D *
              Matrix.conjTranspose T) =
          T * D * (S * T) * Y *
              (Matrix.conjTranspose T * Matrix.conjTranspose S) *
            Matrix.conjTranspose D * Matrix.conjTranspose T := by
              noncomm_ring
      _ = T * D * Y * Matrix.conjTranspose D *
            Matrix.conjTranspose T := by
              rw [hST, hSTc]
              simp
  have hB : T * B * Matrix.conjTranspose T = Q := by
    change
      T * (S * Q * Matrix.conjTranspose S) * Matrix.conjTranspose T = Q
    calc
      T * (S * Q * Matrix.conjTranspose S) * Matrix.conjTranspose T =
          (T * S) * Q *
            (Matrix.conjTranspose S * Matrix.conjTranspose T) := by
              noncomm_ring
      _ = Q := by
        rw [hTS, hTSc]
        simp
  calc
    T * Y * Matrix.conjTranspose T =
        T * (D * Y * Matrix.conjTranspose D + B) *
          Matrix.conjTranspose T := by
            exact congrArg
              (fun Z : Matrix n n ℂ =>
                T * Z * Matrix.conjTranspose T) hY
    _ = T * D * Y * Matrix.conjTranspose D * Matrix.conjTranspose T +
          T * B * Matrix.conjTranspose T := by
            noncomm_ring
    _ = T * D * Y * Matrix.conjTranspose D * Matrix.conjTranspose T +
          Q := by
            rw [hB]
    _ = (T * D * S) * (T * Y * Matrix.conjTranspose T) *
          Matrix.conjTranspose (T * D * S) + Q := by
            exact
              (congrArg (fun Z : Matrix n n ℂ => Z + Q) hAXA).symm

end Matrix
