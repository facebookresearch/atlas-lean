/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing

/-!
# The Craig–Sakamoto determinant criterion

For real symmetric matrices, the determinant of the two-parameter pencil $I-sA-tB$ factors into
its two separate determinants precisely when $AB=0$. The matrices are not assumed to commute.

To see why the factors force $AB=0$, apply the determinant identity on the lines $t=s$ and
$t=-s$. Multiplying the identity at $x$ and $-x$ twice gives additivity of the fourth-power
traces. Adding the fourth-power formulas for $A+B$ and $A-B$ then forces the nonnegative terms
$\|AB\|_F^2$ and $\|AB+BA\|_F^2$ to vanish.

## Main results

* `Matrix.IsSymm.det_sub_smul_factor_iff`: the Craig–Sakamoto theorem.
-/

public section

namespace Matrix

open Polynomial

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem eval_reverse (M : Matrix n n ℝ) (x : ℝ) :
    M.charpolyRev.eval x = (1 - x • M).det := by
  rw [charpolyRev, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simpa [h, Matrix.smul_apply, smul_eq_mul] using mul_comm (M i j) x

-- A factorization along a line survives squaring all three matrices: multiply the identity
-- at x by that at −x. Agreement for positive squares determines the entire polynomial.
private theorem square_factor {M A B : Matrix n n ℝ}
    (h : M.charpolyRev = A.charpolyRev * B.charpolyRev) :
    (M ^ 2).charpolyRev = (A ^ 2).charpolyRev * (B ^ 2).charpolyRev := by
  have line (x : ℝ) : (1 - x • M).det = (1 - x • A).det * (1 - x • B).det := by
    simpa only [eval_mul, eval_reverse] using congrArg (eval x) h
  have product (X : Matrix n n ℝ) (x : ℝ) :
      (1 - x ^ 2 • X ^ 2).det = (1 - x • X).det * (1 - (-x) • X).det := by
    rw [← det_mul]; congr 1
    have hm : (x • X) * (x • X) = x ^ 2 • X ^ 2 := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, sq, sq]
    have alg (Z : Matrix n n ℝ) : 1 - Z * Z = (1 - Z) * (1 + Z) := by noncomm_ring
    rw [neg_smul, sub_neg_eq_add, ← hm]; exact alg _
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0 : ℝ)).mono
  intro y hy
  change ((M ^ 2).charpolyRev.eval y) = _
  rw [eval_mul, eval_reverse, eval_reverse, eval_reverse,
    ← Real.sq_sqrt (le_of_lt hy)]
  simp only [product, line]; ring

private theorem trace_fourth {M A B : Matrix n n ℝ}
    (h : ∀ x : ℝ, (1 - x • M).det = (1 - x • A).det * (1 - x • B).det) :
    (M ^ 4).trace = (A ^ 4).trace + (B ^ 4).trace := by
  have hp : M.charpolyRev = A.charpolyRev * B.charpolyRev := by
    apply Polynomial.funext; intro x; simpa only [eval_mul, eval_reverse] using h x
  have h4 := square_factor (square_factor hp)
  have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h4
  simp only [← pow_mul, mul_coeff_one, coeff_charpolyRev_eq_neg_trace,
    coeff_zero_eq_eval_zero, eval_charpolyRev, mul_one, one_mul] at hcoeff
  linarith

private theorem zero_of_fourths {A B : Matrix n n ℝ} (ha : A.IsSymm) (hb : B.IsSymm)
    (h₁ : ((A + B) ^ 4).trace = (A ^ 4).trace + (B ^ 4).trace)
    (h₂ : ((A - B) ^ 4).trace = (A ^ 4).trace + (B ^ 4).trace) : A * B = 0 := by
  let X := A ^ 2 + B ^ 2
  let Y := A * B + B * A
  have hpol : (A + B) ^ 4 + (A - B) ^ 4 = X ^ 2 + X ^ 2 + Y ^ 2 + Y ^ 2 := by
    dsimp only [X, Y]; noncomm_ring
  have hX : X ^ 2 = A ^ 4 + B ^ 4 + A ^ 2 * B ^ 2 + B ^ 2 * A ^ 2 := by
    dsimp only [X]; noncomm_ring
  have hY : Yᴴ = Y := by
    rw [conjTranspose_eq_transpose_of_trivial]; dsimp only [Y]
    rw [transpose_add, transpose_mul, transpose_mul, ha.eq, hb.eq, add_comm]
  have hAB : (A * B)ᴴ = B * A := by
    rw [conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      conjTranspose_eq_transpose_of_trivial, ha.eq, hb.eq]
  have htr : ((A * B)ᴴ * (A * B)).trace = (A ^ 2 * B ^ 2).trace := by
    rw [hAB, sq, sq, ← Matrix.mul_assoc (B * A) A B, Matrix.mul_assoc B A A,
      trace_mul_cycle B (A * A) B, trace_mul_comm (B * B)]
  have hy : 0 ≤ (Y ^ 2).trace := by
    simpa only [hY, sq] using (posSemidef_conjTranspose_mul_self Y).trace_nonneg
  have hx := (posSemidef_conjTranspose_mul_self (A * B)).trace_nonneg
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [htr] at hx ⊢
  have h := congrArg trace hpol
  simp only [trace_add, hX, h₁, h₂, trace_mul_comm (B ^ 2) (A ^ 2)] at h
  linarith

/-- **Craig–Sakamoto theorem.** For real symmetric matrices $A$ and $B$, the determinant of
$I-sA-tB$ equals $\det(I-sA)\det(I-tB)$ for every pair of real scalars exactly when $AB=0$.

Source: C.-K. Li, *A simple proof of the Craig–Sakamoto theorem*, Linear Algebra Appl. 321
(2000), 281–283, [DOI](https://doi.org/10.1016/S0024-3795(99)00095-6); read in the
[author's manuscript](https://cklixx.people.wm.edu/saka.pdf), Theorem 1, p. 1. -/
theorem IsSymm.det_sub_smul_factor_iff {A B : Matrix n n ℝ} (ha : A.IsSymm) (hb : B.IsSymm) :
    (∀ s t : ℝ, (1 - s • A - t • B).det = (1 - s • A).det * (1 - t • B).det) ↔ A * B = 0 := by
  constructor
  · intro h
    apply zero_of_fourths ha hb
    · apply trace_fourth; intro x; simpa only [smul_add, sub_add_eq_sub_sub] using h x x
    · have hneg := trace_fourth (M := A - B) (A := A) (B := -B) (fun x ↦ by
        simpa only [smul_sub, sub_sub_eq_add_sub, smul_neg, neg_smul, sub_neg_eq_add,
          sub_add_eq_add_sub] using h x (-x))
      simpa only [(show Even 4 from ⟨2, rfl⟩).neg_pow] using hneg
  · intro h s t
    rw [← det_mul]; congr 1
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      h, smul_zero, sub_zero]

end Matrix
