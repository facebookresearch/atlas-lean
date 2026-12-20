/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

/-!
# Exact covariance balance for affine jump processes

Testing the stationary jump generator on a centered coordinate product gives a matrix
Lyapunov equation. The noise matrix is computed from the jump vectors, not supplied as a
covariance. Only second moments are required.
-/

@[expose] public section

open MeasureTheory Matrix

namespace ProbabilityTheory

/-- **A centered factor computes covariance.** If `A` and `B` are square-integrable on a
probability space, the integral of `(A - E[A]) B` equals their covariance; centering `B` again
is unnecessary.

Sources: derived from Mathlib's `ProbabilityTheory.covariance_eq_sub` by linearity. -/
lemma integral_centered_mul_eq_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Ω → ℝ} (hA : MemLp A 2 P) (hB : MemLp B 2 P) :
    ∫ w, (A w - ∫ z, A z ∂P) * B w ∂P = covariance A B P := by
  simp_rw [sub_mul]
  rw [integral_sub, integral_const_mul, covariance_eq_sub hA hB]
  · rfl
  · exact hA.integrable_mul hB
  · exact (hB.integrable (by simp)).const_mul _

/-- **Covariance balance for a finite family of affine jumps.** On a probability space let
`X i` be square-integrable real coordinates and `a p` square-integrable jump intensities, with
jump vector `S · p` for event `p`. Assume each intensity is the affine function
`c p + ∑ i, B p i * X i`, and the expected jump generator vanishes on every centered coordinate
product. Then for `J = S B`, `C i j = Cov(X i, X j)` and the vector `f` of mean intensities,
`J C + C Jᵀ + S diag(f) Sᵀ = 0`. The identity is algebraic and does not require a sign
assumption on the affine functions. Both index types are finite and the jump vectors are constant.

Sources: Filatova, Popović and Grima, *Bulletin of Mathematical Biology* 83 (2021), art. 3,
§2.2, Eq. (5), https://doi.org/10.1007/s11538-020-00827-7; the finite affine version is
derived here by expanding the jump of a centered product. -/
theorem covariance_balance_of_affine_jumps {Ω I R : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype I] [Fintype R] [DecidableEq R]
    (X : I → Ω → ℝ) (a : R → Ω → ℝ) (S : Matrix I R ℝ) (B : Matrix R I ℝ) (c : R → ℝ)
    (hX : ∀ i, MemLp (X i) 2 P) (ha : ∀ p, MemLp (a p) 2 P)
    (hlin : ∀ p w, a p w = c p + ∑ i, B p i * X i w)
    (hstat : ∀ i j, ∫ w, ∑ p, a p w *
      (((X i w - ∫ z, X i z ∂P) + S i p) * ((X j w - ∫ z, X j z ∂P) + S j p) -
        (X i w - ∫ z, X i z ∂P) * (X j w - ∫ z, X j z ∂P)) ∂P = 0) :
    let C : Matrix I I ℝ := Matrix.of fun i j => covariance (X i) (X j) P
    let J := S * B
    J * C + C * J.transpose + S * diagonal (fun p => ∫ w, a p w ∂P) * S.transpose = 0 := by
  classical
  let C : Matrix I I ℝ := Matrix.of fun i j => covariance (X i) (X j) P
  let U : Matrix R I ℝ := Matrix.of fun p j => covariance (a p) (X j) P
  have hu : U = B * C := by
    ext p j
    change covariance (a p) (X j) P = ∑ i, B p i * covariance (X i) (X j) P
    rw [show a p = (fun w => c p + ∑ i, B p i * X i w) from funext (hlin p)]
    have hterm (i : I) : MemLp (fun w => B p i * X i w) 2 P := (hX i).const_mul _
    have hsum : MemLp (fun w => ∑ i, B p i * X i w) 2 P :=
      memLp_finsetSum Finset.univ (fun i _ => hterm i)
    rw [covariance_const_add_left (hsum.integrable (by simp)),
      covariance_fun_sum_left hterm (hX j)]
    simp only [covariance_const_mul_left]
  have hC : C.transpose = C := by
    ext i j
    exact covariance_comm _ _
  change (S * B) * C + C * (S * B).transpose + _ = 0
  rw [Matrix.mul_assoc S B C, ← hu,
    show C * (S * B).transpose = (S * U).transpose by
      rw [hu, ← Matrix.mul_assoc, Matrix.transpose_mul (S * B) C, hC]]
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply]
  simp only [Matrix.mul_apply, Matrix.diagonal, Matrix.of_apply, mul_ite, mul_zero,
    Fintype.sum_ite_eq', U, Matrix.transpose_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  let Z (i : I) := fun w => X i w - ∫ z, X i z ∂P
  have hZ (i : I) : MemLp (Z i) 2 P := (hX i).sub (memLp_const _)
  let F (p : R) := fun w => S i p * (Z j w * a p w) + S j p * (Z i w * a p w) +
    (S i p * S j p) * a p w
  have hF (p : R) : Integrable (F p) P :=
    ((((hZ j).integrable_mul (ha p)).const_mul _).add
      (((hZ i).integrable_mul (ha p)).const_mul _)).add (((ha p).integrable (by simp)).const_mul _)
  calc _ = ∑ p, ∫ w, F p w ∂P := by
          apply Finset.sum_congr rfl
          intro p _
          unfold F
          rw [integral_add, integral_add]
          · simp only [integral_const_mul, Z, integral_centered_mul_eq_covariance (hX j) (ha p),
              integral_centered_mul_eq_covariance (hX i) (ha p), covariance_comm (a p)]
            ring
          · exact ((hZ j).integrable_mul (ha p)).const_mul _
          · exact ((hZ i).integrable_mul (ha p)).const_mul _
          · exact ((((hZ j).integrable_mul (ha p)).const_mul _).add
              (((hZ i).integrable_mul (ha p)).const_mul _))
          · exact ((ha p).integrable (by simp)).const_mul _
       _ = ∫ w, ∑ p, F p w ∂P := (integral_finsetSum _ fun p _ => hF p).symm
       _ = 0 := by
          convert hstat i j using 1
          congr 1
          funext w
          apply Finset.sum_congr rfl
          intro p _
          dsimp [F, Z]
          ring

end ProbabilityTheory
