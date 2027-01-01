/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Determinants for matrices with a rank-one commutation relation

Let `M` and `L` be square complex matrices with `L * M - M * L = 1 - J`, where `J` is the all-ones
matrix `onesMatrix`, and let `detXAdd M` be the polynomial `det (X + M)`. For invertible
`1 - b₁ • L` and `1 - b₂ • L` with inverses `U₁` and `U₂`, the polynomials `detXAdd` of `M`,
`M - b₁ • U₁`, `M - b₂ • U₂` and `M - b₁ • U₁ - b₂ • U₂`, together with the derivatives of the
second and third one, satisfy a quadratic identity (`detXAdd_jacobi`).
-/

noncomputable section

open Matrix Polynomial

namespace SecantConjecture

variable {n : ℕ}

/-- The all-ones matrix. -/
@[expose] public def onesMatrix : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun _ _ => 1

/-- The sum of the entries of a matrix. -/
@[expose] public def entrySum (M : Matrix (Fin n) (Fin n) ℂ) : ℂ := ∑ i, ∑ j, M i j

lemma entrySum_add (M N : Matrix (Fin n) (Fin n) ℂ) :
    entrySum (M + N) = entrySum M + entrySum N := by
  simp [entrySum, Finset.sum_add_distrib]
lemma entrySum_sub (M N : Matrix (Fin n) (Fin n) ℂ) :
    entrySum (M - N) = entrySum M - entrySum N := by
  simp [entrySum, Finset.sum_sub_distrib]

/-- Scaling a matrix by `c` multiplies the sum of its entries by `c`. -/
public lemma entrySum_smul (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    entrySum (c • M) = c * entrySum M := by
  simp [entrySum, Finset.mul_sum]
lemma entrySum_mul_onesMatrix_mul (M N : Matrix (Fin n) (Fin n) ℂ) :
    entrySum (M * onesMatrix * N) = entrySum M * entrySum N := by
  simp only [entrySum, Matrix.mul_apply, onesMatrix, of_apply, mul_one]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

lemma entrySum_mul (B X : Matrix (Fin n) (Fin n) ℂ) :
    entrySum (B * X) = ∑ k, (∑ l, B l k) * ∑ s, X k s := by
  simp only [entrySum, Matrix.mul_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  calc ∑ i, ∑ j, ∑ k, B i k * X k j = ∑ i, ∑ k, ∑ j, B i k * X k j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, B i k * X k j := Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ i, B i k * X k j := Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = _ := by
      rfl

/-- The determinant of a perturbation of rank two. -/
lemma det_sub_mul_onesMatrix_sub (A P Q B : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A.det) :
    (A - P * onesMatrix - Q * onesMatrix * B).det = A.det *
      ((1 - entrySum (A⁻¹ * P)) * (1 - entrySum (B * A⁻¹ * Q)) - entrySum (A⁻¹ * Q) *
        entrySum (B * A⁻¹ * P)) := by
  set U : Matrix (Fin n) (Fin 2) ℂ := Matrix.of fun i j => if j = 0 then ∑ k, P i k else ∑ k, Q i k
  set V : Matrix (Fin 2) (Fin n) ℂ := Matrix.of fun i j => if i = 0 then 1 else ∑ k, B k j
  have h1 : A - P * onesMatrix - Q * onesMatrix * B = A * (1 - (A⁻¹ * U) * V) := by
    rw [mul_sub, mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA,
      Matrix.one_mul, sub_sub]
    congr 1
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, onesMatrix, of_apply, mul_one, Fin.sum_univ_two,
      U, V, Fin.isValue, ite_true, one_ne_zero, ite_false]
    rw [Finset.mul_sum]
  rw [h1, Matrix.det_mul, Matrix.det_one_sub_mul_comm, Matrix.det_fin_two]
  congr 1
  have h00 : (V * (A⁻¹ * U)) 0 0 = entrySum (A⁻¹ * P) := by
    simp only [entrySum, Matrix.mul_apply, U, V, of_apply, ite_true, one_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have h01 : (V * (A⁻¹ * U)) 0 1 = entrySum (A⁻¹ * Q) := by
    simp only [entrySum, Matrix.mul_apply, U, V, of_apply, ite_true, one_mul, Finset.mul_sum,
      one_ne_zero, ite_false, Fin.isValue]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hU0 : ∀ k, (A⁻¹ * U) k 0 = ∑ s, (A⁻¹ * P) k s := by
    intro k
    simp only [Matrix.mul_apply, U, of_apply, ite_true, Finset.mul_sum]
    exact Finset.sum_comm
  have hU1 : ∀ k, (A⁻¹ * U) k 1 = ∑ s, (A⁻¹ * Q) k s := by
    intro k
    simp only [Matrix.mul_apply, U, of_apply, one_ne_zero, ite_false, Fin.isValue, Finset.mul_sum]
    exact Finset.sum_comm
  have h10 : (V * (A⁻¹ * U)) 1 0 = entrySum (B * A⁻¹ * P) := by
    rw [Matrix.mul_assoc B, entrySum_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hU0]; simp [V]
  have h11 : (V * (A⁻¹ * U)) 1 1 = entrySum (B * A⁻¹ * Q) := by
    rw [Matrix.mul_assoc B, entrySum_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hU1]; simp [V]
  simp only [Matrix.sub_apply, h00, h01, h10, h11, Matrix.one_apply_eq, Fin.isValue,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
  ring

/-- For invertible `A` and all-ones `J`, `det (A - P J)` is `det A * (1 - entrySum (A⁻¹ P))`. -/
public lemma det_sub_mul_onesMatrix (A P : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A.det) :
    (A - P * onesMatrix).det = A.det * (1 - entrySum (A⁻¹ * P)) := by
  have h := det_sub_mul_onesMatrix_sub A P 0 0 hA
  simpa [entrySum] using h

section CM

variable {A L U₁ U₂ : Matrix (Fin n) (Fin n) ℂ} {b₁ b₂ : ℂ}

/-- The commutator of `1 - b • L` with `A`. -/
lemma one_sub_smul_mul (hLA : L * A - A * L = 1 - onesMatrix) (b : ℂ) :
    (1 - b • L) * A = A * (1 - b • L) + b • (onesMatrix - 1) := by
  have : L * A = A * L + (1 - onesMatrix) := by rw [← hLA]; abel
  rw [sub_mul, one_mul, smul_mul_assoc, this, mul_sub, mul_one, mul_smul_comm, smul_add, smul_sub,
    smul_sub]
  abel

/-- If `L A - A L = 1 - J` and `(1 - b₁ L) U₁ = 1`, then `det (A - b₁ U₁) = det (A - b₁ U₁ J)`. -/
public lemma det_sub_smul_resolvent (hLA : L * A - A * L = 1 - onesMatrix)
    (h₁ : (1 - b₁ • L) * U₁ = 1) : (A - b₁ • U₁).det = (A - (b₁ • U₁) * onesMatrix).det := by
  have h : (1 - b₁ • L) * (A - (b₁ • U₁) * onesMatrix) * U₁ = A - b₁ • U₁ := by
    rw [mul_sub, one_sub_smul_mul hLA, smul_mul_assoc, mul_smul_comm, ← mul_assoc _ U₁, h₁, one_mul,
      smul_sub, sub_mul, add_mul, mul_assoc A, h₁, mul_one, sub_mul, smul_mul_assoc, smul_mul_assoc,
      one_mul]
    abel
  rw [← h, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, h₁, Matrix.det_one,
    one_mul]

lemma det_sub_smul_sub_smul (hLA : L * A - A * L = 1 - onesMatrix) (h₁ : (1 - b₁ • L) * U₁ = 1)
    (h₁' : U₁ * (1 - b₁ • L) = 1) (h₂ : (1 - b₂ • L) * U₂ = 1) :
    (A - b₁ • U₁ - b₂ • U₂).det =
      (A - (b₁ • U₁) * onesMatrix - (b₂ • (U₁ * U₂)) * onesMatrix * (1 - b₁ • L)).det := by
  set V₁ := 1 - b₁ • L with hV₁
  set V₂ := 1 - b₂ • L with hV₂
  have hV : V₁ * V₂ = V₂ * V₁ := by
    simp only [hV₁, hV₂, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_sub, smul_smul, mul_comm b₁ b₂]
    abel
  have hc1 : V₁ * A = A * V₁ + b₁ • (onesMatrix - 1) := one_sub_smul_mul hLA b₁
  have hc2 : V₂ * A = A * V₂ + b₂ • (onesMatrix - 1) := one_sub_smul_mul hLA b₂
  have h : V₂ * V₁ * (A - (b₁ • U₁) * onesMatrix - (b₂ • (U₁ * U₂)) * onesMatrix * V₁) * (U₁ * U₂) =
      A - b₁ • U₁ - b₂ • U₂ := by
    have hU : V₂ * U₁ = U₁ * V₂ := by
      calc V₂ * U₁ = U₁ * V₁ * V₂ * U₁ := by rw [h₁', one_mul]
        _ = U₁ * V₂ * (V₁ * U₁) := by rw [mul_assoc U₁, hV]; simp only [mul_assoc]
        _ = U₁ * V₂ := by rw [h₁, mul_one]
    have e1 : V₂ * V₁ * A = A * (V₂ * V₁) + b₂ • ((onesMatrix - 1) * V₁) + b₁ •
        (V₂ * (onesMatrix - 1)) := by
      rw [mul_assoc, hc1, mul_add, ← mul_assoc, hc2, add_mul, mul_smul_comm, smul_mul_assoc,
        mul_assoc A]
    have e2 : V₂ * V₁ * (U₁ * U₂) = 1 := by
      rw [mul_assoc, ← mul_assoc V₁, h₁, one_mul, h₂]
    have e3 : V₁ * (U₁ * U₂) = U₂ := by rw [← mul_assoc, h₁, one_mul]
    have e4 : V₂ * (U₁ * U₂) = U₁ := by rw [← mul_assoc, hU, mul_assoc, h₂, mul_one]
    have e5 : V₂ * V₁ * U₁ = V₂ := by rw [mul_assoc, h₁, mul_one]
    calc V₂ * V₁ * (A - (b₁ • U₁) * onesMatrix - (b₂ • (U₁ * U₂)) * onesMatrix * V₁) * (U₁ * U₂)
        = V₂ * V₁ * A * (U₁ * U₂) - b₁ • (V₂ * V₁ * U₁ * onesMatrix * (U₁ * U₂)) -
            b₂ • (V₂ * V₁ * (U₁ * U₂) * onesMatrix * (V₁ * (U₁ * U₂))) := by
          simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
      _ = A - b₁ • U₁ - b₂ • U₂ := by
          rw [e1, e2, e5, e3, add_mul, add_mul, mul_assoc A, e2, mul_one, smul_mul_assoc,
            smul_mul_assoc, mul_assoc _ V₁, e3, mul_sub, mul_one, sub_mul, sub_mul, e4, one_mul,
            one_mul, smul_sub, smul_sub]
          abel
  rw [← h, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul]
  have : V₂ * V₁ * (U₁ * U₂) = 1 := by
    rw [mul_assoc, ← mul_assoc V₁, h₁, one_mul, h₂]
  rw [this, Matrix.det_one, one_mul]

/-- The quadratic identity at a point where `A` is invertible. -/
lemma key_identity (hLA : L * A - A * L = 1 - onesMatrix) (h₁ : (1 - b₁ • L) * U₁ = 1)
    (h₁' : U₁ * (1 - b₁ • L) = 1) (h₂ : (1 - b₂ • L) * U₂ = 1) (h₂' : U₂ * (1 - b₂ • L) = 1)
    (hA : IsUnit A.det) :
    (b₁ - b₂) * (A - b₁ • U₁ - b₂ • U₂).det = A.det * ((b₁ - b₂) *
      ((1 - b₁ * entrySum (A⁻¹ * U₁)) * (1 - b₂ * entrySum (A⁻¹ * U₂))) -
      b₁ * b₂ * (b₁ * entrySum (A⁻¹ * A⁻¹ * U₁) * (1 - b₂ * entrySum (A⁻¹ * U₂)) -
        b₂ * entrySum (A⁻¹ * A⁻¹ * U₂) * (1 - b₁ * entrySum (A⁻¹ * U₁)))) := by
  set V₁ := 1 - b₁ • L with hV₁
  have hc1 : V₁ * A = A * V₁ + b₁ • (onesMatrix - 1) := one_sub_smul_mul hLA b₁
  have hi1 := Matrix.nonsing_inv_mul _ hA
  have hi2 := Matrix.mul_nonsing_inv _ hA
  -- `V₁ A⁻¹ = A⁻¹ V₁ - b₁ A⁻¹ (J - 1) A⁻¹`
  have hc : V₁ * A⁻¹ = A⁻¹ * V₁ - b₁ • (A⁻¹ * onesMatrix * A⁻¹) + b₁ • (A⁻¹ * A⁻¹) := by
    have : A⁻¹ * (V₁ * A) * A⁻¹ = A⁻¹ * V₁ := by
      rw [mul_assoc, mul_assoc, hi2, mul_one]
    rw [← this, hc1, mul_add, add_mul, ← mul_assoc, hi1, one_mul, mul_smul_comm, smul_mul_assoc,
      mul_sub, sub_mul (A⁻¹ * onesMatrix), mul_one, smul_sub]
    abel
  -- partial fractions
  have hU : U₂ * V₁ = V₁ * U₂ := by
    have hV : V₁ * (1 - b₂ • L) = (1 - b₂ • L) * V₁ := by
      simp only [hV₁, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
        smul_sub, smul_smul, mul_comm b₁ b₂]
      abel
    calc U₂ * V₁ = U₂ * V₁ * ((1 - b₂ • L) * U₂) := by rw [h₂, mul_one]
      _ = U₂ * (V₁ * (1 - b₂ • L)) * U₂ := by simp only [mul_assoc]
      _ = U₂ * (1 - b₂ • L) * (V₁ * U₂) := by rw [hV]; simp only [mul_assoc]
      _ = V₁ * U₂ := by rw [h₂', one_mul]
  have hpf : (b₁ - b₂) • (U₁ * U₂) = b₁ • U₁ - b₂ • U₂ := by
    have h3 : b₁ • (1 - b₂ • L) - b₂ • V₁ = (b₁ - b₂) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [hV₁, smul_sub, smul_sub, smul_smul, smul_smul, mul_comm b₂ b₁, sub_smul]; abel
    calc (b₁ - b₂) • (U₁ * U₂) = U₁ * U₂ * ((b₁ - b₂) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
          rw [mul_smul_comm, mul_one]
      _ = b₁ • (U₁ * (U₂ * (1 - b₂ • L))) - b₂ • (U₁ * (U₂ * V₁)) := by
          rw [← h3, mul_sub, mul_smul_comm, mul_smul_comm, mul_assoc, mul_assoc]
      _ = b₁ • U₁ - b₂ • U₂ := by rw [h₂', mul_one, hU, ← mul_assoc, h₁', one_mul]
  have hK : (b₁ - b₂) * entrySum (A⁻¹ * (U₁ * U₂)) = b₁ * entrySum (A⁻¹ * U₁) - b₂ *
      entrySum (A⁻¹ * U₂) := by
    rw [← entrySum_smul, ← mul_smul_comm, hpf, mul_sub, mul_smul_comm, mul_smul_comm, entrySum_sub,
      entrySum_smul, entrySum_smul]
  have hL : (b₁ - b₂) * entrySum (A⁻¹ * A⁻¹ * (U₁ * U₂)) =
      b₁ * entrySum (A⁻¹ * A⁻¹ * U₁) - b₂ * entrySum (A⁻¹ * A⁻¹ * U₂) := by
    rw [← entrySum_smul, ← mul_smul_comm, hpf, mul_sub, mul_smul_comm, mul_smul_comm, entrySum_sub,
      entrySum_smul, entrySum_smul]
  have h4 : entrySum (V₁ * A⁻¹ * (b₂ • (U₁ * U₂))) = b₂ * (entrySum (A⁻¹ * U₂) -
      b₁ * (entrySum A⁻¹ * entrySum (A⁻¹ * (U₁ * U₂))) + b₁ *
        entrySum (A⁻¹ * A⁻¹ * (U₁ * U₂))) := by
    rw [mul_smul_comm, entrySum_smul, hc, add_mul, sub_mul, entrySum_add, entrySum_sub,
      smul_mul_assoc, entrySum_smul, smul_mul_assoc, entrySum_smul, mul_assoc (A⁻¹ * onesMatrix),
      entrySum_mul_onesMatrix_mul, mul_assoc A⁻¹ V₁, ← mul_assoc V₁, h₁, one_mul]
  have h5 : entrySum (V₁ * A⁻¹ * (b₁ • U₁)) = b₁ * (entrySum A⁻¹ -
      b₁ * (entrySum A⁻¹ * entrySum (A⁻¹ * U₁)) + b₁ * entrySum (A⁻¹ * A⁻¹ * U₁)) := by
    rw [mul_smul_comm, entrySum_smul, hc, add_mul, sub_mul, entrySum_add, entrySum_sub,
      smul_mul_assoc, entrySum_smul, smul_mul_assoc, entrySum_smul, mul_assoc (A⁻¹ * onesMatrix),
      entrySum_mul_onesMatrix_mul, mul_assoc A⁻¹ V₁, h₁, mul_one]
  rw [det_sub_smul_sub_smul hLA h₁ h₁' h₂, det_sub_mul_onesMatrix_sub A _ _ _ hA, h4, h5,
    mul_smul_comm, mul_smul_comm, entrySum_smul, entrySum_smul]
  linear_combination A.det * (-b₁ * b₂ * (1 - b₁ * entrySum (A⁻¹ * U₁))) * hL -
    A.det * (b₁ ^ 2 * b₂ * entrySum (A⁻¹ * A⁻¹ * U₁)) * hK

end CM

/-! ### Derivative in the spectral variable -/

/-- The polynomial `det (X + M)`. -/
@[expose] public def detXAdd (M : Matrix (Fin n) (Fin n) ℂ) : ℂ[X] := (-M).charpoly

/-- The value of `detXAdd M` at `u` is `det (u + M)`: a corollary of `Matrix.eval_charpoly`. -/
public lemma detXAdd_eval (M : Matrix (Fin n) (Fin n) ℂ) (u : ℂ) :
    (detXAdd M).eval u = (u • (1 : Matrix (Fin n) (Fin n) ℂ) + M).det := by
  rw [detXAdd, Matrix.eval_charpoly, sub_neg_eq_add, Matrix.scalar_apply,
    Matrix.smul_one_eq_diagonal]

/-- The polynomial `det (X + M)` is nonzero: a corollary of `Matrix.charpoly_monic`. -/
public lemma detXAdd_ne_zero (M : Matrix (Fin n) (Fin n) ℂ) :
    detXAdd M ≠ 0 := (Matrix.charpoly_monic _).ne_zero

/-- The polynomial matrix `X + M`. -/
def xAddMatrix (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ[X] :=
  (X : ℂ[X]) • (1 : Matrix (Fin n) (Fin n) ℂ[X]) + M.map C

lemma xAddMatrix_map (M : Matrix (Fin n) (Fin n) ℂ) (u : ℂ) :
    (xAddMatrix M).map (evalRingHom u) = u • (1 : Matrix (Fin n) (Fin n) ℂ) + M := by
  ext i j
  simp only [xAddMatrix, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, coe_evalRingHom, eval_add, eval_mul, eval_X, eval_C]
  split_ifs <;> simp

lemma xAddMatrix_det (M : Matrix (Fin n) (Fin n) ℂ) : (xAddMatrix M).det = detXAdd M := by
  apply Polynomial.funext
  intro u
  rw [detXAdd_eval, ← xAddMatrix_map M u, ← coe_evalRingHom, RingHom.map_det]
  rfl

lemma adjugate_xAddMatrix_map (M : Matrix (Fin n) (Fin n) ℂ) (u : ℂ) :
    (xAddMatrix M).adjugate.map (evalRingHom u) =
      (u • (1 : Matrix (Fin n) (Fin n) ℂ) + M).adjugate := by
  rw [← xAddMatrix_map M u]
  exact RingHom.map_adjugate _ _

lemma derivative_adjugate_xAddMatrix (M : Matrix (Fin n) (Fin n) ℂ) :
    (xAddMatrix M).adjugate + xAddMatrix M * (xAddMatrix M).adjugate.map derivative =
      (derivative (detXAdd M)) • 1 := by
  have h := Matrix.mul_adjugate (xAddMatrix M)
  have h2 := congrArg (fun K : Matrix (Fin n) (Fin n) ℂ[X] => K.map derivative) h
  have h3 : (xAddMatrix M * (xAddMatrix M).adjugate).map derivative =
      (xAddMatrix M).adjugate + xAddMatrix M * (xAddMatrix M).adjugate.map derivative := by
    ext1 i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, derivative_sum, derivative_mul,
      Finset.sum_add_distrib]
    congr 1
    have : ∀ k, derivative (xAddMatrix M i k) = if i = k then 1 else 0 := by
      intro k
      simp only [xAddMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Matrix.map_apply, derivative_add, derivative_C, add_zero]
      split_ifs <;> simp
    simp [this]
  rw [← h3, h2, xAddMatrix_det]
  ext1 i j
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

lemma derivative_detXAdd (M L U : Matrix (Fin n) (Fin n) ℂ) (b : ℂ)
    (hLM : L * M - M * L = 1 - onesMatrix) (hU : (1 - b • L) * U = 1) (u : ℂ)
    (hA : IsUnit (u • (1 : Matrix (Fin n) (Fin n) ℂ) + M).det) :
    (derivative (detXAdd (M - b • U))).eval u =
      (derivative (detXAdd M)).eval u *
        (1 - b * entrySum ((u • (1 : Matrix (Fin n) (Fin n) ℂ) + M)⁻¹ * U)) +
      b * (detXAdd M).eval u * entrySum ((u • (1 : Matrix (Fin n) (Fin n) ℂ) + M)⁻¹ *
        (u • (1 : Matrix (Fin n) (Fin n) ℂ) + M)⁻¹ * U) := by
  set N : ℂ[X] := ∑ i, ∑ j, ((xAddMatrix M).adjugate * U.map C) i j with hN
  have hNe : ∀ v, N.eval v = entrySum ((v • (1 : Matrix (Fin n) (Fin n) ℂ) + M).adjugate * U) := by
    intro v
    simp only [hN, eval_finsetSum, entrySum, Matrix.mul_apply, Matrix.map_apply, eval_mul, eval_C]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    have := congrFun (congrFun (adjugate_xAddMatrix_map M v) i) k
    rw [← this]; rfl
  have hinv : ∀ A : Matrix (Fin n) (Fin n) ℂ, IsUnit A.det → A.adjugate = A.det • A⁻¹ := by
    intro A hA
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hA, one_smul]
  have hP : detXAdd (M - b • U) = detXAdd M - C b * N := by
    have h1 : detXAdd M * (detXAdd (M - b • U) - (detXAdd M - C b * N)) = 0 := by
      apply Polynomial.funext
      intro v
      rw [eval_mul, eval_zero, mul_eq_zero]
      by_cases hv : (detXAdd M).eval v = 0
      · exact Or.inl hv
      right
      rw [detXAdd_eval] at hv
      have hu : IsUnit (v • (1 : Matrix (Fin n) (Fin n) ℂ) + M).det := isUnit_iff_ne_zero.mpr hv
      have hLA : L * (v • (1 : Matrix (Fin n) (Fin n) ℂ) + M) -
          (v • (1 : Matrix (Fin n) (Fin n) ℂ) + M) * L = 1 - onesMatrix := by
        rw [← hLM, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]; abel
      have e : v • (1 : Matrix (Fin n) (Fin n) ℂ) + (M - b • U) =
          v • (1 : Matrix (Fin n) (Fin n) ℂ) + M - b • U := by abel
      rw [eval_sub, eval_sub, eval_mul, eval_C, detXAdd_eval, detXAdd_eval, hNe, e,
        det_sub_smul_resolvent hLA hU, det_sub_mul_onesMatrix _ _ hu, hinv _ hu, smul_mul_assoc,
        entrySum_smul, mul_smul_comm, entrySum_smul]
      ring
    have := (mul_eq_zero.mp h1).resolve_left (detXAdd_ne_zero M)
    exact sub_eq_zero.mp this
  set A := u • (1 : Matrix (Fin n) (Fin n) ℂ) + M with hAdef
  have hD : ((xAddMatrix M).adjugate.map derivative).map (evalRingHom u) =
      (derivative (detXAdd M)).eval u • A⁻¹ - A.det • (A⁻¹ * A⁻¹) := by
    have h2 := congrArg (fun K : Matrix (Fin n) (Fin n) ℂ[X] => K.map (evalRingHom u))
        (derivative_adjugate_xAddMatrix M)
    have h3 : ((xAddMatrix M).adjugate + xAddMatrix M * (xAddMatrix M).adjugate.map derivative).map
        (evalRingHom u) =
        A.adjugate + A * ((xAddMatrix M).adjugate.map derivative).map (evalRingHom u) := by
      rw [Matrix.map_add _ (fun a b => map_add _ a b), Matrix.map_mul, adjugate_xAddMatrix_map,
        xAddMatrix_map]
    have h4 : ((derivative (detXAdd M)) • (1 : Matrix (Fin n) (Fin n) ℂ[X])).map (evalRingHom u) =
        (derivative (detXAdd M)).eval u • 1 := by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [h3, h4, hinv A hA] at h2
    have h5 := congrArg (fun K => A⁻¹ * K) h2
    simp only [mul_add, mul_smul_comm, ← mul_assoc, Matrix.nonsing_inv_mul _ hA, one_mul,
      mul_one] at h5
    rw [← h5]; abel
  have hN' : (derivative N).eval u =
      entrySum (((xAddMatrix M).adjugate.map derivative).map (evalRingHom u) * U) := by
    simp only [hN, derivative_sum, eval_finsetSum, entrySum, Matrix.mul_apply, Matrix.map_apply,
      derivative_mul, derivative_C, mul_zero, add_zero, eval_mul, eval_C, coe_evalRingHom]
  rw [hP, derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C, hN', hD, sub_mul,
    entrySum_sub, smul_mul_assoc, smul_mul_assoc, entrySum_smul, entrySum_smul, detXAdd_eval]
  ring

/-- The quadratic identity of the module docstring, for `L * M - M * L = 1 - J`. -/
public lemma detXAdd_jacobi (M L U₁ U₂ : Matrix (Fin n) (Fin n) ℂ) (b₁ b₂ : ℂ)
    (hLM : L * M - M * L = 1 - onesMatrix) (h₁ : (1 - b₁ • L) * U₁ = 1)
    (h₁' : U₁ * (1 - b₁ • L) = 1) (h₂ : (1 - b₂ • L) * U₂ = 1) (h₂' : U₂ * (1 - b₂ • L) = 1) :
    C (b₁ - b₂) * detXAdd (M - b₁ • U₁ - b₂ • U₂) * detXAdd M =
      C b₁ * detXAdd (M - b₁ • U₁) *
          (detXAdd (M - b₂ • U₂) + C b₂ * derivative (detXAdd (M - b₂ • U₂))) -
        C b₂ * detXAdd (M - b₂ • U₂) *
          (detXAdd (M - b₁ • U₁) + C b₁ * derivative (detXAdd (M - b₁ • U₁))) := by
  rw [← sub_eq_zero]
  refine (mul_eq_zero.mp (?_ : detXAdd M * _ = 0)).resolve_left (detXAdd_ne_zero M)
  apply Polynomial.funext
  intro v
  rw [eval_mul, eval_zero, mul_eq_zero]
  by_cases hv : (detXAdd M).eval v = 0
  · exact Or.inl hv
  right
  have hv' := hv
  rw [detXAdd_eval] at hv
  have hu : IsUnit (v • (1 : Matrix (Fin n) (Fin n) ℂ) + M).det := isUnit_iff_ne_zero.mpr hv
  have hLA : L * (v • (1 : Matrix (Fin n) (Fin n) ℂ) + M) -
      (v • (1 : Matrix (Fin n) (Fin n) ℂ) + M) * L = 1 - onesMatrix := by
    rw [← hLM, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]; abel
  have hd1 := derivative_detXAdd M L U₁ b₁ hLM h₁ v hu
  have hd2 := derivative_detXAdd M L U₂ b₂ hLM h₂ v hu
  have hk := key_identity hLA h₁ h₁' h₂ h₂' hu
  have e1 : (detXAdd (M - b₁ • U₁)).eval v = (detXAdd M).eval v *
      (1 - b₁ * entrySum ((v • (1 : Matrix (Fin n) (Fin n) ℂ) + M)⁻¹ * U₁)) := by
    rw [detXAdd_eval, detXAdd_eval, ← add_sub_assoc, det_sub_smul_resolvent hLA h₁,
      det_sub_mul_onesMatrix _ _ hu, mul_smul_comm, entrySum_smul]
  have e2 : (detXAdd (M - b₂ • U₂)).eval v = (detXAdd M).eval v *
      (1 - b₂ * entrySum ((v • (1 : Matrix (Fin n) (Fin n) ℂ) + M)⁻¹ * U₂)) := by
    rw [detXAdd_eval, detXAdd_eval, ← add_sub_assoc, det_sub_smul_resolvent hLA h₂,
      det_sub_mul_onesMatrix _ _ hu, mul_smul_comm, entrySum_smul]
  have e3 : (detXAdd (M - b₁ • U₁ - b₂ • U₂)).eval v =
      (v • (1 : Matrix (Fin n) (Fin n) ℂ) + M - b₁ • U₁ - b₂ • U₂).det := by
    rw [detXAdd_eval, ← add_sub_assoc, ← add_sub_assoc]
  simp only [eval_sub, eval_mul, eval_add, eval_C]
  rw [hd1, hd2, e1, e2, e3]
  rw [← detXAdd_eval] at hk
  linear_combination (detXAdd M).eval v * hk

end SecantConjecture
