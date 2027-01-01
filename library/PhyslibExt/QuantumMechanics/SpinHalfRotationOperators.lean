/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PhyslibExt.Chemistry.AngularMomentumRotorHydrogen

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spin-one-half rotation operators

Closed form, SU(2) structure, and coordinate-axis matrices for spin-1/2 rotations.

## i. Overview

For a real unit axis `n : Fin 3 → ℝ`, let `n · σ` denote the complex linear combination of the
Pauli matrices `spinHalfJx 2`, `spinHalfJy 2`, and `spinHalfJz 2` (from
`PhyslibExt.Chemistry.AngularMomentumRotorHydrogen`, built on Physlib's `PauliMatrix.pauliMatrix`).
The active state-rotation operator by angle `θ : ℝ` is the matrix exponential
`U n θ = exp ((-i * θ / 2) • (n · σ))`.

This module establishes the closed form `cos (θ / 2) • 1 - (i * sin (θ / 2)) • (n · σ)`, verifies
that `U n θ ∈ SU(2)`, proves angle addition along a fixed axis and the adjoint/inverse identities,
characterizes the full-turn sign `U n (2 * π) = -1` and the `4πℤ` identity period, and computes the
explicit coordinate-axis matrices and passive spinor actions from *The Feynman Lectures on Physics*.

## ii. Key results

* `WantedExt.Physics.spinHalf_rotation_operators`: closed form, `SU(2)` membership, one-axis
  composition, adjoint/inverse, `2π` sign flip, `4πℤ` identity criterion, and coordinate-axis
  matrices for spin-1/2 rotation operators.

## iii. Table of contents

* A. Pauli-matrix algebra and matrix exponential
* B. Main rotation-operator theorem

## iv. References

* R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume III,
  New Millennium Edition, Sections 6-1 through 6-5 and 17-6,
  https://www.feynmanlectures.caltech.edu/III_06.html#Ch6-S3
-/

open Matrix Complex
open PhyslibExt.Chemistry.AngularMomentumRotorHydrogen

namespace WantedExt.Physics

/-! ## A. Pauli-matrix algebra and matrix exponential -/

private lemma pauli_eq_matrices :
    spinHalfJx 2 = !![(0 : ℂ), 1; 1, 0] ∧
    spinHalfJy 2 = !![(0 : ℂ), -I; I, 0] ∧
    spinHalfJz 2 = !![(1 : ℂ), 0; 0, -1] := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinHalfJx, spinHalfJy, spinHalfJz, PauliMatrix.pauliMatrix]

private lemma nσ_eq_matrix (a : Fin 3 → ℝ) :
    (a 0 : ℂ) • spinHalfJx 2 + (a 1 : ℂ) • spinHalfJy 2 + (a 2 : ℂ) • spinHalfJz 2 =
      !![(a 2 : ℂ), (a 0 : ℂ) - I * (a 1 : ℂ);
        (a 0 : ℂ) + I * (a 1 : ℂ), -(a 2 : ℂ)] := by
  rcases pauli_eq_matrices with ⟨hx, hy, hz⟩
  rw [hx, hy, hz]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma nσ_mul_self (a : Fin 3 → ℝ) (hUnit : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) :
    let A := (a 0 : ℂ) • spinHalfJx 2 + (a 1 : ℂ) • spinHalfJy 2 + (a 2 : ℂ) • spinHalfJz 2
    A * A = 1 := by
  intro A
  have hA : A = !![(a 2 : ℂ), (a 0 : ℂ) - I * (a 1 : ℂ);
      (a 0 : ℂ) + I * (a 1 : ℂ), -(a 2 : ℂ)] := nσ_eq_matrix a
  have hUnitC : (a 0 : ℂ) ^ 2 + (a 1 : ℂ) ^ 2 + (a 2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast hUnit
  have hdiag1 : (a 2 : ℂ) * (a 2 : ℂ) +
      ((a 0 : ℂ) - I * (a 1 : ℂ)) * ((a 0 : ℂ) + I * (a 1 : ℂ)) = 1 := by
    rw [show (a 2 : ℂ) * (a 2 : ℂ) + ((a 0 : ℂ) - I * (a 1 : ℂ)) * ((a 0 : ℂ) + I * (a 1 : ℂ)) =
        (a 0 : ℂ) ^ 2 - I ^ 2 * (a 1 : ℂ) ^ 2 + (a 2 : ℂ) ^ 2 by ring, Complex.I_sq]
    linear_combination hUnitC
  have hdiag2 : ((a 0 : ℂ) + I * (a 1 : ℂ)) * ((a 0 : ℂ) - I * (a 1 : ℂ)) +
      (a 2 : ℂ) * (a 2 : ℂ) = 1 := by
    rw [show ((a 0 : ℂ) + I * (a 1 : ℂ)) * ((a 0 : ℂ) - I * (a 1 : ℂ)) + (a 2 : ℂ) * (a 2 : ℂ) =
        (a 0 : ℂ) ^ 2 - I ^ 2 * (a 1 : ℂ) ^ 2 + (a 2 : ℂ) ^ 2 by ring, Complex.I_sq]
    linear_combination hUnitC
  rw [hA]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hdiag1, hdiag2]
  · ring
  · ring

private lemma nσ_conjTranspose (a : Fin 3 → ℝ) :
    ((a 0 : ℂ) • spinHalfJx 2 + (a 1 : ℂ) • spinHalfJy 2 + (a 2 : ℂ) • spinHalfJz 2)ᴴ =
      (a 0 : ℂ) • spinHalfJx 2 + (a 1 : ℂ) • spinHalfJy 2 + (a 2 : ℂ) • spinHalfJz 2 := by
  rw [nσ_eq_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, sub_eq_add_neg]

open scoped Matrix.Norms.Operator in
private lemma exp_neg_I_half_smul_involution {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A * A = 1)
    (θ : ℝ) :
    NormedSpace.exp ((-I * (θ : ℂ) / 2) • A) =
      (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (I * (Real.sin (θ / 2) : ℂ)) • A := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := (-I / 2 : ℂ) • A
  let f : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z =>
    Complex.cos (z / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (I * Complex.sin (z / 2)) • A
  have hf_deriv : ∀ z : ℂ, HasDerivAt f (M * f z) z := by
    intro z
    have hhalf : HasDerivAt (fun s : ℂ => s / 2) (1 / 2 : ℂ) z :=
      (hasDerivAt_id z).div_const 2
    have hcos : HasDerivAt (fun s : ℂ => Complex.cos (s / 2))
        (-Complex.sin (z / 2) * (1 / 2)) z := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_cos (z / 2)).comp z hhalf
    have hsin : HasDerivAt (fun s : ℂ => Complex.sin (s / 2))
        (Complex.cos (z / 2) * (1 / 2)) z := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_sin (z / 2)).comp z hhalf
    have h1 : HasDerivAt (fun s : ℂ => Complex.cos (s / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        ((-Complex.sin (z / 2) * (1 / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) z :=
      hcos.smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)
    have h2 : HasDerivAt (fun s : ℂ => (I * Complex.sin (s / 2)) • A)
        ((I * (Complex.cos (z / 2) * (1 / 2))) • A) z :=
      (hsin.const_mul I).smul_const A
    have hsub : HasDerivAt f
        ((-Complex.sin (z / 2) * (1 / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (I * (Complex.cos (z / 2) * (1 / 2))) • A) z := h1.sub h2
    have hderiv_eq :
        (-Complex.sin (z / 2) * (1 / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (I * (Complex.cos (z / 2) * (1 / 2))) • A = M * f z := by
      dsimp [M, f]
      rw [mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, smul_mul_assoc, mul_smul_comm, hA,
        smul_smul, smul_smul]
      rw [show -I / 2 * (I * Complex.sin (z / 2)) =
          -(I * I) * Complex.sin (z / 2) / 2 by ring, Complex.I_mul_I]
      rw [show -(-1 : ℂ) * Complex.sin (z / 2) / 2 = Complex.sin (z / 2) * (1 / 2) by ring,
        show -I / 2 * Complex.cos (z / 2) = -(I * (Complex.cos (z / 2) * (1 / 2))) by ring,
        neg_smul, sub_eq_add_neg, sub_eq_add_neg, add_comm, ← neg_smul, neg_mul, neg_smul,
        neg_smul]
    exact hderiv_eq ▸ hsub
  let g : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z => NormedSpace.exp (z • (-M)) * f z
  have hg_deriv : ∀ z : ℂ, HasDerivAt g 0 z := by
    intro z
    have hexp : HasDerivAt (fun s : ℂ => NormedSpace.exp (s • (-M)))
        (NormedSpace.exp (z • (-M)) * (-M)) z :=
      hasDerivAt_exp_smul_const (-M) z
    have hprod := hexp.mul (hf_deriv z)
    have hzero : NormedSpace.exp (z • (-M)) * (-M) * f z +
        NormedSpace.exp (z • (-M)) * (M * f z) = 0 := by
      rw [mul_neg, neg_mul, mul_assoc, neg_add_cancel]
    exact hzero ▸ hprod
  have hg_const : g (θ : ℂ) = g 0 := by
    have hfderiv : ∀ z ∈ (Set.univ : Set ℂ), fderivWithin ℂ g Set.univ z = 0 := fun z _ => by
      rw [fderivWithin_univ, (hg_deriv z).hasFDerivAt.fderiv]
      ext
      simp
    exact convex_univ.is_const_of_fderivWithin_eq_zero
      (fun z _ => (hg_deriv z).differentiableAt.differentiableWithinAt)
      hfderiv (Set.mem_univ _) (Set.mem_univ _)
  have hg0 : g 0 = 1 := by
    simp [g, f]
  have hgθ : NormedSpace.exp ((θ : ℂ) • (-M)) * f (θ : ℂ) = 1 := hg_const.trans hg0
  have hcomm : Commute ((θ : ℂ) • M) ((θ : ℂ) • (-M)) := by
    rw [smul_neg]
    exact (Commute.refl ((θ : ℂ) • M)).neg_right
  have hmul : NormedSpace.exp ((θ : ℂ) • M) * NormedSpace.exp ((θ : ℂ) • (-M)) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm, smul_neg, add_neg_cancel, NormedSpace.exp_zero]
  have hkey : f (θ : ℂ) = NormedSpace.exp ((θ : ℂ) • M) := by
    calc f (θ : ℂ) = 1 * f (θ : ℂ) := (one_mul _).symm
      _ = (NormedSpace.exp ((θ : ℂ) • M) * NormedSpace.exp ((θ : ℂ) • (-M))) * f (θ : ℂ) := by
            rw [hmul]
      _ = NormedSpace.exp ((θ : ℂ) • M) * (NormedSpace.exp ((θ : ℂ) • (-M)) * f (θ : ℂ)) := by
            rw [mul_assoc]
      _ = NormedSpace.exp ((θ : ℂ) • M) * 1 := by rw [hgθ]
      _ = NormedSpace.exp ((θ : ℂ) • M) := mul_one _
  have hsmul : (-I * (θ : ℂ) / 2) • A = (θ : ℂ) • M := by
    change (-I * (θ : ℂ) / 2) • A = (θ : ℂ) • ((-I / 2 : ℂ) • A)
    rw [smul_smul]
    congr 1
    ring
  rw [hsmul, ← hkey]
  dsimp [f]
  rw [show (θ : ℂ) / 2 = ((θ / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rfl

/-! ## B. Main rotation-operator theorem -/

/-- For a real unit axis `n`, let `σ = ![spinHalfJx 2, spinHalfJy 2, spinHalfJz 2]`, the
Pauli matrices in the spin-up/spin-down basis along the third axis. Write
`nσ n = n 0 • σ 0 + n 1 • σ 1 + n 2 • σ 2` with complex scalar action, and define the
active state rotation by the matrix exponential `U n θ = exp ((-i * θ / 2) • nσ n)`.
The hypothesis `hUnit` expresses Euclidean unit length by the sum of squared coordinates.
For unrestricted real angles:

1. `U n θ = cos (θ / 2) • 1 - (i * sin (θ / 2)) • nσ n`;
2. `U n θ` is special unitary, rotations about the same axis compose by adding angles,
   and `(U n θ)ᴴ = U n (-θ) = (U n θ)⁻¹`;
3. `U n (2 * π) = -1`, and `U n θ = 1` exactly when `θ = 4 * π * k` for an integer `k`;
4. for the third, second and first coordinate axes, the matrices are respectively
   `!![exp (-i * θ / 2), 0; 0, exp (i * θ / 2)]`,
   `!![cos (θ / 2), -sin (θ / 2); sin (θ / 2), cos (θ / 2)]`, and
   `!![cos (θ / 2), -i * sin (θ / 2); -i * sin (θ / 2), cos (θ / 2)]`.

The identity criterion is equality of operators on all spinors, including their phases.
Feynman's passive coordinate rotations use the opposite angle `U n (-θ)`: about the
third axis the up amplitude is multiplied by `exp (i * φ / 2)`, and `U ![0, 1, 0] (-π)`
maps `![C₊, C₋]` to `![C₋, -C₊]`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume III, New Millennium Edition, Sections 6-1 through 6-5 and 17-6,
[official online edition](https://www.feynmanlectures.caltech.edu/III_06.html#Ch6-S3),
for the coordinate-rotation amplitudes and full-turn sign. -/
public theorem spinHalf_rotation_operators (n : Fin 3 → ℝ)
    (hUnit : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    let σ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![spinHalfJx 2, spinHalfJy 2, spinHalfJz 2]
    let nσ : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ := fun a =>
      (a 0 : ℂ) • σ 0 + (a 1 : ℂ) • σ 1 + (a 2 : ℂ) • σ 2
    let U : (Fin 3 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun a θ =>
      NormedSpace.exp ((-I * (θ : ℂ) / 2) • nσ a)
    (∀ θ : ℝ, U n θ = (Real.cos (θ / 2) : ℂ) • 1 -
      (I * (Real.sin (θ / 2) : ℂ)) • nσ n) ∧
    (∀ θ : ℝ, U n θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (∀ θ φ : ℝ, U n θ * U n φ = U n (θ + φ)) ∧
    (∀ θ : ℝ, (U n θ)ᴴ = U n (-θ) ∧ U n (-θ) = (U n θ)⁻¹) ∧
    U n (2 * Real.pi) = -1 ∧
    (∀ θ : ℝ, U n θ = 1 ↔ ∃ k : ℤ, θ = 4 * Real.pi * (k : ℝ)) ∧
    (∀ θ : ℝ,
      U ![0, 0, 1] θ = !![Complex.exp (-I * (θ : ℂ) / 2), 0;
        0, Complex.exp (I * (θ : ℂ) / 2)] ∧
      U ![0, 1, 0] θ = !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ);
        (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)] ∧
      U ![1, 0, 0] θ = !![(Real.cos (θ / 2) : ℂ), -I * (Real.sin (θ / 2) : ℂ);
        -I * (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]) ∧
    (∀ (φ : ℝ) (C : Fin 2 → ℂ),
      (U ![0, 0, 1] (-φ) *ᵥ C) 0 = Complex.exp (I * (φ : ℂ) / 2) * C 0) ∧
    (∀ C : Fin 2 → ℂ, U ![0, 1, 0] (-Real.pi) *ᵥ C = ![C 1, -C 0]) := by
  intro σ nσ U
  have hnσ_eq : ∀ a : Fin 3 → ℝ, nσ a =
      !![(a 2 : ℂ), (a 0 : ℂ) - I * (a 1 : ℂ);
        (a 0 : ℂ) + I * (a 1 : ℂ), -(a 2 : ℂ)] := fun a => nσ_eq_matrix a
  have hnσ_adj : ∀ a : Fin 3 → ℝ, (nσ a)ᴴ = nσ a := fun a => nσ_conjTranspose a
  have hformula : ∀ (a : Fin 3 → ℝ), a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 →
      ∀ θ : ℝ, U a θ = (Real.cos (θ / 2) : ℂ) • 1 -
        (I * (Real.sin (θ / 2) : ℂ)) • nσ a := fun a ha θ =>
    exp_neg_I_half_smul_involution (nσ_mul_self a ha) θ
  have h1 : ∀ θ : ℝ, U n θ = (Real.cos (θ / 2) : ℂ) • 1 -
      (I * (Real.sin (θ / 2) : ℂ)) • nσ n := hformula n hUnit
  have hcomp : ∀ θ φ : ℝ, U n θ * U n φ = U n (θ + φ) := fun θ φ => by
    dsimp [U]
    have hcomm : Commute ((-I * (θ : ℂ) / 2) • nσ n) ((-I * (φ : ℂ) / 2) • nσ n) :=
      ((Commute.refl (nσ n)).smul_left _).smul_right _
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
    congr 2
    push_cast
    ring
  have hadj : ∀ θ : ℝ, (U n θ)ᴴ = U n (-θ) := fun θ => by
    rw [h1 θ, h1 (-θ), conjTranspose_sub, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_one, hnσ_adj n]
    simp only [star_def, Complex.conj_ofReal, map_mul, Complex.conj_I, neg_div,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_mul]
  have hinv : ∀ θ : ℝ, U n (-θ) = (U n θ)⁻¹ := fun θ => by
    have hmul : U n (-θ) * U n θ = 1 := by
      rw [hcomp, neg_add_cancel]
      simp [U]
    exact (Matrix.inv_eq_left_inv hmul).symm
  have hSU : ∀ θ : ℝ, U n θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := fun θ => by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hadj θ, hcomp,
        neg_add_cancel]
      simp [U]
    · rw [h1 θ, hnσ_eq n, Matrix.det_fin_two]
      have hUnitC : (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2 = 1 := by
        exact_mod_cast hUnit
      have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero, zero_sub]
      have hcalc :
          ((Real.cos (θ / 2) : ℂ) - I * (Real.sin (θ / 2) : ℂ) * (n 2 : ℂ)) *
              ((Real.cos (θ / 2) : ℂ) - I * (Real.sin (θ / 2) : ℂ) * -(n 2 : ℂ)) -
            -(I * (Real.sin (θ / 2) : ℂ) * ((n 0 : ℂ) - I * (n 1 : ℂ))) *
              -(I * (Real.sin (θ / 2) : ℂ) * ((n 0 : ℂ) + I * (n 1 : ℂ))) =
            (Real.cos (θ / 2) : ℂ) ^ 2 -
              I ^ 2 * (Real.sin (θ / 2) : ℂ) ^ 2 *
                ((n 0 : ℂ) ^ 2 - I ^ 2 * (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2) := by ring
      rw [hcalc, Complex.I_sq]
      linear_combination (Real.sin (θ / 2) : ℂ) ^ 2 * hUnitC + hcs
  have h2pi : U n (2 * Real.pi) = -1 := by
    rw [h1 (2 * Real.pi)]
    have hdiv : 2 * Real.pi / 2 = Real.pi := by ring
    rw [hdiv, Real.cos_pi, Real.sin_pi]
    simp
  have hid : ∀ θ : ℝ, U n θ = 1 ↔ ∃ k : ℤ, θ = 4 * Real.pi * (k : ℝ) := fun θ => by
    constructor
    · intro hEq
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hEq
      have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hEq
      rw [h1 θ, hnσ_eq n] at h00 h11
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, ↓reduceIte, mul_one] at h00 h11
      have hcosC : (Real.cos (θ / 2) : ℂ) = 1 := by
        have hsum : (Real.cos (θ / 2) : ℂ) + (Real.cos (θ / 2) : ℂ) = 2 := by
          linear_combination h00 + h11
        linear_combination hsum / 2
      have hcos : Real.cos (θ / 2) = Real.cos 0 := by
        rw [Real.cos_zero]
        exact_mod_cast hcosC
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hcos
      · exact ⟨-k, by push_cast; linarith⟩
      · exact ⟨k, by linarith⟩
    · rintro ⟨k, rfl⟩
      rw [h1]
      have harg : 4 * Real.pi * (k : ℝ) / 2 = 0 + (k : ℝ) * (2 * Real.pi) := by ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
        Real.cos_zero, Real.sin_zero]
      simp
  have haxes : ∀ θ : ℝ,
      U ![0, 0, 1] θ = !![Complex.exp (-I * (θ : ℂ) / 2), 0;
        0, Complex.exp (I * (θ : ℂ) / 2)] ∧
      U ![0, 1, 0] θ = !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ);
        (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)] ∧
      U ![1, 0, 0] θ = !![(Real.cos (θ / 2) : ℂ), -I * (Real.sin (θ / 2) : ℂ);
        -I * (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)] := by
    intro θ
    refine ⟨?_, ?_, ?_⟩
    · rw [hformula ![0, 0, 1] (by norm_num) θ, hnσ_eq]
      have hexp1 : Complex.cos ((θ : ℂ) / 2) - I * Complex.sin ((θ : ℂ) / 2) =
          Complex.exp (-(I * (θ : ℂ)) / 2) := by
        rw [show -(I * (θ : ℂ)) / 2 = (-((θ : ℂ) / 2)) * I by ring, Complex.exp_mul_I,
          Complex.cos_neg, Complex.sin_neg]
        ring
      have hexp2 : Complex.cos ((θ : ℂ) / 2) + I * Complex.sin ((θ : ℂ) / 2) =
          Complex.exp (I * (θ : ℂ) / 2) := by
        rw [show I * (θ : ℂ) / 2 = ((θ : ℂ) / 2) * I by ring, Complex.exp_mul_I]
        ring
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hexp1, hexp2]
    · rw [hformula ![0, 1, 0] (by norm_num) θ, hnσ_eq]
      have hI1 : I * Complex.sin ((θ : ℂ) / 2) * I = -Complex.sin ((θ : ℂ) / 2) := by
        rw [mul_right_comm, Complex.I_mul_I]
        ring
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hI1]
    · rw [hformula ![1, 0, 0] (by norm_num) θ, hnσ_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  refine ⟨h1, hSU, hcomp, fun θ => ⟨hadj θ, hinv θ⟩, h2pi, hid, haxes, ?_, ?_⟩
  · intro φ C
    rw [(haxes (-φ)).1]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, neg_div]
  · intro C
    rw [(haxes (-Real.pi)).2.1]
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, neg_div, Real.cos_pi_div_two,
        Real.sin_pi_div_two]

end WantedExt.Physics
