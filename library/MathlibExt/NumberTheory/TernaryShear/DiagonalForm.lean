/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TernaryShear.EscapingColumns
public import Mathlib.NumberTheory.Real.Irrational
import MathlibExt.Topology.Algebra.IrrationalSlope.Coordinates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coordinates for the diagonal form

For nonzero `s`, the frame for the diagonal form with last coefficient
`s ^ 2` is transverse to the coordinate planes. When the last coefficient
is irrational, an integral symmetry must preserve the last standard
column up to sign.
-/

@[expose] public noncomputable section

open Matrix

namespace MathlibExt.NumberTheory.TernaryShear

/-- The diagonal form with diagonal entries `-1, -1, α`. -/
def diagonalForm (α : ℝ) : Mat := sym (-1) 0 0 (-1) 0 α

/-- A frame for `diagonalForm (s ^ 2)`, obtained by a lower triangular
shear of parameter one half from sum and difference coordinates. -/
def start (s : ℝ) : Mat :=
  !![1, 0, s; 1 / 2, 1, s / 2; -3 / 8, 1 / 2, 5 * s / 8]

/-- On a real column `(x, y, z)`, the diagonal form with last coefficient `α` has value
`−(x² + y² − z²α)`. -/
theorem value_diagonal (α : ℝ) (v : Vec) :
    value (diagonalForm α) v = -(v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 * α) := by
  simp [diagonalForm, sym, value, MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence.quadForm,
    mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- The determinant of the initial frame `start s` equals `s` for every real `s`. -/
@[simp] theorem det_start (s : ℝ) : (start s).det = s := by
  simp [start, det_fin_three]
  ring

/-- In the frame `start s`, the matrix of `J` is diagonal with entries `−1, −1, s²`. -/
theorem form_start (s : ℝ) : form (start s) = diagonalForm (s ^ 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [form, pull, J, sym, start, diagonalForm, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- For `s ≠ 0`, every nonzero real column that `start s` maps to the first coordinate axis has
all three coordinates nonzero. -/
theorem transverse_start {s : ℝ} (hs : s ≠ 0) : Transverse (start s) := by
  intro v hv h1 h2
  simp only [mulVec, dotProduct, start, one_div, Fin.isValue, of_apply, cons_val', cons_val_fin_one,
    cons_val_one, cons_val_zero, Fin.sum_univ_three, one_mul, cons_val] at h1 h2
  have h3 : s * v 2 ≠ 0 := by
    intro h
    have hz := (mul_eq_zero.mp h).resolve_left hs
    apply hv
    ext i
    fin_cases i
    · change v 0 = 0
      linarith
    · change v 1 = 0
      linarith
    · exact hz
  intro i hi
  apply h3
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at hi
  · linarith
  · linarith
  · change v 2 = 0 at hi
    rw [hi, mul_zero]

/-- For irrational `α`, the only integral columns representing `α` under
`diagonalForm α` are the two signs of the last standard column.
Use `Topology.IrrationalSlope.injective_value` to separate the integral
coefficients of `1` and `α`. -/
theorem column_irrational {α : ℝ} (ha : Irrational α) {n : IVec}
    (hn : value (diagonalForm α) (embed n) = α) :
    embed n = ![0, 0, 1] ∨ embed n = -![0, 0, 1] := by
  rw [value_diagonal] at hn
  have hc : (-(n 0 ^ 2 + n 1 ^ 2), n 2 ^ 2) = ((0, 1) : ℤ × ℤ) := by
    apply Topology.IrrationalSlope.injective_value ha
    rw [Topology.IrrationalSlope.value_read, Topology.IrrationalSlope.value_read]
    push_cast
    simp only [embed] at hn
    linarith
  have hz : (embed n 2) ^ 2 = 1 := by
    have he : n 2 ^ 2 = 1 := congrArg Prod.snd hc
    unfold embed
    exact_mod_cast he
  rw [hz, one_mul] at hn
  have h0 : embed n 0 = 0 := by nlinarith [sq_nonneg (embed n 1)]
  have h1 : embed n 1 = 0 := by nlinarith
  rcases sq_eq_one_iff.mp hz with h | h
  · left
    ext i
    fin_cases i <;> simp [h0, h1, h]
  · right
    ext i
    fin_cases i <;> simp [h0, h1, h]

/-- If `α` is irrational, every integral change of basis preserving the diagonal form with
entries `−1, −1, α` sends the last standard column to itself or its negative. -/
theorem last_column {α : ℝ} (ha : Irrational α) {γ : Change}
    (h : pull (diagonalForm α) (basis γ) = diagonalForm α) :
    basis γ *ᵥ ![0, 0, 1] = ![0, 0, 1] ∨ basis γ *ᵥ ![0, 0, 1] = -![0, 0, 1] := by
  let e : IVec := ![0, 0, 1]
  have he : embed e = ![0, 0, 1] := by ext i; fin_cases i <;> simp [e, embed]
  have hγ : embed (γ.val *ᵥ e) = basis γ *ᵥ ![0, 0, 1] := by
    rw [embed_mul, he]
    rfl
  rw [← hγ]
  apply column_irrational ha
  rw [hγ, ← value_pull, h, value_diagonal]
  simp

end MathlibExt.NumberTheory.TernaryShear
