/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.OmittedValues
public import MathlibExt.Dynamics.IndefiniteValues.PlaneReduction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Frames adapted to a non-null first column

By standard isometries put the first column at `(1,0,q/2)`. The remaining
columns are recorded by their longitudinal coordinates and their projections
along the first column. In these coordinates a transverse isometry changes
neither the Gram matrix nor the projected area.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

/-- Read off the first diagonal entry as a value on the first column. -/
theorem gram_first (g : M3) : gram g 0 0 = quadForm J (g.col 0) := by
  have he := quadForm_congr J g (Pi.single 0 1)
  simpa [gram, quadForm] using he

private theorem first_nonzero {g : M3} (hg : gram g 0 0 ≠ 0) :
    ∃ f : M3, gram f = gram g ∧ f 0 0 ≠ 0 := by
  by_cases h : g 0 0 = 0
  · have hh (t : ℝ) : gram (shear t * g) = gram g := by
      rw [gram, pull_mul, J, pencil_shear]
      rfl
    by_cases h1 : (shear 1 * g) 0 0 = 0
    · refine ⟨_, hh (-1), fun h2 => hg ?_⟩
      simp [shear, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h] at h1 h2
      have he : g 1 0 = 0 := by linarith
      rw [gram_first, standard_value]
      simp [h, he]
    · exact ⟨_, hh 1, h1⟩
  exact ⟨g, rfl, h⟩

private theorem align_first {g : M3} (hg : gram g 0 0 ≠ 0) :
    ∃ f : M3, gram f = gram g ∧ f 0 0 = 1 ∧ f 1 0 = 0 := by
  obtain ⟨f, hf, hx⟩ := first_nonzero hg
  let x := f 0 0
  let y := f 1 0
  let k : M3 := !![x⁻¹,0,0; -y/x,1,0; y^2/(2*x),-y,x]
  have hk : gram k = J := by
    have h : x ≠ 0 := hx
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gram, pull, k, J, pencil, Matrix.mul_apply, Fin.sum_univ_three, h] <;>
      field_simp <;> ring
  refine ⟨k * f, ?_, ?_, ?_⟩
  · rw [gram, pull_mul, show pull J k = J from hk, ← hf]
    rfl
  · simp [k, Matrix.vecMul, dotProduct, Fin.sum_univ_three, x, hx]
  · simp [k, Matrix.vecMul, dotProduct, Fin.sum_univ_three, x, y, hx]

/-- A frame with first column `(1,0,q/2)` and remaining first coordinates
`x,X`. Projection along the first column gives the rows `(y,Y)`, `(t,T)`. -/
def adaptedFrame (q x X y Y t T : ℝ) : M3 :=
  !![1,x,X; 0,y,Y; q/2,t+q*x/2,T+q*X/2]

/-- The adapted frame determinant is the oriented area of the projected basis. -/
theorem adapted_det (q x X y Y t T : ℝ) :
    (adaptedFrame q x X y Y t T).det = y * T - Y * t := by
  simp [adaptedFrame, Matrix.det_fin_three]
  ring

/-- Every frame with nonzero first Gram entry has an adapted frame with
the same Gram matrix and the given entry as parameter. -/
theorem exists_adapted {g : M3} (hg : gram g 0 0 ≠ 0) :
    ∃ x X y Y t T, gram (adaptedFrame (gram g 0 0) x X y Y t T) = gram g := by
  obtain ⟨f, hf, hx, hy⟩ := align_first hg
  let q := gram g 0 0
  have hz : q = 2 * f 2 0 := by
    dsimp [q]
    rw [← hf, gram_first, standard_value]
    simp [hx, hy]
  refine ⟨f 0 1, f 0 2, f 1 1, f 1 2, f 2 1 - q * f 0 1 / 2,
    f 2 2 - q * f 0 2 / 2, Eq.trans (congrArg gram ?_) hf⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adaptedFrame, hx, hy, ← show q = gram g 0 0 from rfl,
    hz]

private theorem frame_value {q : ℝ} (hq : q ≠ 0) (x X y Y t T : ℝ) (v : V3) :
    quadForm (gram (adaptedFrame q x X y Y t T)) v =
      q * (v 0 + (x + t / q) * v 1 + (X + T / q) * v 2) ^ 2 -
        ((y * v 1 + Y * v 2) ^ 2 + (t * v 1 + T * v 2) ^ 2 / q) := by
  rw [gram, quadForm_congr, standard_value, projected _ _ _ q hq]
  simp [adaptedFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- For nonzero `q`, the adapted frame on an integer column gives the
completed-square polynomial with longitudinal coordinates `x + t/q`,
`X + T/q`. -/
theorem adapted_value {q : ℝ} (hq : q ≠ 0) (x X y Y t T : ℝ) (r m n : ℤ) :
    quadForm (gram (adaptedFrame q x X y Y t T)) (realCol ![r, m, n]) =
      adapted q (x + t / q) (X + T / q) y Y t T r m n := by
  rw [frame_value hq]
  simp [adapted, realCol, coord, add_assoc]

private theorem change_transverse {q a b : ℝ} (hq : q ≠ 0) (h : a ^ 2 + q * b ^ 2 = 1)
    (x X y Y t T : ℝ) :
    ∃ u v, gram (adaptedFrame q u v (a * y + b * t) (a * Y + b * T)
      (a * t - q * b * y) (a * T - q * b * Y)) = gram (adaptedFrame q x X y Y t T) := by
  refine ⟨x + t / q - (a * t - q * b * y) / q, X + T / q - (a * T - q * b * Y) / q,
    ext_value (gram_symm _) (gram_symm _) ?_⟩
  intro v
  rw [frame_value hq, frame_value hq, sub_add_cancel, sub_add_cancel]
  have he := transverse_isometry hq h (y * v 1 + Y * v 2) (t * v 1 + T * v 2)
  linear_combination -he

private theorem small_sign {τ q δ : ℝ} (hτ : τ ≠ 0) (hδ : |τ| * (6 * δ ^ 2) < 1)
    (h : τ * q ∉ Set.Ioo (0 : ℝ) 1) (hq : |q| ≤ 6 * δ ^ 2) (hne : q ≠ 0) :
    τ * q < 0 := by
  have h1 : |τ * q| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hq (abs_nonneg _)).trans_lt hδ
  exact lt_of_le_of_ne (le_of_not_gt (fun hp => h ⟨hp, (abs_lt.mp h1).2⟩)) (mul_ne_zero hτ hne)

/-- Suppose the integer values scaled by nonzero `τ` avoid `(0,1)`, the
nonzero first Gram entry has absolute value at most `δ²`, the absolute
determinant exceeds `δ²`, and `6|τ|δ² < 1`. There is an adapted frame with
the same Gram matrix whose projected squared lengths for nontrivial
combinations are at least `δ²`. -/
theorem thick_adapted {g : M3} {τ δ : ℝ} (hτ : τ ≠ 0) (ho : Omits τ (gram g))
    (hδ : |τ| * (6 * δ ^ 2) < 1) (hd : δ ^ 2 < |g.det|)
    (hne : gram g 0 0 ≠ 0) (hq : |gram g 0 0| ≤ δ ^ 2) :
    ∃ x X y Y t T, gram (adaptedFrame (gram g 0 0) x X y Y t T) = gram g ∧ Thick δ y Y t T := by
  obtain ⟨x, X, y, Y, t, T, he⟩ := exists_adapted hne
  have hd' := congrArg Matrix.det he
  rw [gram_det, gram_det, adapted_det, sq_eq_sq_iff_abs_eq_abs] at hd'
  let q := gram g 0 0
  rcases transverse_projection hne (hd.trans_eq hd'.symm) (x + t / q) (X + T / q)
    with ⟨a, b, ha, hh⟩ | ⟨hp, r, m, n, hl, hu⟩
  · obtain ⟨u, v, he'⟩ := change_transverse hne ha x X y Y t T
    exact ⟨u, v, _, _, _, _, he'.trans he, hh⟩
  have hv : τ * gram g 0 0 ∉ Set.Ioo (0 : ℝ) 1 := by
    have h := ho ![1,0,0]
    simpa [quadForm, realCol, dotProduct, Matrix.mulVec, Fin.sum_univ_three] using h
  have ht := neg_of_mul_neg_left (small_sign hτ hδ hv (by linarith [sq_nonneg δ]) hne) hp.le
  have hw := ho ![r,m,n]
  rw [← he, adapted_value hne] at hw
  have hl' := small_sign hτ hδ hw (by
    rw [abs_of_neg hu]
    change -(adapted q (x + t / q) (X + T / q) y Y t T r m n) ≤ _
    change -(2 * q + 4 * δ ^ 2) ≤ adapted q (x + t / q) (X + T / q) y Y t T r m n at hl
    linarith [(le_abs_self q).trans hq]) hu.ne
  exact (hl'.not_ge (mul_nonneg_of_nonpos_of_nonpos ht.le hu.le)).elim

end MathlibExt.Dynamics.IndefiniteValues
