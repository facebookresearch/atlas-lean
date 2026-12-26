/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.TernaryDensity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A triangular restriction in standard coordinates

Take the sum and difference of the first two scaled coordinates for the
two null coordinates of the standard form. Choose the overall sign from
the last pivot. Rational separation of the first two diagonal entries
then gives the independent image required for ternary density.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

/-- A triangular sum of three squares with coefficients `A > 0`, `B < 0`,
and `C ≠ 0` is a nonzero multiple of the standard form in an invertible
real frame. -/
theorem standard_frame {A B C : ℝ} (ha : 0 < A) (hb : B < 0) (hc : C ≠ 0)
    (p q r : ℝ) :
    ∃ (g : M3) (s : ℝ), g.det ≠ 0 ∧ s ≠ 0 ∧ ∀ v : V3,
      s * quadForm (gram g) v =
        A * (v 0 + p * v 1 + q * v 2) ^ 2 + B * (v 1 + r * v 2) ^ 2 + C * v 2 ^ 2 := by
  let a := Real.sqrt A
  let b := Real.sqrt (-B)
  let c := Real.sqrt |C|
  let s : ℝ := if C < 0 then 1 else -1
  have ha' : a ^ 2 = A := Real.sq_sqrt ha.le
  have hb' : b ^ 2 = -B := Real.sq_sqrt (by linarith)
  have hc' : -s * c ^ 2 = C := by
    rw [show c ^ 2 = |C| from Real.sq_sqrt (abs_nonneg _)]
    rcases hc.lt_or_gt with h | h
    · simp [s, h, abs_of_neg h]
    · simp [s, h.not_gt, abs_of_pos h]
  have hs : s ^ 2 = 1 := by unfold s; split <;> norm_num
  have hs' : s ≠ 0 := by unfold s; split <;> norm_num
  let g : M3 := !![a, a * p + b, a * q + b * r;
                    0, 0, c;
                    s * a / 2, s * (a * p - b) / 2, s * (a * q - b * r) / 2]
  refine ⟨g, s, ?_, hs', fun v => ?_⟩
  · have hd : g.det = a * b * c * s := by simp [g, Matrix.det_fin_three]; ring
    have hp : 0 < -B := neg_pos.mpr hb
    rw [hd]
    unfold a b c
    positivity
  · rw [gram, quadForm_congr, standard_value]
    calc
      _ = s ^ 2 * (a ^ 2 * (v 0 + p * v 1 + q * v 2) ^ 2 -
          b ^ 2 * (v 1 + r * v 2) ^ 2) + -s * c ^ 2 * v 2 ^ 2 := by
        simp [g, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ring
      _ = _ := by rw [hs, ha', hb', hc']; ring

/-- Suppose `g` is invertible, `s ≠ 0`, and a rational-linear map kills
the first diagonal entry of the scaled Gram matrix but not the second.
If the first entry is nonzero, the scaled values on integer columns are
dense by `dense_ternary` and `DenseRange.comp`. -/
theorem dense_scaled {g : M3} (hd : g.det ≠ 0) {s : ℝ} (hs : s ≠ 0)
    (L : ℝ →ₗ[ℚ] ℝ) (ha : s * gram g 0 0 ≠ 0)
    (hL : L (s * gram g 0 0) = 0) (hL' : L (s * gram g 1 1) ≠ 0) :
    Dense (Set.range fun z : Z3 => s * quadForm (gram g) (realCol z)) := by
  have hi : IndependentImage (gram g) := by
    refine ⟨L.comp (s • LinearMap.id), fun c he => ?_⟩
    have hh (i : Fin 3) : L (s * gram g i i) = c * gram g i i :=
      congrArg (fun X : M3 => X i i) he
    have hc := (mul_eq_zero.mp ((hh 0).symm.trans hL)).resolve_right (right_ne_zero_of_mul ha)
    exact hL' ((hh 1).trans (by rw [hc, zero_mul]))
  have h : Function.Surjective (fun x => s * x) :=
    fun x => ⟨x / s, mul_div_cancel₀ x hs⟩
  exact h.denseRange.comp (dense_ternary hd hi) (by fun_prop)

end MathlibExt.Dynamics.IndefiniteValues
