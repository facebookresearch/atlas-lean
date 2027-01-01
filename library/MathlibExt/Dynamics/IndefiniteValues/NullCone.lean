/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.IndependentForm
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Restricting a second form to the null cone

On the affine slice `z = 1` of `2xz = y²` a ternary form is a polynomial
of degree at most four. If it stays bounded along any sequence of parameters
tending to infinity, it is a linear combination of `2xz - y²` and `z²`.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

/-- The null column with middle coordinate `-t` and last coordinate one. -/
def cone (t : ℝ) : V3 := ![t ^ 2 / 2, -t, 1]

/-- A symmetric form either has the global expression `a(2xz - y²) + dz²`
and takes the constant value `d` on the null slice `2xz = y²`, `z = 1`, or its
absolute value on `cone t` tends to infinity as `t` tends to positive infinity,
by `Polynomial.abs_tendsto_atTop`. -/
theorem cone_dichotomy {B : M3} (h : B.IsSymm) :
    (∃ a d : ℝ, ∀ v : V3, quadForm B v = a * quadForm J v + d * (v 2) ^ 2) ∨
    Filter.Tendsto (fun t => |quadForm B (cone t)|) Filter.atTop Filter.atTop := by
  let X : Polynomial ℝ := Polynomial.X
  let C := Polynomial.C (R := ℝ)
  let P : Polynomial ℝ := C (B 0 0 / 4) * X ^ 4 - C (B 0 1) * X ^ 3 +
    C (B 0 2 + B 1 1) * X ^ 2 - C (2 * B 1 2) * X + C (B 2 2)
  have he (t : ℝ) : quadForm B (cone t) = P.eval t := by
    simp [P, X, C, cone, quadForm, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      h.apply 0 1, h.apply 0 2, h.apply 1 2]
    ring
  rcases lt_or_ge 0 P.degree with hp | hp
  · right
    simp only [he]
    exact Polynomial.abs_tendsto_atTop hp
  have hc (t : ℝ) : P.eval t = P.eval 0 := by
    rw [Polynomial.eq_C_of_degree_le_zero hp, Polynomial.eval_C, Polynomial.eval_C]
  have h₁ := hc 1
  have h₂ := hc (-1)
  have h₃ := hc 2
  have h₄ := hc (-2)
  simp [P, X, C] at h₁ h₂ h₃ h₄
  have h00 : B 0 0 = 0 := by linarith
  have h01 : B 0 1 = 0 := by linarith
  have h11 : B 1 1 = -B 0 2 := by linarith
  have h12 : B 1 2 = 0 := by linarith
  left
  refine ⟨B 0 2, B 2 2, fun v => ?_⟩
  rw [standard_value]
  simp [quadForm, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h.apply 0 1, h.apply 0 2,
    h.apply 1 2, h00, h01, h11, h12]
  ring

/-- If `B` is symmetric and independent of the standard form, its expression
as `a(2xz-y²) + dz²` has nonzero `d`. -/
theorem cone_coeff_ne {B : M3} (h : B.IsSymm) (hi : ∀ c : ℝ, B ≠ c • J)
    {a d : ℝ} (he : ∀ v : V3, quadForm B v = a * quadForm J v + d * (v 2) ^ 2) : d ≠ 0 := by
  rintro rfl
  apply hi a
  apply ext_value h ((pencil_symm 0).smul a)
  intro v
  rw [he]
  simp [J, quadForm, Matrix.smul_mulVec, dotProduct_smul]

/-- For every symmetric matrix independent of the standard form, some
`cone t` has nonzero value. -/
theorem cone_ne_zero {B : M3} (h : B.IsSymm) (hi : ∀ c : ℝ, B ≠ c • J) :
    ∃ t, quadForm B (cone t) ≠ 0 := by
  rcases cone_dichotomy h with ⟨a, d, he⟩ | ht
  · exact ⟨0, by simpa [he, standard_value, cone] using cone_coeff_ne h hi he⟩
  · obtain ⟨t, ht⟩ := (ht.eventually_gt_atTop 0).exists
    exact ⟨t, abs_pos.mp ht⟩

end MathlibExt.Dynamics.IndefiniteValues
