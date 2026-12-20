/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.NewtonFaceLeadingTerm

/-!
# Tests for leading terms from a Newton face

The polynomial `Q = Y - x` with the branch `Y(x) = x`, the exponent `s = 1` and `b = 1` satisfies
the hypotheses of `leading_term_from_newton_face`: its two support exponents `(0, 1)` and `(1, 0)`
both have weight `1`. The polynomial `Q = x Y - 1` with the branch `Y(x) = x⁻¹`, the exponent
`s = -1` and `b = 1` is outside the case `s > 0` and satisfies the hypotheses of
`NewtonPolygon.leading_term_from_newton_face_general`.
-/

open Filter Set
open scoped Topology

namespace MathlibExtTest.Combinatorics.NewtonFaceLeadingTerm

/-- The polynomial `Y - x`, with `x` the variable `0` and `Y` the variable `1`. -/
private noncomputable def lineQ : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 1 - MvPolynomial.X 0

private theorem lineQ_ne_zero : lineQ ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval ![(0 : ℂ), 1]) h
  simp [lineQ] at this

/-- `Y - x` vanishes on the branch `Y(x) = x`, and `x / x ^ 1 → 1` as `x → 0⁺`. -/
example :
    let weight : (Fin 2 → ℝ) → ℝ := fun p ↦ p 0 + 1 * p 1
    let supportWeight : (Fin 2 →₀ ℕ) → ℝ := fun e ↦ weight (fun i ↦ (e i : ℝ))
    ∃ w : ℝ,
      IsLeast (supportWeight '' (lineQ.support : Set (Fin 2 →₀ ℕ))) w ∧
      (∀ p ∈ NewtonPolygon.newtonPolygon lineQ, w ≤ weight p) ∧
      (∃ e₁ ∈ lineQ.support, ∃ e₂ ∈ lineQ.support,
        e₁ ≠ e₂ ∧ supportWeight e₁ = w ∧ supportWeight e₂ = w) ∧
      (NewtonPolygon.edgeRestriction lineQ
        {p ∈ NewtonPolygon.newtonPolygon lineQ | weight p = w}).eval ![(1 : ℂ), 1] = 0 := by
  refine WantedExt.Combinatorics.NewtonFaceLeadingTermWanted.leading_term_from_newton_face
    lineQ lineQ_ne_zero (fun x ↦ (x : ℂ)) 1 one_ne_zero 1 one_pos ?_ ?_
  · exact Eventually.of_forall fun x ↦ by simp [lineQ]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.rpow_eq_pow, Real.rpow_one,
      div_self (Complex.ofReal_ne_zero.mpr (ne_of_gt (Set.mem_Ioi.mp hx)))]

/-- The polynomial `x Y - 1`. -/
private noncomputable def hyperbolaQ : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - 1

private theorem hyperbolaQ_ne_zero : hyperbolaQ ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval ![(0 : ℂ), 0]) h
  simp [hyperbolaQ] at this

/-- `x Y - 1` vanishes on the branch `Y(x) = x⁻¹` for `x > 0`, and `x⁻¹ / x ^ (-1) → 1` as
`x → 0⁺`, with the negative exponent `s = -1`. -/
example :
    let weight : (Fin 2 → ℝ) → ℝ := fun p ↦ p 0 + -1 * p 1
    let supportWeight : (Fin 2 →₀ ℕ) → ℝ := fun e ↦ weight (fun i ↦ (e i : ℝ))
    ∃ w : ℝ,
      IsLeast (supportWeight '' (hyperbolaQ.support : Set (Fin 2 →₀ ℕ))) w ∧
      (∀ p ∈ NewtonPolygon.newtonPolygon hyperbolaQ, w ≤ weight p) ∧
      (∃ e₁ ∈ hyperbolaQ.support, ∃ e₂ ∈ hyperbolaQ.support,
        e₁ ≠ e₂ ∧ supportWeight e₁ = w ∧ supportWeight e₂ = w) ∧
      (NewtonPolygon.edgeRestriction hyperbolaQ
        {p ∈ NewtonPolygon.newtonPolygon hyperbolaQ | weight p = w}).eval ![(1 : ℂ), 1] = 0 := by
  refine NewtonPolygon.leading_term_from_newton_face_general hyperbolaQ hyperbolaQ_ne_zero
    (fun x ↦ ((x⁻¹ : ℝ) : ℂ)) 1 one_ne_zero (-1) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Set.mem_Ioi.mp hx))
    simp [hyperbolaQ, hx0]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (Set.mem_Ioi.mp hx))
    rw [Real.rpow_eq_pow, Real.rpow_neg_one, div_self (Complex.ofReal_ne_zero.mpr hx0)]

end MathlibExtTest.Combinatorics.NewtonFaceLeadingTerm
