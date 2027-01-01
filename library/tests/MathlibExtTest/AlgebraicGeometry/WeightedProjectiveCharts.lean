/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.WeightedProjectiveCharts
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Weighted projective charts

Focused checks of the weighted rescaling action and the cyclic chart data:

* the diagonal action scales a monomial by the total weight and is multiplicative;
* a remaining coordinate is a character vector of its own weight;
* the weight of a single-coordinate monomial is weight times exponent;
* the stabilizer of the chart origin is the whole cyclic group, while a point whose only
  nonzero coordinate has weight one has trivial stabilizer;
* the comparison exists for the algebraic closure of `ℚ`; for the weights `(1, 2)` on the chart
  of `x₁`, the coordinate `x₀` is not invariant but `x₀²` is, the comparison sends `x₀²` to
  `x₀² / x₁`, and on the character-`1` polynomials it sends `x₀` to `x₀`.
-/

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.WeightedProjectiveCharts

open MathlibExt.AlgebraicGeometry.WeightedProjectiveCharts

/-- Weights `(1, 2)` on two variables: `x₀x₁ ↦ a³ x₀x₁`. -/
example (k : Type) [Field k] (a : kˣ) :
    diagonalHom k (![1, 2] : Fin 2 → ℕ) a (MvPolynomial.X 0 * MvPolynomial.X 1) =
      MvPolynomial.C ((a : k) ^ 3) * (MvPolynomial.X 0 * MvPolynomial.X 1) := by
  rw [map_mul, diagonalHom_X, diagonalHom_X]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show (a : k) ^ 3 = (a : k) ^ 1 * (a : k) ^ 2 by ring, MvPolynomial.C_mul]
  ring

example (k : Type) [Field k] (w : Fin 3 → ℕ) (a b : kˣ) (p : MvPolynomial (Fin 3) k) :
    diagonalHom k w (a * b) p = diagonalHom k w a (diagonalHom k w b p) := by
  rw [diagonalHom_mul]
  rfl

example (k : Type) [Field k] (w : Fin 3 → ℕ) : diagonalHom k w 1 = AlgHom.id k _ :=
  diagonalHom_one k w

variable (k : Type) [Field k] (n : ℕ) (w : Fin (n + 1) → ℕ) (i : Fin (n + 1))

/-- A remaining coordinate transforms by the character of its own weight. -/
example (j : OtherCoordinate n i) :
    (MvPolynomial.X j : cyclicPolynomialRing k n i) ∈ characterSpace k n w i (w j.1) := by
  intro a
  rw [diagonalHom_X]
  simp

/-- The weight of `x_j^e` is `w_j * e`. -/
example (j : OtherCoordinate n i) (e : ℕ) :
    monomialWeight n w i (Finsupp.single j e) = w j.1 * e := by
  simp [monomialWeight]

/-- The chart origin has the whole cyclic group as stabilizer. -/
example : geometricStabilizer k n w i 0 = ⊤ := by
  rw [geometricStabilizer]
  refine iInf_eq_top.2 fun j ↦ absurd rfl j.2

/-- A point whose nonzero coordinate has weight one has trivial stabilizer. -/
example (j : OtherCoordinate n i) (hj : w j.1 = 1) (z : OtherCoordinate n i → k) (hz : z j ≠ 0) :
    geometricStabilizer k n w i z = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  have hker := (Subgroup.mem_iInf.1 ha) ⟨j, hz⟩
  rw [MonoidHom.mem_ker] at hker
  change a.1 ^ w j.1 = 1 at hker
  rw [hj, pow_one] at hker
  exact Subgroup.mem_bot.2 (Subtype.ext hker)

section Comparison

open WantedExt.AlgebraicGeometry.WeightedProjectiveChartsWanted

/-- The comparison exists for the algebraic closure of `ℚ`, here on the chart of `x₁` for the
weights `(1, 2)`. -/
example : WeightedChartComparison (AlgebraicClosure ℚ) 1 ![1, 2] 1 :=
  weighted_chart_comparison _ 1 ![1, 2] (fun j => by fin_cases j <;> simp) 1

variable (K : Type) [Field K] [IsAlgClosed K] [CharZero K]

/-- The remaining coordinate `x₀` of the chart of `x₁`. -/
def x₀ : OtherCoordinate 1 1 := ⟨0, by decide⟩

theorem weights_pos : ∀ j, 0 < (![1, 2] : Fin 2 → ℕ) j := fun j => by fin_cases j <;> simp

instance instUniqueOtherCoordinate : Unique (OtherCoordinate 1 1) where
  default := x₀
  uniq j := by
    rcases j with ⟨j, hj⟩
    fin_cases j
    · rfl
    · exact absurd rfl hj

theorem default_eq : (default : OtherCoordinate 1 1) = x₀ := rfl

/-- Over an algebraically closed field `K` of characteristic zero, for the weights `(1, 2)`, `x₀` is
not invariant under `μ₂` on the chart of `x₁`. -/
example : (MvPolynomial.X x₀ : cyclicPolynomialRing K 1 1) ∉ invariantChartRing K 1 ![1, 2] 1 := by
  rw [mem_invariantChartRing_iff K 1 ![1, 2] 1 (weights_pos 1)]
  intro h
  have := h (Finsupp.single x₀ 1) (by simp)
  simp [monomialWeight, x₀] at this

/-- Its square is invariant. -/
theorem sq_mem : (MvPolynomial.X x₀ ^ 2 : cyclicPolynomialRing K 1 1) ∈
    invariantChartRing K 1 ![1, 2] 1 := by
  rw [mem_invariantChartRing_iff K 1 ![1, 2] 1 (weights_pos 1)]
  intro s hs
  rw [MvPolynomial.coeff_X_pow] at hs
  split_ifs at hs with h
  · subst h
    simp [monomialWeight, x₀]
  · exact absurd rfl hs

/-- The comparison sends `x₀²` to `x₀² / x₁`. -/
example : HomogeneousLocalization.val
    ((weighted_chart_comparison K 1 ![1, 2] weights_pos 1).invariantIso ⟨_, sq_mem K⟩) =
      algebraMap (MvPolynomial (Fin 2) K) (ordinaryChart K 1 1) (MvPolynomial.X 0 ^ 2) *
        ((coordinateUnit K 1 1 ^ (-1 : ℤ) : (ordinaryChart K 1 1)ˣ) : ordinaryChart K 1 1) := by
  rw [(weighted_chart_comparison K 1 ![1, 2] weights_pos 1).invariant_normalization]
  simp [chartValue, MvPolynomial.support_X_pow, MvPolynomial.coeff_X_pow, monomialWeight,
    default_eq, x₀]

omit [IsAlgClosed K] [CharZero K] in
/-- `x₀` has character `1`, its weight. -/
theorem x₀_mem :
    (MvPolynomial.X x₀ : cyclicPolynomialRing K 1 1) ∈ characterSpace K 1 ![1, 2] 1 1 := by
  intro a
  rw [diagonalHom_X]
  simp [x₀]

/-- On the character-`1` polynomials, the comparison sends `x₀` to `x₀`. -/
example : ((weighted_chart_comparison K 1 ![1, 2] weights_pos 1).twistingIso 1 ⟨_, x₀_mem K⟩ :
      ordinaryChart K 1 1) =
      algebraMap (MvPolynomial (Fin 2) K) (ordinaryChart K 1 1) (MvPolynomial.X 0) := by
  rw [(weighted_chart_comparison K 1 ![1, 2] weights_pos 1).twisting_normalization]
  simp [chartValue, MvPolynomial.support_X, MvPolynomial.coeff_X, monomialWeight, default_eq, x₀]

end Comparison

end MathlibExtTest.AlgebraicGeometry.WeightedProjectiveCharts
