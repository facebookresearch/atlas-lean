/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Eval.Coeff

@[expose] public section

open scoped BigOperators

namespace Combinatorics

/-- A finite jump set `J ⊆ ℤ` with smallest jump `-down < 0`, largest jump `up > 0`, and a strictly
positive real weight for every jump in `J`.

Source: P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press (2009),
§ VII.8.1, printed pp. 506–507, including footnote 14,
https://ac.cs.princeton.edu/. -/
structure WeightedJumpSet where
  /-- The allowed increments. -/
  jumps : Finset ℤ
  /-- The magnitude of the smallest jump. -/
  down : ℕ
  /-- The largest jump. -/
  up : ℕ
  /-- The smallest jump is strictly negative. -/
  down_pos : 0 < down
  /-- The largest jump is strictly positive. -/
  up_pos : 0 < up
  /-- The minimum increment is `-down`. -/
  isLeast_neg_down : IsLeast (jumps : Set ℤ) (-(down : ℤ))
  /-- The maximum increment is `up`. -/
  isGreatest_up : IsGreatest (jumps : Set ℤ) (up : ℤ)
  /-- The weight assigned to each permitted increment. -/
  weight : jumps → ℝ
  /-- Every assigned weight is strictly positive. -/
  weight_pos : ∀ j, 0 < weight j

namespace WeightedJumpSet

variable (A : WeightedJumpSet)

/-- A length-`n` walk starting at height zero, recorded by its `n` increments in `A.jumps`.

Source: Flajolet and Sedgewick, *Analytic Combinatorics*, § VII.8.1, printed p. 506. -/
abbrev Walk (n : ℕ) := Fin n → A.jumps

/-- The height after the first `k` steps, with height zero at `k = 0` by the empty sum.

Source: Flajolet and Sedgewick, *Analytic Combinatorics*, § VII.8.1, printed p. 506, with the
source's heights written as partial sums of the increments. -/
def height {n : ℕ} (w : A.Walk n) (k : Fin (n + 1)) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val), (w i : ℤ)

/-- The product of a walk's increment weights. The empty walk has weight one by convention.

Source: Flajolet and Sedgewick, *Analytic Combinatorics*, § VII.8.1, printed p. 507, footnote 14
and Eq. (85), with the weight read as the product of the successive step weights. -/
noncomputable def walkWeight {n : ℕ} (w : A.Walk n) : ℝ :=
  ∏ i, A.weight (w i)

/-- A bridge has terminal height zero.

Source: Flajolet and Sedgewick, *Analytic Combinatorics*, § VII.8.1, printed p. 506. -/
def IsBridge {n : ℕ} (w : A.Walk n) : Prop := A.height w (Fin.last n) = 0

/-- A meander stays at nonnegative heights at all times from zero through `n`.

Source: Flajolet and Sedgewick, *Analytic Combinatorics*, § VII.8.1, printed p. 506. -/
def IsMeander {n : ℕ} (w : A.Walk n) : Prop := ∀ k, 0 ≤ A.height w k

/-- An excursion is a meander with terminal height zero.

Source: Flajolet and Sedgewick, *Analytic Combinatorics*, § VII.8.1, printed p. 506. -/
def IsExcursion {n : ℕ} (w : A.Walk n) : Prop := A.IsMeander w ∧ A.IsBridge w

/-- The step Laurent polynomial `S(u) = ∑ j ∈ J, s_j u^j`.

Source: Flajolet and Sedgewick, *Analytic Combinatorics*, § VII.8.1, printed p. 507,
the characteristic polynomial and footnote 14. -/
noncomputable def stepPolynomial : LaurentPolynomial ℝ :=
  ∑ j : A.jumps, LaurentPolynomial.C (A.weight j) * LaurentPolynomial.T (j : ℤ)

/-- The total weight of length-`n` bridges.

Source: Flajolet and Sedgewick, *Analytic Combinatorics*, § VII.8.1, printed p. 507,
“Bridges” and footnote 14. -/
noncomputable def bridgeWeight (n : ℕ) : ℝ := by
  classical
  exact ∑ w ∈ Finset.univ.filter (A.IsBridge (n := n)), A.walkWeight w

/-- The total weight of length-`n` excursions.

Source: Flajolet and Sedgewick, *Analytic Combinatorics*, § VII.8.1, printed p. 507,
“Excursions and meanders” and footnote 14. -/
noncomputable def excursionWeight (n : ℕ) : ℝ := by
  classical
  exact ∑ w ∈ Finset.univ.filter (A.IsExcursion (n := n)), A.walkWeight w

/-- The coefficient of `z^n` in the meander series: sum the weight of each length-`n` meander
against the monomial in `u` whose exponent is its terminal height. The meander condition ensures
that this height is nonnegative.

Source: Flajolet and Sedgewick, *Analytic Combinatorics*, § VII.8.1, printed p. 507,
“Excursions and meanders” and footnote 14, grouping terms of the same length. -/
noncomputable def meanderPolynomial (n : ℕ) : Polynomial ℝ := by
  classical
  exact ∑ w ∈ Finset.univ.filter (A.IsMeander (n := n)),
    Polynomial.monomial (A.height w (Fin.last n)).toNat (A.walkWeight w)

/-- The ordinary generating series `B(z)` of total bridge weights, indexed by length.

Source: Flajolet and Sedgewick, *Analytic Combinatorics*, § VII.8.1, printed p. 507,
“Bridges” and footnote 14. -/
noncomputable def bridgeSeries : PowerSeries ℝ := PowerSeries.mk A.bridgeWeight

/-- The ordinary generating series `E(z)` of total excursion weights, indexed by length.

Source: Flajolet and Sedgewick, *Analytic Combinatorics*, § VII.8.1, printed p. 507,
“Excursions and meanders” and footnote 14 (the source writes `F(z)` for `E(z)`). -/
noncomputable def excursionSeries : PowerSeries ℝ := PowerSeries.mk A.excursionWeight

/-- The meander series `F(z,u)`, recorded as a formal series in length variable `z` with
polynomials in terminal-height variable `u` as coefficients.

Source: Flajolet and Sedgewick, *Analytic Combinatorics*, § VII.8.1, printed p. 507,
“Excursions and meanders” and footnote 14. -/
noncomputable def meanderSeries : PowerSeries (Polynomial ℝ) := PowerSeries.mk A.meanderPolynomial

/-- Evaluating the terminal-height variable at zero in the meander series gives the excursion
series, `F(z,0) = E(z)`.

Source: Flajolet and Sedgewick, *Analytic Combinatorics*, § VII.8.1, printed p. 507,
“Excursions and meanders” and footnote 14, https://ac.cs.princeton.edu/. -/
theorem meanderSeries_eval_zero :
    PowerSeries.map (Polynomial.evalRingHom 0) A.meanderSeries = A.excursionSeries := by
  classical
  ext n
  rw [PowerSeries.coeff_map, meanderSeries, PowerSeries.coeff_mk, excursionSeries,
    PowerSeries.coeff_mk, meanderPolynomial, map_sum, excursionWeight]
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hm : A.IsMeander w
  · have hnonneg : 0 ≤ A.height w (Fin.last n) := hm _
    by_cases hzero : A.height w (Fin.last n) = 0
    · simp [IsExcursion, IsBridge, hm, hzero]
    · have hnat : (A.height w (Fin.last n)).toNat ≠ 0 := by omega
      simp [IsExcursion, IsBridge, hm, hzero, zero_pow hnat]
  · simp [IsExcursion, hm]

end WeightedJumpSet
end Combinatorics
