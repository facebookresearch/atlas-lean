/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Algebra of the short-cycle moment estimator -/

@[expose] public section

namespace WantedExt.Biology.ShortCycleMomentEstimatorWanted

/-- **Exact surrogate system of the short-cycle moment estimator.** The observations are the number
`b` of broken regions and the counts `c₂`, `c₃` of alternating 2- and 3-cycles in the breakpoint
graph of two circular genomes. Here `b = ∑ ℓ ≥ 2, ℓ c_ℓ`; trivial 1-cycles, and hence the total
number of fragile regions, are unobserved. Breakpoints are chosen uniformly in a model with 2-breaks
and 3-breaks.

The source gives leading-order approximations `n - b ≈ n exp(-γ)`,
`c₂ ≈ k₂ exp(-2γ)` and `c₃ ≈ (k₃ + 2 k₂² / n) exp(-3γ)`, where
`γ = (2 k₂ + 3 k₃) / n`. The second contribution to `c₃` comes from successive 2-breaks sharing
one edge. These approximations neglect splitting of longer cycles, whose probability is of
order `b / n²` when `b = O(n)`. The exact equalities below describe the estimator's surrogate
moment model; they do not assert exact finite-population stochastic moments or an error bound.

For `b > 0` and a positive candidate `γ`, the real-valued estimates are `n = b / (1 - exp(-γ))`,
`k₂ = c₂ exp(2γ)`, `k₃ = (n γ - 2 k₂) / 3` and `p = k₃ / (k₂ + k₃)`. The eliminated scalar equation
`γ exp(-3γ) = (1 - exp(-γ)) / b · (2 c₂ exp(-γ) + 3 c₃ - 6 c₂² exp(γ) (1 - exp(-γ)) / b)` holds
exactly when all three surrogate moments hold, together with the defining relation for `γ`. Both
reconstruction denominators are positive. The reconstructed rate belongs to `[0, 1]` exactly when
the reconstructed 3-break count is nonnegative. A numerical procedure must select a positive root;
existence and uniqueness for arbitrary observations are not asserted.

The target rate is `k₃ / (k₂ + k₃)`, and `k₂ + k₃` estimates the actual rearrangement count.
The method uses only `b`, `c₂`, `c₃` and makes no parsimony assumption. Simulation accuracy and
the approximately 26 percent mammalian estimate reported by the source are empirical results.

Source: N. Alexeev, R. Aidagulov and M. A. Alekseyev, "A Computational Method for the Rate
Estimation of Evolutionary Transpositions" (2015), arXiv:1501.07546,
https://doi.org/10.48550/arXiv.1501.07546, Section 4, Eqs. (1)–(4). The exact
equivalence, denominator signs, and rate bounds are derived here. -/
public theorem short_cycle_moment_estimator (b c₂ c₃ : ℕ) (hb : 0 < b)
    (γ : ℝ) (hγ : 0 < γ) :
    let n : ℝ := b / (1 - Real.exp (-γ))
    let k₂ : ℝ := c₂ * Real.exp (2 * γ)
    let k₃ : ℝ := (n * γ - 2 * k₂) / 3
    let p : ℝ := k₃ / (k₂ + k₃)
    0 < 1 - Real.exp (-γ) ∧ 0 < n ∧ 0 ≤ k₂ ∧ 0 < k₂ + k₃ ∧
      (γ * Real.exp (-3 * γ) =
          (1 - Real.exp (-γ)) / b *
            (2 * c₂ * Real.exp (-γ) + 3 * c₃ -
              6 * (c₂ : ℝ) ^ 2 * Real.exp γ * (1 - Real.exp (-γ)) / b) ↔
        n - b = n * Real.exp (-γ) ∧
          (c₂ : ℝ) = k₂ * Real.exp (-2 * γ) ∧
          (c₃ : ℝ) = (k₃ + 2 * k₂ ^ 2 / n) * Real.exp (-3 * γ) ∧
          γ = (2 * k₂ + 3 * k₃) / n) ∧
      (0 ≤ p ∧ p ≤ 1 ↔ 0 ≤ k₃) := by
  let e := Real.exp (-γ)
  let n : ℝ := b / (1 - e)
  let k₂ : ℝ := c₂ * Real.exp (2 * γ)
  let k₃ : ℝ := (n * γ - 2 * k₂) / 3
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have he : 0 < e := Real.exp_pos _
  have hd : 0 < 1 - e := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hγ))
  have hn : 0 < n := div_pos hb' hd
  have hk₂ : 0 ≤ k₂ := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hCount : n * γ = 2 * k₂ + 3 * k₃ := by
    dsimp only [k₃]
    ring
  have hTotal : 0 < k₂ + k₃ := by linarith only [mul_pos hn hγ, hCount, hk₂]
  have he₂ : Real.exp (-2 * γ) = e ^ 2 := by
    rw [show -2 * γ = ((2 : ℕ) : ℝ) * (-γ) by ring]
    exact Real.exp_natCast_mul 2 (-γ)
  have he₃ : Real.exp (-3 * γ) = e ^ 3 := by
    rw [show -3 * γ = ((3 : ℕ) : ℝ) * (-γ) by ring]
    exact Real.exp_natCast_mul 3 (-γ)
  have hInv : Real.exp γ = e⁻¹ := by
    change Real.exp γ = (Real.exp (-γ))⁻¹
    rw [Real.exp_neg, inv_inv]
  have hRecip : (1 - e) / (b : ℝ) = 1 / n := by
    simp only [n, one_div, inv_div]
  have hFirst : n - (b : ℝ) = n * e := by
    have h : n * (1 - e) = (b : ℝ) := div_mul_cancel₀ _ hd.ne'
    linarith only [h]
  have hSecond : (c₂ : ℝ) = k₂ * e ^ 2 := by
    rw [← he₂]
    change _ = ((c₂ : ℝ) * Real.exp (2 * γ)) * Real.exp (-2 * γ)
    rw [mul_assoc, ← Real.exp_add, show 2 * γ + -2 * γ = 0 by ring, Real.exp_zero, mul_one]
  have hRel : γ = (2 * k₂ + 3 * k₃) / n :=
    (eq_div_iff hn.ne').2 (by simpa only [mul_comm γ n] using hCount)
  have hCorrection : 6 * (c₂ : ℝ) ^ 2 * Real.exp γ * (1 - e) / b =
      6 * k₂ ^ 2 * e ^ 3 / n := by
    calc
      _ = (6 * (c₂ : ℝ) ^ 2 * Real.exp γ) * ((1 - e) / (b : ℝ)) := by ring
      _ = _ := by
        rw [hSecond, hInv, hRecip]
        field_simp [he.ne', hn.ne']
  have hScaled : (γ * e ^ 3) * n = (2 * k₂ + 3 * k₃) * e ^ 3 := by
    calc
      _ = (n * γ) * e ^ 3 := by ring
      _ = _ := by rw [hCount]
  have hTriple : 6 * k₂ ^ 2 * e ^ 3 / n = 3 * ((2 * k₂ ^ 2 / n) * e ^ 3) := by ring
  have hThird :
      (γ * e ^ 3 = (1 / n) * (2 * (c₂ : ℝ) * e + 3 * (c₃ : ℝ) - 6 * k₂ ^ 2 * e ^ 3 / n)) ↔
        (c₃ : ℝ) = (k₃ + 2 * k₂ ^ 2 / n) * e ^ 3 := by
    rw [one_div, mul_comm (n⁻¹), ← div_eq_mul_inv, eq_div_iff hn.ne', hScaled, hSecond, hTriple]
    constructor <;> intro h <;> linarith only [h]
  refine ⟨hd, hn, hk₂, hTotal, ?_, ?_⟩
  · change (γ * Real.exp (-3 * γ) = (1 - e) / (b : ℝ) *
      (2 * (c₂ : ℝ) * e + 3 * (c₃ : ℝ) - 6 * (c₂ : ℝ) ^ 2 * Real.exp γ * (1 - e) / b)) ↔
      n - (b : ℝ) = n * e ∧ (c₂ : ℝ) = k₂ * Real.exp (-2 * γ) ∧
        (c₃ : ℝ) = (k₃ + 2 * k₂ ^ 2 / n) * Real.exp (-3 * γ) ∧
        γ = (2 * k₂ + 3 * k₃) / n
    rw [he₃, he₂, hRecip, hCorrection]
    exact hThird.trans ⟨fun h => ⟨hFirst, hSecond, h, hRel⟩, fun h => h.2.2.1⟩
  · change (0 ≤ k₃ / (k₂ + k₃) ∧ k₃ / (k₂ + k₃) ≤ 1) ↔ 0 ≤ k₃
    constructor
    · intro h
      have h' := (le_div_iff₀ hTotal).1 h.1
      simpa only [zero_mul] using h'
    · intro h
      exact ⟨div_nonneg h hTotal.le, (div_le_one hTotal).2 (le_add_of_nonneg_left hk₂)⟩

end WantedExt.Biology.ShortCycleMomentEstimatorWanted
