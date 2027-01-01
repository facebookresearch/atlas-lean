/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.IndustrialOrganization.HotellingLearners
import Mathlib.Tactic

/-! Examples for vendors at a fixed price on $[0, 1]$, with customers uniform on $[0, 1]$ who buy
from the nearest vendor and split ties equally, who compare their sales with those at one fixed
site.

* Two vendors that gain at most $1/100$ on average by moving to one fixed site are at mean
  distance at most $1/25$ from the middle in total; for $\varepsilon = 1/100$ the bound is attained.
* Two vendors whose regrets over $T$ rounds are $0$ stay at the middle in every round.
* Against rivals at $0$ and $1$, the sites $1/4$ and $3/4$ together get at least half of the
  customers.
* A vendor among three that gains at most $1/20$ on average has mean sales at least $1/5$, and the
  first vendor of the law that attains the bound at $\varepsilon = 0$ has mean sales exactly $1/4$.

The first example assumes a law of two locations in $[0, 1]$ under which no vendor gains more than
$1/100$ by a fixed move; the third assumes $T$ rounds of locations in $[0, 1]$ with regrets at most
$0$; the fifth assumes a law of three locations in $[0, 1]$ under which the first vendor gains at
most $1/20$ by a fixed move; the others assume no hypothesis. -/

namespace DomainsTest.Economics.HotellingLearners

open MeasureTheory Set _root_.Economics.HotellingLocation _root_.Economics.HotellingLearners

/-- Two vendors in $[0, 1]$ that gain at most $1/100$ on average by moving to one fixed site are at
mean distance at most $1/25$ from the middle in total. -/
example (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Icc (0 : ℝ) 1)
    (h₁ : ∀ z ∈ Icc (0 : ℝ) 1, ∫ q, sales z [q.2] ∂μ ≤ ∫ q, sales q.1 [q.2] ∂μ + 1 / 100)
    (h₂ : ∀ z ∈ Icc (0 : ℝ) 1, ∫ q, sales z [q.1] ∂μ ≤ ∫ q, sales q.2 [q.1] ∂μ + 1 / 100) :
    ∫ q, |q.1 - 1 / 2| ∂μ + ∫ q, |q.2 - 1 / 2| ∂μ ≤ 1 / 25 := by
  have := two_vendors_le μ hμ (1 / 100) h₁ h₂
  linarith

/-- For $\varepsilon = 1/100$, the vendors at independent uniform points of $\{12/25, 13/25\}$ reach
the bound $1/25$. -/
example : ∫ q, |q.1 - 1 / 2| ∂(((1 / 2 : ENNReal) • Measure.dirac (1 / 2 - 2 * (1 / 100) : ℝ) +
      (1 / 2 : ENNReal) • Measure.dirac (1 / 2 + 2 * (1 / 100) : ℝ)).prod
      ((1 / 2 : ENNReal) • Measure.dirac (1 / 2 - 2 * (1 / 100) : ℝ) +
      (1 / 2 : ENNReal) • Measure.dirac (1 / 2 + 2 * (1 / 100) : ℝ))) +
    ∫ q, |q.2 - 1 / 2| ∂(((1 / 2 : ENNReal) • Measure.dirac (1 / 2 - 2 * (1 / 100) : ℝ) +
      (1 / 2 : ENNReal) • Measure.dirac (1 / 2 + 2 * (1 / 100) : ℝ)).prod
      ((1 / 2 : ENNReal) • Measure.dirac (1 / 2 - 2 * (1 / 100) : ℝ) +
      (1 / 2 : ENNReal) • Measure.dirac (1 / 2 + 2 * (1 / 100) : ℝ))) = 1 / 25 := by
  have := (two_vendors_attained (ε := 1 / 100) (by norm_num) (by norm_num)).2.2.2.2
  rw [this]
  norm_num

/-- Two vendors in $[0, 1]$ whose regrets over $T$ rounds are at most $0$ stay at the middle in
every round. -/
example {T : ℕ} (x y : Fin T → ℝ) (hx : ∀ t, x t ∈ Icc (0 : ℝ) 1)
    (hy : ∀ t, y t ∈ Icc (0 : ℝ) 1)
    (h₁ : ∀ z ∈ Icc (0 : ℝ) 1, ∑ t, sales z [y t] ≤ ∑ t, sales (x t) [y t] + 0 * T)
    (h₂ : ∀ z ∈ Icc (0 : ℝ) 1, ∑ t, sales z [x t] ≤ ∑ t, sales (y t) [x t] + 0 * T) (t : Fin T) :
    x t = 1 / 2 ∧ y t = 1 / 2 := by
  have h := two_vendors_history_le x y hx hy 0 h₁ h₂
  have h0 : ∑ s, (|x s - 1 / 2| + |y s - 1 / 2|) = 0 :=
    le_antisymm (by simpa using h) (Finset.sum_nonneg fun s _ ↦ by positivity)
  have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ by positivity)).1 h0 t
    (Finset.mem_univ _)
  have hx0 : |x t - 1 / 2| = 0 :=
    le_antisymm (by linarith [abs_nonneg (y t - 1 / 2)]) (abs_nonneg _)
  have hy0 : |y t - 1 / 2| = 0 :=
    le_antisymm (by linarith [abs_nonneg (x t - 1 / 2)]) (abs_nonneg _)
  exact ⟨by linarith [abs_eq_zero.1 hx0], by linarith [abs_eq_zero.1 hy0]⟩

/-- Against rivals at $0$ and $1$, the sites $1/4$ and $3/4$ together get at least half of the
customers. -/
example : 1 / 2 ≤ sales (1 / 4) [0, 1] + sales (3 / 4) [0, 1] :=
  sales_quarter_add_sales_three_quarters ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

/-- A vendor among three in $[0, 1]$ that gains at most $1/20$ on average by moving to one fixed
site has mean sales at least $1/5$. -/
example (μ : Measure (Fin 3 → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ q ∂μ, ∀ j, q j ∈ Icc (0 : ℝ) 1)
    (h : ∀ z ∈ Icc (0 : ℝ) 1,
      ∫ q, sales z [q 1, q 2] ∂μ ≤ ∫ q, sales (q 0) [q 1, q 2] ∂μ + 1 / 20) :
    1 / 5 ≤ ∫ q, sales (q 0) [q 1, q 2] ∂μ := by
  have := three_vendors_le μ hμ 0 (1 / 20) h
  norm_num at this ⊢
  linarith

/-- The first vendor of the law that attains the bound at $\varepsilon = 0$ has mean sales exactly
$1/4$. -/
example : ∫ q, sales (q 0) [q 1, q 2] ∂((1 / 4 : ENNReal) •
    (Measure.dirac ![1 / 4, 3 / 4, 1 / 4] + Measure.dirac ![1 / 2, 1 / 4, 3 / 4] +
      Measure.dirac ![1 / 2, 3 / 4, 1 / 4] + Measure.dirac ![3 / 4, 3 / 4, 1 / 4])) = 1 / 4 :=
  three_vendors_attained.2.2.2

end DomainsTest.Economics.HotellingLearners
