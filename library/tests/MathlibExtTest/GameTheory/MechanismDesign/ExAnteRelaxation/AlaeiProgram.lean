/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiProgram
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

-- A positive level uses the shared inverse. Nonpositive levels keep the defined fallback.
example : levelPrice 1 = AnonymousPricingConstant.Rinv 1 ∧
    levelPrice 0 = 2 ∧ levelPrice (-1) = 2 := by norm_num [levelPrice]

-- The normalized constraint is genuinely feasible for the analytic upper bound.
example : IsTriangularAPBound alaeiRho := isTriangularAPBound_alaeiRho
-- The exact finite four-buyer certificate rules out every constant at most `2.38`; it is no
-- leastness statement.
example : (238 : ℝ) / 100 < alaeiRho :=
  lowerBound_four_of_isTriangularAPBound isTriangularAPBound_alaeiRho

/-! ### `levelPrice` and `levelQ` at positive, zero and negative levels -/

-- A positive level `R 2 > 0`: its price is `2`, and `levelQ` there is `alaeiQ 2 > 0`.
example : levelPrice (AnonymousPricingConstant.R 2) = 2 ∧
    levelQ (AnonymousPricingConstant.R 2) = alaeiQ 2 ∧
    0 < levelQ (AnonymousPricingConstant.R 2) := by
  have hR : 0 < AnonymousPricingConstant.R 2 := AnonymousPricingConstant.R_pos one_lt_two
  have hP : levelPrice (AnonymousPricingConstant.R 2) = 2 := by
    simp only [levelPrice, hR, ↓reduceIte]; exact AnonymousPricingConstant.Rinv_R one_lt_two
  have hQ : levelQ (AnonymousPricingConstant.R 2) = alaeiQ 2 := by
    simp only [levelQ, hR, ↓reduceIte, hP]
  exact ⟨hP, hQ, by rw [hQ]; exact alaeiQ_pos one_lt_two⟩

-- Level `0`: `levelQ 0 = 0` stands for the source's `Q(∞) = 0`. It is not the value of `alaeiQ` at
-- the fallback price `levelPrice 0 = 2`, and the fallback is no inverse: `R 2 ≠ 0`.
example : levelQ 0 = 0 ∧ levelPrice 0 = 2 ∧ levelQ 0 < alaeiQ (levelPrice 0) ∧
    AnonymousPricingConstant.R (levelPrice 0) ≠ 0 := by
  have hP : levelPrice 0 = 2 := by simp [levelPrice]
  refine ⟨by simp [levelQ], hP, ?_, ?_⟩
  · rw [hP, show levelQ 0 = 0 by simp [levelQ]]; exact alaeiQ_pos one_lt_two
  · rw [hP]; exact (AnonymousPricingConstant.R_pos one_lt_two).ne'

-- A negative level keeps both conventions.
example : levelQ (-1) = 0 ∧ levelPrice (-1) = 2 := by norm_num [levelQ, levelPrice]

/-! ### `sortedSeq` follows the permutation -/

-- Swapping two distinct values: the order changes, and index `2` is out of range.
example : sortedSeq (Equiv.swap 0 1) ![(3 : ℝ), 5] 0 = 5 ∧
    sortedSeq (Equiv.swap 0 1) ![(3 : ℝ), 5] 1 = 3 ∧
    sortedSeq (Equiv.swap 0 1) ![(3 : ℝ), 5] 2 = 0 ∧
    sortedSeq (Equiv.swap 0 1) ![(3 : ℝ), 5] 0 ≠ ![(3 : ℝ), 5] 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sortedSeq_of_lt _ _ (by norm_num)]
    rw [show (⟨0, by norm_num⟩ : Fin 2) = 0 from rfl, Equiv.swap_apply_left]; rfl
  · rw [sortedSeq_of_lt _ _ (by norm_num)]
    rw [show (⟨1, by norm_num⟩ : Fin 2) = 1 from rfl, Equiv.swap_apply_right]; rfl
  · simp [sortedSeq]
  · rw [sortedSeq_of_lt _ _ (by norm_num)]
    rw [show (⟨0, by norm_num⟩ : Fin 2) = 0 from rfl, Equiv.swap_apply_left]; norm_num

/-! ### The sorted bound and its hypotheses -/

private noncomputable def wS : ℕ → ℝ := fun i => if i = 0 then 3 else 2
private noncomputable def rS : ℕ → ℝ := fun i => if i = 0 then 1 else 1 / 2
private noncomputable def qS : ℕ → ℝ := fun i => if i = 0 then 1 / 3 else 1 / 4

-- Two sorted agents of values `3 ≥ 2` with total revenue `3/2 > 1`: the case of the proof that
-- sets aside the first unit but keeps the remaining `1/2` at the second index.
example : ∑ i ∈ Finset.range 2, rS i = 3 / 2 := by norm_num [Finset.sum_range_succ, rS]
example : ∑ i ∈ Finset.range 2, rS i ≤ alaeiRho := by
  refine sorted_sum_le_alaeiRho (w := wS) (q := qS) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i k hik hk
    interval_cases k <;> interval_cases i <;> norm_num [wS]
  · intro i hi; interval_cases i <;> norm_num [rS]
  · intro i hi; interval_cases i <;> norm_num [rS]
  · intro i hi; interval_cases i <;> norm_num [rS, wS, qS]
  · intro i hi; interval_cases i <;> norm_num [qS]
  · norm_num [Finset.sum_range_succ, qS]
  · intro k hk _
    interval_cases k
    · norm_num [Finset.sum_range_succ, rS, wS]
      exact Real.log_le_log (by norm_num) (by norm_num)
    · norm_num [Finset.sum_range_succ, rS, wS]
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      exact Real.log_le_log (by norm_num) (by norm_num)

-- Total capacity is needed: with `w = r = q = 1` on `n > alaeiRho` agents every other hypothesis
-- holds (the price constraints are vacuous at value `1`), and the revenue is `n`.
example : ¬ ∀ (n : ℕ) (w r q : ℕ → ℝ), (∀ i k, i ≤ k → k < n → w k ≤ w i) →
    (∀ i < n, 0 ≤ r i) → (∀ i < n, r i ≤ 1) → (∀ i < n, r i ≤ w i * q i) →
    (∀ i < n, 0 ≤ q i) →
    (∀ k < n, 1 < w k →
      ∑ i ∈ Finset.range (k + 1), Real.log (1 + r i / w k) ≤ Real.log (w k / (w k - 1))) →
    ∑ i ∈ Finset.range n, r i ≤ alaeiRho := by
  intro h
  obtain ⟨n, hn⟩ := exists_nat_gt alaeiRho
  have := h n (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ _ _ _ => le_rfl)
    (fun _ _ => zero_le_one) (fun _ _ => le_rfl) (fun _ _ => by norm_num)
    (fun _ _ => zero_le_one) (fun _ _ h1 => absurd h1 (lt_irrefl 1))
  simp at this
  linarith

-- A certain sale can earn the full price, including below the normalization price one.
example : triPriceRev ![(2 : ℝ)] ![1] (1 / 2) = 1 / 2 := by
  norm_num [triPriceRev, priceRev, triSale, Fin.prod_univ_one]

-- With both tops and the posted price equal to 1, independent half-mass top atoms earn 3/4.
example : triPriceRev ![(1 : ℝ), 1] ![1 / 2, 1 / 2] 1 = 3 / 4 := by
  norm_num [triPriceRev, priceRev, triSale, Fin.prod_univ_two]

-- Keep the posted price at 1 but move both tops to 2: the receipt changes to 8/9.
example : triPriceRev ![(2 : ℝ), 2] ![1 / 2, 1 / 2] 1 = 8 / 9 := by
  norm_num [triPriceRev, priceRev, triSale, Fin.prod_univ_two]

-- The singleton endpoint equalities use the hypotheses, not equality from a ≤ conclusion.
example {a b z : ℝ} (ha : 0 ≤ a) (h : a + b = z) (hz : z ≤ b) :
    a = 0 ∧ b = z ∧ Real.log (1 + a) + Real.log (1 + b) = Real.log (1 + z) := by
  have e : a = 0 := by linarith
  have f : b = z := by linarith
  exact ⟨e, f, by simp [e, f]⟩

example (r : ℝ) : Real.log (1 + r) / 1 = Real.log (1 + r / 1) := by simp

example (p : ℝ) : Real.log (1 + (0 : ℝ)) / p = Real.log (1 + 0 / p) := by simp

-- At (p, r) = (2, 2), Bernoulli's logarithmic comparison is strict.
example : Real.log 3 / 2 < Real.log 2 := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 2 * 2)
  rw [Real.log_mul (by norm_num) (by norm_num)] at h
  linarith

/-! ### The triangular upper bound with an unnormalized and a zero bound `M` -/

private lemma triPriceRev_four_half {p : ℝ} (hp : 0 < p) (hp4 : p ≤ 4) :
    triPriceRev ![(4 : ℝ)] ![1 / 2] p = 4 * p / (p + 4) := by
  simp only [triPriceRev, priceRev, triSale, Fin.prod_univ_one, Matrix.cons_val_fin_one,
    not_lt.2 hp4, ↓reduceIte]
  field_simp
  ring

private lemma bound_four_half : ∀ p, 0 < p → triPriceRev ![(4 : ℝ)] ![1 / 2] p ≤ 2 := by
  intro p hp
  by_cases hp4 : p ≤ 4
  · rw [triPriceRev_four_half hp hp4, div_le_iff₀ (by linarith)]
    linarith
  · simp [triPriceRev, priceRev, triSale, not_le.1 hp4]

-- One bidder `Tri(4, 1/2)` earns at most `2` at every positive price; the bound gives `2 ≤ 2 ρ`.
example : ∑ i, ![(4 : ℝ)] i * ![(1 / 2 : ℝ)] i ≤ alaeiRho * 2 :=
  isTriangularAPBound_alaeiRho 1 ![4] ![1 / 2] (fun _ => by simp) (fun _ => by simp)
    (by norm_num [Fin.sum_univ_one]) 2 bound_four_half

-- A bidder of value `0` earns nothing at any positive price, so `M = 0` is a valid bound.
example : ∑ i, ![(0 : ℝ)] i * ![(1 : ℝ)] i ≤ alaeiRho * 0 :=
  isTriangularAPBound_alaeiRho 1 ![0] ![1] (fun _ => by simp) (fun _ => by simp)
    (by norm_num [Fin.sum_univ_one]) 0 fun p hp => by
      simp [triPriceRev, priceRev, triSale, hp]

/-! ### A finite program: one bidder `Tri(2, 1/2)`

At a positive price `p ≤ 2` the bidder accepts with probability `2 / (p + 2)`, so the constraint
(P3.1) reads `2p / (p + 2) ≤ 1`, that is `p ≤ 2`; above `2` the bidder never buys. -/

private lemma triPriceRev_two_half {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    triPriceRev ![(2 : ℝ)] ![1 / 2] p = 2 * p / (p + 2) := by
  simp only [triPriceRev, priceRev, triSale, Fin.prod_univ_one, Matrix.cons_val_fin_one,
    not_lt.2 hp2, ↓reduceIte]
  field_simp
  ring

private lemma feasible_two_half : ∀ p, 0 < p → triPriceRev ![(2 : ℝ)] ![1 / 2] p ≤ 1 := by
  intro p hp
  by_cases hp2 : p ≤ 2
  · rw [triPriceRev_two_half hp hp2, div_le_one (by linarith)]
    linarith
  · simp [triPriceRev, priceRev, triSale, not_le.1 hp2]

-- The constraint binds at the bidder's value: the atom `1/2` at `2` earns exactly `1`.
example : triPriceRev ![(2 : ℝ)] ![1 / 2] 2 = 1 := by
  rw [triPriceRev_two_half two_pos le_rfl]; norm_num

-- Its logarithmic form at the price `2`: `log (1 + 2 · (1/2) / 2) ≤ log (2 / (2 - 1))`.
example : ∑ i, Real.log (1 + (if (2 : ℝ) ≤ ![(2 : ℝ)] i then ![(2 : ℝ)] i * ![(1 / 2 : ℝ)] i / 2
    else 0)) ≤ Real.log (2 / (2 - 1)) :=
  sum_log_le_of_triPriceRev_le_one (fun _ => by simp) (fun _ => by simp; norm_num)
    (by norm_num) (feasible_two_half 2 two_pos)

-- The objective `2 · 1/2 = 1` is within `ρ` by the normalized upper bound.
example : ∑ i, ![(2 : ℝ)] i * ![(1 / 2 : ℝ)] i ≤ alaeiRho :=
  sum_le_alaeiRho_of_triPriceRev_le_one (fun _ => by simp) (fun _ => by simp)
    (by norm_num [Fin.sum_univ_one]) feasible_two_half

-- Mutation: the capacity `1/2 + 1/1000` makes the price `2` earn `1.002`, so the instance is not
-- feasible for the normalized program.
example : triPriceRev ![(2 : ℝ)] ![1 / 2 + 1 / 1000] 2 = 1002 / 1000 := by
  simp only [triPriceRev, priceRev, triSale, Fin.prod_univ_one, Matrix.cons_val_fin_one,
    lt_irrefl, ↓reduceIte]
  norm_num
example : ¬ ∀ p, 0 < p → triPriceRev ![(2 : ℝ)] ![1 / 2 + 1 / 1000] p ≤ 1 := fun h => by
  have h2 := h 2 two_pos
  simp only [triPriceRev, priceRev, triSale, Fin.prod_univ_one, Matrix.cons_val_fin_one,
    lt_irrefl, ↓reduceIte] at h2
  norm_num at h2
