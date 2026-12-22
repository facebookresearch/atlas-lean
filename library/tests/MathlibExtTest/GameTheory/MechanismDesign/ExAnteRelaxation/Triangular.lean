/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.Triangular
import Mathlib.Tactic.NormNum

/-! # Checks for the triangular program

Sale probabilities of triangular bidders below, at and above the top value (including the atom
at a positive top value and the point mass `q = 1`), the anonymous pricing revenue of two
bidders, both branches of the triangular revenue curve and its `q = 1` endpoint, the sale
probability of the unit density below, inside and above `[0, 1]`, the ex ante revenue of a
triangular instance and the sign hypotheses it needs, the scope of the value-checking lemma
(no bidders, all-zero values) and the sign of its bound `M` (no bidders, `M = -1`), the
revenue of the two rational instances at the values `43/100` and `21/5`, and the conditional
lower bounds.
-/

open Set MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

/-! ### Sale probabilities and revenue -/

-- `Tri(2, 1/2)`: price `1` inside, the atom `1/2` at the top value `2`, nothing above it.
example : triSale 2 (1 / 2) 1 = 2 / 3 := by norm_num [triSale]

example : triSale 2 (1 / 2) 2 = 1 / 2 := by norm_num [triSale]

example : triSale 2 (1 / 2) 3 = 0 := by norm_num [triSale]

-- The point mass `q = 1` accepts every positive price up to its value.
example : triSale 2 1 1 = 1 := by norm_num [triSale]

-- Domain control: at a negative price the formula is not a probability.
example : triSale 2 (1 / 2) (-1) = 2 := by norm_num [triSale]

-- Two independent `Tri(2, 1/2)` bidders: price `2` sells with probability `3/4`, earning `3/2`;
-- price `3` sells to nobody.
example : triPriceRev (fun _ : Fin 2 => (2 : ℝ)) (fun _ => 1 / 2) 2 = 3 / 2 := by
  norm_num [triPriceRev, priceRev, triSale, Fin.prod_univ_two]

example : triPriceRev (fun _ : Fin 2 => (2 : ℝ)) (fun _ => 1 / 2) 3 = 0 := by
  norm_num [triPriceRev, priceRev, triSale, Fin.prod_univ_two]

-- Sign control for `priceRev_le_priceRev`: at the price `-1`, raising the acceptance
-- probability from `0` to `1` lowers the value from `0` to `-1`.
example : priceRev (fun _ : Fin 1 => (0 : ℝ)) (-1) = 0 ∧
    priceRev (fun _ : Fin 1 => (1 : ℝ)) (-1) = -1 := by
  norm_num [priceRev]

/-! ### Revenue curves -/

-- Both branches of `triCurve 2 (1/2)` and the endpoint `x = 1`.
example : triCurve 2 (1 / 2) (1 / 4) = 1 / 2 := by norm_num [triCurve]

example : triCurve 2 (1 / 2) (3 / 4) = 1 / 2 := by norm_num [triCurve]

example : triCurve 2 (1 / 2) 1 = 0 := by norm_num [triCurve]

-- For `q = 1` the curve is the line `x ↦ v x`, ending at `(1, v)`, not at `(1, 0)`.
example : triCurve 3 1 1 = 3 := by norm_num [triCurve]

-- The unit density on `[0, 1]`: sale probability `1` below the interval, `1 - p` inside, `0`
-- above.
example : saleProb (fun _ => 1) 0 1 (-1) = 1 := by
  norm_num [saleProb, uniform_survival]

example : saleProb (fun _ => 1) 0 1 (1 / 4) = 3 / 4 := by
  norm_num [saleProb, uniform_survival]

example : saleProb (fun _ => 1) 0 1 2 = 0 := by
  norm_num [saleProb, uniform_survival]

/-! ### Ex ante revenue -/

-- Two `Tri(2, 1/2)` curves have ex ante revenue `2`.
example : exAnteRevenue (fun _ : Fin 2 => triCurve 2 (1 / 2)) = 2 := by
  rw [exAnteRevenue_triangle (v := fun _ => 2) (q := fun _ => 1 / 2) (fun _ => by norm_num)
    (fun _ => by norm_num) (by norm_num [Fin.sum_univ_two])]
  norm_num [Fin.sum_univ_two]

-- Sign control for `exAnteRevenue_triangle`: one curve with `v = -1`, `q = 1/2` satisfies the
-- capacity constraint, but its ex ante revenue is at least `0` (sell with probability `0`), not
-- `-1/2`.
example : exAnteRevenue (fun _ : Fin 1 => triCurve (-1) (1 / 2)) ≠ -1 / 2 := by
  have hle : ∀ x ∈ Icc (0 : ℝ) 1, triCurve (-1) (1 / 2) x ≤ 0 := by
    intro x hx
    unfold triCurve
    split_ifs
    · linarith [hx.1]
    · have : 0 ≤ 1 - x := by linarith [hx.2]
      have : (-1 : ℝ) * (1 / 2) * (1 - x) / (1 - 1 / 2) = -(1 - x) := by ring
      linarith
  have hbdd : BddAbove (exAnteValues fun _ : Fin 1 => triCurve (-1) (1 / 2)) :=
    bddAbove_exAnteValues fun _ => ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hle x hx⟩
  have h := sum_le_exAnteRevenue hbdd isExAnteFeasible_zero
  intro heq
  rw [heq] at h
  norm_num [triCurve] at h

/-! ### Checking at the values is not attainment -/

-- With no bidders the lemma applies with `M = 0`, vacuously at the values: there is no index.
example : ∀ p : ℝ, 0 < p → triPriceRev (fun i : Fin 0 => i.elim0) (fun i => i.elim0) p ≤ 0 :=
  fun _ hp => triPriceRev_le_of_le_at_values (fun i => i.elim0) (fun i => i.elim0) le_rfl
    (fun k => k.elim0) hp

-- The bound must be nonnegative: with no bidders every check holds vacuously for `M = -1`, but
-- the revenue at price `1` is `0`, so the conclusion fails without `0 ≤ M`.
example : (∀ k : Fin 0, triPriceRev (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
      ((fun i : Fin 0 => i.elim0) k : ℝ) ≤ -1) ∧
    ¬ triPriceRev (fun i : Fin 0 => (i.elim0 : ℝ)) (fun i => i.elim0) 1 ≤ -1 :=
  ⟨fun k => k.elim0, by norm_num [triPriceRev, priceRev]⟩

-- With all values `0` every positive price earns `0`; no value is a positive candidate price.
example : triPriceRev (fun _ : Fin 2 => (0 : ℝ)) (fun _ => 1 / 2) 1 = 0 := by
  norm_num [triPriceRev, priceRev, triSale]

/-! ### The rational instances and the lower bounds -/

-- The three-bidder instance earns its bound `M` exactly at the value `43/100`.
example : triPriceRev ![3 / 5, 18, 43 / 100] ![38 / 100, 2 / 100, 60 / 100] (43 / 100) =
    1835790099 / 4831005500 := by
  norm_num [triPriceRev, priceRev, triSale, Fin.prod_univ_three]

-- The four-bidder instance earns its bound `M` exactly at the value `21/5`.
example : triPriceRev ![44, 21 / 5, 41 / 20, 33 / 20] ![33 / 1000, 114 / 1000, 367 / 1000,
    486 / 1000] (21 / 5) = 11170831 / 7657500 := by
  norm_num [triPriceRev, priceRev, triSale, Fin.prod_univ_four]

-- No constant below `2.38` bounds the triangular program; in particular `2` does not.
example : ¬ IsTriangularAPBound 2 := fun h => by
  have := lowerBound_four_of_isTriangularAPBound h
  norm_num at this

example {c : ℝ} (hc : IsTriangularAPBound c) : 2 ≤ c := two_le_of_isTriangularAPBound hc

example {c : ℝ} (hc : IsTriangularAPBound c) : 4 / 3 ≤ c := four_thirds_le_of_isTriangularAPBound hc

/-! ### Axioms -/

/-- info: 'MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.exAnteRevenue_le_mul_of_isTriangularAPBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exAnteRevenue_le_mul_of_isTriangularAPBound

/-- info: 'MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.lowerBound_four_of_isTriangularAPBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerBound_four_of_isTriangularAPBound
