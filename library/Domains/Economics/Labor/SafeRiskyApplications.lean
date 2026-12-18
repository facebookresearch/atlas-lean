/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Labor.DirectedSearchMarket

/-!
# Workers send safe and risky applications

In a directed search market in which every worker sends two applications, a worker's best
portfolio sends one application at or below the largest wage `w̄` that maximizes the value
`p(w) w` of a single application, and the other at or above it, when the offer probability `p`
takes values in `(0, 1)` and is strictly decreasing on the posted wages and the posted wages are
positive.

## Main results

* `Domains.Economics.Labor.SafeRiskyApplications.safe_le_and_le_risky`: Galenianos and Kircher's
  safe and risky applications.

## Implementation notes

The posted wages always form a compact set, the support of the wage distribution on `[0, 1]`
(`isCompact_postedWages`). The theorem takes `w̄` with the properties that define it, the largest
maximizer of `p(w) w` over the posted wages, rather than proving that the maximum is attained,
which would need a continuity of `p` that the market does not impose. A worker's utility from
an ordered pair of posted wages is the market's `utility`, which the market's
`ordered_utility_formula` gives as `p(w₂) w₂ + (1 - p(w₂)) p(w₁) w₁`. The comparison of a
portfolio with one-application deviations is `le_and_le_of_largest_maximizer`, for any real
function `p` on any linearly ordered set of wages with positive values.

## References

* [M. Galenianos and P. Kircher, *Directed search with multiple job applications* (Section 3.1,
  Proposition 3.1 and its proof, with Lemma 2.1, pp. 10–14)][galenianos2009directed]
-/

@[expose] public section

open WantedExt.Economics.DirectedSearchMarketWanted

namespace Domains.Economics.Labor.SafeRiskyApplications

-- The posted wages are compact: they are the support of a measure on the compact `[0, 1]`.
theorem isCompact_postedWages (N : ℕ) (M : MarketData N) : IsCompact (postedWages N M) :=
  MeasureTheory.Measure.isClosed_support.isCompact

-- A portfolio `w₁ ≤ w₂` in a set `W` of wages, linearly ordered, with positive real values `x w`,
-- that maximizes `U(v₁, v₂) = p(v₂) x(v₂) + (1 - p(v₂)) p(v₁) x(v₁)` over the pairs `v₁ ≤ v₂` in
-- `W` has `w₁ ≤ w̄ ≤ w₂` when `p` takes values in `(0, 1)` and is strictly decreasing on `W` and
-- `w̄` is the largest maximizer of `p(w) x(w)` over `W`.
theorem le_and_le_of_largest_maximizer {α : Type*} [LinearOrder α] {W : Set α} (x : α → ℝ)
    (hW : ∀ w ∈ W, 0 < x w) {p : α → ℝ} (hp : ∀ w ∈ W, 0 < p w ∧ p w < 1)
    (hanti : StrictAntiOn p W) {wbar : α} (hwbar : wbar ∈ W)
    (hmax : ∀ w ∈ W, p w * x w ≤ p wbar * x wbar)
    (hlargest : ∀ w ∈ W, p w * x w = p wbar * x wbar → w ≤ wbar)
    {w₁ w₂ : α} (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ W) (h12 : w₁ ≤ w₂)
    (hopt : ∀ v₁ ∈ W, ∀ v₂ ∈ W, v₁ ≤ v₂ →
      p v₂ * x v₂ + (1 - p v₂) * (p v₁ * x v₁) ≤ p w₂ * x w₂ + (1 - p w₂) * (p w₁ * x w₁)) :
    w₁ ≤ wbar ∧ wbar ≤ w₂ := by
  constructor
  · -- Otherwise replacing the safe application `w₁` by `w̄` raises the utility.
    by_contra h
    push Not at h
    have hlt : p w₁ * x w₁ < p wbar * x wbar := lt_of_le_of_ne (hmax w₁ hw₁)
      fun heq => absurd (hlargest w₁ hw₁ heq) (not_le.2 h)
    have hdev := hopt wbar hwbar w₂ hw₂ (h.le.trans h12)
    have h2 := (hp w₂ hw₂).2
    nlinarith
  · -- Otherwise replacing the risky application `w₂` by `w̄` raises the utility.
    by_contra h
    push Not at h
    have hdev := hopt w₁ hw₁ wbar hwbar (h12.trans h.le)
    have hpw : p wbar < p w₂ := hanti hw₂ hwbar h
    have hv₁ : 0 < p w₁ * x w₁ := mul_pos (hp w₁ hw₁).1 (hW w₁ hw₁)
    have hm := hmax w₂ hw₂
    nlinarith

-- The utility of an ordered pair of posted wages.
theorem utility_pair {b : ℝ} {M : MarketData 2} (hM : IsDirectedSearchMarket b 2 M)
    {v₁ v₂ : unitInterval} (hv₁ : v₁ ∈ postedWages 2 M) (hv₂ : v₂ ∈ postedWages 2 M)
    (h12 : v₁ ≤ v₂) :
    M.utility ![v₁, v₂] = (M.p v₂ : ℝ) * v₂ + (1 - (M.p v₂ : ℝ)) * ((M.p v₁ : ℝ) * v₁) := by
  have hmono : Monotone ![v₁, v₂] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have h0 : Finset.univ.filter (fun l : Fin 2 => (0 : Fin 2) < l) = {1} := by decide
  have h1 : Finset.univ.filter (fun l : Fin 2 => (1 : Fin 2) < l) = ∅ := by decide
  rw [hM.ordered_utility_formula ![v₁, v₂] (fun k => by fin_cases k <;> assumption) hmono]
  simp only [Fin.sum_univ_two, h0, h1, Finset.prod_singleton, Finset.prod_empty,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Workers send safe and risky applications.** In a directed search market with worker mass
$b > 0$ in which every worker sends $N = 2$ applications, let $W \subseteq [0, 1]$ be the set of
posted wages, and suppose that $W \subset (0, 1]$ and that the offer probability $p$ takes values in
$(0, 1)$ and is strictly decreasing on $W$. Suppose that $p(w)\,w$ attains its maximum $u_1$ on
$W$ and that the wages attaining it have a largest element $\bar w$. If a pair $w_1 \le w_2$ in
$W$ maximizes the worker's utility
$U(w_1, w_2) = p(w_2) w_2 + (1 - p(w_2))\, p(w_1) w_1$ over the pairs $v_1 \le v_2$ in $W$, then
$$w_1 \le \bar w \le w_2.$$

Source: [M. Galenianos and P. Kircher, *Directed search with multiple job applications*
(Section 3.1, Proposition 3.1 and its proof, pp. 12–14)][galenianos2009directed], which states it
for any distribution of posted wages, with the strict decrease of $p$ derived there from worker
optimization on the posted wages at or above the lowest wage that receives applications
(Lemma 2.1, p. 10) and the maximum $u_1$ attained because the queue length is continuous and the
posted wages are closed (footnote 12, p. 13); here the strict decrease of $p$ on all posted wages,
its values in $(0, 1)$, the positivity of the posted wages, the attained maximum and its largest
maximizer $\bar w$ are hypotheses. -/
theorem safe_le_and_le_risky {b : ℝ} {hb : 0 < b} {h2 : 1 ≤ 2}
    (M : (DirectedSearchMarket b hb 2 h2).1)
    (hW : ∀ w ∈ postedWages 2 M.1, 0 < (w : ℝ))
    (hp : ∀ w ∈ postedWages 2 M.1, 0 < (M.1.p w : ℝ) ∧ (M.1.p w : ℝ) < 1)
    (hanti : StrictAntiOn (fun w => (M.1.p w : ℝ)) (postedWages 2 M.1))
    {wbar : unitInterval} (hwbar : wbar ∈ postedWages 2 M.1)
    (hmax : ∀ w ∈ postedWages 2 M.1, (M.1.p w : ℝ) * w ≤ (M.1.p wbar : ℝ) * wbar)
    (hlargest : ∀ w ∈ postedWages 2 M.1,
      (M.1.p w : ℝ) * w = (M.1.p wbar : ℝ) * wbar → w ≤ wbar)
    {w₁ w₂ : unitInterval} (hw₁ : w₁ ∈ postedWages 2 M.1) (hw₂ : w₂ ∈ postedWages 2 M.1)
    (h12 : w₁ ≤ w₂)
    (hopt : ∀ v₁ ∈ postedWages 2 M.1, ∀ v₂ ∈ postedWages 2 M.1, v₁ ≤ v₂ →
      M.1.utility ![v₁, v₂] ≤ M.1.utility ![w₁, w₂]) :
    w₁ ≤ wbar ∧ wbar ≤ w₂ := by
  refine le_and_le_of_largest_maximizer (fun w : unitInterval => (w : ℝ)) hW hp hanti hwbar hmax
    hlargest hw₁ hw₂ h12 fun v₁ hv₁ v₂ hv₂ hv12 => ?_
  rw [← utility_pair M.2 hv₁ hv₂ hv12, ← utility_pair M.2 hw₁ hw₂ h12]
  exact hopt v₁ hv₁ v₂ hv₂ hv12

end Domains.Economics.Labor.SafeRiskyApplications
