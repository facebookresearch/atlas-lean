/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# Bargaining with a power utility

An allocation specifies monetary shares, not utilities. With disagreement at zero, the Nash
product at $(x,y)$ is $x y^a$. Leaving money unallocated is feasible.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§12.4, Example 12.4.7, p. 213, considers one unit, a linear first utility and an increasing
concave second utility. It gives the monetary split $(2/3,1/3)$ for square root. The
power-family solution for all $a>0$ and its equality criteria are derived here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.PowerUtilityBargaining

/-- **Feasible monetary allocations.** Each partner receives a nonnegative amount, and their
combined allocation cannot exceed one unit.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, §12.4, Example 12.4.7, p. 213 (the monetary domain). -/
def feasibleSplits : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

private theorem eq_of_product_ge {a u v x y : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hs : u + v = 1) (hw : a * u = v) (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : x + y ≤ 1)
    (h : u * v ^ a ≤ x * y ^ a) : x = u ∧ y = v := by
  have hx' := div_nonneg hx hu.le
  have hy' := div_nonneg hy hv.le
  have hprod : 1 ≤ (x / u) * (y / v) ^ a := by
    rw [Real.div_rpow hy hv.le, div_mul_div_comm,
      one_le_div (mul_pos hu (Real.rpow_pos_of_pos hv a))]
    exact h
  have hgeom : 1 ≤ (x / u) ^ u * (y / v) ^ v := by
    calc 1 = (1 : ℝ) ^ u := (Real.one_rpow _).symm
      _ ≤ ((x / u) * (y / v) ^ a) ^ u := Real.rpow_le_rpow zero_le_one hprod hu.le
      _ = _ := by rw [Real.mul_rpow hx' (Real.rpow_nonneg hy' _), ← Real.rpow_mul hy', hw]
  have ham := Real.geom_mean_le_arith_mean2_weighted hu.le hv.le hx' hy' hs
  have havg : u * (x / u) + v * (y / v) = x + y := by field_simp
  have hbudget : x + y = 1 := le_antisymm hb (hgeom.trans (ham.trans_eq havg))
  have hratio := (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hu hv hx' hy' hs).1
    (le_antisymm ham ((havg.trans hbudget).trans_le hgeom))
  rw [← hratio, ← add_mul, hs, one_mul, hbudget] at havg
  exact ⟨(div_eq_one_iff_eq hu.ne').1 havg, (div_eq_one_iff_eq hv.ne').1 (hratio.symm.trans havg)⟩

/-- **Unique monetary split for power utility.** Let $a>0$. With utilities $x$ and $y^a$ and zero
disagreement payoffs, the feasible maximizers of the Nash product consist of the single
allocation $(1/(1+a),a/(1+a))$.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§12.4, Example 12.4.7, p. 213, gives $(2/3,1/3)$ for square-root utility ($a=1/2$). The unique
allocation $(1/(1+a),a/(1+a))$ for every $a>0$, including exponents above one outside the
book's concavity setting, is proved here. -/
theorem isMaxOn_powerProduct_iff {a : ℝ} (ha : 0 < a) (p : ℝ × ℝ) :
    (p ∈ feasibleSplits ∧ IsMaxOn (fun q : ℝ × ℝ => q.1 * q.2 ^ a) feasibleSplits p) ↔
      p = (1 / (1 + a), a / (1 + a)) := by
  let u := 1 / (1 + a)
  let v := a / (1 + a)
  have hd : 0 < 1 + a := by positivity
  have hu : 0 < u := one_div_pos.mpr hd
  have hv : 0 < v := div_pos ha hd
  have hs : u + v = 1 := by dsimp [u, v]; field_simp
  have hw : a * u = v := by dsimp [u, v]; ring
  have hm : (u, v) ∈ feasibleSplits := ⟨hu.le, hv.le, hs.le⟩
  have only_eq (q : ℝ × ℝ) (hq : q ∈ feasibleSplits) (h : u * v ^ a ≤ q.1 * q.2 ^ a) :
      q = (u, v) := Prod.ext_iff.mpr (eq_of_product_ge hu hv hs hw hq.1 hq.2.1 hq.2.2 h)
  change _ ↔ p = (u, v)
  constructor
  · rintro ⟨hp, h⟩
    exact only_eq p hp (isMaxOn_iff.mp h _ hm)
  · rintro rfl
    refine ⟨hm, isMaxOn_iff.mpr fun q hq => ?_⟩
    change q.1 * q.2 ^ a ≤ u * v ^ a
    by_contra! h
    exact h.ne (congrArg (fun z : ℝ × ℝ => z.1 * z.2 ^ a) (only_eq q hq h.le)).symm

/-- **Budget exhaustion and the neutral partner's share.** A maximizing allocation spends the
entire unit. With $0<a≤1$, the first share is at least half, and exceeds half exactly for $a<1$.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§12.4, Example 12.4.7, p. 213, compares the linear partner's share with one half for concave
second utility and gives $(2/3,1/3)$ for square root. For powers $0<a\le1$, the exact
comparison (strict for $a<1$, equality for $a=1$) and budget exhaustion are proved here. -/
theorem shares_of_maximizer {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) {p : ℝ × ℝ}
    (hp : p ∈ feasibleSplits) (hmax : IsMaxOn (fun q : ℝ × ℝ => q.1 * q.2 ^ a) feasibleSplits p) :
    p.1 + p.2 = 1 ∧ 1 / 2 ≤ p.1 ∧ (1 / 2 < p.1 ↔ a < 1) := by
  obtain rfl := (isMaxOn_powerProduct_iff ha p).1 ⟨hp, hmax⟩
  have hd : 0 < 1 + a := by positivity
  dsimp only
  refine ⟨by field_simp, ?_, ?_⟩
  · apply (le_div_iff₀ hd).2
    linarith
  · rw [lt_div_iff₀ hd]
    constructor <;> intro h <;> linarith

/-- **Square-root bargaining.** When the second utility is $\sqrt{y}$, the product with the first
partner's utility is maximized at just one feasible allocation: $(2/3,1/3)$ in monetary shares.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§12.4, Example 12.4.7, p. 213, reports $(2/3,1/3)$ as the optimal allocation with linear and
square-root utilities on the one-unit budget. The feasible-maximizer equivalence is proved
here for that same monetary problem. -/
theorem isMaxOn_sqrtProduct_iff (p : ℝ × ℝ) :
    (p ∈ feasibleSplits ∧ IsMaxOn (fun q : ℝ × ℝ => q.1 * Real.sqrt q.2) feasibleSplits p) ↔
      p = (2 / 3, 1 / 3) := by
  simpa only [Real.sqrt_eq_rpow, show (1 / (1 + 1 / 2) : ℝ) = 2 / 3 by norm_num,
    show ((1 / 2) / (1 + 1 / 2) : ℝ) = 1 / 3 by norm_num] using
    isMaxOn_powerProduct_iff (a := 1 / 2) (by norm_num) p

end MathlibExt.GameTheory.PowerUtilityBargaining
