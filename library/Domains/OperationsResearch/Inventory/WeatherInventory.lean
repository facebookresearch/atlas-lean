/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# Optimal inventory under two weather outcomes

An order can leave some of the cash budget unused. Profit is sales revenue less the actual
purchase cost, so no special assumption of full investment is needed. Weather is drawn with
a specified probability rather than selected by a minimizing player.
-/

@[expose] public noncomputable section

namespace Inventory.WeatherInventory

/-- **Realised profit of an order in each weather.** An order of `u` umbrellas and `g` pairs of
sunglasses (nonnegative whole numbers) is placed once, before the weather is observed; its
realised profit depends on the weather (`rain = true` for rain). An umbrella costs 5 and sells for
10; a pair of sunglasses costs 2 and sells for 5. Rain demand is 500 umbrellas and no glasses;
sunshine demand is 100 umbrellas and 1000 pairs of glasses. Sales of each good are capped by its
demand and excess units have no salvage value, so the profit is the revenue from these sales minus
the cost `5 * u + 2 * g` of the whole order.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.13, p. 52, specifies the prices and weather demands
and presents two buying strategies. Here the same payoffs are defined for arbitrary whole-unit
orders, with sales capped separately for each good. -/
def profit (rain : Bool) (u g : ℕ) : ℤ :=
  (if rain then 10 * (min u 500 : ℕ) else 10 * min u 100 + 5 * min g 1000 : ℕ) -
    (5 * (u : ℤ) + 2 * g)

/-- **Expected concession profit at a prescribed rain probability.** With rain chance $p$ in
$[0,1]$, the expected profit from an order is its rain profit weighted by $p$ plus its sunshine
profit weighted by $1-p$. The formula extends algebraically to a real argument; only probabilities
in $[0,1]$ are used in the optimality statements.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.13, p. 52, asks for optimal play at rain chance
one half. The general-probability expectation for the enlarged inventory menu is defined here. -/
def expected (p : ℝ) (stock : ℕ × ℕ) : ℝ :=
  p * profit true stock.1 stock.2 + (1 - p) * profit false stock.1 stock.2

private theorem cap_rain {u g : ℕ} (budget : 5 * u + 2 * g ≤ 2500) :
    profit true u g ≤ 2500 ∧ (profit true u g = 2500 ↔ u = 500 ∧ g = 0) := by
  simp only [profit, ↓reduceIte]; push_cast; omega

private theorem cap_sun (u g : ℕ) : profit false u g ≤ 3500 ∧
    (profit false u g = 3500 ↔ u = 100 ∧ g = 1000) := by
  simp only [profit, Bool.false_eq_true, ↓reduceIte]; push_cast; omega

private theorem cap_break {u g : ℕ} (budget : 5 * u + 2 * g ≤ 2500) :
    5 * profit true u g + 4 * profit false u g ≤ 6500 ∧
    (5 * profit true u g + 4 * profit false u g = 6500 ↔
      ∃ k : ℕ, k ≤ 200 ∧ u = 100 + 2 * k ∧ g + 5 * k = 1000) := by
  have core : 5 * profit true u g + 4 * profit false u g ≤ 6500 ∧
      (5 * profit true u g + 4 * profit false u g = 6500 ↔ 5 * u + 2 * g = 2500 ∧ 100 ≤ u) := by
    have hu : u ≤ 500 := by omega
    by_cases uu : u ≤ 100 <;> by_cases gg : g ≤ 1000 <;>
      simp only [profit, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_left hu,
        Nat.min_def, uu, gg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] <;> omega
  refine ⟨core.1, core.2.trans ?_⟩; constructor
  · rintro ⟨full, lower⟩; exact ⟨(u - 100) / 2, by omega, by omega, by omega⟩
  · rintro ⟨k, hk, hu, hg⟩; omega

/-- **Best two-state inventory orders, including the exact indifference boundary.** With a
2500 budget, an umbrella costs 5 and sells for 10, and sunglasses cost 2 and sell for 5.
Rain demand is $(500,0)$ and sunshine demand $(100,1000)$; excess stock has no salvage value.
For integer purchasing let $p\in[0,1]$ be the rain probability.
Below $5/9$ the unique best order is 100 umbrellas and 1000 glasses;
above $5/9$ it is 500 umbrellas alone. At exactly $5/9$, all and only the orders
$(100+2k,1000-5k)$ for integers $0\le k\le200$ maximize expected profit.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.13, p. 52, asks which of the rain and sunshine
plans to use with equal chances. The extension to arbitrary rain probabilities, all affordable
integer stocks including unspent budgets, and the exact boundary orders are proved here. -/
theorem optimal_orders {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (u g : ℕ)
    (budget : 5 * u + 2 * g ≤ 2500) :
    IsMaxOn (expected p) {z : ℕ × ℕ | 5 * z.1 + 2 * z.2 ≤ 2500} (u, g) ↔
      (if p < 5 / 9 then u = 100 ∧ g = 1000 else if 5 / 9 < p then u = 500 ∧ g = 0
       else ∃ k : ℕ, k ≤ 200 ∧ u = 100 + 2 * k ∧ g + 5 * k = 1000) := by
  have sun : expected p (100, 1000) = 3500 - 5000 * p := by norm_num [expected, profit]; ring
  have rain : expected p (500, 0) = 4000 * p - 1500 := by norm_num [expected, profit]; ring
  let w : ℕ × ℕ := if 5 / 9 < p then (500, 0) else (100, 1000)
  have hw : w ∈ {z : ℕ × ℕ | 5 * z.1 + 2 * z.2 ≤ 2500} := by
    unfold w; split <;> decide
  have best {a b : ℕ} (h : 5 * a + 2 * b ≤ 2500) :
      expected p (a, b) ≤ expected p w ∧ (expected p (a, b) = expected p w ↔
        (if p < 5 / 9 then a = 100 ∧ b = 1000 else if 5 / 9 < p then a = 500 ∧ b = 0
         else ∃ k : ℕ, k ≤ 200 ∧ a = 100 + 2 * k ∧ b + 5 * k = 1000)) := by
    have hb : 5 * (profit true a b : ℝ) + 4 * profit false a b ≤ 6500 := by
      exact_mod_cast (cap_break h).1
    -- Away from the cutoff, missing the preferred weather's cap gives a strict loss.
    have endpoint {i j : ℕ} {x c : ℤ} (cap : x ≤ c ∧ (x = c ↔ a = i ∧ b = j))
        (loss : (x : ℝ) < c → expected p (a, b) < expected p (i, j)) :
        expected p (a, b) ≤ expected p (i, j) ∧ (expected p (a, b) = expected p (i, j) ↔
          a = i ∧ b = j) := by
      rcases cap.1.eq_or_lt with he | hl
      · obtain ⟨rfl, rfl⟩ := cap.2.mp he
        simp
      · have lt := loss (by exact_mod_cast hl)
        exact ⟨lt.le, iff_of_false lt.ne (mt cap.2.mpr hl.ne)⟩
    -- Interpolate between the cutoff bound and the corresponding single-weather bound.
    unfold w
    rcases lt_trichotomy p (5 / 9) with lo | rfl | hi
    · simp only [lo, lo.not_gt, ↓reduceIte]
      refine endpoint (cap_sun a b) fun hs => ?_
      rw [sun]
      norm_num [expected] at hs ⊢
      linarith only [mul_le_mul_of_nonneg_left hb hp.1,
        mul_lt_mul_of_pos_left hs (show 0 < 5 - 9 * p by linarith only [lo])]
    · simp only [lt_self_iff_false, ↓reduceIte, sun, ← (cap_break h).2]
      rw [← Int.cast_inj (α := ℝ)]
      push_cast
      dsimp [expected]
      exact ⟨by linarith only [hb], by constructor <;> intro he <;> linarith only [he]⟩
    · simp only [hi, hi.not_gt, ↓reduceIte]
      refine endpoint (cap_rain h) fun hr => ?_
      rw [rain]
      norm_num [expected] at hr ⊢
      linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hp.2),
        mul_lt_mul_of_pos_left hr (show 0 < 9 * p - 5 by linarith only [hi])]
  rw [isMaxOn_iff, ← (best budget).2]
  exact ⟨fun H => (best budget).1.antisymm (H w hw), fun he z hz => (best hz).1.trans he.ge⟩

/-- **The sunshine inventory uniquely maximizes profit at equal rain and sunshine odds.**
With a 2500 budget, umbrellas bought for 5 and sold for 10, sunglasses bought for 2 and sold for
5, and no salvage, demands are $(500,0)$ in rain and $(100,1000)$ in sunshine. At rain chance
$1/2$, the sunshine order earns expected profit 1000; the rain order earns 500. Choosing
the rain order with probability $q\in[0,1]$ and the sunshine order otherwise, independently of
the weather, gives expected profit $1000-500q$, which is $500q$ less than the sunshine order.
No other affordable whole-unit order ties the sunshine order.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.13, p. 52, asks for the optimal strategy among
two weather plans at rain probability one half. The exact net profits and uniqueness among
all affordable whole-unit orders are proved here. -/
theorem fair_weather (u g : ℕ) (budget : 5 * u + 2 * g ≤ 2500) :
    expected (1 / 2) (100, 1000) = 1000 ∧ expected (1 / 2) (500, 0) = 500 ∧
      (IsMaxOn (expected (1 / 2)) {z : ℕ × ℕ | 5 * z.1 + 2 * z.2 ≤ 2500} (u, g) ↔
        u = 100 ∧ g = 1000) ∧ ∀ q ∈ Set.Icc (0 : ℝ) 1,
        q * expected (1 / 2) (500, 0) + (1 - q) * expected (1 / 2) (100, 1000) =
          1000 - 500 * q := by
  have h₁ : expected (1 / 2) (100, 1000) = 1000 := by norm_num [expected, profit]
  have h₂ : expected (1 / 2) (500, 0) = 500 := by norm_num [expected, profit]
  refine ⟨h₁, h₂, ?_, fun q _ => ?_⟩
  · simpa only [show (1 / 2 : ℝ) < 5 / 9 by norm_num, ↓reduceIte] using
      optimal_orders (p := 1 / 2) (by constructor <;> norm_num) u g budget
  · rw [h₁, h₂]; ring

end Inventory.WeatherInventory
