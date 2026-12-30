/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.Analysis.SpecialFunctions.Integrals.AffineReciprocal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic

/-!
# The split-the-difference double auction with uniform cost and value: trade with probability 9/32

A seller with a cost $s$ and a buyer with a value $v$, independent and uniform on $[0, 1]$, each
know their own number and submit a price at the same time, an ask $a$ and a bid $b$; they trade at
the mean $(a + b)/2$ when the bid is at least the ask, and otherwise both get $0$. This is the
split-the-difference double auction. In it, the seller's ask $2s/3 + 1/4$ and the buyer's bid
$2v/3 + 1/12$ are best replies to each other over all real prices, for every cost and every value
in $[0, 1]$; with them the two trade exactly when $v \ge s + 1/4$, with probability $9/32$, and
realize $27/32$ of the expected gains from trading whenever the value exceeds the cost. The seller
then gets the price minus its cost, and the buyer its value minus the price.

* `sellerPayoff`, `buyerPayoff`: the expected payoff of the seller from an ask against a bid rule,
  with the value uniform on $[0, 1]$, and that of the buyer from a bid against an ask rule, with the
  cost uniform on $[0, 1]$.
* `ask`, `bid`: the linear ask $2s/3 + 1/4$ and the linear bid $2v/3 + 1/12$.
* `sellerPayoff_le_ask`: against the bid $2v/3 + 1/12$ with $v$ uniform on $[0, 1]$, for every cost
  $s \ge 0$ the ask $2s/3 + 1/4$ is a best reply over all real asks.
* `buyerPayoff_le_bid`: against the ask $2s/3 + 1/4$ with $s$ uniform on $[0, 1]$, for every value
  $v \le 1$ the bid $2v/3 + 1/12$ is a best reply over all real bids.
* `ask_le_bid_iff`: for all reals $s$ and $v$, $2s/3 + 1/4 \le 2v/3 + 1/12$ if and only if
  $v \ge s + 1/4$.
* `trade_and_gains`: for independent cost and value uniform on $[0, 1]$ and these strategies, the
  probability of trade is $9/32$, the expected gains from trade are $9/64$, the expected gains of
  trading whenever $v > s$ are $1/6$, and $9/64$ is $27/32$ of $1/6$.

**Reading.** A seller with cost $1/2$ asks $7/12$ and trades only with buyers of value at least
$3/4$, so the trades with values in $(1/2, 3/4)$, which would gain, are lost. The probability of
trade is $9/32 \approx 0.28$, and the share of the gains realized is $27/32 \approx 0.84$.

## References

* K. Chatterjee and W. Samuelson, *Bargaining under incomplete information*, Operations Research 31
  (1983).
* R. B. Myerson and M. A. Satterthwaite, *Efficient mechanisms for bilateral trading*, Journal of
  Economic Theory 29 (1983).
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.DoubleAuction

open MeasureTheory intervalIntegral Set

/-- **The seller's expected payoff from an ask in the split-the-difference double auction, against a
bid rule of a buyer whose value is uniform on $[0, 1]$.** For a bid rule $B$, a cost $s$ and an ask
$a$, the mean over the buyer's value $v$, uniform on $[0, 1]$, of the seller's payoff: the two trade
when the bid $B(v)$ is at least the ask $a$, at the price $(a + B(v))/2$, and the seller then gets
the price minus its cost; otherwise the seller gets $0$. When the cost and the value are
independent, this is the seller's expected payoff given its cost.

Source: the double auction of K. Chatterjee and W. Samuelson, *Bargaining under incomplete
information*, Operations Research 31 (1983), with values uniform on $[0, 1]$; written here as an
integral over the value. -/
noncomputable def sellerPayoff (B : ℝ → ℝ) (s a : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, if a ≤ B v then (a + B v) / 2 - s else 0

/-- **The buyer's expected payoff from a bid in the split-the-difference double auction, against an
ask rule of a seller whose cost is uniform on $[0, 1]$.** For an ask rule $A$, a value $v$ and a bid
$b$, the mean over the seller's cost $s$, uniform on $[0, 1]$, of the buyer's payoff: the two trade
when the bid $b$ is at least the ask $A(s)$, at the price $(A(s) + b)/2$, and the buyer then gets
its value minus the price; otherwise the buyer gets $0$. When the cost and the value are
independent, this is the buyer's expected payoff given its value.

Source: the double auction of K. Chatterjee and W. Samuelson, *Bargaining under incomplete
information*, Operations Research 31 (1983), with costs uniform on $[0, 1]$; written here as an
integral over the cost. -/
noncomputable def buyerPayoff (A : ℝ → ℝ) (v b : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, if A s ≤ b then v - (A s + b) / 2 else 0

/-- **The linear ask $2s/3 + 1/4$ of a seller with cost $s$.**

Source: the linear equilibrium strategy of the seller in K. Chatterjee and W. Samuelson, *Bargaining
under incomplete information*, Operations Research 31 (1983), for costs and values uniform on
$[0, 1]$. -/
noncomputable def ask (s : ℝ) : ℝ := 2 / 3 * s + 1 / 4

/-- **The linear bid $2v/3 + 1/12$ of a buyer with value $v$.**

Source: the linear equilibrium strategy of the buyer in K. Chatterjee and W. Samuelson, *Bargaining
under incomplete information*, Operations Research 31 (1983), for costs and values uniform on
$[0, 1]$. -/
noncomputable def bid (v : ℝ) : ℝ := 2 / 3 * v + 1 / 12

-- The point `c` moved into `[0, 1]`, by Mathlib's projection onto an interval.
private noncomputable def clamp01 (c : ℝ) : ℝ := Set.projIcc 0 1 zero_le_one c

-- The projection as a maximum and a minimum.
private lemma clamp01_eq (c : ℝ) : clamp01 c = max 0 (min c 1) := by
  rw [clamp01, Set.coe_projIcc, min_comm]

-- `AffineReciprocal.integral_quadratic`, with the difference at the two ends expanded.
private lemma integral_quadratic (p q r x y : ℝ) :
    ∫ v in x..y, (p + q * v + r * v ^ 2) =
      p * (y - x) + q * (y ^ 2 - x ^ 2) / 2 + r * (y ^ 3 - x ^ 3) / 3 := by
  rw [_root_.integral_quadratic]
  ring

-- An integral over `[0, 1]` of a function cut below at `c`.
private lemma integral_ite_le (g : ℝ → ℝ) (c : ℝ) :
    ∫ v in (0 : ℝ)..1, (if c ≤ v then g v else 0) = ∫ v in clamp01 c..1, g v := by
  have hf : (fun v => if c ≤ v then g v else 0) = (Ici c).indicator g := by
    funext v
    simp [Set.indicator, Set.mem_Ici]
  rw [hf, integral_of_le zero_le_one, setIntegral_indicator measurableSet_Ici]
  rcases le_or_gt c 0 with h0 | h0
  · have hd : clamp01 c = 0 := by
      rw [clamp01_eq]; rw [max_eq_left (by linarith [min_le_left c 1])]
    have hs : Ioc (0 : ℝ) 1 ∩ Ici c = Ioc 0 1 := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ici]
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, by linarith [h.1]⟩
    rw [hs, hd, integral_of_le zero_le_one]
  rcases le_or_gt c 1 with h1 | h1
  · have hd : clamp01 c = c := by
      rw [clamp01_eq]; rw [min_eq_left h1, max_eq_right h0.le]
    have hs : Ioc (0 : ℝ) 1 ∩ Ici c = Icc c 1 := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      constructor
      · exact fun h => ⟨h.2, h.1.2⟩
      · exact fun h => ⟨⟨by linarith [h.1], h.2⟩, h.1⟩
    rw [hs, hd, integral_of_le h1, integral_Icc_eq_integral_Ioc]
  · have hd : clamp01 c = 1 := by
      rw [clamp01_eq]; rw [min_eq_right h1.le, max_eq_right zero_le_one]
    have hs : Ioc (0 : ℝ) 1 ∩ Ici c = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_empty_iff_false, iff_false]
      intro h; linarith [h.1.2, h.2]
    rw [hs, hd, Measure.restrict_empty, integral_zero_measure, integral_same]

-- An integral over `[0, 1]` of a function cut above at `c`.
private lemma integral_ite_ge (g : ℝ → ℝ) (c : ℝ) :
    ∫ v in (0 : ℝ)..1, (if v ≤ c then g v else 0) = ∫ v in (0 : ℝ)..clamp01 c, g v := by
  have hf : (fun v => if v ≤ c then g v else 0) = (Iic c).indicator g := by
    funext v
    simp [Set.indicator, Set.mem_Iic]
  rw [hf, integral_of_le zero_le_one, setIntegral_indicator measurableSet_Iic]
  rcases le_or_gt c 0 with h0 | h0
  · have hd : clamp01 c = 0 := by
      rw [clamp01_eq]; rw [max_eq_left (by linarith [min_le_left c 1])]
    have hs : Ioc (0 : ℝ) 1 ∩ Iic c = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iic, mem_empty_iff_false, iff_false]
      intro h; linarith [h.1.1, h.2]
    rw [hs, hd, Measure.restrict_empty, integral_zero_measure, integral_same]
  rcases le_or_gt c 1 with h1 | h1
  · have hd : clamp01 c = c := by
      rw [clamp01_eq]; rw [min_eq_left h1, max_eq_right h0.le]
    have hs : Ioc (0 : ℝ) 1 ∩ Iic c = Ioc 0 c := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · exact fun h => ⟨⟨h.1, by linarith [h.2]⟩, h.2⟩
    rw [hs, hd, integral_of_le h0.le]
  · have hd : clamp01 c = 1 := by
      rw [clamp01_eq]; rw [min_eq_right h1.le, max_eq_right zero_le_one]
    have hs : Ioc (0 : ℝ) 1 ∩ Iic c = Ioc 0 1 := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, by linarith [h.2]⟩
    rw [hs, hd, integral_of_le zero_le_one]

-- The seller's expected payoff against the linear bid, in closed form.
private lemma sellerPayoff_bid (s a : ℝ) :
    sellerPayoff bid s a = (a / 2 + 1 / 24 - s) * (1 - clamp01 (3 / 2 * a - 1 / 8)) +
      (1 - clamp01 (3 / 2 * a - 1 / 8) ^ 2) / 6 := by
  have hf : (fun v => if a ≤ bid v then (a + bid v) / 2 - s else 0) =
      fun v => if 3 / 2 * a - 1 / 8 ≤ v then (a / 2 + 1 / 24 - s) + 1 / 3 * v + 0 * v ^ 2
        else 0 := by
    funext v
    have hiff : a ≤ bid v ↔ 3 / 2 * a - 1 / 8 ≤ v := by
      unfold bid; constructor <;> intro h <;> linarith
    split_ifs with h1 h2 h2
    · unfold bid; ring
    · exact absurd (hiff.1 h1) h2
    · exact absurd (hiff.2 h2) h1
    · rfl
  unfold sellerPayoff
  rw [hf, integral_ite_le, integral_quadratic]
  ring

-- The buyer's expected payoff against the linear ask, in closed form.
private lemma buyerPayoff_ask (v b : ℝ) :
    buyerPayoff ask v b = (v - 1 / 8 - b / 2) * clamp01 (3 / 2 * b - 3 / 8) -
      clamp01 (3 / 2 * b - 3 / 8) ^ 2 / 6 := by
  have hf : (fun s => if ask s ≤ b then v - (ask s + b) / 2 else 0) =
      fun s => if s ≤ 3 / 2 * b - 3 / 8 then (v - 1 / 8 - b / 2) + (-1 / 3) * s + 0 * s ^ 2
        else 0 := by
    funext s
    have hiff : ask s ≤ b ↔ s ≤ 3 / 2 * b - 3 / 8 := by
      unfold ask; constructor <;> intro h <;> linarith
    split_ifs with h1 h2 h2
    · unfold ask; ring
    · exact absurd (hiff.1 h1) h2
    · exact absurd (hiff.2 h2) h1
    · rfl
  unfold buyerPayoff
  rw [hf, integral_ite_ge, integral_quadratic]
  ring

-- The three cases of `clamp01`.
private lemma clamp01_cases (c : ℝ) :
    (c ≤ 0 ∧ clamp01 c = 0) ∨ (0 ≤ c ∧ c ≤ 1 ∧ clamp01 c = c) ∨ (1 ≤ c ∧ clamp01 c = 1) := by
  rw [clamp01_eq]
  rcases le_or_gt c 0 with h0 | h0
  · exact Or.inl ⟨h0, max_eq_left (by linarith [min_le_left c 1])⟩
  rcases le_or_gt c 1 with h1 | h1
  · exact Or.inr (Or.inl ⟨h0.le, h1, by rw [min_eq_left h1, max_eq_right h0.le]⟩)
  · exact Or.inr (Or.inr ⟨h1.le, by rw [min_eq_right h1.le, max_eq_right zero_le_one]⟩)

/-- **In the split-the-difference double auction against the bid $2v/3 + 1/12$ of a buyer whose
value $v$ is uniform on $[0, 1]$, the ask $2s/3 + 1/4$ is a best reply over all real asks for every
cost $s \ge 0$.** Let $s \ge 0$, so in particular any cost in $[0, 1]$, and let the buyer bid
$2v/3 + 1/12$ with value $v$ uniform on $[0, 1]$; the two trade at the mean of the ask and the bid
when the bid is at least the ask. Then for every real ask $a$, the seller's expected payoff from $a$
is at most its expected payoff from the ask $2s/3 + 1/4$.

Source: in substance, the linear equilibrium of K. Chatterjee and W. Samuelson, *Bargaining under
incomplete information*, Operations Research 31 (1983). Derived here: the statement for every real
ask and every cost $s \ge 0$, with its proof. -/
theorem sellerPayoff_le_ask {s : ℝ} (hs : 0 ≤ s) (a : ℝ) :
    sellerPayoff bid s a ≤ sellerPayoff bid s (ask s) := by
  rw [sellerPayoff_bid, sellerPayoff_bid]
  have hA : 3 / 2 * ask s - 1 / 8 = s + 1 / 4 := by unfold ask; ring
  rw [hA]
  rcases clamp01_cases (3 / 2 * a - 1 / 8) with ⟨hc, hd⟩ | ⟨hc0, hc1, hd⟩ | ⟨hc, hd⟩ <;>
  rcases clamp01_cases (s + 1 / 4) with ⟨hc', hd'⟩ | ⟨hc0', hc1', hd'⟩ | ⟨hc', hd'⟩ <;>
  rw [hd, hd'] <;> unfold ask <;>
  nlinarith [sq_nonneg (a - (2 / 3 * s + 1 / 4)), sq_nonneg (1 / 12 - (2 / 3 * s + 1 / 4)),
    sq_nonneg (3 / 4 - (2 / 3 * s + 1 / 4))]

/-- **In the split-the-difference double auction against the ask $2s/3 + 1/4$ of a seller whose cost
$s$ is uniform on $[0, 1]$, the bid $2v/3 + 1/12$ is a best reply over all real bids for every value
$v \le 1$.** Let $v \le 1$, so in particular any value in $[0, 1]$, and let the seller ask
$2s/3 + 1/4$ with cost $s$ uniform on $[0, 1]$; the two trade at the mean of the ask and the bid
when the bid is at least the ask. Then for every real bid $b$, the buyer's expected payoff from $b$
is at most its expected payoff from the bid $2v/3 + 1/12$.

Source: in substance, the linear equilibrium of K. Chatterjee and W. Samuelson, *Bargaining under
incomplete information*, Operations Research 31 (1983). Derived here: the statement for every real
bid and every value $v \le 1$, with its proof. -/
theorem buyerPayoff_le_bid {v : ℝ} (hv : v ≤ 1) (b : ℝ) :
    buyerPayoff ask v b ≤ buyerPayoff ask v (bid v) := by
  rw [buyerPayoff_ask, buyerPayoff_ask]
  have hB : 3 / 2 * bid v - 3 / 8 = v - 1 / 4 := by unfold bid; ring
  rw [hB]
  rcases clamp01_cases (3 / 2 * b - 3 / 8) with ⟨hc, hd⟩ | ⟨hc0, hc1, hd⟩ | ⟨hc, hd⟩ <;>
  rcases clamp01_cases (v - 1 / 4) with ⟨hc', hd'⟩ | ⟨hc0', hc1', hd'⟩ | ⟨hc', hd'⟩ <;>
  rw [hd, hd'] <;> unfold bid <;>
  nlinarith [sq_nonneg (b - (2 / 3 * v + 1 / 12)), sq_nonneg (1 / 4 - (2 / 3 * v + 1 / 12)),
    sq_nonneg (11 / 12 - (2 / 3 * v + 1 / 12))]

/-- **The linear ask $2s/3 + 1/4$ of a cost $s$ is at most the linear bid $2v/3 + 1/12$ of a value
$v$ exactly when $v \ge s + 1/4$.** For all reals $s$ and $v$, $2s/3 + 1/4 \le 2v/3 + 1/12$ if and
only if $s + 1/4 \le v$: with these strategies the seller and the buyer trade exactly when the value
exceeds the cost by at least $1/4$.

Source: in substance, the trading region of the linear equilibrium of K. Chatterjee and W.
Samuelson, *Bargaining under incomplete information*, Operations Research 31 (1983); derived here,
with its proof. -/
theorem ask_le_bid_iff (s v : ℝ) : ask s ≤ bid v ↔ s + 1 / 4 ≤ v := by
  unfold ask bid
  constructor <;> intro h <;> linarith

-- The inner integrals of the trade, for a cost in `[0, 1]`.
private lemma inner_trade {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ v in (0 : ℝ)..1, if ask s ≤ bid v then (1 : ℝ) else 0) =
        (if s ≤ 3 / 4 then 3 / 4 + (-1) * s + 0 * s ^ 2 else 0) ∧
    (∫ v in (0 : ℝ)..1, if ask s ≤ bid v then v - s else 0) =
        (if s ≤ 3 / 4 then 15 / 32 - s + 1 / 2 * s ^ 2 else 0) ∧
    (∫ v in (0 : ℝ)..1, max (v - s) 0) = 1 / 2 - s + 1 / 2 * s ^ 2 := by
  have hc : ∀ v, (ask s ≤ bid v ↔ s + 1 / 4 ≤ v) := fun v => ask_le_bid_iff s v
  have e1 : (fun v => if ask s ≤ bid v then (1 : ℝ) else 0) =
      fun v => if s + 1 / 4 ≤ v then (1 : ℝ) + 0 * v + 0 * v ^ 2 else 0 := by
    funext v
    split_ifs with h1 h2 h2
    · ring
    · exact absurd ((hc v).1 h1) h2
    · exact absurd ((hc v).2 h2) h1
    · rfl
  have e2 : (fun v => if ask s ≤ bid v then v - s else 0) =
      fun v => if s + 1 / 4 ≤ v then -s + 1 * v + 0 * v ^ 2 else 0 := by
    funext v
    split_ifs with h1 h2 h2
    · ring
    · exact absurd ((hc v).1 h1) h2
    · exact absurd ((hc v).2 h2) h1
    · rfl
  have e3 : (fun v => max (v - s) 0) = fun v => if s ≤ v then -s + 1 * v + 0 * v ^ 2 else 0 := by
    funext v
    split_ifs with h
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith)]
  have hd3 : clamp01 s = s := by
    rw [clamp01_eq]; rw [min_eq_left hs1, max_eq_right hs0]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, integral_ite_le, integral_quadratic]
    rcases clamp01_cases (s + 1 / 4) with ⟨h, hd⟩ | ⟨h0, h1, hd⟩ | ⟨h, hd⟩ <;> rw [hd]
    · linarith
    · split_ifs with h' <;> nlinarith
    · split_ifs with h' <;> nlinarith
  · rw [e2, integral_ite_le, integral_quadratic]
    rcases clamp01_cases (s + 1 / 4) with ⟨h, hd⟩ | ⟨h0, h1, hd⟩ | ⟨h, hd⟩ <;> rw [hd]
    · linarith
    · split_ifs with h' <;> nlinarith
    · split_ifs with h' <;> nlinarith
  · rw [e3, integral_ite_le, integral_quadratic, hd3]
    ring

/-- **In the split-the-difference double auction with independent cost and value uniform on
$[0, 1]$, the linear ask $2s/3 + 1/4$ and bid $2v/3 + 1/12$ trade with probability $9/32$ and
realize the expected gains from trade $9/64$, which is $27/32$ of the expected gains $1/6$ of
trading whenever the value exceeds the cost.** Let the cost $s$ and the value $v$ be independent and
uniform on $[0, 1]$, so that an expectation is the integral over $s \in [0, 1]$ of the integral over
$v \in [0, 1]$, and let the seller ask $2s/3 + 1/4$ and the buyer bid $2v/3 + 1/12$, trading when
the bid is at least the ask. Then:

1. the probability of trade is $9/32$;
2. the expected gains from trade, $v - s$ when they trade and $0$ otherwise, are $9/64$;
3. the expected gains $\max(v - s, 0)$ of trading whenever the value exceeds the cost are $1/6$;
4. the expected gains of item 2 are $27/32$ times those of item 3.

Source: in substance, the expected gains $9/64$ of the linear equilibrium and the expected gains
$1/6$ of trading whenever the value exceeds the cost, for uniform values, are in R. B. Myerson and
M. A. Satterthwaite, *Efficient mechanisms for bilateral trading*, Journal of Economic Theory 29
(1983). Derived here: these values as integrals, with their proofs. -/
theorem trade_and_gains :
    (∫ s in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, if ask s ≤ bid v then (1 : ℝ) else 0) = 9 / 32 ∧
    (∫ s in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, if ask s ≤ bid v then v - s else 0) = 9 / 64 ∧
    (∫ s in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, max (v - s) 0) = 1 / 6 ∧
    (∫ s in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, if ask s ≤ bid v then v - s else 0) =
      27 / 32 * ∫ s in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, max (v - s) 0 := by
  have h1 : (∫ s in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, if ask s ≤ bid v then (1 : ℝ) else 0) =
      9 / 32 := by
    rw [integral_congr (g := fun s => if s ≤ 3 / 4 then 3 / 4 + (-1) * s + 0 * s ^ 2 else 0)
      fun s hs => by
        rw [uIcc_of_le zero_le_one] at hs
        exact (inner_trade hs.1 hs.2).1]
    rw [integral_ite_ge, integral_quadratic]
    have : clamp01 (3 / 4) = 3 / 4 := by
      rw [clamp01_eq]; rw [min_eq_left (by norm_num), max_eq_right (by norm_num)]
    rw [this]; norm_num
  have h2 : (∫ s in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, if ask s ≤ bid v then v - s else 0) =
      9 / 64 := by
    rw [integral_congr (g := fun s => if s ≤ 3 / 4 then 15 / 32 - s + 1 / 2 * s ^ 2 else 0)
      fun s hs => by
        rw [uIcc_of_le zero_le_one] at hs
        exact (inner_trade hs.1 hs.2).2.1]
    have e : (fun s => if s ≤ 3 / 4 then 15 / 32 - s + 1 / 2 * s ^ 2 else (0 : ℝ)) =
        fun s => if s ≤ 3 / 4 then 15 / 32 + (-1) * s + 1 / 2 * s ^ 2 else 0 := by
      funext s; split_ifs <;> ring
    rw [e, integral_ite_ge, integral_quadratic]
    have : clamp01 (3 / 4) = 3 / 4 := by
      rw [clamp01_eq]; rw [min_eq_left (by norm_num), max_eq_right (by norm_num)]
    rw [this]; norm_num
  have h3 : (∫ s in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, max (v - s) 0) = 1 / 6 := by
    rw [integral_congr (g := fun s => 1 / 2 + (-1) * s + 1 / 2 * s ^ 2) fun s hs => by
        rw [uIcc_of_le zero_le_one] at hs
        simp only
        rw [(inner_trade hs.1 hs.2).2.2]; ring]
    rw [integral_quadratic]; norm_num
  refine ⟨h1, h2, h3, ?_⟩
  rw [h2, h3]; norm_num

end MathlibExt.GameTheory.MechanismDesign.DoubleAuction
