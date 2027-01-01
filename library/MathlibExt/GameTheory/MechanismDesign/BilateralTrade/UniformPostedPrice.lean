/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.BilateralTrade
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# The best posted price between a seller and a buyer keeps three quarters of the gains from trade

A seller of cost $c$ and a buyer of value $v$, independent and uniform on $[0, 1]$, meet at a
posted price $p$: they trade at the price $p$ exactly when the reported cost is at most $p$ and the
reported value at least $p$. Reporting truthfully is a dominant strategy for both,
and the mechanism is individually rational and budget balanced (`postedPrice_buyerDSIC`,
`postedPrice_sellerDSIC`, `postedPrice_exPostIR`, `postedPrice_weaklyBudgetBalanced`). With
truthful reports, the expected gains from trade are $p(1 - p)/2$ and the probability of trade is
$p(1 - p)$ for $p \in [0, 1]$; a price outside $[0, 1]$ never leads to trade. The best price,
$1/2$, keeps $1/8$, three quarters of the $1/6$ of every efficient mechanism, and trades in a
quarter of the meetings.

* `gains`, `tradeProb`: the expected gains from trade and the probability of trade of a mechanism,
  for cost and value independent and uniform on $[0, 1]$ and truthful reports.
* `gains_postedPrice`, `tradeProb_postedPrice`: for $p \in [0, 1]$, the gains $p(1 - p)/2$ and the
  probability of trade $p(1 - p)$.
* `gains_postedPrice_le`, `tradeProb_postedPrice_le`: for every real $p$, gains at most $1/8$ and
  probability of trade at most $1/4$, each with equality only at $p = 1/2$.
* `gains_of_efficient`: every efficient mechanism has the gains $1/6$.
* `gains_postedPrice_le_of_efficient`: every posted price keeps at most three quarters of the gains
  of an efficient mechanism.

**Reading.** The price $1/3$ keeps the gains $1/9$ and trades in $2/9$ of the meetings; the price
$1/2$ keeps $1/8 = (3/4) \cdot (1/6)$; the price $2$ never trades.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.BilateralTrade.UniformPostedPrice

open MeasureTheory

/-- **The expected gains from trade of a mechanism for cost and value independent and uniform on
$[0, 1]$ and truthful reports.** For a bilateral-trade mechanism $M$, the iterated integral
$\int_0^1 \int_0^1 (v - c)\, x(c, v)\, dv\, dc$, where $x(c, v) \in \{0, 1\}$ is the trade
decision of $M$ at the reports $(c, v)$: for an allocation integrable on $[0, 1]^2$, by
independence, the mean of the gain, $v - c$ when trade occurs and $0$ otherwise, for cost and value
independent and uniform on $[0, 1]$ and truthful reports. For other allocations the value is that of
Lean's iterated integral, in which each inner or outer integral of a function that is not integrable
counts as $0$, so it need not be $0$.

Source: notation introduced here. -/
noncomputable def gains (M : BilateralMechanism) : ℝ :=
  ∫ c in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (v - c) * M.alloc c v

/-- **The probability of trade of a mechanism for cost and value independent and uniform on
$[0, 1]$ and truthful reports.** For a bilateral-trade mechanism $M$, the iterated integral
$\int_0^1 \int_0^1 x(c, v)\, dv\, dc$ of its trade decision: for an allocation integrable on
$[0, 1]^2$, by independence, the probability of trade for cost and value independent and uniform on
$[0, 1]$ and truthful reports. For other allocations the value is that of Lean's iterated integral,
in which each inner or outer integral of a function that is not integrable counts as $0$, so it need
not be $0$.

Source: notation introduced here. -/
noncomputable def tradeProb (M : BilateralMechanism) : ℝ :=
  ∫ c in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, M.alloc c v

-- The integral over `[0, 1]` of a function cut off below `p ∈ [0, 1]` is its integral over
-- `[p, 1]`.
private lemma integral_indicator_Ici {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : ℝ → ℝ) :
    ∫ v in (0 : ℝ)..1, Set.indicator (Set.Ici p) g v = ∫ v in p..1, g v := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hp1,
    setIntegral_indicator measurableSet_Ici]
  rcases eq_or_lt_of_le hp0 with rfl | hp
  · have e : Set.Ioc (0 : ℝ) 1 ∩ Set.Ici 0 = Set.Ioc 0 1 := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici]
      exact ⟨fun h => h.1, fun h => ⟨h, h.1.le⟩⟩
    rw [e]
  · have e : Set.Ioc (0 : ℝ) 1 ∩ Set.Ici p = Set.Icc p 1 := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hp.trans_le h.1, h.2⟩, h.1⟩⟩
    rw [e, integral_Icc_eq_integral_Ioc]

-- The integral over `[0, 1]` of a function cut off above `p ∈ [0, 1]` is its integral over
-- `[0, p]`.
private lemma integral_indicator_Iic {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℝ → ℝ) :
    ∫ c in (0 : ℝ)..1, Set.indicator (Set.Iic p) h c = ∫ c in (0 : ℝ)..p, h c := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hp0,
    setIntegral_indicator measurableSet_Iic]
  have e : Set.Ioc (0 : ℝ) 1 ∩ Set.Iic p = Set.Ioc 0 p := by
    ext c
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hp1⟩, h.2⟩⟩
  rw [e]

-- At a posted price `p ∈ [0, 1]`, the integral over the value is taken over `[p, 1]`, and it is `0`
-- for a cost above `p`.
private lemma inner_postedPrice {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : ℝ → ℝ → ℝ) (c : ℝ) :
    ∫ v in (0 : ℝ)..1, f c v * (postedPrice p).alloc c v =
      Set.indicator (Set.Iic p) (fun c => ∫ v in p..1, f c v) c := by
  by_cases hc : c ≤ p
  · rw [Set.indicator_of_mem (show c ∈ Set.Iic p from hc), ← integral_indicator_Ici hp0 hp1]
    congr 1
    funext v
    by_cases hv : p ≤ v
    · simp [postedPrice, hc, hv]
    · simp [postedPrice, hc, hv]
  · rw [Set.indicator_of_notMem (show c ∉ Set.Iic p from hc)]
    simp [postedPrice, hc]

-- Outside `[0, 1]` a posted price never trades on `[0, 1]²`.
private lemma alloc_postedPrice_eq_zero {p c v : ℝ} (hc : c ∈ Set.uIcc (0 : ℝ) 1)
    (hv : v ∈ Set.uIcc (0 : ℝ) 1) (hp : p < 0 ∨ 1 < p) : (postedPrice p).alloc c v = 0 := by
  rw [Set.uIcc_of_le zero_le_one] at hc hv
  simp only [postedPrice]
  split_ifs with h
  · rcases hp with hp | hp
    · linarith [hc.1, h.1]
    · linarith [hv.2, h.2]
  · rfl

/-- **For cost and value independent and uniform on $[0, 1]$ and truthful reports, a posted price
$p \in [0, 1]$ has expected gains from trade $p(1 - p)/2$.** A seller of cost $c$ and a buyer of
value $v$, independent and uniform on $[0, 1]$, report them truthfully, and the posted price $p$
trades, at the price $p$, exactly when the reported cost is at most $p$ and the reported value at
least $p$. For $0 \le p \le 1$, the expected gains from trade are $p(1 - p)/2$.

Source: derived here. -/
theorem gains_postedPrice {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    gains (postedPrice p) = p * (1 - p) / 2 := by
  unfold gains
  simp_rw [inner_postedPrice hp0 hp1 (fun c v => v - c)]
  rw [integral_indicator_Iic hp0 hp1]
  have h : ∀ c : ℝ, ∫ v in p..1, (v - c) = (1 - p ^ 2) / 2 - c * (1 - p) := fun c => by
    rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
      (continuous_const.intervalIntegrable _ _), integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (intervalIntegral.intervalIntegrable_id.mul_const _), intervalIntegral.integral_const,
    intervalIntegral.integral_mul_const, integral_id, smul_eq_mul]
  ring

/-- **For cost and value independent and uniform on $[0, 1]$ and truthful reports, a posted price
$p \in [0, 1]$ trades with probability $p(1 - p)$.** A seller of cost $c$ and a buyer of value
$v$, independent and uniform on $[0, 1]$, report them truthfully, and the posted price $p$ trades,
at the price $p$, exactly when the reported cost is at most $p$ and the reported value at least
$p$. For $0 \le p \le 1$, the probability of trade is $p(1 - p)$.

Source: derived here. -/
theorem tradeProb_postedPrice {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    tradeProb (postedPrice p) = p * (1 - p) := by
  unfold tradeProb
  have e := inner_postedPrice hp0 hp1 (fun _ _ => (1 : ℝ))
  simp only [one_mul] at e
  simp_rw [e]
  rw [integral_indicator_Iic hp0 hp1]
  simp
  ring

/-- **For cost and value independent and uniform on $[0, 1]$ and truthful reports, a posted price
has expected gains from trade at most $1/8$, attained only at the price $1/2$.** A seller of cost
$c$ and a buyer of value $v$, independent and uniform on $[0, 1]$, report them truthfully, and the
posted price $p$ trades, at the price $p$, exactly when the reported cost is at most $p$ and the
reported value at least $p$. For every real $p$, the expected gains from trade are at most $1/8$,
with equality if and only if $p = 1/2$. A price outside $[0, 1]$ never leads to trade, and then
the gains are $0$.

Source: derived here. -/
theorem gains_postedPrice_le (p : ℝ) :
    gains (postedPrice p) ≤ 1 / 8 ∧ (gains (postedPrice p) = 1 / 8 ↔ p = 1 / 2) := by
  by_cases hp : 0 ≤ p ∧ p ≤ 1
  · rw [gains_postedPrice hp.1 hp.2]
    refine ⟨by nlinarith [sq_nonneg (p - 1 / 2)], fun h => ?_, fun h => by rw [h]; norm_num⟩
    nlinarith [sq_nonneg (p - 1 / 2)]
  · have hp' : p < 0 ∨ 1 < p := by
      rcases not_and_or.1 hp with h' | h'
      · exact Or.inl (lt_of_not_ge h')
      · exact Or.inr (lt_of_not_ge h')
    have h0 : gains (postedPrice p) = 0 := by
      unfold gains
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun c hc => ?_]
      · simp
      · simp only
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun v hv => ?_]
        · simp
        · simp only
          rw [alloc_postedPrice_eq_zero hc hv hp', mul_zero]
    rw [h0]
    refine ⟨by norm_num, fun h => by norm_num at h, fun h => ?_⟩
    rcases hp' with h' | h' <;> linarith

/-- **For cost and value independent and uniform on $[0, 1]$ and truthful reports, a posted price
trades in at most a quarter of the meetings, and in a quarter only at the price $1/2$.** A seller
of cost $c$ and a buyer of value $v$, independent and uniform on $[0, 1]$, report them truthfully,
and the posted price $p$ trades, at the price $p$, exactly when the reported cost is at most $p$
and the reported value at least $p$. For every real $p$, the probability of trade is at most
$1/4$, with equality if and only if $p = 1/2$. A price outside $[0, 1]$ never leads to trade.

Source: derived here. -/
theorem tradeProb_postedPrice_le (p : ℝ) :
    tradeProb (postedPrice p) ≤ 1 / 4 ∧ (tradeProb (postedPrice p) = 1 / 4 ↔ p = 1 / 2) := by
  by_cases hp : 0 ≤ p ∧ p ≤ 1
  · rw [tradeProb_postedPrice hp.1 hp.2]
    refine ⟨by nlinarith [sq_nonneg (p - 1 / 2)], fun h => ?_, fun h => by rw [h]; norm_num⟩
    nlinarith [sq_nonneg (p - 1 / 2)]
  · have hp' : p < 0 ∨ 1 < p := by
      rcases not_and_or.1 hp with h' | h'
      · exact Or.inl (lt_of_not_ge h')
      · exact Or.inr (lt_of_not_ge h')
    have h0 : tradeProb (postedPrice p) = 0 := by
      unfold tradeProb
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun c hc => ?_]
      · simp
      · simp only
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun v hv => ?_]
        · simp
        · simp only
          rw [alloc_postedPrice_eq_zero hc hv hp']
    rw [h0]
    refine ⟨by norm_num, fun h => by norm_num at h, fun h => ?_⟩
    rcases hp' with h' | h' <;> linarith

/-- **For cost and value independent and uniform on $[0, 1]$ and truthful reports, every efficient
mechanism has expected gains from trade $1/6$.** Let $M$ be a bilateral-trade mechanism that is
efficient: on $[0, 1]^2$ it trades when the reported value exceeds the reported cost and does not
trade when it is below. For a seller of cost $c$ and a buyer of value $v$, independent and uniform
on $[0, 1]$, who report them truthfully, the expected gains from trade of $M$ are $1/6$, the mean
of $\max(v - c, 0)$.

Source: derived here. -/
theorem gains_of_efficient {M : BilateralMechanism} (hM : Efficient M) : gains M = 1 / 6 := by
  unfold gains
  have hin : ∀ c ∈ Set.uIcc (0 : ℝ) 1,
      ∫ v in (0 : ℝ)..1, (v - c) * M.alloc c v = (1 - c) ^ 2 / 2 := fun c hc => by
    rw [Set.uIcc_of_le zero_le_one] at hc
    have e : ∀ v ∈ Set.uIcc (0 : ℝ) 1, (v - c) * M.alloc c v = max (v - c) 0 := fun v hv => by
      rw [Set.uIcc_of_le zero_le_one] at hv
      rcases lt_trichotomy c v with h | h | h
      · rw [(hM c hc v hv).1 h, mul_one, max_eq_left (by linarith)]
      · rw [h, sub_self, zero_mul, max_self]
      · rw [(hM c hc v hv).2 h, mul_zero, max_eq_right (by linarith)]
    rw [intervalIntegral.integral_congr e]
    have hcont : Continuous fun v : ℝ => max (v - c) 0 := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := c) (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)]
    have h1 : ∫ v in (0 : ℝ)..c, max (v - c) 0 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun v hv => by
        rw [Set.uIcc_of_le hc.1] at hv
        exact max_eq_right (by linarith [hv.2])]
      simp
    have h2 : ∫ v in c..1, max (v - c) 0 = ∫ v in c..1, (v - c) :=
      intervalIntegral.integral_congr fun v hv => by
        rw [Set.uIcc_of_le hc.2] at hv
        exact max_eq_left (by linarith [hv.1])
    rw [h1, h2, zero_add, intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
      (continuous_const.intervalIntegrable _ _), integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  rw [intervalIntegral.integral_congr hin, intervalIntegral.integral_div]
  have : ∫ c in (0 : ℝ)..1, (1 - c) ^ 2 = 1 / 3 := by
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2)]
    norm_num [integral_pow]
  rw [this]
  norm_num

/-- **For cost and value independent and uniform on $[0, 1]$ and truthful reports, a posted price
keeps at most three quarters of the expected gains from trade of an efficient mechanism.** Let $M$
be an efficient bilateral-trade mechanism. For a seller of cost $c$ and a buyer of value $v$,
independent and uniform on $[0, 1]$, who report them truthfully, every posted price $p$ has
expected gains from trade at most $3/4$ of those of $M$; the bound is reached at $p = 1/2$.

Source: derived here, from the two theorems on the gains. -/
theorem gains_postedPrice_le_of_efficient (p : ℝ) {M : BilateralMechanism} (hM : Efficient M) :
    gains (postedPrice p) ≤ 3 / 4 * gains M := by
  rw [gains_of_efficient hM]
  linarith [(gains_postedPrice_le p).1]

end MathlibExt.GameTheory.MechanismDesign.BilateralTrade.UniformPostedPrice
