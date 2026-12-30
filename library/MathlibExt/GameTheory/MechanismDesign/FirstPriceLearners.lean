/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.DominantStrategy
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Learners in the first-price auction

One item is worth $1$ to each of two bidders. Each bidder submits a real bid; the higher bid wins
and pays its bid, and at equal bids each bidder wins with probability $1/2$. How little can the
seller earn when the bidders avoid regret, compared with the only pure Nash equilibrium, in which
both bid $1$?

* `payoff`: the payoff $1 - x$ of the bid $x$ times its chance of winning against the bid $y$.
* `integral_payoff_div_one_sub`: the random bid with density $1/(1 - x)$ on $[0, 1 - 1/e]$ has
  total mass $1$ and earns $\max(1 - 1/e - c, 0)$ against every bid $c \ge 0$.
* `le_integral_max`: every coarse correlated $\varepsilon$-equilibrium with nonnegative integrable
  bids has mean revenue at least $1 - 2/e - 2\varepsilon$.
* `extremal_law`: the two equal bids $\max(0, 1 - 1/(eV))$, for one $V$ uniform on $(0, 1]$, form
  a coarse correlated equilibrium with $\varepsilon = 0$, with mean revenue $1 - 2/e$ and mean
  payoff $1/e$ for each bidder.
* `le_average_max`: in $T \ge 1$ rounds with nonnegative bids and regrets at most $\varepsilon T$
  against every fixed real bid, the average revenue is at least $1 - 2/e - 2\varepsilon$.
* `isNash_iff`: the only pure Nash equilibrium is that both bid $1$.

**Reading.** A coarse correlated equilibrium can leave the seller as little as $1 - 2/e$, between
$0.26$ and $0.27$, and no coarse correlated equilibrium with nonnegative integrable bids, nor any
history of nonnegative bids without positive regret, leaves less, while the only pure Nash
equilibrium gives $1$. With the change of variables $p = 1 - b$, a bid $b$ becomes the price $p$ of
a seller without costs who competes with another such seller for one unit of demand, which goes to
the lower price and is split at a tie, and the payoff becomes that seller's profit, $1/e$ for each
seller in the extremal law. Mixed Nash equilibria are not treated.

## References

* J. Bertrand, review of Cournot and Walras, *Journal des Savants* 67 (1883).
* M. Feldman, B. Lucier and N. Nisan, *Correlated and coarse equilibria of single-item
  auctions*, WINE 2016.
* V. Syrgkanis and É. Tardos, *Composable and efficient mechanisms*, STOC 2013.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.FirstPriceLearners

/-- **Payoff of a bidder in the first-price auction for an item of value $1$ with split ties.** A
bidder who bids $x$ against the rival bid $y$ wins and pays $x$ when $x > y$, wins with probability
$1/2$ when $x = y$, and loses when $x < y$; its payoff is $1 - x$ times $1$, $1/2$ or $0$.

Source: introduced here as notation. -/
noncomputable def payoff (x y : ℝ) : ℝ :=
  (1 - x) * (if y < x then 1 else if x = y then 1 / 2 else 0)

/-! ### Elementary facts -/

-- The payoffs of the two bidders add up to one minus the winning bid.
private theorem payoff_add_payoff (x y : ℝ) : payoff x y + payoff y x = 1 - max x y := by
  unfold payoff
  rcases lt_trichotomy x y with h | h | h
  · have h1 : ¬ y < x := not_lt.2 h.le
    have h2 : x ≠ y := h.ne
    simp only [h, h1, h2, ↓reduceIte, max_eq_right h.le]; ring
  · subst h; simp only [lt_irrefl, ↓reduceIte, max_self]; ring
  · have h1 : ¬ x < y := not_lt.2 h.le
    have h2 : y ≠ x := h.ne
    simp only [h, h1, h2, ↓reduceIte, max_eq_left h.le]; ring

-- The payoff is measurable in the two bids.
private theorem measurable_payoff : Measurable (fun p : ℝ × ℝ => payoff p.1 p.2) := by
  unfold payoff
  refine (measurable_const.sub measurable_fst).mul ?_
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
    (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const
      measurable_const)

-- The factor of a win, a tie or a loss lies in `[0, 1]`.
private theorem ite_mem (x y : ℝ) :
    0 ≤ (if y < x then (1 : ℝ) else if x = y then 1 / 2 else 0) ∧
      (if y < x then (1 : ℝ) else if x = y then 1 / 2 else 0) ≤ 1 := by
  split_ifs <;> norm_num

-- The size of the payoff is at most `|1 - x|`.
private theorem abs_payoff_le (x y : ℝ) : |payoff x y| ≤ |1 - x| := by
  unfold payoff
  obtain ⟨h0, h1⟩ := ite_mem x y
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_right (abs_nonneg _) h1

-- The payoff is at most the positive part of `1 - x`.
private theorem payoff_le (x y : ℝ) : payoff x y ≤ max (1 - x) 0 := by
  unfold payoff
  obtain ⟨h0, h1⟩ := ite_mem x y
  rcases le_or_gt 0 (1 - x) with h | h
  · exact (mul_le_of_le_one_right h h1).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonpos_of_nonneg h.le h0).trans (le_max_right _ _)

-- `1/e` lies strictly between `0` and `1`.
private theorem exp_neg_one_mem : 0 < Real.exp (-1) ∧ Real.exp (-1) < 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by norm_num)⟩

/-! ### The mixed bid -/

-- The integral over `[0, a]` of the factor of a win against the bid `c ≥ 0`.
private theorem integral_ite {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∫ x in (0 : ℝ)..a, (if c < x then (1 : ℝ) else if x = c then 1 / 2 else 0) =
      max (a - c) 0 := by
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
    simp [ae_iff, measure_singleton]
  rcases le_or_gt a c with hac | hac
  · rw [max_eq_right (by linarith)]
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    · filter_upwards [hne] with x hx hxI
      rw [uIoc_of_le ha] at hxI
      have : ¬ c < x := not_lt.2 (hxI.2.trans hac)
      simp [this, hx]
  · rw [max_eq_left (by linarith)]
    rw [intervalIntegral.integral_congr_ae
      (g := fun x => (1 : ℝ) - ({x | x ≤ c} : Set ℝ).indicator (fun _ => (1 : ℝ)) x)]
    · rw [intervalIntegral.integral_sub intervalIntegrable_const,
        intervalIntegral.integral_indicator ⟨hc, hac.le⟩]
      · simp
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
        exact (integrableOn_const (by simp)).indicator (measurableSet_le measurable_id
          measurable_const)
    · filter_upwards [hne] with x hx _
      rcases lt_or_gt_of_ne hx with h | h
      · simp [not_lt.2 h.le, h.le, hx]
      · simp [h, not_le.2 h]

-- The integral of `1 / (1 - x)` over `[0, 1 - 1/e]`.
private theorem integral_one_div_one_sub :
    ∫ x in (0 : ℝ)..(1 - Real.exp (-1)), 1 / (1 - x) = 1 := by
  obtain ⟨h0, h1⟩ := exp_neg_one_mem
  rw [intervalIntegral.integral_comp_sub_left (fun x => 1 / x) 1]
  rw [integral_one_div]
  · rw [sub_sub_cancel, sub_zero, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  · rw [sub_sub_cancel, sub_zero]
    intro h
    rw [mem_uIcc] at h
    rcases h with h | h <;> linarith

/-- **The random bid with density $1/(1 - x)$ on $[0, 1 - 1/e]$ has total mass $1$ and earns
$\max(1 - 1/e - c, 0)$ against every rival bid $c \ge 0$.** Let $a = 1 - 1/e$ and let $\pi(x, c)$
be the payoff of the bid $x$ against the bid $c$ in the first-price auction for an item of value
$1$ with split ties: $1 - x$ for $x > c$, $(1 - x)/2$ for $x = c$ and $0$ for $x < c$. Then
$\int_0^a dx/(1 - x) = 1$, and for every real $c \ge 0$,
$$\int_0^a \frac{\pi(x, c)}{1 - x}\, dx = \max(a - c, 0).$$

Source: in substance, the random bid of density $1/(v - x)$ on $[0, (1 - 1/e) v]$, with this
guarantee against every bid, is that of V. Syrgkanis and É. Tardos, *Composable and efficient
mechanisms*, STOC 2013, in their proof that the first-price auction is $(1 - 1/e, 1)$-smooth;
written here for $v = 1$ with split ties. Derived here: the computation, with its proof. -/
theorem integral_payoff_div_one_sub :
    ∫ x in (0 : ℝ)..(1 - Real.exp (-1)), 1 / (1 - x) = 1 ∧
      ∀ c, 0 ≤ c → ∫ x in (0 : ℝ)..(1 - Real.exp (-1)), payoff x c / (1 - x) =
        max (1 - Real.exp (-1) - c) 0 := by
  obtain ⟨h0, h1⟩ := exp_neg_one_mem
  refine ⟨integral_one_div_one_sub, fun c hc => ?_⟩
  rw [← integral_ite (by linarith) hc]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by linarith)] at hx
  have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
  simp only [payoff]
  rw [mul_div_cancel_left₀ _ hx1]

/-! ### Coarse correlated equilibria -/

-- The payoff of a bidder is integrable when the bids are.
private theorem integrable_payoff {μ : Measure (Bool → ℝ)} [IsFiniteMeasure μ] (j : Bool)
    (hint : Integrable (fun b : Bool → ℝ => b j) μ) :
    Integrable (fun b : Bool → ℝ => payoff (b j) (b (!j))) μ := by
  have hm : Measurable fun b : Bool → ℝ => ((b j, b (!j)) : ℝ × ℝ) :=
    (measurable_pi_apply j).prodMk (measurable_pi_apply (!j))
  refine Integrable.mono' ((integrable_const 1).add hint.abs) ?_
    (Filter.Eventually.of_forall fun b => ?_)
  · exact (measurable_payoff.comp hm).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    refine (abs_payoff_le _ _).trans ?_
    calc |1 - b j| ≤ |1| + |b j| := abs_sub _ _
      _ = 1 + |b j| := by rw [abs_one]

-- The averaged deviation of bidder `j`: the mixed bid against the other bid.
private theorem sub_integral_le {μ : Measure (Bool → ℝ)} [IsProbabilityMeasure μ] {ε : ℝ}
    (j : Bool) (hnn : ∀ᵐ b ∂μ, 0 ≤ b (!j)) (hint : Integrable (fun b : Bool → ℝ => b (!j)) μ)
    (hcce : ∀ x : ℝ, ∫ b, payoff x (b (!j)) ∂μ ≤ ∫ b, payoff (b j) (b (!j)) ∂μ + ε) :
    1 - Real.exp (-1) - ∫ b, b (!j) ∂μ ≤ ∫ b, payoff (b j) (b (!j)) ∂μ + ε := by
  obtain ⟨h0, h1⟩ := exp_neg_one_mem
  set a := 1 - Real.exp (-1) with ha
  have ha0 : 0 ≤ a := by linarith
  have ha1 : a < 1 := by linarith
  set U := ∫ b, payoff (b j) (b (!j)) ∂μ
  set ν : Measure ℝ := volume.restrict (Ioc 0 a)
  let F : ℝ → (Bool → ℝ) → ℝ := fun x b => payoff x (b (!j)) / (1 - x)
  -- integrability on the product
  have hmeas : Measurable (Function.uncurry F) :=
    (measurable_payoff.comp (measurable_fst.prodMk ((measurable_pi_apply (!j)).comp
      measurable_snd))).div (measurable_const.sub measurable_fst)
  have hprod : ν.prod μ = (volume.prod μ).restrict (Ioc 0 a ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hFint : Integrable (Function.uncurry F) (ν.prod μ) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    rw [hprod]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
    obtain ⟨⟨hp0, hp1⟩, -⟩ := hp
    have hpos : 0 < 1 - p.1 := by linarith
    simp only [Function.uncurry, F, Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    rw [div_le_one hpos]
    exact (abs_payoff_le _ _).trans (by rw [abs_of_pos hpos])
  -- the mixed bid earns at least `a - b (!j)` against the other bid
  have hlow : ∫ b, (a - b (!j)) ∂μ ≤ ∫ b, ∫ x, F x b ∂ν ∂μ := by
    refine integral_mono_ae ((integrable_const a).sub hint) hFint.integral_prod_right ?_
    filter_upwards [hnn] with b hb
    have := (integral_payoff_div_one_sub.2 (b (!j)) hb)
    rw [intervalIntegral.integral_of_le ha0] at this
    simp only [F, ν]
    rw [this]
    exact le_max_left _ _
  -- the deviations are worth at most `U + ε`
  have hw : IntegrableOn (fun x : ℝ => 1 / (1 - x)) (Ioc 0 a) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      fun x hx => by linarith [hx.2]
  have hup : ∫ x, ∫ b, F x b ∂μ ∂ν ≤ ∫ x, (U + ε) * (1 / (1 - x)) ∂ν := by
    refine integral_mono_ae hFint.integral_prod_left (hw.const_mul (U + ε)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hpos : 0 < 1 - x := by linarith [hx.2]
    simp only [F]
    rw [integral_div, mul_one_div]
    exact div_le_div_of_nonneg_right (hcce x) hpos.le
  have hmass : ∫ x, (U + ε) * (1 / (1 - x)) ∂ν = U + ε := by
    rw [integral_const_mul]
    have := integral_payoff_div_one_sub.1
    rw [intervalIntegral.integral_of_le ha0] at this
    simp only [ν]
    rw [this, mul_one]
  have hswap := integral_integral_swap hFint
  have hsub : ∫ b, (a - b (!j)) ∂μ = a - ∫ b, b (!j) ∂μ := by
    rw [integral_sub (integrable_const a) hint, integral_const]; simp
  linarith

/-- **In the first-price auction for two bidders of value $1$ with split ties, every coarse
correlated $\varepsilon$-equilibrium with nonnegative integrable bids has mean revenue at least
$1 - 2/e - 2\varepsilon$, for every real $\varepsilon$.** Let $\pi(x, y)$ be the payoff of the
bid $x$ against the bid $y$: $1 - x$ for $x > y$, $(1 - x)/2$ for $x = y$ and $0$ for $x < y$. Let
$\mu$ be a probability law of the pair of bids $(b_1, b_2)$, with $b_1, b_2 \ge 0$ almost surely
and $b_1$, $b_2$ integrable, and let $\varepsilon$ be real. Assume that $\mu$ is a coarse
correlated $\varepsilon$-equilibrium: for each bidder $i$, with rival $j$, and every real bid $x$,
the mean of $\pi(x, b_j)$ is at most the mean of $\pi(b_i, b_j)$ plus $\varepsilon$. Then the mean
of the winning bid $\max(b_1, b_2)$ is at least $1 - 2/e - 2\varepsilon$.

Source: in substance M. Feldman, B. Lucier and N. Nisan, *Correlated and coarse equilibria of
single-item auctions*, WINE 2016, for the bound $1 - 2/e$ on the revenue of the coarse correlated
equilibria of the first-price auction with two bidders of equal values, and V. Syrgkanis and É.
Tardos, *Composable and efficient mechanisms*, STOC 2013, for the random bid of density $1/(1 - x)$
of the proof. Derived here: the proof through this bid, and the term in $\varepsilon$. -/
theorem le_integral_max {μ : Measure (Bool → ℝ)} [IsProbabilityMeasure μ] {ε : ℝ}
    (hnn : ∀ᵐ b ∂μ, ∀ j, 0 ≤ b j) (hint : ∀ j, Integrable (fun b : Bool → ℝ => b j) μ)
    (hcce : ∀ j (x : ℝ), ∫ b, payoff x (b (!j)) ∂μ ≤ ∫ b, payoff (b j) (b (!j)) ∂μ + ε) :
    1 - 2 * Real.exp (-1) - 2 * ε ≤ ∫ b, max (b false) (b true) ∂μ := by
  have hf := sub_integral_le false (hnn.mono fun b hb => hb _) (hint _) (hcce false)
  have ht := sub_integral_le true (hnn.mono fun b hb => hb _) (hint _) (hcce true)
  simp only [Bool.not_false, Bool.not_true] at hf ht
  have hmaxint : Integrable (fun b : Bool → ℝ => max (b false) (b true)) μ :=
    (hint false).sup (hint true)
  have hsum : ∫ b, payoff (b false) (b true) ∂μ + ∫ b, payoff (b true) (b false) ∂μ =
      1 - ∫ b, max (b false) (b true) ∂μ := by
    have h1 := integrable_payoff (μ := μ) false (hint false)
    have h2 := integrable_payoff (μ := μ) true (hint true)
    simp only [Bool.not_false, Bool.not_true] at h1 h2
    rw [← integral_add h1 h2]
    simp only [payoff_add_payoff]
    rw [integral_sub (integrable_const 1) hmaxint]
    simp
  have hmax : ∫ b, b false ∂μ + ∫ b, b true ∂μ ≤ 2 * ∫ b, max (b false) (b true) ∂μ := by
    rw [← integral_add (hint false) (hint true), two_mul, ← integral_add hmaxint hmaxint]
    exact integral_mono ((hint false).add (hint true)) (hmaxint.add hmaxint)
      fun b => add_le_add (le_max_left _ _) (le_max_right _ _)
  linarith

/-! ### The extremal law -/

-- The bid of the extremal law is measurable in the value.
private theorem measurable_bid : Measurable fun v : ℝ => max 0 (1 - Real.exp (-1) / v) :=
  measurable_const.max (measurable_const.sub (measurable_const.div measurable_id))

-- The bid of the extremal law lies in `[0, 1]` for a value `v ≥ 0`.
private theorem bid_mem {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ max 0 (1 - Real.exp (-1) / v) ∧ max 0 (1 - Real.exp (-1) / v) ≤ 1 := by
  have h : 0 ≤ Real.exp (-1) / v := div_nonneg (Real.exp_pos _).le hv
  exact ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩

-- The mean bid of the extremal law.
private theorem integral_bid :
    ∫ v in Ioc (0 : ℝ) 1, max 0 (1 - Real.exp (-1) / v) = 1 - 2 * Real.exp (-1) := by
  obtain ⟨h0, h1⟩ := exp_neg_one_mem
  have hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun v => max 0 (1 - Real.exp (-1) / v)) volume a b := by
    intro a b ha hab
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine Measure.integrableOn_of_bounded (M := 1) (by simp) measurable_bid.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    obtain ⟨hb0, hb1⟩ := bid_mem (ha.trans hv.1.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hb0]
    exact hb1
  rw [← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 _ le_rfl h0.le)
      (hint _ 1 h0.le h1.le)]
  have hA : ∫ v in (0 : ℝ)..Real.exp (-1), max 0 (1 - Real.exp (-1) / v) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    refine Filter.Eventually.of_forall fun v hv => ?_
    rw [uIoc_of_le h0.le] at hv
    have : 1 ≤ Real.exp (-1) / v := (one_le_div hv.1).2 hv.2
    exact max_eq_left (by linarith)
  have hB : ∫ v in Real.exp (-1)..1, max 0 (1 - Real.exp (-1) / v) =
      ∫ v in Real.exp (-1)..1, (1 - Real.exp (-1) * (1 / v)) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le h1.le] at hv
    have hv0 : 0 < v := h0.trans_le hv.1
    have : Real.exp (-1) / v ≤ 1 := (div_le_one hv0).2 hv.1
    rw [max_eq_right (by linarith), mul_one_div]
  have h0I : (0 : ℝ) ∉ uIcc (Real.exp (-1)) 1 := by
    rw [uIcc_of_le h1.le]; intro h; linarith [h.1]
  have hcont : IntervalIntegrable (fun v : ℝ => Real.exp (-1) * (1 / v)) volume
      (Real.exp (-1)) 1 :=
    (continuousOn_const.mul (continuousOn_const.div continuousOn_id
      fun v hv h => h0I (h ▸ hv))).intervalIntegrable
  rw [hA, hB, intervalIntegral.integral_sub intervalIntegrable_const hcont,
    intervalIntegral.integral_const_mul, integral_one_div h0I, intervalIntegral.integral_const,
    div_eq_mul_inv, one_mul, ← Real.exp_neg, neg_neg, Real.log_exp]
  simp only [smul_eq_mul, mul_one]
  ring

-- No fixed bid earns more than `1/e` against the extremal law.
private theorem integral_payoff_bid_le (x : ℝ) :
    ∫ v in Ioc (0 : ℝ) 1, payoff x (max 0 (1 - Real.exp (-1) / v)) ≤ Real.exp (-1) := by
  obtain ⟨h0, h1⟩ := exp_neg_one_mem
  have hmeas : Measurable fun v : ℝ => payoff x (max 0 (1 - Real.exp (-1) / v)) :=
    measurable_payoff.comp (measurable_const.prodMk measurable_bid)
  have hint : Integrable (fun v : ℝ => payoff x (max 0 (1 - Real.exp (-1) / v)))
      (volume.restrict (Ioc 0 1)) :=
    Integrable.of_bound hmeas.aestronglyMeasurable |1 - x|
      (Filter.Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact abs_payoff_le _ _)
  rcases lt_or_ge x 0 with hx | hx
  · -- a negative bid never wins
    have hz : ∀ v ∈ Ioc (0 : ℝ) 1, payoff x (max 0 (1 - Real.exp (-1) / v)) = 0 := by
      intro v _
      have hb := le_max_left (0 : ℝ) (1 - Real.exp (-1) / v)
      have h1 : ¬ max 0 (1 - Real.exp (-1) / v) < x := by linarith
      have h2 : x ≠ max 0 (1 - Real.exp (-1) / v) := by intro h; linarith
      simp [payoff, h1, h2]
    rw [setIntegral_congr_fun measurableSet_Ioc hz]
    simp only [integral_zero]
    exact h0.le
  rcases lt_or_ge x (1 - Real.exp (-1)) with hxa | hxa
  · -- a bid below `1 - 1/e` wins only on an interval of values
    have hx1 : 0 < 1 - x := by linarith
    set c := Real.exp (-1) / (1 - x) with hc
    have hce : Real.exp (-1) ≤ c := by
      rw [hc, le_div_iff₀ hx1]; nlinarith
    have hc1 : c ≤ 1 := by
      rw [hc, div_le_one hx1]; linarith
    have hle : ∀ᵐ v ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        payoff x (max 0 (1 - Real.exp (-1) / v)) ≤ (1 - x) * (Iic c).indicator 1 v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      obtain ⟨hi0, hi1⟩ := ite_mem x (max 0 (1 - Real.exp (-1) / v))
      by_cases hB : max 0 (1 - Real.exp (-1) / v) ≤ x
      · have hvc : v ≤ c := by
          by_cases hve : v ≤ Real.exp (-1)
          · exact hve.trans hce
          · push Not at hve
            have hv0 : 0 < v := hv.1
            have h' : 1 - Real.exp (-1) / v ≤ x := (le_max_right _ _).trans hB
            have h'' : 1 - x ≤ Real.exp (-1) / v := by linarith
            rw [le_div_iff₀ hv0] at h''
            rw [hc, le_div_iff₀ hx1]; linarith
        rw [indicator_of_mem (show v ∈ Iic c from hvc), Pi.one_apply, mul_one]
        exact mul_le_of_le_one_right hx1.le hi1
      · push Not at hB
        have h1 : ¬ max 0 (1 - Real.exp (-1) / v) < x := not_lt.2 hB.le
        have h2 : x ≠ max 0 (1 - Real.exp (-1) / v) := hB.ne
        simp only [payoff, h1, h2, ↓reduceIte, mul_zero]
        exact mul_nonneg hx1.le (indicator_nonneg (fun _ _ => zero_le_one) _)
    calc ∫ v in Ioc (0 : ℝ) 1, payoff x (max 0 (1 - Real.exp (-1) / v))
        ≤ ∫ v in Ioc (0 : ℝ) 1, (1 - x) * (Iic c).indicator 1 v :=
          integral_mono_ae hint
            (((integrable_const (1 : ℝ)).indicator measurableSet_Iic).const_mul _) hle
      _ = Real.exp (-1) := by
          rw [integral_const_mul, integral_indicator_one measurableSet_Iic,
            measureReal_restrict_apply measurableSet_Iic,
            show Iic c ∩ Ioc (0 : ℝ) 1 = Ioc 0 c by
              ext v; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
              constructor
              · rintro ⟨h, h', -⟩; exact ⟨h', h⟩
              · rintro ⟨h', h⟩; exact ⟨h, h', h.trans hc1⟩,
            Real.volume_real_Ioc, max_eq_left (by linarith), sub_zero, hc]
          field_simp
  · -- a bid of at least `1 - 1/e` earns at most `1/e` against every bid
    calc ∫ v in Ioc (0 : ℝ) 1, payoff x (max 0 (1 - Real.exp (-1) / v))
        ≤ ∫ v in Ioc (0 : ℝ) 1, Real.exp (-1) :=
          integral_mono hint (integrable_const _) fun v =>
            (payoff_le _ _).trans (max_le (by linarith) h0.le)
      _ = Real.exp (-1) := by simp [Real.volume_real_Ioc]

/-- **For $V$ uniform on $(0, 1]$, both bidders bidding $\max(0, 1 - 1/(eV))$ form a coarse
correlated equilibrium with $\varepsilon = 0$ of the first-price auction for two bidders of value
$1$ with split ties, with mean revenue $1 - 2/e$ and mean payoff $1/e$ for each bidder.** Let
$\pi(x, y)$ be the payoff of the bid $x$ against the bid $y$: $1 - x$ for $x > y$, $(1 - x)/2$ for
$x = y$ and $0$ for $x < y$. Let $V$ be uniform on $(0, 1]$, $B = \max(0, 1 - 1/(eV))$, and let
$\mu$ be the law of the pair of bids $(B, B)$. Then:

1. $\mu$ is a probability law, and under $\mu$ both bids lie in $[0, 1]$ almost surely;
2. for each bidder $i$, with rival $j$, and every real bid $x$, the mean of $\pi(x, b_j)$ is at
   most the mean of $\pi(b_i, b_j)$: $\mu$ is a coarse correlated equilibrium with
   $\varepsilon = 0$;
3. the mean payoff of each bidder is $1/e$;
4. the mean of the winning bid is $1 - 2/e$.

Source: in substance M. Feldman, B. Lucier and N. Nisan, *Correlated and coarse equilibria of
single-item auctions*, WINE 2016, for a coarse correlated equilibrium of revenue $1 - 2/e$; written
here with the bid $\max(0, 1 - 1/(eV))$. -/
theorem extremal_law {μ : Measure (Bool → ℝ)}
    (hμ : μ = (volume.restrict (Ioc (0 : ℝ) 1)).map
      (fun v (_ : Bool) => max 0 (1 - Real.exp (-1) / v))) :
    IsProbabilityMeasure μ ∧ (∀ᵐ b ∂μ, ∀ j, 0 ≤ b j ∧ b j ≤ 1) ∧
      (∀ j (x : ℝ), ∫ b, payoff x (b (!j)) ∂μ ≤ ∫ b, payoff (b j) (b (!j)) ∂μ) ∧
      (∀ j, ∫ b, payoff (b j) (b (!j)) ∂μ = Real.exp (-1)) ∧
      ∫ b, max (b false) (b true) ∂μ = 1 - 2 * Real.exp (-1) := by
  obtain ⟨h0, h1⟩ := exp_neg_one_mem
  have hν : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hφ : Measurable (fun v (_ : Bool) => max 0 (1 - Real.exp (-1) / v)) :=
    measurable_pi_iff.2 fun _ => measurable_bid
  have hmap : ∀ f : (Bool → ℝ) → ℝ, Measurable f → ∫ b, f b ∂μ =
      ∫ v in Ioc (0 : ℝ) 1, f (fun _ => max 0 (1 - Real.exp (-1) / v)) := fun f hf => by
    rw [hμ, integral_map hφ.aemeasurable hf.aestronglyMeasurable]
  have hbint : Integrable (fun v : ℝ => max 0 (1 - Real.exp (-1) / v))
      (volume.restrict (Ioc 0 1)) := by
    refine Integrable.of_bound measurable_bid.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    obtain ⟨hb0, hb1⟩ := bid_mem hv.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg hb0]
    exact hb1
  have hU : ∀ j, ∫ b, payoff (b j) (b (!j)) ∂μ = Real.exp (-1) := by
    intro j
    have hm : Measurable fun b : Bool → ℝ => ((b j, b (!j)) : ℝ × ℝ) :=
      (measurable_pi_apply j).prodMk (measurable_pi_apply (!j))
    rw [hmap (fun b => payoff (b j) (b (!j))) (measurable_payoff.comp hm)]
    have : ∀ v : ℝ, payoff (max 0 (1 - Real.exp (-1) / v)) (max 0 (1 - Real.exp (-1) / v)) =
        (1 - max 0 (1 - Real.exp (-1) / v)) / 2 := fun v => by
      simp only [payoff, lt_irrefl, ↓reduceIte]; ring
    simp only [this]
    rw [integral_div, integral_sub (integrable_const 1) hbint, integral_bid]
    simp
  refine ⟨by rw [hμ]; infer_instance, ?_, fun j x => ?_, hU, ?_⟩
  · rw [hμ, ae_map_iff hφ.aemeasurable]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv j
      exact bid_mem hv.1.le
    · have : {b : Bool → ℝ | ∀ j, 0 ≤ b j ∧ b j ≤ 1} = ⋂ j, (fun b => b j) ⁻¹' Icc 0 1 := by
        ext b; simp
      rw [this]
      exact MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Icc
  · rw [hU j, hmap (fun b => payoff x (b (!j))) (measurable_payoff.comp (measurable_const.prodMk
      (measurable_pi_apply (!j))))]
    exact integral_payoff_bid_le x
  · rw [hmap (fun b => max (b false) (b true))
      ((measurable_pi_apply false).max (measurable_pi_apply true))]
    simp only [max_self]
    exact integral_bid

/-! ### Learners -/

/-- **In $T \ge 1$ rounds of the first-price auction for two bidders of value $1$ with split ties,
with nonnegative bids and regrets at most $\varepsilon T$ against every fixed real bid, the average
revenue is at least $1 - 2/e - 2\varepsilon$, for every real $\varepsilon$.** Let $\pi(x, y)$ be
the payoff of the bid $x$ against the bid $y$: $1 - x$ for $x > y$, $(1 - x)/2$ for $x = y$ and
$0$ for $x < y$. Let $T \ge 1$ rounds be played with bids $b_1(t), b_2(t) \ge 0$, and let
$\varepsilon$ be real. The regret of bidder $i$, with rival $j$, against a real bid $x$ is
$\sum_t \pi(x, b_j(t)) - \sum_t \pi(b_i(t), b_j(t))$. If the regret of each bidder against every
real bid is at most $\varepsilon T$, then
$$\frac{1}{T} \sum_t \max(b_1(t), b_2(t)) \ge 1 - \frac{2}{e} - 2\varepsilon.$$

Source: in substance M. Feldman, B. Lucier and N. Nisan, *Correlated and coarse equilibria of
single-item auctions*, WINE 2016, for the bound $1 - 2/e$ on the revenue of coarse correlated
equilibria. Derived here: its form for histories of bids, through their empirical law. -/
theorem le_average_max {T : ℕ} [NeZero T] {play : Fin T → Bool → ℝ} {ε : ℝ}
    (hnn : ∀ t j, 0 ≤ play t j)
    (hreg : ∀ j (x : ℝ), ∑ t, payoff x (play t (!j)) - ∑ t, payoff (play t j) (play t (!j)) ≤
      T * ε) :
    1 - 2 * Real.exp (-1) - 2 * ε ≤ (∑ t, max (play t false) (play t true)) / T := by
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  set μ : Measure (Bool → ℝ) := ∑ t, (T : ℝ≥0∞)⁻¹ • Measure.dirac (play t) with hμ
  have hTinv : (T : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by simp [NeZero.ne T])
  have hintμ : ∀ f : (Bool → ℝ) → ℝ, Integrable f μ := fun f =>
    integrable_finsetSum_measure.2 fun t _ =>
      (integrable_dirac (by simp)).smul_measure hTinv
  have hav : ∀ f : (Bool → ℝ) → ℝ, ∫ b, f b ∂μ = (∑ t, f (play t)) / T := by
    intro f
    rw [hμ, integral_finsetSum_measure fun t _ =>
      (integrable_dirac (by simp)).smul_measure hTinv]
    simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul]
    rw [← Finset.mul_sum, inv_mul_eq_div]
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [hμ, FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
      smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp [NeZero.ne T]) (by simp)
  have hnnμ : ∀ᵐ b ∂μ, ∀ j, 0 ≤ b j := by
    rw [ae_iff]
    simp only [hμ, FunLike.coe_sum, Finset.sum_apply, smul_apply, Measure.dirac_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [indicator_of_notMem, smul_zero]
    simp only [mem_ofPred_eq, not_forall, not_le, not_exists, not_lt]
    exact hnn t
  have h := le_integral_max hnnμ (fun j => hintμ _) fun j x => by
    rw [hav, hav]
    have key : (∑ t, payoff x (play t (!j))) / T - (∑ t, payoff (play t j) (play t (!j))) / T ≤
        ε := by
      rw [← sub_div, div_le_iff₀ hT]; linarith [hreg j x]
    exact (sub_le_iff_le_add.mp key).trans_eq (add_comm _ _)
  rwa [hav] at h

/-! ### Pure Nash equilibria -/

/-- **In the first-price auction for two bidders of value $1$ with split ties, the only pure Nash
equilibrium is that both bid $1$.** Let $\pi(x, y)$ be the payoff of the bid $x$ against the bid
$y$: $1 - x$ for $x > y$, $(1 - x)/2$ for $x = y$ and $0$ for $x < y$. A pair of real bids
$(b_1, b_2)$ is a pure Nash equilibrium, no bidder raising its payoff by changing its own bid
alone, if and only if $b_1 = b_2 = 1$.

Source: in substance, with the change of variables $p = 1 - b$, this is the paradox of J. Bertrand,
review of Cournot and Walras, *Journal des Savants* 67 (1883), for two sellers without costs who
compete for one unit of demand. Derived here: the proof for bids. -/
theorem isNash_iff (b : Bool → ℝ) :
    DominantStrategy.IsNash (fun j b => payoff (b j) (b (!j))) b ↔ b = fun _ => 1 := by
  have hupd : ∀ (j : Bool) (t : ℝ), payoff (Function.update b j t j) (Function.update b j t (!j)) =
      payoff t (b (!j)) := fun j t => by
    rw [Function.update_self, Function.update_of_ne (by cases j <;> decide)]
  constructor
  · intro h
    have hf : ∀ t, payoff t (b true) ≤ payoff (b false) (b true) := fun t => by
      have := h false t; beta_reduce at this; rwa [hupd] at this
    have ht : ∀ t, payoff t (b false) ≤ payoff (b true) (b false) := fun t => by
      have := h true t; beta_reduce at this; rwa [hupd] at this
    have hlose : ∀ y, payoff (y - 1) y = 0 := fun y => by
      have h1 : ¬ y < y - 1 := by linarith
      have h2 : y - 1 ≠ y := by linarith
      simp [payoff, h1, h2]
    have hwin : ∀ y z, y < z → payoff z y = 1 - z := fun y z hyz => by simp [payoff, hyz]
    set m := max (b false) (b true)
    have hsum := payoff_add_payoff (b false) (b true)
    have h0f : 0 ≤ payoff (b false) (b true) := by have := hf (b true - 1); rwa [hlose] at this
    have h0t : 0 ≤ payoff (b true) (b false) := by have := ht (b false - 1); rwa [hlose] at this
    have hmf : 1 - m ≤ payoff (b false) (b true) := by
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      have := hf (m + δ)
      rw [hwin _ _ (by linarith [le_max_right (b false) (b true)])] at this
      linarith
    have hmt : 1 - m ≤ payoff (b true) (b false) := by
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      have := ht (m + δ)
      rw [hwin _ _ (by linarith [le_max_left (b false) (b true)])] at this
      linarith
    have hm : m = 1 := by linarith
    have hzf : payoff (b false) (b true) = 0 := by linarith
    have hzt : payoff (b true) (b false) = 0 := by linarith
    -- a bidder below `1` would let the other one lower its winning bid
    have hbf : b false = 1 := by
      by_contra hne
      have hlt : b false < 1 := lt_of_le_of_ne (hm ▸ le_max_left _ _) hne
      have := ht ((b false + 1) / 2)
      rw [hwin _ _ (by linarith), hzt] at this
      linarith
    have hbt : b true = 1 := by
      by_contra hne
      have hlt : b true < 1 := lt_of_le_of_ne (hm ▸ le_max_right _ _) hne
      have := hf ((b true + 1) / 2)
      rw [hwin _ _ (by linarith), hzf] at this
      linarith
    funext j
    cases j
    · exact hbf
    · exact hbt
  · rintro rfl j t
    beta_reduce
    rw [hupd]
    simp only [payoff]
    rcases lt_trichotomy t 1 with h | h | h
    · have h1 : ¬ (1 : ℝ) < t := by linarith
      have h2 : t ≠ 1 := h.ne
      simp [h1, h2]
    · subst h; simp
    · have h2 : t ≠ 1 := h.ne'
      simp only [h, ↓reduceIte, mul_one, lt_irrefl]
      norm_num
      linarith

end MathlibExt.GameTheory.MechanismDesign.FirstPriceLearners
