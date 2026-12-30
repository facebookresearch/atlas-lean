/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AuctionFormats
public import MathlibExt.GameTheory.MechanismDesign.UniformTwoReserve
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Learners in the all-pay auction with complete information

A prize worth $1$ to each of two bidders goes to the higher bid, with ties to bidder $0$, and both
bidders pay their bids. In the mixed equilibrium both bids are uniform on $[0, 1]$ and the prize
is paid away in full (Hillman and Riley 1989; Baye, Kovenock and de Vries 1996). How much do
bidders who avoid regret pay in total, and how close must their play be to that equilibrium?

* `le_integral_add_and_le`: every coarse correlated $\varepsilon$-equilibrium with nonnegative
  integrable bids has mean total payment at most $1 + 2\varepsilon$, and at least
  $(1 - \sqrt{2\varepsilon})^2$ when $0 \le \varepsilon \le 1/2$.
* `lower_law`: for $0 \le \varepsilon \le 1/8$ and $V$ uniform on $(0, 1]$, the bids
  $\max(0, V - \sqrt{2\varepsilon})$ and $\max(0, 1 - V - \sqrt{2\varepsilon})$ form a coarse
  correlated $\varepsilon$-equilibrium with mean total payment $(1 - \sqrt{2\varepsilon})^2$.
* `upper_law`: for $\varepsilon \ge 0$, the bids $(1 + 2\varepsilon)V$ and
  $(1 + 2\varepsilon)(1 - V)$ form a coarse correlated $\varepsilon$-equilibrium with mean total
  payment $1 + 2\varepsilon$.
* `isCCE_iff`: a law of nonnegative integrable bids is a coarse correlated equilibrium with
  $\varepsilon = 0$ if and only if both bids are uniform on $[0, 1]$ and bidder $0$ wins with
  probability $1/2$.
* `exists_regret_pos`: in $T \ge 1$ rounds of nonnegative bids, some bidder has positive regret
  against some fixed bid $x \ge 0$.
* `le_average_add`: in $T \ge 1$ rounds of nonnegative bids with regrets at most $\varepsilon T$
  against every fixed bid $x \ge 0$, $0 \le \varepsilon \le 1/2$, the average total payment is at
  least $(1 - \sqrt{2\varepsilon})^2$.

**Reading.** With $\varepsilon = 0$ the mean total payment is exactly $1$, and both bids are uniform
on $[0, 1]$, as in the mixed equilibrium. Since an empirical law has atoms, no history of $T \ge 1$
rounds of nonnegative bids leaves both bidders without positive regret.

## References

* A. L. Hillman and J. G. Riley, *Politically contestable rents and transfers*, Economics and
  Politics 1 (1989).
* M. R. Baye, D. Kovenock and C. G. de Vries, *The all-pay auction with complete information*,
  Economic Theory 8 (1996).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.AllPayLearners

open QuasilinearMechanism

/-! ### Payoffs -/

-- The payoff of bidder `0`: the prize when its bid is at least the other one, minus its bid.
private theorem utility_zero (b : Fin 2 → ℝ) :
    (allPay 2).utility 0 1 b = (if b 1 ≤ b 0 then 1 else 0) - b 0 := by
  rw [allPay_utility_eq, SingleItemPricing.vickreyWinner_finTwo]
  by_cases h : b 1 ≤ b 0 <;> simp [h]

-- The payoff of bidder `1`: the prize when its bid is above the other one, minus its bid.
private theorem utility_one (b : Fin 2 → ℝ) :
    (allPay 2).utility 1 1 b = (if b 0 < b 1 then 1 else 0) - b 1 := by
  rw [allPay_utility_eq, SingleItemPricing.vickreyWinner_finTwo]
  by_cases h : b 1 ≤ b 0
  · simp [h, not_lt.2 h]
  · simp [h, lt_of_not_ge h]

-- The payoff of bidder `0` when it alone bids `x`.
private theorem utility_zero_update (b : Fin 2 → ℝ) (x : ℝ) :
    (allPay 2).utility 0 1 (Function.update b 0 x) = (if b 1 ≤ x then 1 else 0) - x := by
  rw [utility_zero, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]

-- The payoff of bidder `1` when it alone bids `x`.
private theorem utility_one_update (b : Fin 2 → ℝ) (x : ℝ) :
    (allPay 2).utility 1 1 (Function.update b 1 x) = (if b 0 < x then 1 else 0) - x := by
  rw [utility_one, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]

-- Exactly one bidder wins.
private theorem utility_add (b : Fin 2 → ℝ) :
    (allPay 2).utility 0 1 b + (allPay 2).utility 1 1 b = 1 - (b 0 + b 1) := by
  rw [utility_zero, utility_one]
  by_cases h : b 1 ≤ b 0
  · simp [h, not_lt.2 h]; ring
  · simp [h, lt_of_not_ge h]; ring

/-! ### Means -/

variable {μ : Measure (Fin 2 → ℝ)}

-- The mean of an indicator minus an integrable function.
private theorem integral_ite_sub [IsProbabilityMeasure μ] {p : (Fin 2 → ℝ) → Prop}
    [DecidablePred p] (hp : MeasurableSet {b | p b}) {f : (Fin 2 → ℝ) → ℝ} (hf : Integrable f μ) :
    ∫ b, ((if p b then 1 else 0) - f b) ∂μ = μ.real {b | p b} - ∫ b, f b ∂μ := by
  have h1 : (fun b => (if p b then (1 : ℝ) else 0) - f b) =
      fun b => ({b | p b}.indicator (fun _ => (1 : ℝ)) b - f b) := by
    funext b
    by_cases h : p b <;> simp [h]
  rw [h1, integral_sub ((integrable_const (1 : ℝ)).indicator hp) hf]
  congr 1
  exact integral_indicator_one hp

-- Events on one bid are measurable.
private theorem measurableSet_le_coord (j : Fin 2) (x : ℝ) :
    MeasurableSet {b : Fin 2 → ℝ | b j ≤ x} :=
  measurableSet_le (measurable_pi_apply j) measurable_const

-- Events on one bid are measurable.
private theorem measurableSet_lt_coord (j : Fin 2) (x : ℝ) :
    MeasurableSet {b : Fin 2 → ℝ | b j < x} :=
  measurableSet_lt (measurable_pi_apply j) measurable_const

-- The mean payoffs of a fixed bid and of the bids themselves.
private theorem integral_utility [IsProbabilityMeasure μ]
    (hint : ∀ m, Integrable (fun b : Fin 2 → ℝ => b m) μ) (x : ℝ) :
    ∫ b, (allPay 2).utility 0 1 (Function.update b 0 x) ∂μ = μ.real {b | b 1 ≤ x} - x ∧
    ∫ b, (allPay 2).utility 1 1 (Function.update b 1 x) ∂μ = μ.real {b | b 0 < x} - x ∧
    ∫ b, (allPay 2).utility 0 1 b ∂μ = μ.real {b | b 1 ≤ b 0} - ∫ b, b 0 ∂μ ∧
    ∫ b, (allPay 2).utility 1 1 b ∂μ = μ.real {b | b 0 < b 1} - ∫ b, b 1 ∂μ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [utility_zero_update]
    rw [integral_ite_sub (measurableSet_le_coord 1 x) (integrable_const x), integral_const]
    simp
  · simp only [utility_one_update]
    rw [integral_ite_sub (measurableSet_lt_coord 0 x) (integrable_const x), integral_const]
    simp
  · simp only [utility_zero]
    exact integral_ite_sub (measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0))
      (hint 0)
  · simp only [utility_one]
    exact integral_ite_sub (measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1))
      (hint 1)

-- The payoffs are integrable when the bids are.
private theorem integrable_utility (hint : ∀ m, Integrable (fun b : Fin 2 → ℝ => b m) μ)
    [IsFiniteMeasure μ] (m : Fin 2) : Integrable (fun b => (allPay 2).utility m 1 b) μ := by
  fin_cases m
  · simp only [Fin.zero_eta, Fin.isValue, utility_zero]
    exact (((integrable_const (1 : ℝ)).indicator (measurableSet_le (measurable_pi_apply 1)
      (measurable_pi_apply 0))).congr (Filter.Eventually.of_forall fun b => by
        by_cases h : b 1 ≤ b 0 <;> simp [h])).sub (hint 0)
  · simp only [Fin.mk_one, Fin.isValue, utility_one]
    exact (((integrable_const (1 : ℝ)).indicator (measurableSet_lt (measurable_pi_apply 0)
      (measurable_pi_apply 1))).congr (Filter.Eventually.of_forall fun b => by
        by_cases h : b 0 < b 1 <;> simp [h])).sub (hint 1)

/-! ### Distribution functions and means -/

-- The mean of the smaller of a nonnegative bid and a level `a ≥ 0`, as a layer-cake integral.
private theorem integral_min_eq [IsProbabilityMeasure μ] (j : Fin 2)
    (hint : Integrable (fun b : Fin 2 → ℝ => b j) μ) (hnn : ∀ᵐ b ∂μ, 0 ≤ b j) {a : ℝ}
    (ha : 0 ≤ a) :
    ∫ b, min (b j) a ∂μ = ∫ t in Ioc 0 a, μ.real {b | t ≤ b j} := by
  have hmin : Integrable (fun b : Fin 2 → ℝ => min (b j) a) μ := hint.inf (integrable_const a)
  rw [hmin.integral_eq_integral_Ioc_meas_le (M := a) (hnn.mono fun b hb => le_min hb ha)
    (Filter.Eventually.of_forall fun b => min_le_right _ _)]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  congr 1
  ext b
  simp only [mem_ofPred_eq, le_min_iff, ht.2, and_true]

-- The function `t ↦ P(t ≤ b j)` is integrable on bounded intervals.
private theorem integrableOn_meas [IsProbabilityMeasure μ] (j : Fin 2) (a : ℝ) :
    IntegrableOn (fun t => μ.real {b : Fin 2 → ℝ | t ≤ b j}) (Ioc 0 a) := by
  refine Measure.integrableOn_of_bounded (M := 1) (by simp) ?_ ?_
  · refine (Antitone.measurable fun s t hst => ?_).aestronglyMeasurable
    exact measureReal_mono (fun b hb => le_trans hst hb)
  · exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one

-- The probability of `t ≤ b j` is one minus the distribution function.
private theorem meas_le_eq [IsProbabilityMeasure μ] (j : Fin 2) (t : ℝ) :
    μ.real {b : Fin 2 → ℝ | t ≤ b j} = 1 - μ.real {b | b j < t} := by
  rw [← probReal_compl_eq_one_sub (measurableSet_lt_coord j t)]
  congr 1
  ext b
  simp

-- The integral of `a - t` over `(0, a]`.
private theorem integral_Ioc_sub (a : ℝ) (ha : 0 ≤ a) : ∫ t in Ioc 0 a, (a - t) = a ^ 2 / 2 := by
  rw [← intervalIntegral.integral_of_le ha, intervalIntegral.integral_sub intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
  simp
  ring

-- A lower bound on a mean bid from upper bounds on the distribution function.
private theorem le_integral_of_cdf_le [IsProbabilityMeasure μ] (j : Fin 2)
    (hint : Integrable (fun b : Fin 2 → ℝ => b j) μ) (hnn : ∀ᵐ b ∂μ, 0 ≤ b j) {c : ℝ}
    (hc1 : c ≤ 1) (hF : ∀ x, 0 ≤ x → μ.real {b | b j < x} ≤ x + c) :
    (1 - c) ^ 2 / 2 ≤ ∫ b, b j ∂μ := by
  have ha : 0 ≤ 1 - c := by linarith
  calc (1 - c) ^ 2 / 2 = ∫ t in Ioc 0 (1 - c), ((1 - c) - t) := (integral_Ioc_sub _ ha).symm
    _ ≤ ∫ t in Ioc 0 (1 - c), μ.real {b : Fin 2 → ℝ | t ≤ b j} := by
        refine setIntegral_mono_on ((continuous_const.sub continuous_id).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self) (integrableOn_meas j _) measurableSet_Ioc fun t ht => ?_
        rw [meas_le_eq]
        linarith [hF t ht.1.le]
    _ = ∫ b, min (b j) (1 - c) ∂μ := (integral_min_eq j hint hnn ha).symm
    _ ≤ ∫ b, b j ∂μ := integral_mono (hint.inf (integrable_const _)) hint
        fun b => min_le_left _ _

/-! ### Coarse correlated equilibria -/

/-- **In the all-pay auction for a prize worth $1$ to each of two bidders, with ties to bidder $0$,
every coarse correlated $\varepsilon$-equilibrium with nonnegative integrable bids has mean total
payment at most $1 + 2\varepsilon$, for every real $\varepsilon$, and at least
$(1 - \sqrt{2\varepsilon})^2$ when $0 \le \varepsilon \le 1/2$.** Let $\mu$ be a probability law of
the bids $(b_0, b_1)$, with $b_0, b_1 \ge 0$ almost surely and integrable. Let $u_i$ be the payoff
of bidder $i$ at the bids $(b_0, b_1)$: $1 - b_i$ when it wins and $-b_i$ otherwise, bidder $0$
winning when $b_1 \le b_0$. Assume that for each bidder $i$ and every bid $x \ge 0$, the mean of
$u_i$ when $i$ bids $x$ instead is at most the mean of $u_i$ plus $\varepsilon$. Then:

1. if $0 \le \varepsilon \le 1/2$, then $(1 - \sqrt{2\varepsilon})^2 \le \mathbb{E}(b_0 + b_1)$;
2. $\mathbb{E}(b_0 + b_1) \le 1 + 2\varepsilon$.

Source: in substance A. L. Hillman and J. G. Riley, *Politically contestable rents and transfers*,
Economics and Politics 1 (1989), and M. R. Baye, D. Kovenock and C. G. de Vries, *The all-pay
auction with complete information*, Economic Theory 8 (1996), for the full dissipation of the prize
in equilibrium and for the bound on the distribution function of the rival's bid by fixed-bid
deviations. Derived here: the bounds for coarse correlated $\varepsilon$-equilibria. -/
theorem le_integral_add_and_le [IsProbabilityMeasure μ] {ε : ℝ} (hnn : ∀ᵐ b ∂μ, ∀ m, 0 ≤ b m)
    (hint : ∀ m, Integrable (fun b : Fin 2 → ℝ => b m) μ)
    (hcce : ∀ m (x : ℝ), 0 ≤ x → ∫ b, (allPay 2).utility m 1 (Function.update b m x) ∂μ ≤
      ∫ b, (allPay 2).utility m 1 b ∂μ + ε) :
    (0 ≤ ε → ε ≤ 1 / 2 → (1 - √(2 * ε)) ^ 2 ≤ ∫ b, (b 0 + b 1) ∂μ) ∧
      ∫ b, (b 0 + b 1) ∂μ ≤ 1 + 2 * ε := by
  set U0 := ∫ b, (allPay 2).utility 0 1 b ∂μ
  set U1 := ∫ b, (allPay 2).utility 1 1 b ∂μ
  set S := ∫ b, (b 0 + b 1) ∂μ
  have hS : S = ∫ b, b 0 ∂μ + ∫ b, b 1 ∂μ := integral_add (hint 0) (hint 1)
  have hsum : U0 + U1 = 1 - S := by
    rw [← integral_add (integrable_utility hint 0) (integrable_utility hint 1)]
    simp only [utility_add]
    have hi : Integrable (fun b : Fin 2 → ℝ => b 0 + b 1) μ := (hint 0).add (hint 1)
    rw [integral_sub (integrable_const 1) hi]
    simp [S]
  -- the bid `0` gives each bidder a nonnegative payoff
  have hU0 : -ε ≤ U0 := by
    have h := hcce 0 0 le_rfl
    rw [(integral_utility hint 0).1] at h
    linarith [measureReal_nonneg (μ := μ) (s := {b : Fin 2 → ℝ | b 1 ≤ 0})]
  have hU1 : -ε ≤ U1 := by
    have h := hcce 1 0 le_rfl
    rw [(integral_utility hint 0).2.1] at h
    linarith [measureReal_nonneg (μ := μ) (s := {b : Fin 2 → ℝ | b 0 < 0})]
  refine ⟨fun hε0 hε1 => ?_, by linarith⟩
  -- distribution functions of the bids
  have hF1 : ∀ x, 0 ≤ x → μ.real {b : Fin 2 → ℝ | b 1 < x} ≤ x + (U0 + ε) := fun x hx => by
    have h := hcce 0 x hx
    rw [(integral_utility hint x).1] at h
    have : μ.real {b : Fin 2 → ℝ | b 1 < x} ≤ μ.real {b | b 1 ≤ x} :=
      measureReal_mono fun b (hb : b 1 < x) => (le_of_lt hb : b 1 ≤ x)
    linarith
  have hF0 : ∀ x, 0 ≤ x → μ.real {b : Fin 2 → ℝ | b 0 < x} ≤ x + (U1 + ε) := fun x hx => by
    have h := hcce 1 x hx
    rw [(integral_utility hint x).2.1] at h
    linarith
  -- each mean bid is at least `(1 - c)² / 2` when `c ≤ 1`
  have hm : ∀ j : Fin 2, ∀ c, (∀ x, 0 ≤ x → μ.real {b : Fin 2 → ℝ | b j < x} ≤ x + c) →
      (max (1 - c) 0) ^ 2 / 2 ≤ ∫ b, b j ∂μ := fun j c hc => by
    rcases le_or_gt c 1 with h | h
    · rw [max_eq_left (by linarith)]
      exact le_integral_of_cdf_le j (hint j) (hnn.mono fun b hb => hb j) h hc
    · rw [max_eq_right (by linarith)]
      simpa using integral_nonneg_of_ae (hnn.mono fun b hb => hb j)
  have hb1 := hm 1 _ hF1
  have hb0 := hm 0 _ hF0
  set A := max (1 - (U0 + ε)) 0
  set B := max (1 - (U1 + ε)) 0
  have hS0 : 0 ≤ S := integral_nonneg_of_ae (hnn.mono fun b hb => add_nonneg (hb 0) (hb 1))
  have hAB : 1 + S - 2 * ε ≤ A + B := by
    have := le_max_left (1 - (U0 + ε)) 0
    have := le_max_left (1 - (U1 + ε)) 0
    linarith
  have hkey : (1 + S - 2 * ε) ^ 2 ≤ 4 * S := by
    have h1 : 0 ≤ 1 + S - 2 * ε := by linarith
    have hA : 0 ≤ A := le_max_right _ _
    have hB : 0 ≤ B := le_max_right _ _
    nlinarith [sq_nonneg (A - B), mul_le_mul hAB hAB h1 (by linarith)]
  -- solve the quadratic inequality
  set s := √(2 * ε) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 * ε := Real.sq_sqrt (by linarith)
  have hs1 : s ≤ 1 := by
    rw [hs, Real.sqrt_le_one]
    linarith
  set r := √S with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = S := Real.sq_sqrt hS0
  have h2r : 1 + S - s ^ 2 ≤ 2 * r := by
    by_contra hlt
    push Not at hlt
    have : (2 * r) ^ 2 < (1 + S - s ^ 2) ^ 2 := pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
    rw [hs2] at this
    nlinarith
  have hrs : 1 - s ≤ r := by nlinarith
  calc (1 - s) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by linarith) hrs 2
    _ = S := hr2

/-! ### Laws of two bids given by one uniform variable -/

-- The uniform law on `(0, 1]`.
private theorem isProbabilityMeasure_unif :
    IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Ioc]⟩

-- A bound on the probability of an event contained in an interval.
private theorem real_le_of_subset {E : Set ℝ} {a c : ℝ} (hac : a ≤ c)
    (h : E ∩ Ioc 0 1 ⊆ Icc a c) : (volume.restrict (Ioc (0 : ℝ) 1)).real E ≤ c - a := by
  rw [measureReal_def, Measure.restrict_apply' measurableSet_Ioc]
  refine ENNReal.toReal_le_of_le_ofReal (by linarith) ?_
  rw [← Real.volume_Icc]
  exact measure_mono h

-- The probability of an event that meets `(0, 1]` in `[1/2, 1]`.
private theorem real_eq_half {E : Set ℝ} (hE : MeasurableSet E) (h : E ∩ Ioc 0 1 = Icc (1 / 2) 1) :
    (volume.restrict (Ioc (0 : ℝ) 1)).real E = 1 / 2 := by
  rw [measureReal_restrict_apply hE, h, Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

-- Facts about the law of two bids `f V` and `g V` for `V` uniform on `(0, 1]`.
private theorem law_facts {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) {C : ℝ}
    (hb : ∀ v ∈ Ioc (0 : ℝ) 1, 0 ≤ f v ∧ f v ≤ C ∧ 0 ≤ g v ∧ g v ≤ C)
    (hμ : μ = (volume.restrict (Ioc (0 : ℝ) 1)).map (fun v => ![f v, g v])) :
    IsProbabilityMeasure μ ∧ (∀ᵐ b ∂μ, ∀ m, 0 ≤ b m ∧ b m ≤ C) ∧
    (∀ x, ∫ b, (allPay 2).utility 0 1 (Function.update b 0 x) ∂μ =
      (volume.restrict (Ioc (0 : ℝ) 1)).real {v | g v ≤ x} - x) ∧
    (∀ x, ∫ b, (allPay 2).utility 1 1 (Function.update b 1 x) ∂μ =
      (volume.restrict (Ioc (0 : ℝ) 1)).real {v | f v < x} - x) ∧
    ∫ b, (allPay 2).utility 0 1 b ∂μ =
      (volume.restrict (Ioc (0 : ℝ) 1)).real {v | g v ≤ f v} - ∫ v in Ioc 0 1, f v ∧
    ∫ b, (allPay 2).utility 1 1 b ∂μ =
      (volume.restrict (Ioc (0 : ℝ) 1)).real {v | f v < g v} - ∫ v in Ioc 0 1, g v ∧
    ∫ b, (b 0 + b 1) ∂μ = (∫ v in Ioc 0 1, f v) + ∫ v in Ioc 0 1, g v := by
  have := isProbabilityMeasure_unif
  have hφ : Measurable fun v => ![f v, g v] := measurable_pi_iff.2 fun m => by
    fin_cases m
    · simpa using hf
    · simpa using hg
  have hprob : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have hae : ∀ᵐ b ∂μ, ∀ m, 0 ≤ b m ∧ b m ≤ C := by
    have hset : {b : Fin 2 → ℝ | ∀ m, 0 ≤ b m ∧ b m ≤ C} = ⋂ m, (fun b => b m) ⁻¹' Icc 0 C := by
      ext b; simp
    rw [hμ, ae_map_iff hφ.aemeasurable (by
      rw [hset]; exact MeasurableSet.iInter fun m => measurable_pi_apply m measurableSet_Icc)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv m
    obtain ⟨h1, h2, h3, h4⟩ := hb v hv
    fin_cases m
    · exact ⟨by simpa using h1, by simpa using h2⟩
    · exact ⟨by simpa using h3, by simpa using h4⟩
  have hint : ∀ m, Integrable (fun b : Fin 2 → ℝ => b m) μ := fun m =>
    Integrable.of_bound (measurable_pi_apply m).aestronglyMeasurable (|C|)
      (hae.mono fun b hb => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hb m, le_abs_self C, neg_abs_le C])
  have hreal : ∀ S : Set (Fin 2 → ℝ), MeasurableSet S →
      μ.real S = (volume.restrict (Ioc (0 : ℝ) 1)).real ((fun v => ![f v, g v]) ⁻¹' S) :=
    fun S hS => by rw [hμ, map_measureReal_apply hφ hS]
  have hmean : ∀ m, ∫ b, b m ∂μ = ∫ v in Ioc 0 1, ![f v, g v] m := fun m => by
    rw [hμ, integral_map hφ.aemeasurable (measurable_pi_apply m).aestronglyMeasurable]
  refine ⟨hprob, hae, fun x => ?_, fun x => ?_, ?_, ?_, ?_⟩
  · rw [(integral_utility hint x).1, hreal _ (measurableSet_le_coord 1 x)]
    rfl
  · rw [(integral_utility hint x).2.1, hreal _ (measurableSet_lt_coord 0 x)]
    rfl
  · rw [(integral_utility hint 0).2.2.1, hreal _ (measurableSet_le (measurable_pi_apply 1)
      (measurable_pi_apply 0)), hmean 0]
    rfl
  · rw [(integral_utility hint 0).2.2.2, hreal _ (measurableSet_lt (measurable_pi_apply 0)
      (measurable_pi_apply 1)), hmean 1]
    rfl
  · rw [integral_add (hint 0) (hint 1), hmean 0, hmean 1]
    rfl

-- The mean of `max 0 (V - s)` for `V` uniform on `(0, 1]` and `0 ≤ s ≤ 1`.
private theorem integral_max_sub {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∫ v in Ioc (0 : ℝ) 1, max 0 (v - s) = (1 - s) ^ 2 / 2 := by
  have hc : Continuous fun v : ℝ => max 0 (v - s) := continuous_const.max
    (continuous_id.sub continuous_const)
  have h1 : ∫ v in (0 : ℝ)..s, max 0 (v - s) = 0 := by
    rw [intervalIntegral.integral_congr (a := 0) (b := s) (g := fun _ => (0 : ℝ)) (fun v hv => by
      rw [uIcc_of_le hs0] at hv; exact max_eq_left (by linarith [hv.2]))]
    simp
  have h2 : ∫ v in s..1, max 0 (v - s) = (1 - s) ^ 2 / 2 := by
    rw [intervalIntegral.integral_congr (a := s) (b := 1) (g := fun v => v - s) (fun v hv => by
      rw [uIcc_of_le hs1] at hv; exact max_eq_right (by linarith [hv.1])),
      intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const]
    simp
    ring
  rw [← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (b := s) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), h1, h2, zero_add]

-- The mean of `max 0 (1 - V - s)` for `V` uniform on `(0, 1]` and `0 ≤ s ≤ 1`.
private theorem integral_max_one_sub {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∫ v in Ioc (0 : ℝ) 1, max 0 (1 - v - s) = (1 - s) ^ 2 / 2 := by
  have hc : Continuous fun v : ℝ => max 0 (1 - v - s) := continuous_const.max
    ((continuous_const.sub continuous_id).sub continuous_const)
  have h1 : ∫ v in (0 : ℝ)..(1 - s), max 0 (1 - v - s) = (1 - s) ^ 2 / 2 := by
    rw [intervalIntegral.integral_congr (a := 0) (b := 1 - s) (g := fun v => (1 - s) - v)
      (fun v hv => by
        rw [uIcc_of_le (by linarith)] at hv; rw [max_eq_right (by linarith [hv.2])]; ring),
      intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      integral_id, intervalIntegral.integral_const]
    simp
    ring
  have h2 : ∫ v in (1 - s)..1, max 0 (1 - v - s) = 0 := by
    rw [intervalIntegral.integral_congr (a := 1 - s) (b := 1) (g := fun _ => (0 : ℝ))
      (fun v hv => by
        rw [uIcc_of_le (by linarith)] at hv; exact max_eq_left (by linarith [hv.1]))]
    simp
  rw [← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1 - s) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), h1, h2, add_zero]

/-- **In the all-pay auction for a prize worth $1$ to each of two bidders, with ties to bidder $0$,
for $0 \le \varepsilon \le 1/8$ and $V$ uniform on $(0, 1]$, the bids
$\max(0, V - \sqrt{2\varepsilon})$ and $\max(0, 1 - V - \sqrt{2\varepsilon})$ form a coarse
correlated $\varepsilon$-equilibrium with mean total payment $(1 - \sqrt{2\varepsilon})^2$.** Let
$u_i$ be the payoff of bidder $i$ at the bids $(b_0, b_1)$: $1 - b_i$ when it wins and $-b_i$
otherwise, bidder $0$ winning when $b_1 \le b_0$. Let $\mu$ be the law of these two bids. Then $\mu$
is a probability law, both bids lie in $[0, 1]$ almost surely, for each bidder $i$ and every bid
$x \ge 0$ the mean of $u_i$ when $i$ bids $x$ instead is at most the mean of $u_i$ plus
$\varepsilon$, and $\mathbb{E}(b_0 + b_1) = (1 - \sqrt{2\varepsilon})^2$.

Source: derived here. -/
theorem lower_law {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 8)
    (hμ : μ = (volume.restrict (Ioc (0 : ℝ) 1)).map
      (fun v => ![max 0 (v - √(2 * ε)), max 0 (1 - v - √(2 * ε))])) :
    IsProbabilityMeasure μ ∧ (∀ᵐ b ∂μ, ∀ m, 0 ≤ b m ∧ b m ≤ 1) ∧
      (∀ m (x : ℝ), 0 ≤ x → ∫ b, (allPay 2).utility m 1 (Function.update b m x) ∂μ ≤
        ∫ b, (allPay 2).utility m 1 b ∂μ + ε) ∧
      ∫ b, (b 0 + b 1) ∂μ = (1 - √(2 * ε)) ^ 2 := by
  set s := √(2 * ε) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 * ε := Real.sq_sqrt (by linarith)
  have hs1 : s ≤ 1 / 2 := by nlinarith
  have := isProbabilityMeasure_unif
  have hf : Measurable fun v : ℝ => max 0 (v - s) := by fun_prop
  have hg : Measurable fun v : ℝ => max 0 (1 - v - s) := by fun_prop
  obtain ⟨hprob, hae, h0x, h1x, hU0, hU1, hS⟩ := law_facts (μ := μ) hf hg (C := 1)
    (fun v hv => ⟨le_max_left _ _, max_le zero_le_one (by linarith [hv.2]), le_max_left _ _,
      max_le zero_le_one (by linarith [hv.1])⟩) hμ
  -- bidder `0` wins exactly when `V ≥ 1/2`
  have hwin : (volume.restrict (Ioc (0 : ℝ) 1)).real
      {v : ℝ | max 0 (1 - v - s) ≤ max 0 (v - s)} = 1 / 2 := by
    refine real_eq_half (measurableSet_le hg hf) ?_
    ext v
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨h, hv0, hv1⟩
      refine ⟨?_, hv1⟩
      by_contra hlt
      push Not at hlt
      have : max 0 (v - s) < max 0 (1 - v - s) := by
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - v - s)]
        exact max_lt (by linarith) (by linarith)
      linarith
    · rintro ⟨hv0, hv1⟩
      exact ⟨max_le_max le_rfl (by linarith), by linarith, hv1⟩
  have hlose : (volume.restrict (Ioc (0 : ℝ) 1)).real
      {v : ℝ | max 0 (v - s) < max 0 (1 - v - s)} = 1 / 2 := by
    have hc : {v : ℝ | max 0 (v - s) < max 0 (1 - v - s)} =
        {v : ℝ | max 0 (1 - v - s) ≤ max 0 (v - s)}ᶜ := by
      ext v; simp only [mem_ofPred_eq, mem_compl_iff, not_le]
    rw [hc, probReal_compl_eq_one_sub (measurableSet_le hg hf), hwin]
    norm_num
  have hEf := integral_max_sub hs0 (by linarith)
  have hEg := integral_max_one_sub hs0 (by linarith)
  refine ⟨hprob, hae, fun m x hx => ?_, by rw [hS, hEf, hEg]; ring⟩
  fin_cases m
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [h0x, hU0, hwin, hEf]
    have : (volume.restrict (Ioc (0 : ℝ) 1)).real {v : ℝ | max 0 (1 - v - s) ≤ x} ≤
        1 - (1 - s - x) := real_le_of_subset (by linarith) fun v ⟨hv, hv'⟩ =>
      ⟨by linarith [le_max_right 0 (1 - v - s), (show max 0 (1 - v - s) ≤ x from hv)], hv'.2⟩
    nlinarith
  · simp only [Fin.mk_one, Fin.isValue]
    rw [h1x, hU1, hlose, hEg]
    have : (volume.restrict (Ioc (0 : ℝ) 1)).real {v : ℝ | max 0 (v - s) < x} ≤ (s + x) - 0 :=
      real_le_of_subset (by linarith) fun v ⟨hv, hv'⟩ =>
        ⟨hv'.1.le, by linarith [le_max_right 0 (v - s), (show max 0 (v - s) < x from hv)]⟩
    nlinarith

/-- **In the all-pay auction for a prize worth $1$ to each of two bidders, with ties to bidder $0$,
for $\varepsilon \ge 0$ and $V$ uniform on $(0, 1]$, the bids $(1 + 2\varepsilon)V$ and
$(1 + 2\varepsilon)(1 - V)$ form a coarse correlated $\varepsilon$-equilibrium with mean total
payment $1 + 2\varepsilon$.** Let $u_i$ be the payoff of bidder $i$ at the bids $(b_0, b_1)$:
$1 - b_i$ when it wins and $-b_i$ otherwise, bidder $0$ winning when $b_1 \le b_0$. Let $\mu$ be the
law of these two bids. Then $\mu$ is a probability law, both bids lie in $[0, 1 + 2\varepsilon]$
almost surely, for each bidder $i$ and every bid $x \ge 0$ the mean of $u_i$ when $i$ bids $x$
instead is at most the mean of $u_i$ plus $\varepsilon$, and
$\mathbb{E}(b_0 + b_1) = 1 + 2\varepsilon$.

Source: derived here. -/
theorem upper_law {ε : ℝ} (hε0 : 0 ≤ ε)
    (hμ : μ = (volume.restrict (Ioc (0 : ℝ) 1)).map
      (fun v => ![(1 + 2 * ε) * v, (1 + 2 * ε) * (1 - v)])) :
    IsProbabilityMeasure μ ∧ (∀ᵐ b ∂μ, ∀ m, 0 ≤ b m ∧ b m ≤ 1 + 2 * ε) ∧
      (∀ m (x : ℝ), 0 ≤ x → ∫ b, (allPay 2).utility m 1 (Function.update b m x) ∂μ ≤
        ∫ b, (allPay 2).utility m 1 b ∂μ + ε) ∧
      ∫ b, (b 0 + b 1) ∂μ = 1 + 2 * ε := by
  set k := 1 + 2 * ε with hk
  have hk1 : 1 ≤ k := by linarith
  have := isProbabilityMeasure_unif
  have hf : Measurable fun v : ℝ => k * v := by fun_prop
  have hg : Measurable fun v : ℝ => k * (1 - v) := by fun_prop
  obtain ⟨hprob, hae, h0x, h1x, hU0, hU1, hS⟩ := law_facts (μ := μ) hf hg (C := k)
    (fun v hv => ⟨by nlinarith [hv.1], by nlinarith [hv.2], by nlinarith [hv.2],
      by nlinarith [hv.1]⟩) hμ
  have hwin : (volume.restrict (Ioc (0 : ℝ) 1)).real {v : ℝ | k * (1 - v) ≤ k * v} = 1 / 2 := by
    refine real_eq_half (measurableSet_le hg hf) ?_
    ext v
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨h, hv0, hv1⟩
      exact ⟨by nlinarith, hv1⟩
    · rintro ⟨hv0, hv1⟩
      exact ⟨by nlinarith, by linarith, hv1⟩
  have hlose : (volume.restrict (Ioc (0 : ℝ) 1)).real {v : ℝ | k * v < k * (1 - v)} = 1 / 2 := by
    have hc : {v : ℝ | k * v < k * (1 - v)} = {v : ℝ | k * (1 - v) ≤ k * v}ᶜ := by
      ext v; simp only [mem_ofPred_eq, mem_compl_iff, not_le]
    rw [hc, probReal_compl_eq_one_sub (measurableSet_le hg hf), hwin]
    norm_num
  have hEf : ∫ v in Ioc (0 : ℝ) 1, k * v = k / 2 := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    ring
  have hEg : ∫ v in Ioc (0 : ℝ) 1, k * (1 - v) = k / 2 := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      integral_id, intervalIntegral.integral_const]
    simp
    ring
  refine ⟨hprob, hae, fun m x hx => ?_, by rw [hS, hEf, hEg]; ring⟩
  have hkx : x / k ≤ x := div_le_self hx hk1
  fin_cases m
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [h0x, hU0, hwin, hEf]
    have : (volume.restrict (Ioc (0 : ℝ) 1)).real {v : ℝ | k * (1 - v) ≤ x} ≤
        1 - (1 - x / k) := real_le_of_subset (by linarith [div_nonneg hx (by linarith : 0 ≤ k)])
      fun v ⟨hv, hv'⟩ => ⟨by
        have h' : k * (1 - v) ≤ x := hv
        rw [sub_le_comm, le_div_iff₀ (by linarith)]
        nlinarith, hv'.2⟩
    linarith
  · simp only [Fin.mk_one, Fin.isValue]
    rw [h1x, hU1, hlose, hEg]
    have : (volume.restrict (Ioc (0 : ℝ) 1)).real {v : ℝ | k * v < x} ≤ x / k - 0 :=
      real_le_of_subset (by positivity) fun v ⟨hv, hv'⟩ => ⟨hv'.1.le, by
        have h' : k * v < x := hv
        rw [le_div_iff₀ (by linarith)]
        nlinarith⟩
    linarith

/-! ### Coarse correlated equilibria with `ε = 0` -/

/-- **In the all-pay auction for a prize worth $1$ to each of two bidders, with ties to bidder $0$,
a law of nonnegative integrable bids is a coarse correlated equilibrium with $\varepsilon = 0$ if
and only if both bids are uniform on $[0, 1]$ and bidder $0$ wins with probability $1/2$.** Let
$\mu$ be a probability law of the bids $(b_0, b_1)$, with $b_0, b_1 \ge 0$ almost surely and
integrable. Let $u_i$ be the payoff of bidder $i$ at the bids $(b_0, b_1)$: $1 - b_i$ when it wins
and $-b_i$ otherwise, bidder $0$ winning when $b_1 \le b_0$. Then no bidder raises the mean of its
payoff by bidding a fixed $x \ge 0$ instead if and only if $\Pr(b_j < x) = x$ for $j = 0, 1$ and
every $x \in [0, 1]$, and $\Pr(b_1 \le b_0) = 1/2$.

Source: derived here; the uniform bids are those of the equilibrium of A. L. Hillman and
J. G. Riley, *Politically contestable rents and transfers*, Economics and Politics 1 (1989), and of
M. R. Baye, D. Kovenock and C. G. de Vries, *The all-pay auction with complete information*,
Economic Theory 8 (1996), in substance. -/
theorem isCCE_iff [IsProbabilityMeasure μ] (hnn : ∀ᵐ b ∂μ, ∀ m, 0 ≤ b m)
    (hint : ∀ m, Integrable (fun b : Fin 2 → ℝ => b m) μ) :
    (∀ m (x : ℝ), 0 ≤ x → ∫ b, (allPay 2).utility m 1 (Function.update b m x) ∂μ ≤
      ∫ b, (allPay 2).utility m 1 b ∂μ) ↔
    (∀ j, ∀ x ∈ Icc (0 : ℝ) 1, μ.real {b : Fin 2 → ℝ | b j < x} = x) ∧
      μ.real {b : Fin 2 → ℝ | b 1 ≤ b 0} = 1 / 2 := by
  have hsum : ∫ b, (allPay 2).utility 0 1 b ∂μ + ∫ b, (allPay 2).utility 1 1 b ∂μ =
      1 - (∫ b, b 0 ∂μ + ∫ b, b 1 ∂μ) := by
    rw [← integral_add (integrable_utility hint 0) (integrable_utility hint 1)]
    simp only [utility_add]
    have hi : Integrable (fun b : Fin 2 → ℝ => b 0 + b 1) μ := (hint 0).add (hint 1)
    rw [integral_sub (integrable_const 1) hi, integral_add (hint 0) (hint 1)]
    simp
  constructor
  · intro hcce
    have hb := le_integral_add_and_le hnn hint (ε := 0) fun m x hx => by
      rw [add_zero]; exact hcce m x hx
    have hS1 : 1 ≤ ∫ b, b 0 ∂μ + ∫ b, b 1 ∂μ := by
      have := hb.1 le_rfl (by norm_num)
      rw [integral_add (hint 0) (hint 1)] at this
      simpa using this
    -- both mean payoffs are `0`
    have hU0' : 0 ≤ ∫ b, (allPay 2).utility 0 1 b ∂μ := by
      have h := hcce 0 0 le_rfl
      rw [(integral_utility hint 0).1] at h
      linarith [measureReal_nonneg (μ := μ) (s := {b : Fin 2 → ℝ | b 1 ≤ 0})]
    have hU1' : 0 ≤ ∫ b, (allPay 2).utility 1 1 b ∂μ := by
      have h := hcce 1 0 le_rfl
      rw [(integral_utility hint 0).2.1] at h
      linarith [measureReal_nonneg (μ := μ) (s := {b : Fin 2 → ℝ | b 0 < 0})]
    have hF : ∀ j : Fin 2, ∀ x, 0 ≤ x → μ.real {b : Fin 2 → ℝ | b j < x} ≤ x + 0 := by
      intro j x hx
      fin_cases j
      · have h := hcce 1 x hx
        rw [(integral_utility hint x).2.1] at h
        simp only [Fin.zero_eta, Fin.isValue]
        linarith
      · have h := hcce 0 x hx
        rw [(integral_utility hint x).1] at h
        have : μ.real {b : Fin 2 → ℝ | b 1 < x} ≤ μ.real {b | b 1 ≤ x} :=
          measureReal_mono fun b (hb : b 1 < x) => (le_of_lt hb : b 1 ≤ x)
        simp only [Fin.mk_one, Fin.isValue]
        linarith
    have hhalf : ∀ j : Fin 2, 1 / 2 ≤ ∫ b, b j ∂μ := fun j => by
      have := le_integral_of_cdf_le j (hint j) (hnn.mono fun b hb => hb j) (by norm_num) (hF j)
      norm_num at this ⊢
      linarith
    have hmean : ∀ j : Fin 2, ∫ b, b j ∂μ = 1 / 2 := fun j => by
      have h0 := hhalf 0
      have h1 := hhalf 1
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> linarith
    refine ⟨fun j x hx => le_antisymm (by simpa using hF j x hx.1) ?_, ?_⟩
    · -- the distribution function equals the identity almost everywhere on `(0, 1]`
      have hG : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ μ.real {b : Fin 2 → ℝ | t ≤ b j} - (1 - t) :=
        fun t ht => by
          rw [meas_le_eq]
          linarith [hF j t ht.1.le]
      have hlin : IntegrableOn (fun t : ℝ => 1 - t) (Ioc 0 1) :=
        (continuous_const.sub continuous_id).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hint_eq : ∫ t in Ioc (0 : ℝ) 1, (μ.real {b : Fin 2 → ℝ | t ≤ b j} - (1 - t)) = 0 := by
        apply le_antisymm
        · rw [integral_sub (integrableOn_meas j 1) hlin,
            ← integral_min_eq j (hint j) (hnn.mono fun b hb => hb j) zero_le_one]
          have h1 : ∫ b, min (b j) 1 ∂μ ≤ ∫ b, b j ∂μ :=
            integral_mono ((hint j).inf (integrable_const _)) (hint j) fun b => min_le_left _ _
          have h2 := integral_Ioc_sub 1 zero_le_one
          rw [hmean j] at h1
          norm_num at h2 ⊢
          linarith
        · exact setIntegral_nonneg measurableSet_Ioc hG
      have hae : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)),
          μ.real {b : Fin 2 → ℝ | b j < t} = t := by
        have h := (integral_eq_zero_iff_of_nonneg_ae
          ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hG t ht)
          ((integrableOn_meas j 1).sub hlin)).1 hint_eq
        filter_upwards [h] with t ht
        simp only [Pi.zero_apply, meas_le_eq] at ht
        linarith
      rcases hx.1.lt_or_eq with hx0 | hx0
      · refine le_of_forall_pos_lt_add fun δ hδ => ?_
        set a := max 0 (x - δ)
        have hax : a < x := max_lt hx0 (by linarith)
        have hsub : Ioo a x ⊆ Ioc 0 1 := fun t ht =>
          ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, ht.2.le.trans hx.2⟩
        have hne : (ae (volume.restrict (Ioo a x))).NeBot := by
          rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero,
            not_le]
          linarith
        obtain ⟨t, ht, hFt⟩ := ((ae_restrict_mem measurableSet_Ioo).and
          (ae_restrict_of_ae_restrict_of_subset hsub hae)).exists
        have hmono : μ.real {b : Fin 2 → ℝ | b j < t} ≤ μ.real {b | b j < x} :=
          measureReal_mono fun b (hb : b j < t) => (lt_trans hb ht.2 : b j < x)
        linarith [le_max_right 0 (x - δ), ht.1]
      · rw [← hx0]
        exact measureReal_nonneg
    · have h := (integral_utility hint 0).2.2.1
      linarith [hmean 0]
  · rintro ⟨hunif, hwin⟩ m x hx
    -- each mean bid is `1/2`
    have hmean : ∀ j : Fin 2, ∫ b, b j ∂μ = 1 / 2 := fun j => by
      have hle : ∀ᵐ b ∂μ, b j ≤ 1 := by
        have h1 := hunif j 1 ⟨zero_le_one, le_rfl⟩
        have hc : μ.real {b : Fin 2 → ℝ | b j < 1}ᶜ = 0 := by
          rw [probReal_compl_eq_one_sub (measurableSet_lt_coord j 1), h1, sub_self]
        rw [measureReal_eq_zero_iff] at hc
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hc] with b hb
        simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hb
        exact hb.le
      rw [(hint j).integral_eq_integral_Ioc_meas_le (M := 1) (hnn.mono fun b hb => hb j) hle]
      rw [setIntegral_congr_fun measurableSet_Ioc fun t ht => by
        rw [meas_le_eq, hunif j t ⟨ht.1.le, ht.2⟩]]
      have := integral_Ioc_sub 1 zero_le_one
      norm_num at this ⊢
      exact this
    have hU0' : ∫ b, (allPay 2).utility 0 1 b ∂μ = 0 := by
      rw [(integral_utility hint 0).2.2.1, hwin, hmean 0]
      norm_num
    have hU1' : ∫ b, (allPay 2).utility 1 1 b ∂μ = 0 := by
      linarith [hmean 0, hmean 1]
    fin_cases m
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [(integral_utility hint x).1, hU0']
      -- `P(b 1 ≤ x) ≤ x`
      have : μ.real {b : Fin 2 → ℝ | b 1 ≤ x} ≤ x := by
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        rcases le_or_gt 1 (x + δ) with h | h
        · exact measureReal_le_one.trans h
        · rw [← hunif 1 (x + δ) ⟨by linarith, h.le⟩]
          exact measureReal_mono fun b (hb : b 1 ≤ x) => (by linarith : b 1 < x + δ)
      linarith
    · simp only [Fin.mk_one, Fin.isValue]
      rw [(integral_utility hint x).2.1, hU1']
      have : μ.real {b : Fin 2 → ℝ | b 0 < x} ≤ x := by
        rcases le_or_gt x 1 with h | h
        · rw [hunif 0 x ⟨hx, h⟩]
        · exact measureReal_le_one.trans h.le
      linarith

/-! ### Learners -/

-- The empirical law of `T ≥ 1` rounds of bids.
private theorem empirical_facts {T : ℕ} [NeZero T] (play : Fin T → Fin 2 → ℝ)
    (hnn : ∀ t m, 0 ≤ play t m) :
    IsProbabilityMeasure (∑ t, (T : ℝ≥0∞)⁻¹ • Measure.dirac (play t)) ∧
    (∀ᵐ b ∂(∑ t, (T : ℝ≥0∞)⁻¹ • Measure.dirac (play t)), ∀ m, 0 ≤ b m) ∧
    (∀ f : (Fin 2 → ℝ) → ℝ, Integrable f (∑ t, (T : ℝ≥0∞)⁻¹ • Measure.dirac (play t))) ∧
    ∀ f : (Fin 2 → ℝ) → ℝ, ∫ b, f b ∂(∑ t, (T : ℝ≥0∞)⁻¹ • Measure.dirac (play t)) =
      (∑ t, f (play t)) / T := by
  have hTinv : (T : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by simp [NeZero.ne T])
  refine ⟨⟨?_⟩, ?_, fun f => integrable_finsetSum_measure.2 fun t _ =>
    (integrable_dirac (by simp)).smul_measure hTinv, fun f => ?_⟩
  · simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp [NeZero.ne T]) (by simp)
  · rw [ae_iff]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, Measure.dirac_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [indicator_of_notMem, smul_zero]
    simp only [mem_ofPred_eq, not_forall, not_le, not_exists, not_lt]
    exact hnn t
  · rw [integral_finsetSum_measure fun t _ => (integrable_dirac (by simp)).smul_measure hTinv]
    simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul]
    rw [← Finset.mul_sum, inv_mul_eq_div]

/-- **In $T \ge 1$ rounds of the all-pay auction for a prize worth $1$ to each of two bidders, with
ties to bidder $0$ and nonnegative bids, some bidder has positive regret against some fixed bid
$x \ge 0$.** Let $u_i$ be the payoff of bidder $i$ at the bids $(b_0, b_1)$: $1 - b_i$ when it wins
and $-b_i$ otherwise, bidder $0$ winning when $b_1 \le b_0$. The regret of bidder $i$ against a bid
$x$ is its total payoff when it bids $x$ in every round, the other bids unchanged, minus its total
payoff. For some bidder and some $x \ge 0$ this regret is positive.

Source: derived here, from the characterization of coarse correlated equilibria with
$\varepsilon = 0$: the empirical law of the rounds gives the event $b_0 < 1/(2T)$ a multiple of
$1/T$ as probability, not $1/(2T)$. -/
theorem exists_regret_pos {T : ℕ} [NeZero T] (play : Fin T → Fin 2 → ℝ)
    (hnn : ∀ t m, 0 ≤ play t m) :
    ∃ m, ∃ x : ℝ, 0 ≤ x ∧ 0 < ∑ t, (allPay 2).utility m 1 (Function.update (play t) m x) -
      ∑ t, (allPay 2).utility m 1 (play t) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hprob, hnnμ, hintμ, hav⟩ := empirical_facts play hnn
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  have hcce := (isCCE_iff hnnμ fun m => hintμ _).1 fun m x hx => by
    rw [hav, hav]
    exact div_le_div_of_nonneg_right (by linarith [hcon m x hx]) hT.le
  -- an empirical law takes values in multiples of `1 / T`
  set c : ℝ := 1 / (2 * T) with hc
  have h := hcce.1 0 c ⟨by positivity, by
    rw [hc, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ T := by exact_mod_cast NeZero.one_le
    linarith⟩
  rw [← integral_indicator_one (measurableSet_lt_coord 0 _), hav] at h
  set n := (Finset.univ.filter fun t => play t 0 < c).card with hn
  have hcount : ∑ t, ({b : Fin 2 → ℝ | b 0 < c}.indicator 1 (play t) : ℝ) = (n : ℝ) := by
    rw [hn, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rw [hcount, hc, div_eq_div_iff hT.ne' (by positivity)] at h
  have h' : ((2 * n : ℕ) : ℝ) * T = 1 * T := by push_cast; linarith
  have h2 : ((2 * n : ℕ) : ℝ) = 1 := mul_right_cancel₀ hT.ne' h'
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- **In $T \ge 1$ rounds of the all-pay auction for a prize worth $1$ to each of two bidders, with
ties to bidder $0$, nonnegative bids and regrets at most $\varepsilon T$ against every fixed bid
$x \ge 0$, $0 \le \varepsilon \le 1/2$, the average total payment is at least
$(1 - \sqrt{2\varepsilon})^2$.** Let $u_i$ be the payoff of bidder $i$ at the bids $(b_0, b_1)$:
$1 - b_i$ when it wins and $-b_i$ otherwise, bidder $0$ winning when $b_1 \le b_0$. The regret of
bidder $i$ against a bid $x$ is its total payoff when it bids $x$ in every round, the other bids
unchanged, minus its total payoff. If every regret against a bid $x \ge 0$ is at most
$\varepsilon T$, then $\frac{1}{T} \sum_t (b_0(t) + b_1(t)) \ge (1 - \sqrt{2\varepsilon})^2$.

Source: derived here, from the bound for coarse correlated $\varepsilon$-equilibria applied to the
empirical law of the rounds. -/
theorem le_average_add {T : ℕ} [NeZero T] (play : Fin T → Fin 2 → ℝ)
    (hnn : ∀ t m, 0 ≤ play t m) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hreg : ∀ m (x : ℝ), 0 ≤ x → ∑ t, (allPay 2).utility m 1 (Function.update (play t) m x) -
      ∑ t, (allPay 2).utility m 1 (play t) ≤ T * ε) :
    (1 - √(2 * ε)) ^ 2 ≤ (∑ t, (play t 0 + play t 1)) / T := by
  obtain ⟨hprob, hnnμ, hintμ, hav⟩ := empirical_facts play hnn
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  have h := (le_integral_add_and_le hnnμ (fun m => hintμ _) fun m x hx => by
    rw [hav, hav]
    have key : (∑ t, (allPay 2).utility m 1 (Function.update (play t) m x)) / T -
        (∑ t, (allPay 2).utility m 1 (play t)) / T ≤ ε := by
      rw [← sub_div, div_le_iff₀ hT]; linarith [hreg m x hx]
    linarith).1 hε0 hε
  rwa [hav (fun b => b 0 + b 1)] at h

end MathlibExt.GameTheory.MechanismDesign.AllPayLearners
