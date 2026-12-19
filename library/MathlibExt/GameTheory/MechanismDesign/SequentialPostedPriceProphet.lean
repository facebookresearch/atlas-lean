/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SequentialPostedPriceRevenue
public import MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction
public import MathlibExt.Probability.OptimalStopping.SingleThresholdProphet
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Sequential posted prices earn half of the optimal revenue

There are `n` bidders with independent private values; bidder `i`'s value has a continuous
positive density `f i` on `[0, h i]`, `h i > 0`, normalized to mass one, with nondecreasing
virtual value `φᵢ` (regularity), as in `SingleItemOptimalAuction`. The seller's value is `0`.

Fix any order `σ` of the bidders. Let `OPT` be the optimal expected revenue over all feasible
Bayesian incentive-compatible, interim individually rational mechanisms with integrable payments
(`SingleItemOptimalAuction.IsFeasibleBICIR`), attained by Myerson's virtual-score auction. Offer
the item to the bidders in the order `σ` at the personal prices `prophetPrice`: bidder `i`'s price
is the infimum of the values in `[0, h i]` whose virtual value is at least `τ = OPT / 2`, attained
because `φᵢ` is continuous, and bidders whose virtual values never reach `τ` are skipped (they get
the unattainable price `h i + 1`). The prices do not depend on the order. The
expected actual payments of this sequential posted-price mechanism are at least `OPT / 2`
(`half_integral_sum_pay_le_sequentialPostedPriceRevenue`).

The same prices work in every fixed order `σ`: the single-item case of the order-oblivious
pricing of Chawla, Hartline, Malec and Sivan (§5.2, Theorem 10, uniform matroids of rank one). The
proof follows Roughgarden (CS364A, Lecture 6, Theorem 2.1 and §3), with the threshold at half the
expected maximum, as in `ProbabilityTheory.single_threshold_prophet_inequality` (Lucier,
Theorem 3.1), instead of the median threshold `q(t) = 1/2` chosen in Roughgarden's proof:

* `OPT = E[maxᵢ φᵢ(vᵢ)⁺]`, the expected maximum of the virtual prizes `φᵢ(vᵢ)⁺`
  (`integral_sum_optimalPay_eq_integral_sup'`), so `τ` is half the prophet's expected prize.
* On the support, bidder `i` accepts its price iff its prize reaches `τ`
  (`thresholdPrice_le_iff`); with ties accepted, the first acceptor in the order is the first
  prize in `[τ, ∞)` (`singleThresholdReward_virtualPrize_eq`), whatever the flat parts of `φᵢ`.
* The mechanism is admissible, DSIC and normalized, so by Myerson's identity its expected actual
  payments equal its expected virtual surplus
  (`sequentialPostedPriceRevenue_eq_integral_virtualValue`), which is the expected prize of the
  single-threshold rule.
* The single-threshold prophet inequality `ProbabilityTheory.single_threshold_prophet_inequality`
  bounds that expected prize below by `τ`.

The degenerate case `OPT = 0` (no bidders) is handled separately.

## Main results

* `thresholdPrice`, `thresholdPrice_le_iff`: the price that realizes a virtual-value cutoff.
* `isFeasibleBICIR_sequentialPostedPrice`: every sequential posted-price mechanism belongs to the
  benchmark class.
* `sequentialPostedPriceRevenue_eq_integral_virtualValue`: with nonnegative prices, expected
  revenue equals expected virtual surplus.
* `half_integral_sum_optimalPay_le_sequentialPostedPriceRevenue` and
  `half_integral_sum_pay_le_sequentialPostedPriceRevenue`: the factor one half against the
  optimal revenue, for every order.
* `exists_sequentialPostedPrice_half_optimalRevenue`: in every order there are nonnegative prices
  whose mechanism is admissible, DSIC, individually rational and normalized and earns at least
  half of every admissible mechanism's expected revenue.

## References

* T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford University, Fall 2013, Lecture 6,
  §§2–3 (Theorem 2.1).
* S. Chawla, J. D. Hartline, D. Malec and B. Sivan, "Multi-parameter mechanism design and
  sequential posted pricing", arXiv:0907.2435v2 (2010), §5.2, Theorem 10.
* B. Lucier, *An economic view of prophet inequalities*, Theorem 3.1: the threshold at half the
  expected maximum, as used by `ProbabilityTheory.single_threshold_prophet_inequality`.
-/

open MeasureTheory Set Function ProbabilityTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction

/-- With at least one bidder, the score winner collects the largest positive part of the scores:
`∑ⱼ sⱼ xⱼ(s) = maxⱼ sⱼ⁺`. -/
theorem sum_mul_scoreWinAlloc_eq_sup' {n : ℕ} [Nonempty (Fin n)] (s : Fin n → ℝ) :
    ∑ j, s j * scoreWinAlloc s j =
      Finset.univ.sup' Finset.univ_nonempty fun j => max (s j) 0 := by
  obtain ⟨hS0, hSj⟩ := le_sum_mul_scoreWinAlloc s
  have hw := scoreWinAlloc_mem_feasibleSet s
  have hle : ∀ j, max (s j) 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j => max (s j) 0 :=
    fun j => Finset.le_sup' (fun j => max (s j) 0) (Finset.mem_univ j)
  have hM0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j => max (s j) 0 :=
    (le_max_right _ _).trans (hle (Classical.arbitrary _))
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun j _ => max_le (hSj j) hS0)
  calc ∑ j, s j * scoreWinAlloc s j
      ≤ ∑ j, (Finset.univ.sup' Finset.univ_nonempty fun j => max (s j) 0) * scoreWinAlloc s j :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (hle j)) (hw.1 j)
    _ = (Finset.univ.sup' Finset.univ_nonempty fun j => max (s j) 0) *
          ∑ j, scoreWinAlloc s j := (Finset.mul_sum _ _ _).symm
    _ ≤ Finset.univ.sup' Finset.univ_nonempty fun j => max (s j) 0 :=
        mul_le_of_le_one_right hM0 hw.2

end MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! ### Prices that realize a virtual-value cutoff -/

section Threshold

variable {n : ℕ} {f : Fin n → ℝ → ℝ} {h : Fin n → ℝ}
  {hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1}

variable (f h hf1) in
/-- **Threshold price** for the virtual-value cutoff `τ`: if some value `v ∈ [0, h i]` has virtual
score `score f h hf1 i v` (Myerson's virtual value on the support) at least `τ`, the infimum of
those values; otherwise `h i + 1`, which exceeds every value in the support, so bidder `i` is
skipped. For continuous positive densities with nondecreasing virtual values the infimum is the
least such value (`thresholdPrice_le_iff`). -/
noncomputable def thresholdPrice (τ : ℝ) (i : Fin n) : ℝ := by
  classical
  exact if ∃ v ∈ Icc 0 (h i), τ ≤ score f h hf1 i v then
    sInf {v | v ∈ Icc 0 (h i) ∧ τ ≤ score f h hf1 i v} else h i + 1

/-- When every `h i > 0`, threshold prices are nonnegative. -/
theorem thresholdPrice_nonneg (hh : ∀ i, 0 < h i) (τ : ℝ) (i : Fin n) :
    0 ≤ thresholdPrice f h hf1 τ i := by
  classical
  unfold thresholdPrice
  split_ifs with hne
  · obtain ⟨v, hv, hτ⟩ := hne
    exact le_csInf ⟨v, hv, hτ⟩ fun w hw => hw.1.1
  · linarith [hh i]

/-- **The cutoff bridge.** For densities `f i` continuous and strictly positive on `[0, h i]`,
`h i > 0`, normalized by `hf1`, with nondecreasing virtual values on `[0, h i]` (regularity), a
value `z ∈ [0, h i]` is at least bidder `i`'s threshold price exactly when its virtual value reaches
the cutoff: `thresholdPrice τ i ≤ z ↔ τ ≤ φᵢ(z)`, for every real `τ`. In particular the values
reaching `τ` form a closed final segment of `[0, h i]`, possibly containing a flat part of `φᵢ`, and
when that segment is nonempty the price is its least element (ties accept). -/
theorem thresholdPrice_le_iff (hh : ∀ i, 0 < h i) (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hreg : ∀ i, MonotoneOn (virtualValue (f i) 0 (h i) (hf1 i)) (Icc 0 (h i)))
    (τ : ℝ) (i : Fin n) {z : ℝ} (hz : z ∈ Icc 0 (h i)) :
    thresholdPrice f h hf1 τ i ≤ z ↔ τ ≤ score f h hf1 i z := by
  classical
  by_cases hne : ∃ v ∈ Icc 0 (h i), τ ≤ score f h hf1 i v
  · have hp : thresholdPrice f h hf1 τ i =
        sInf {v | v ∈ Icc 0 (h i) ∧ τ ≤ score f h hf1 i v} := by
      unfold thresholdPrice
      rw [ite_eq_left hne]
    obtain ⟨v, hv, hτ⟩ := hne
    have hbdd : BddBelow {v | v ∈ Icc 0 (h i) ∧ τ ≤ score f h hf1 i v} := ⟨0, fun w hw => hw.1.1⟩
    have hclosed : IsClosed {v | v ∈ Icc 0 (h i) ∧ τ ≤ score f h hf1 i v} :=
      isClosed_Icc.inter (isClosed_le continuous_const (continuous_score hh hfc hfpos i))
    have hmem := hclosed.csInf_mem ⟨v, hv, hτ⟩ hbdd
    rw [hp]
    constructor
    · intro hle
      exact hmem.2.trans (monotone_score hh hreg i hle)
    · intro hzτ
      exact csInf_le hbdd ⟨hz, hzτ⟩
  · have hp : thresholdPrice f h hf1 τ i = h i + 1 := by
      unfold thresholdPrice
      rw [ite_eq_right hne]
    rw [hp]
    constructor
    · intro hle
      linarith [hz.2]
    · intro hzτ
      exact absurd ⟨z, hz, hzτ⟩ hne

/-- **Skipped bidders.** If no value in `[0, h i]` reaches the cutoff, the threshold price is
`h i + 1`, which exceeds every value in the support. -/
theorem thresholdPrice_of_forall_lt {τ : ℝ} {i : Fin n}
    (hlt : ∀ v ∈ Icc 0 (h i), score f h hf1 i v < τ) : thresholdPrice f h hf1 τ i = h i + 1 := by
  classical
  unfold thresholdPrice
  rw [ite_eq_right fun ⟨v, hv, hτ⟩ => absurd hτ (not_le.2 (hlt v hv))]

end Threshold

/-! ### Virtual prizes and the optimal revenue -/

section Prize

variable {n : ℕ} {f : Fin n → ℝ → ℝ} {h : Fin n → ℝ}
  {hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1}

variable (f h hf1) in
/-- **Virtual prize** of bidder `i` at the profile `t`: the positive part `φᵢ(tᵢ)⁺` of the
virtual score of its value (Myerson's virtual value on the support). -/
noncomputable def virtualPrize (i : Fin n) (t : Fin n → ℝ) : ℝ :=
  max (score f h hf1 i (t i)) 0

/-- For densities continuous and strictly positive on `[0, h i]`, `h i > 0`, the virtual prizes
are measurable. -/
theorem measurable_virtualPrize (hh : ∀ i, 0 < h i) (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t) (i : Fin n) :
    Measurable (virtualPrize f h hf1 i) :=
  ((continuous_score hh hfc hfpos i).measurable.comp (measurable_pi_apply i)).max measurable_const

/-- For densities continuous and strictly positive on `[0, h i]`, `h i > 0`, normalized by `hf1`,
the virtual prizes are integrable under the product of the value laws. -/
theorem integrable_virtualPrize (hh : ∀ i, 0 < h i) (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t) (i : Fin n) :
    Integrable (virtualPrize f h hf1 i) (Measure.pi (valueLaw f (fun _ => 0) h)) := by
  have : ∀ j, IsProbabilityMeasure (valueLaw f (fun _ => 0) h j) := fun j =>
    isProbabilityMeasure_valueLaw (hh j) (hfc j) (hfpos j) (hf1 j)
  obtain ⟨C, hC⟩ := exists_abs_score_le (hf1 := hf1) hh hfc hfpos i
  refine Integrable.of_bound (measurable_virtualPrize hh hfc hfpos i).aestronglyMeasurable C
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (hC _)) ((abs_nonneg _).trans (hC 0))

/-- For densities continuous and strictly positive on `[0, h i]`, `h i > 0`, normalized by `hf1`,
the virtual prizes of different bidders are independent under the product of the value laws. -/
theorem iIndepFun_virtualPrize (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i))) (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t) :
    iIndepFun (virtualPrize f h hf1) (Measure.pi (valueLaw f (fun _ => 0) h)) := by
  have : ∀ j, IsProbabilityMeasure (valueLaw f (fun _ => 0) h j) := fun j =>
    isProbabilityMeasure_valueLaw (hh j) (hfc j) (hfpos j) (hf1 j)
  exact iIndepFun_pi (X := fun i z => max (score f h hf1 i z) 0) fun i =>
    ((continuous_score hh hfc hfpos i).measurable.max measurable_const).aemeasurable

/-- **The optimal revenue is the prophet's expected prize.** With at least one bidder, under
independent values with continuous, strictly positive densities `f i` of mass one on `[0, h i]`,
`h i > 0`, and nondecreasing virtual values on the supports (regularity), the expected revenue of
Myerson's virtual-score auction, which is the optimal expected revenue
(`integral_sum_pay_le_optimal`), equals `E[maxᵢ φᵢ(vᵢ)⁺]` (Roughgarden, CS364A, Lecture 6, §3).
Without regularity the optimal auction irons the virtual values, and `E[maxᵢ φᵢ(vᵢ)⁺]` can exceed
the optimal revenue. -/
theorem integral_sum_optimalPay_eq_integral_sup' [Nonempty (Fin n)] (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hreg : ∀ i, MonotoneOn (virtualValue (f i) 0 (h i) (hf1 i)) (Icc 0 (h i))) :
    ∫ t, ∑ i, optimalPay f h hf1 t i ∂(Measure.pi (valueLaw f (fun _ => 0) h)) =
      ∫ t, Finset.univ.sup' Finset.univ_nonempty (fun i => virtualPrize f h hf1 i t)
        ∂(Measure.pi (valueLaw f (fun _ => 0) h)) := by
  rw [integral_sum_optimalPay_eq hh hfc hfpos hreg]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 (ae_mem_Icc hh hfc hfpos hf1)] with t ht
  have e : ∀ i, virtualValue (f i) 0 (h i) (hf1 i) (t i) = score f h hf1 i (t i) :=
    fun i => (score_of_mem i (ht i)).symm
  simp only [e]
  exact sum_mul_scoreWinAlloc_eq_sup' (fun j => score f h hf1 j (t j))

end Prize

/-! ### Sequential posted prices are admissible, and revenue is virtual surplus -/

section Admissible

variable {n : ℕ}

/-- The solid simplex, where sequential posted-price allocations lie, is the feasible set of the
benchmark. -/
theorem solidSimplex_eq_feasibleSet :
    MathlibExt.Analysis.ODE.solidSimplex (Fin n) = feasibleSet (Fin n) :=
  rfl

open Classical in
/-- The allocation of a sequential posted-price mechanism is the indicator of the buying
event. -/
theorem sequentialPostedPrice_alloc_eq_indicator (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ)
    (i : Fin n) :
    (fun b => (sequentialPostedPrice σ p).alloc b i) =
      {b | IsFirstAcceptor σ p b i}.indicator fun _ => 1 := by
  funext b
  by_cases hb : IsFirstAcceptor σ p b i
  · rw [sequentialPostedPrice_alloc_of_isFirstAcceptor (σ := σ) (p := p) (b := b) (i := i) hb,
      Set.indicator_of_mem (show b ∈ {b | IsFirstAcceptor σ p b i} from hb)]
  · rw [sequentialPostedPrice_alloc_of_not_isFirstAcceptor (σ := σ) (p := p) (b := b) (i := i) hb,
      Set.indicator_of_notMem (show b ∉ {b | IsFirstAcceptor σ p b i} from hb)]

/-- The allocation of a sequential posted-price mechanism is measurable. -/
theorem measurable_sequentialPostedPrice_alloc (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ)
    (i : Fin n) : Measurable fun b => (sequentialPostedPrice σ p).alloc b i := by
  rw [sequentialPostedPrice_alloc_eq_indicator]
  exact measurable_const.indicator (measurableSet_setOf_isFirstAcceptor (σ := σ) (p := p) (i := i))

/-- Each allocation probability lies in `[0, 1]`, at every bid profile. -/
theorem sequentialPostedPrice_alloc_mem_Icc (σ : Equiv.Perm (Fin n)) (p b : Fin n → ℝ)
    (i : Fin n) : (sequentialPostedPrice σ p).alloc b i ∈ Icc (0 : ℝ) 1 :=
  mem_Icc_of_mem_feasibleSet (ι := Fin n) (x := (sequentialPostedPrice σ p).alloc b)
    (solidSimplex_eq_feasibleSet ▸
      sequentialPostedPrice_alloc_mem (σ := σ) (p := p) (b := b)) i

/-- Each payment is bounded by the bidder's price in absolute value. -/
theorem abs_sequentialPostedPrice_pay_le (σ : Equiv.Perm (Fin n)) (p b : Fin n → ℝ)
    (i : Fin n) : |(sequentialPostedPrice σ p).pay b i| ≤ |p i| := by
  classical
  rw [sequentialPostedPrice_pay]
  split_ifs
  · exact le_rfl
  · rw [abs_zero]
    exact abs_nonneg _

/-- With nonnegative prices the lowest type gets zero interim utility, under every law. -/
theorem sequentialPostedPrice_truthfulUtility_zero (σ : Equiv.Perm (Fin n)) {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (μ : Measure (Fin n → ℝ)) (i : Fin n) :
    truthfulUtility (interimAlloc μ (sequentialPostedPrice σ p).alloc i)
      (interimPayment μ (sequentialPostedPrice σ p).pay i) 0 = 0 := by
  have hzero : ∀ t : Fin n → ℝ, (sequentialPostedPrice σ p).pay (update t i 0) i = 0 := by
    intro t
    classical
    rw [sequentialPostedPrice_pay]
    split_ifs with hb
    · have h0 := hb.1
      rw [Function.update_self] at h0
      exact le_antisymm h0 (hp i)
    · rfl
  unfold truthfulUtility interimPayment
  simp only [hzero, integral_zero, zero_mul, sub_zero]

variable {f : Fin n → ℝ → ℝ} {h : Fin n → ℝ}

/-- For densities continuous and strictly positive on `[0, h i]`, `h i > 0`, of mass one, each
allocation of a sequential posted-price mechanism is integrable under the product of the value
laws in every own-report slice `t ↦ alloc (update t i s) i`, for every real `s`. -/
theorem integrable_sequentialPostedPrice_alloc_update (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i))) (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ)
    (i : Fin n) (s : ℝ) :
    Integrable (fun t => (sequentialPostedPrice σ p).alloc (update t i s) i)
      (Measure.pi (valueLaw f (fun _ => 0) h)) := by
  have : ∀ j, IsProbabilityMeasure (valueLaw f (fun _ => 0) h j) := fun j =>
    isProbabilityMeasure_valueLaw (hh j) (hfc j) (hfpos j) (hf1 j)
  have hu : Measurable fun t : Fin n → ℝ => update t i s := measurable_update_left
  refine Integrable.of_bound ((measurable_sequentialPostedPrice_alloc σ p i).comp
    hu).aestronglyMeasurable 1 (ae_of_all _ fun t => ?_)
  have hz := sequentialPostedPrice_alloc_mem_Icc σ p (update t i s) i
  rw [Real.norm_eq_abs]
  exact abs_le.2 ⟨by linarith [hz.1], hz.2⟩

/-- For densities continuous and strictly positive on `[0, h i]`, `h i > 0`, of mass one, each
payment of a sequential posted-price mechanism is integrable under the product of the value laws
in every own-report slice `t ↦ pay (update t i s) i`, for every real `s`. -/
theorem integrable_sequentialPostedPrice_pay_update (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i))) (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ)
    (i : Fin n) (s : ℝ) :
    Integrable (fun t => (sequentialPostedPrice σ p).pay (update t i s) i)
      (Measure.pi (valueLaw f (fun _ => 0) h)) := by
  have : ∀ j, IsProbabilityMeasure (valueLaw f (fun _ => 0) h j) := fun j =>
    isProbabilityMeasure_valueLaw (hh j) (hfc j) (hfpos j) (hf1 j)
  have hu : Measurable fun t : Fin n → ℝ => update t i s := measurable_update_left
  refine Integrable.of_bound ((measurable_sequentialPostedPrice_pay (σ := σ) (p := p) (i := i)).comp
    hu).aestronglyMeasurable |p i| (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs]
  exact abs_sequentialPostedPrice_pay_le σ p (update t i s) i

/-- For densities continuous and strictly positive on `[0, h i]`, `h i > 0`, of mass one, almost
every value profile under the product of the value laws is nonnegative. -/
theorem ae_forall_nonneg_valueLaw (hh : ∀ i, 0 < h i) (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t) (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) :
    ∀ᵐ t ∂(Measure.pi (valueLaw f (fun _ => 0) h)), ∀ j, 0 ≤ t j := by
  filter_upwards [ae_all_iff.2 (ae_mem_Icc hh hfc hfpos hf1)] with t ht j using (ht j).1

/-- **Bayesian incentive compatibility.** Under independent values with continuous, strictly
positive densities of mass one on `[0, h i]`, `h i > 0`, every sequential posted-price mechanism, in
every order and at all real prices, is Bayesian incentive compatible on `[0, h i]`: its interim
rules satisfy `IsIncentiveCompatibleOn` there. -/
theorem sequentialPostedPrice_bic (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i))) (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ)
    (i : Fin n) :
    IsIncentiveCompatibleOn
      (interimAlloc (Measure.pi (valueLaw f (fun _ => 0) h)) (sequentialPostedPrice σ p).alloc i)
      (interimPayment (Measure.pi (valueLaw f (fun _ => 0) h)) (sequentialPostedPrice σ p).pay i)
      0 (h i) := by
  intro s hs t ht
  unfold truthfulUtility interimAlloc interimPayment
  have hA := integrable_sequentialPostedPrice_alloc_update hh hfc hfpos hf1 σ p i
  have hP := integrable_sequentialPostedPrice_pay_update hh hfc hfpos hf1 σ p i
  have key : ∫ τ, (t * (sequentialPostedPrice σ p).alloc (update τ i s) i -
        (sequentialPostedPrice σ p).pay (update τ i s) i)
        ∂(Measure.pi (valueLaw f (fun _ => 0) h)) ≤
      ∫ τ, (t * (sequentialPostedPrice σ p).alloc (update τ i t) i -
        (sequentialPostedPrice σ p).pay (update τ i t) i)
        ∂(Measure.pi (valueLaw f (fun _ => 0) h)) := by
    refine integral_mono_ae (((hA s).const_mul t).sub (hP s)) (((hA t).const_mul t).sub (hP t)) ?_
    filter_upwards [ae_forall_nonneg_valueLaw hh hfc hfpos hf1] with τ hτ
    exact sequentialPostedPrice_isDSIC (σ := σ) (p := p) i t s τ ht.1 hs.1 hτ
  rw [integral_sub ((hA s).const_mul t) (hP s), integral_sub ((hA t).const_mul t) (hP t),
    integral_const_mul, integral_const_mul] at key
  exact key

/-- **Interim individual rationality.** Under independent values with continuous, strictly positive
densities of mass one on `[0, h i]`, `h i > 0`, every sequential posted-price mechanism, in every
order and at all real prices, gives every type `s ≥ 0` nonnegative interim utility. -/
theorem sequentialPostedPrice_interimIR (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i))) (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ)
    (i : Fin n) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ truthfulUtility
      (interimAlloc (Measure.pi (valueLaw f (fun _ => 0) h)) (sequentialPostedPrice σ p).alloc i)
      (interimPayment (Measure.pi (valueLaw f (fun _ => 0) h)) (sequentialPostedPrice σ p).pay i)
      s := by
  unfold truthfulUtility interimAlloc interimPayment
  have hA := integrable_sequentialPostedPrice_alloc_update hh hfc hfpos hf1 σ p i s
  have hP := integrable_sequentialPostedPrice_pay_update hh hfc hfpos hf1 σ p i s
  have key : 0 ≤ ∫ τ, (s * (sequentialPostedPrice σ p).alloc (update τ i s) i -
      (sequentialPostedPrice σ p).pay (update τ i s) i)
      ∂(Measure.pi (valueLaw f (fun _ => 0) h)) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_forall_nonneg_valueLaw hh hfc hfpos hf1] with τ hτ
    exact sequentialPostedPrice_isIndividuallyRational (σ := σ) (p := p) i s τ hs hτ
  rw [integral_sub (hA.const_mul s) hP, integral_const_mul] at key
  exact key

/-- **Admissibility.** Under independent values with continuous, strictly positive densities of mass
one on `[0, h i]`, `h i > 0`, every sequential posted-price mechanism, in every order and at all
real prices, belongs to the benchmark class `IsFeasibleBICIR f h` of feasible Bayesian
incentive-compatible, interim individually rational mechanisms with integrable payments. -/
theorem isFeasibleBICIR_sequentialPostedPrice (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i))) (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) :
    IsFeasibleBICIR f h (sequentialPostedPrice σ p).alloc (sequentialPostedPrice σ p).pay where
  measurable_alloc := measurable_sequentialPostedPrice_alloc σ p
  alloc_mem t := solidSimplex_eq_feasibleSet ▸
    sequentialPostedPrice_alloc_mem (σ := σ) (p := p) (b := t)
  integrable_pay := by
    have : ∀ j, IsProbabilityMeasure (valueLaw f (fun _ => 0) h j) := fun j =>
      isProbabilityMeasure_valueLaw (hh j) (hfc j) (hfpos j) (hf1 j)
    exact integrable_sequentialPostedPrice_pay (valueLaw f (fun _ => 0) h) (σ := σ) (p := p)
  integrable_pay_update i s _ :=
    integrable_sequentialPostedPrice_pay_update hh hfc hfpos hf1 σ p i s
  bic := sequentialPostedPrice_bic hh hfc hfpos hf1 σ p
  interimIR i _ hs := sequentialPostedPrice_interimIR hh hfc hfpos hf1 σ p i hs.1

/-- **Revenue is virtual surplus.** Under independent values with continuous, strictly positive
densities of mass one on `[0, h i]`, `h i > 0`, the expected actual payments of a sequential
posted-price mechanism with nonnegative prices, in any order, equal its expected virtual surplus
`E[∑ᵢ φᵢ(vᵢ) xᵢ(v)]`: Myerson's revenue identity, in which every lowest type has zero utility. -/
theorem sequentialPostedPriceRevenue_eq_integral_virtualValue (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i))) (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) (σ : Equiv.Perm (Fin n)) {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i) :
    sequentialPostedPriceRevenue (valueLaw f (fun _ => 0) h) σ p =
      ∫ t, ∑ i, virtualValue (f i) 0 (h i) (hf1 i) (t i) * (sequentialPostedPrice σ p).alloc t i
        ∂(Measure.pi (valueLaw f (fun _ => 0) h)) := by
  have hadm := isFeasibleBICIR_sequentialPostedPrice hh hfc hfpos hf1 σ p
  unfold sequentialPostedPriceRevenue
  rw [integral_sum_payment_eq f (fun _ => 0) h hh hfc hfpos hf1 hadm.measurable_alloc
    (fun t i => sequentialPostedPrice_alloc_mem_Icc σ p t i) hadm.integrable_pay
    hadm.integrable_pay_update hadm.bic]
  rw [Finset.sum_eq_zero fun i _ => sequentialPostedPrice_truthfulUtility_zero σ hp _ i, sub_zero]

end Admissible

/-! ### The prophet bound -/

section Prophet

variable {n : ℕ} {f : Fin n → ℝ → ℝ} {h : Fin n → ℝ}
  {hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1}

/-- **The first acceptor is the first prize above the cutoff.** For densities continuous and
strictly positive on `[0, h i]`, `h i > 0`, normalized by `hf1`, with nondecreasing virtual values
on the supports, a positive cutoff `τ` and a value profile `t` in the supports, the single-threshold
rule that accepts the first virtual prize in `[τ, ∞)` in the order `σ` collects exactly
`∑ᵢ φᵢ(tᵢ) xᵢ(t)` for the sequential posted-price mechanism at the threshold prices. Ties are
accepted by both, and a bidder with a flat virtual value at `τ` is accepted from the start of the
flat part. The cutoff must be positive: at `τ = 0` the prize `φᵢ⁺ = 0` of a bidder with negative
virtual value would be accepted. -/
theorem singleThresholdReward_virtualPrize_eq (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i))) (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hreg : ∀ i, MonotoneOn (virtualValue (f i) 0 (h i) (hf1 i)) (Icc 0 (h i)))
    (σ : Equiv.Perm (Fin n)) {τ : ℝ} (hτ : 0 < τ) {t : Fin n → ℝ}
    (ht : ∀ i, t i ∈ Icc 0 (h i)) :
    singleThresholdReward (fun k => virtualPrize f h hf1 (σ k)) (Ici τ) t =
      ∑ i, virtualValue (f i) 0 (h i) (hf1 i) (t i) *
        (sequentialPostedPrice σ fun i => thresholdPrice f h hf1 τ i).alloc t i := by
  classical
  have hacc : ∀ j, thresholdPrice f h hf1 τ j ≤ t j ↔ virtualPrize f h hf1 j t ∈ Ici τ := by
    intro j
    rw [thresholdPrice_le_iff hh hfc hfpos hreg τ j (ht j), mem_Ici, virtualPrize, le_max_iff]
    exact ⟨Or.inl, fun hj => hj.elim id fun h0 => absurd h0 (not_le.2 hτ)⟩
  unfold singleThresholdReward
  rw [← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.apply_symm_apply]
  by_cases hb : IsFirstAcceptor σ (fun i => thresholdPrice f h hf1 τ i) t i
  · rw [sequentialPostedPrice_alloc_of_isFirstAcceptor (b := t) (i := i) hb, mul_one]
    have hmem : t ∈ {η | virtualPrize f h hf1 i η ∈ Ici τ ∧
        ∀ l, l < σ.symm i → virtualPrize f h hf1 (σ l) η ∉ Ici τ} := by
      refine ⟨(hacc i).1 hb.1, fun l hl hl' => ?_⟩
      have hlt := hb.2 (σ l) (by rwa [Equiv.symm_apply_apply])
      exact absurd ((hacc (σ l)).2 hl') (not_le.2 hlt)
    rw [Set.indicator_of_mem hmem]
    have hsc : τ ≤ score f h hf1 i (t i) :=
      (thresholdPrice_le_iff hh hfc hfpos hreg τ i (ht i)).1 hb.1
    rw [virtualPrize, max_eq_left (hτ.le.trans hsc), score_of_mem i (ht i)]
  · rw [sequentialPostedPrice_alloc_of_not_isFirstAcceptor (b := t) (i := i) hb, mul_zero]
    have hnot : t ∉ {η | virtualPrize f h hf1 i η ∈ Ici τ ∧
        ∀ l, l < σ.symm i → virtualPrize f h hf1 (σ l) η ∉ Ici τ} := by
      rintro ⟨h1, h2⟩
      refine hb ⟨(hacc i).2 h1, fun j hj => lt_of_not_ge fun hle => ?_⟩
      have := h2 (σ.symm j) hj
      rw [Equiv.apply_symm_apply] at this
      exact this ((hacc j).1 hle)
    exact Set.indicator_of_notMem hnot _

variable (f h hf1) in
/-- **Prophet prices**: the threshold prices at the cutoff `τ = R / 2`, where `R` is the expected
revenue of Myerson's virtual-score auction `optimalPay` under the product of the value laws. They do
not depend on any order. Under regularity, `R` is the optimal expected revenue
(`integral_sum_pay_le_optimal`) and, with at least one bidder, equals the expected maximal virtual
prize (`prophetPrice_eq_thresholdPrice`). -/
noncomputable def prophetPrice (i : Fin n) : ℝ :=
  thresholdPrice f h hf1
    ((∫ t, ∑ j, optimalPay f h hf1 t j ∂(Measure.pi (valueLaw f (fun _ => 0) h))) / 2) i

/-- When every `h i > 0`, prophet prices are nonnegative. -/
theorem prophetPrice_nonneg (hh : ∀ i, 0 < h i) (i : Fin n) : 0 ≤ prophetPrice f h hf1 i :=
  thresholdPrice_nonneg hh _ i

/-- With at least one bidder, under independent values with continuous, strictly positive densities
of mass one on `[0, h i]`, `h i > 0`, and nondecreasing virtual values (regularity), the prophet
prices are the threshold prices at half the expected maximal virtual prize `E[maxᵢ φᵢ(vᵢ)⁺] / 2`. -/
theorem prophetPrice_eq_thresholdPrice [Nonempty (Fin n)] (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hreg : ∀ i, MonotoneOn (virtualValue (f i) 0 (h i) (hf1 i)) (Icc 0 (h i))) :
    prophetPrice f h hf1 = thresholdPrice f h hf1
      ((∫ t, Finset.univ.sup' Finset.univ_nonempty (fun i => virtualPrize f h hf1 i t)
        ∂(Measure.pi (valueLaw f (fun _ => 0) h))) / 2) := by
  funext i
  unfold prophetPrice
  rw [integral_sum_optimalPay_eq_integral_sup' hh hfc hfpos hreg]

/-- **Sequential posted prices earn half of the optimal revenue.** For any number of bidders, under
independent values with continuous, strictly positive densities `f i` of mass one on `[0, h i]`,
`h i > 0`, and nondecreasing virtual values on the supports (regularity), in every order `σ` the
expected actual payments of the sequential posted-price mechanism at the prophet prices are at least
half the expected revenue of Myerson's virtual-score auction, which is the optimal expected revenue.
The prices are the same for every order; their cutoff is half that revenue, which, with at least one
bidder, equals half the expected maximal virtual prize; it is not the median cutoff of Roughgarden's
proof (Chawla, Hartline, Malec and Sivan, §5.2, Theorem 10; Roughgarden, CS364A, Lecture 6,
Theorem 2.1 and §3). -/
theorem half_integral_sum_optimalPay_le_sequentialPostedPriceRevenue (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i))) (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hreg : ∀ i, MonotoneOn (virtualValue (f i) 0 (h i) (hf1 i)) (Icc 0 (h i)))
    (σ : Equiv.Perm (Fin n)) :
    (∫ t, ∑ i, optimalPay f h hf1 t i ∂(Measure.pi (valueLaw f (fun _ => 0) h))) / 2 ≤
      sequentialPostedPriceRevenue (valueLaw f (fun _ => 0) h) σ (prophetPrice f h hf1) := by
  have : ∀ j, IsProbabilityMeasure (valueLaw f (fun _ => 0) h j) := fun j =>
    isProbabilityMeasure_valueLaw (hh j) (hfc j) (hfpos j) (hf1 j)
  have hrev0 : 0 ≤ sequentialPostedPriceRevenue (valueLaw f (fun _ => 0) h) σ
      (prophetPrice f h hf1) :=
    sequentialPostedPriceRevenue_nonneg _ (σ := σ) (prophetPrice_nonneg hh)
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · have h0 : ∫ t, ∑ i, optimalPay f h hf1 t i ∂(Measure.pi (valueLaw f (fun _ => 0) h)) = 0 := by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, integral_zero]
    rw [h0, zero_div]
    exact hrev0
  · have hE := integral_sum_optimalPay_eq_integral_sup' hh hfc hfpos hreg
    have hOPT0 : 0 ≤ ∫ t, ∑ i, optimalPay f h hf1 t i
        ∂(Measure.pi (valueLaw f (fun _ => 0) h)) := by
      rw [hE]
      exact integral_nonneg fun t => (le_max_right _ _).trans
        (Finset.le_sup' (fun i => virtualPrize f h hf1 i t)
          (Finset.mem_univ (Classical.arbitrary _)))
    rcases hOPT0.eq_or_lt with h0 | hpos
    · rw [← h0, zero_div]
      exact hrev0
    set τ := (∫ t, ∑ i, optimalPay f h hf1 t i ∂(Measure.pi (valueLaw f (fun _ => 0) h))) / 2
      with hτdef
    have hτ : 0 < τ := half_pos hpos
    let Y : Fin n → (Fin n → ℝ) → ℝ := fun k => virtualPrize f h hf1 (σ k)
    have hsup : ∀ t, Finset.univ.sup' Finset.univ_nonempty (fun k => Y k t) =
        Finset.univ.sup' Finset.univ_nonempty (fun i => virtualPrize f h hf1 i t) := by
      intro t
      refine le_antisymm (Finset.sup'_le _ _ fun k _ =>
        Finset.le_sup' (fun i => virtualPrize f h hf1 i t) (Finset.mem_univ (σ k)))
        (Finset.sup'_le _ _ fun i _ => ?_)
      have := Finset.le_sup' (fun k => Y k t) (Finset.mem_univ (σ.symm i))
      simp only [Y, Equiv.apply_symm_apply] at this
      exact this
    have hY := single_threshold_prophet_inequality Y
      (fun k => measurable_virtualPrize hh hfc hfpos (σ k))
      (fun k => integrable_virtualPrize hh hfc hfpos (σ k))
      (ae_of_all _ fun t k => le_max_right _ _)
      ((iIndepFun_virtualPrize hh hfc hfpos).precomp σ.injective)
    have hp : (∫ t, Finset.univ.sup' Finset.univ_nonempty (fun k => Y k t)
        ∂(Measure.pi (valueLaw f (fun _ => 0) h))) / 2 = τ := by
      rw [show (fun t => Finset.univ.sup' Finset.univ_nonempty (fun k => Y k t)) =
          fun t => Finset.univ.sup' Finset.univ_nonempty (fun i => virtualPrize f h hf1 i t) from
        funext hsup, ← hE]
    have hreward : τ ≤ ∫ t, singleThresholdReward Y (Ici τ) t
        ∂(Measure.pi (valueLaw f (fun _ => 0) h)) := by
      have := hY (Ici τ) measurableSet_Ici (by rw [hp]; exact Ioi_subset_Ici_self)
        (by rw [hp])
      rwa [hp] at this
    have hprice : prophetPrice f h hf1 = fun i => thresholdPrice f h hf1 τ i := rfl
    calc τ ≤ ∫ t, singleThresholdReward Y (Ici τ) t
          ∂(Measure.pi (valueLaw f (fun _ => 0) h)) := hreward
      _ = ∫ t, ∑ i, virtualValue (f i) 0 (h i) (hf1 i) (t i) *
            (sequentialPostedPrice σ fun i => thresholdPrice f h hf1 τ i).alloc t i
            ∂(Measure.pi (valueLaw f (fun _ => 0) h)) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_all_iff.2 (ae_mem_Icc hh hfc hfpos hf1)] with t ht
        exact singleThresholdReward_virtualPrize_eq hh hfc hfpos hreg σ hτ ht
      _ = sequentialPostedPriceRevenue (valueLaw f (fun _ => 0) h) σ (prophetPrice f h hf1) := by
        rw [hprice]
        exact (sequentialPostedPriceRevenue_eq_integral_virtualValue hh hfc hfpos hf1 σ
          fun i => thresholdPrice_nonneg hh τ i).symm

/-- **Half of every admissible mechanism's revenue.** For any number of bidders, under independent
values with continuous, strictly positive densities `f i` of mass one on `[0, h i]`, `h i > 0`, and
nondecreasing virtual values on the supports (regularity), in every order `σ` the sequential
posted-price mechanism at the prophet prices (the same prices for every order) earns at least half
the expected revenue of every feasible Bayesian incentive-compatible, interim individually rational
mechanism with integrable payments (`IsFeasibleBICIR f h`) under the same product of value laws. -/
theorem half_integral_sum_pay_le_sequentialPostedPriceRevenue (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i))) (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hreg : ∀ i, MonotoneOn (virtualValue (f i) 0 (h i) (hf1 i)) (Icc 0 (h i)))
    (σ : Equiv.Perm (Fin n)) {p x : (Fin n → ℝ) → Fin n → ℝ} (hadm : IsFeasibleBICIR f h p x) :
    (∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw f (fun _ => 0) h))) / 2 ≤
      sequentialPostedPriceRevenue (valueLaw f (fun _ => 0) h) σ (prophetPrice f h hf1) := by
  have h1 := integral_sum_pay_le_optimal hh hfc hfpos hreg hadm
  have h2 := half_integral_sum_optimalPay_le_sequentialPostedPriceRevenue hh hfc hfpos hreg σ
  linarith

/-- **A fixed-order sequential posted-price mechanism with half of the optimal revenue.** Under
independent values with continuous, strictly positive densities `f i` of mass one on `[0, h i]`,
`h i > 0`, and nondecreasing virtual values on the supports (regularity), in every order `σ` there
are nonnegative prices whose sequential posted-price mechanism is admissible, DSIC, individually
rational and normalized, and whose expected actual payments are at least half the expected revenue
of every admissible mechanism. The witness is `prophetPrice f h hf1`, which does not depend on `σ`.
-/
theorem exists_sequentialPostedPrice_half_optimalRevenue (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i))) (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hreg : ∀ i, MonotoneOn (virtualValue (f i) 0 (h i) (hf1 i)) (Icc 0 (h i)))
    (σ : Equiv.Perm (Fin n)) :
    ∃ q : Fin n → ℝ, (∀ i, 0 ≤ q i) ∧
      IsFeasibleBICIR f h (sequentialPostedPrice σ q).alloc (sequentialPostedPrice σ q).pay ∧
      (sequentialPostedPrice σ q).IsDSIC ∧ (sequentialPostedPrice σ q).IsIndividuallyRational ∧
      (sequentialPostedPrice σ q).IsNormalized ∧
      ∀ p x : (Fin n → ℝ) → Fin n → ℝ, IsFeasibleBICIR f h p x →
        (∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw f (fun _ => 0) h))) / 2 ≤
          sequentialPostedPriceRevenue (valueLaw f (fun _ => 0) h) σ q :=
  ⟨prophetPrice f h hf1, prophetPrice_nonneg hh,
    isFeasibleBICIR_sequentialPostedPrice hh hfc hfpos hf1 σ _,
    sequentialPostedPrice_isDSIC (σ := σ) (p := _),
    sequentialPostedPrice_isIndividuallyRational (σ := σ) (p := _),
    sequentialPostedPrice_isNormalized (σ := σ) (p := _) (prophetPrice_nonneg hh),
    fun _ _ hadm => half_integral_sum_pay_le_sequentialPostedPriceRevenue hh hfc hfpos hreg σ hadm⟩

end Prophet

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
