/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import MathlibExt.GameTheory.MechanismDesign.AllocationLottery
public import MathlibExt.GameTheory.MechanismDesign.FiniteSupportMenuRevenue
public import MathlibExt.GameTheory.MechanismDesign.ScalarSellingRevenue
import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Laws
import Mathlib.Tactic.Ring

/-!
# Separate, bundle and unrestricted revenue for an additive buyer

Each item has its own probability law on `ℝ≥0`. Under their product, we relate three
suprema: item pricing (`srev`), grand-bundle pricing (`MenuSizeRevenue.bundleRevenue`)
and unrestricted lottery menus (`MeasurableSellingMechanism.optimalRevenue` applied to
`MenuSizeRevenue.additiveValue`). Prices posted for items or the bundle sell at equality.
A general menu need not be finite and the choice among utility ties is part of the rule.

## References

* [M. Babaioff, N. Immorlica, B. Lucier and S. M. Weinberg, *A Simple and Approximately
  Optimal Mechanism for an Additive Buyer* (§§1.1, 4, 5.1)][babaioff2014additivev3].
-/

@[expose] public noncomputable section

open MeasureTheory Set Convexity
open scoped NNReal ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.AdditiveBuyer

open MenuSizeRevenue (Valuation additiveValue bundleValue bundleRevenue)

variable {ι : Type*}

-- Extend the lottery one coordinate at a time by mixing two overwrites of that coordinate.
private theorem exists_lottery [Finite ι] (a : ι → AllocationProbability) :
    ∃ L : AllocationLottery ι Unit, ∀ i, L.marginal () i = (a i : ℝ) := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ L : AllocationLottery ι Unit,
      ∀ i ∈ s, L.marginal () i = (a i : ℝ) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨.single (fun _ => none), by simp⟩
  | @insert i s hi ih =>
    obtain ⟨L, hL⟩ := ih
    let setItem (b : Option Unit) : AllocationLottery ι Unit :=
      L.map (fun A => Function.update A i b)
    refine ⟨convexCombPair (a i : ℝ) (1 - a i) (a i).2.1 (sub_nonneg.mpr (a i).2.2)
      (by ring) (setItem (some ())) (setItem none), ?_⟩
    intro j hj
    rw [AllocationLottery.marginal_convexCombPair]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp [setItem, AllocationLottery.marginal, StdSimplex.map_map]
    · have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
      have he (b : Option Unit) : (setItem b).marginal () j = (a j : ℝ) := by
        rw [← hL j hj]
        simp [setItem, AllocationLottery.marginal, StdSimplex.map_map, hji]
      rw [he, he]
      ring

variable [Fintype ι]

/-- The allocation probabilities `a` and transfers `t` are realized by a buyer choosing
from a set of priced lotteries over whole bundles. A type `v` values a bundle `S` at
`∑ i ∈ S, v i`. The free empty bundle is available; each type may select any maximizer
of expected additive value minus price.

Source: [M. Babaioff, N. Immorlica, B. Lucier and S. M. Weinberg, *A Simple and Approximately
Optimal Mechanism for an Additive Buyer* (§1.1, footnote 3, Examples Two and Three;
§4)][babaioff2014additivev3]. -/
def IsLotteryMenu (a : Valuation ι → ι → AllocationProbability) (t : Valuation ι → ℝ) : Prop :=
  ∃ (S : Set (AllocationLottery ι Unit × ℝ)) (L : Valuation ι → AllocationLottery ι Unit),
    (.single (fun _ => none), 0) ∈ S ∧
    (∀ v, (L v, t v) ∈ S) ∧
    (∀ v i, (L v).marginal () i = (a v i : ℝ)) ∧
    ∀ v,
      let w := BundleValuation.ofAdditive (fun i => (v i : ℝ)) (fun i => (v i).coe_nonneg)
      ∀ e ∈ S, e.1.expectedValue () w - e.2 ≤ (L v).expectedValue () w - t v

/-- Choosing a utility maximum from a lottery menu with opt-out is equivalent to truthful
reporting and individual rationality, pointwise on all nonnegative value vectors. The
menu characterization is derived here from the single-buyer incentive constraints.

Source: [M. Babaioff, N. Immorlica, B. Lucier and S. M. Weinberg, *A Simple and Approximately
Optimal Mechanism for an Additive Buyer* (§4)][babaioff2014additivev3]. -/
theorem isLotteryMenu_iff (a : Valuation ι → ι → AllocationProbability) (t : Valuation ι → ℝ) :
    IsLotteryMenu a t ↔
      (∀ v r, additiveValue v (a r) - t r ≤ additiveValue v (a v) - t v) ∧
      ∀ v, 0 ≤ additiveValue v (a v) - t v := by
  constructor
  · rintro ⟨S, L, h0, hmem, hm, hbest⟩
    constructor
    · intro v r
      simpa only [AllocationLottery.expectedValue_ofAdditive, hm, additiveValue] using
        hbest v _ (hmem r)
    · intro v
      simpa [AllocationLottery.expectedValue_ofAdditive, hm, additiveValue] using hbest v _ h0
  · rintro ⟨hic, hir⟩
    choose L hL using fun v => exists_lottery (a v)
    refine ⟨insert (.single (fun _ => none), 0) (range fun v => (L v, t v)), L,
      mem_insert _ _, fun v => mem_insert_of_mem _ (mem_range_self v), hL, ?_⟩
    intro v w e he
    dsimp only [w]
    rcases he with rfl | ⟨r, rfl⟩
    · simpa [AllocationLottery.expectedValue_ofAdditive, hL, additiveValue] using hir v
    · simpa only [AllocationLottery.expectedValue_ofAdditive, hL, additiveValue] using hic v r

variable (D : ι → ProbabilityMeasure ℝ≥0)

/-- REV for independent values is the supremum of signed expected prices of unrestricted
lottery menus. Measurability of the selected item probabilities and payment makes the
random allocations and expected payment well-defined. The negative part has finite integral
by `MeasurableSellingMechanism.negativeRevenue_ne_top` at the zero type; the positive part
may have infinite integral. The equality with the direct-mechanism benchmark is derived here.

Source: [M. Babaioff, N. Immorlica, B. Lucier and S. M. Weinberg, *A Simple and Approximately
Optimal Mechanism for an Additive Buyer* (§4)][babaioff2014additivev3]. -/
theorem optimalRevenue_eq_iSup_lotteryMenu :
    let μ := Measure.pi fun i => (D i : Measure ℝ≥0)
    (MeasurableSellingMechanism.optimalRevenue additiveValue μ : EReal) =
      ⨆ (a : Valuation ι → ι → AllocationProbability) (t : Valuation ι → ℝ)
        (_ : Measurable a ∧ Measurable t ∧ IsLotteryMenu a t),
        ((∫⁻ v, ENNReal.ofReal (t v) ∂μ) : EReal) - ((∫⁻ v, ENNReal.ofReal (-t v) ∂μ) : EReal) := by
  intro μ
  rw [MeasurableSellingMechanism.coe_optimalRevenue (value := additiveValue) μ 0
    (by simp [additiveValue])
    (fun v a => Finset.sum_nonneg fun i _ => mul_nonneg (a i).2.1 (v i).coe_nonneg)
    (fun _ => ⟨0, by simp⟩)]
  apply le_antisymm
  · refine iSup_le fun M => le_iSup_of_le M.alloc (le_iSup_of_le M.payment ?_)
    exact le_iSup_of_le ⟨M.measurable_alloc, M.measurable_payment,
      (isLotteryMenu_iff _ _).mpr ⟨M.dsic, M.ir⟩⟩ le_rfl
  · refine iSup_le fun a => iSup_le fun t => iSup_le fun h => ?_
    obtain ⟨hic, hir⟩ := (isLotteryMenu_iff a t).mp h.2.2
    exact le_iSup_of_le ⟨a, t, h.1, h.2.1, hic, hir⟩ le_rfl

/-- SREV adds the single-item posted-price suprema for the independent marginals `D`.
Each item `i` contributes the supremum of `p · Pr[v i ≥ p]` over nonnegative prices `p`.

Source: [M. Babaioff, N. Immorlica, B. Lucier and S. M. Weinberg, *A Simple and Approximately
Optimal Mechanism for an Additive Buyer* (§§4, 5.1)][babaioff2014additivev3]. -/
def srev : ℝ≥0∞ := ∑ i, monopolyRevenue (D i)

/-- SREV equals the supremum over price vectors of the expected sum of payments, with each
item bought at or above its price. No optimizing price vector is assumed to exist.

Source: [M. Babaioff, N. Immorlica, B. Lucier and S. M. Weinberg, *A Simple and Approximately
Optimal Mechanism for an Additive Buyer* (§§4, 5.1)][babaioff2014additivev3]. -/
theorem srev_eq_iSup_postedPrice :
    srev D = ⨆ p : ι → ℝ≥0, ∫⁻ v, ∑ i, ENNReal.ofReal ((postedPrice (p i)).payment (v i))
      ∂Measure.pi (fun i => (D i : Measure ℝ≥0)) := by
  let f (i : ι) (p : ι → ℝ≥0) := postedRevenue (D i) (p i)
  have hf (i : ι) : monopolyRevenue (D i) = ⨆ p, f i p := by
    apply le_antisymm
    · exact iSup_le fun t => le_iSup (f i) (fun _ => t)
    · exact iSup_le fun p => le_iSup (postedRevenue (D i)) (p i)
  unfold srev
  simp_rw [hf]
  rw [ENNReal.finsetSum_iSup (f := f) (by
    intro p q
    refine ⟨fun i => if f i p ≤ f i q then q i else p i, fun i => ?_⟩
    dsimp only [f]
    split
    · exact ⟨by assumption, le_rfl⟩
    · exact ⟨le_rfl, le_of_not_ge (by assumption)⟩)]
  refine iSup_congr fun p => ?_
  rw [lintegral_finsetSum _ (f := fun i (v : Valuation ι) =>
    ENNReal.ofReal ((postedPrice (p i)).payment (v i))) (fun i _ =>
      ((postedPrice (p i)).measurable_payment.comp (measurable_pi_apply i)).ennreal_ofReal)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (postedPrice_positiveRevenue (D i) (p i)).symm.trans
    ((measurePreserving_eval (fun j => (D j : Measure ℝ≥0)) i).lintegral_comp
      (postedPrice (p i)).measurable_payment.ennreal_ofReal).symm

/-- BREV for independent items is the posted-price supremum for the law of their sum,
including the probability of equality at the posted price.

Source: [M. Babaioff, N. Immorlica, B. Lucier and S. M. Weinberg, *A Simple and Approximately
Optimal Mechanism for an Additive Buyer* (§4)][babaioff2014additivev3]. -/
theorem bundleRevenue_eq_monopolyRevenue :
    let μ := Measure.pi fun i => (D i : Measure ℝ≥0)
    bundleRevenue μ = monopolyRevenue (μ.map bundleValue) := by
  intro μ
  have hm : Measurable (bundleValue (ι := ι)) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  unfold bundleRevenue monopolyRevenue
  refine iSup_congr fun p => ?_
  rw [postedRevenue, Measure.map_apply hm measurableSet_Ici]
  rfl

/-- For any item law with weak tail `1 / (1 + p)`, posting `p` earns `p / (1 + p)`.
The supremum is one, strictly above every such revenue (derived here). -/
theorem monopolyRevenue_of_reciprocal_tail (μ : Measure ℝ≥0)
    (h : ∀ p : ℝ≥0, μ (Ici p) = ↑(1 / (1 + p) : ℝ≥0)) :
    monopolyRevenue μ = 1 ∧ ∀ p : ℝ≥0, postedRevenue μ p = ↑(p / (1 + p) : ℝ≥0) ∧
      postedRevenue μ p < 1 := by
  have he (p : ℝ≥0) : postedRevenue μ p = ↑(p / (1 + p) : ℝ≥0) := by
    rw [postedRevenue, h, ← ENNReal.coe_mul, mul_one_div]
  have hl (p : ℝ≥0) : postedRevenue μ p < 1 := by
    rw [he, ENNReal.coe_lt_one_iff, div_lt_one (by positivity)]
    exact lt_add_of_pos_left _ one_pos
  refine ⟨le_antisymm (iSup_le fun p => (hl p).le) ?_, fun p => ⟨he p, hl p⟩⟩
  by_contra! hlt
  obtain ⟨q, hq, hq1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hq' := ENNReal.coe_lt_one_iff.mp hq1
  let p := q / (1 - q)
  have hp : p / (1 + p) = q := by
    rw [div_eq_iff (by positivity), mul_add, mul_one, mul_comm q p]
    have hpq : p * (1 - q) = q := div_mul_cancel₀ _ (tsub_pos_of_lt hq').ne'
    calc p = p * (1 - q + q) := by rw [tsub_add_cancel_of_le hq'.le, mul_one]
      _ = q + p * q := by rw [mul_add, hpq]
  have hle : postedRevenue μ p ≤ monopolyRevenue μ := le_iSup (postedRevenue μ) p
  rw [he, hp] at hle
  exact hq.not_ge hle

/-- A probability distribution with the reciprocal weak tail at every nonnegative price,
including zero. Derived here by transporting `SequentialAnonymousGap.equalRevenueLaw`. -/
theorem exists_reciprocal_tail :
    ∃ μ : ProbabilityMeasure ℝ≥0, ∀ p : ℝ≥0, (μ : Measure ℝ≥0) (Ici p) = ↑(1 / (1 + p) : ℝ≥0) := by
  let ν := SequentialAnonymousGap.equalRevenueLaw
  have hm : Measurable Real.toNNReal := by fun_prop
  let μ := ν.map Real.toNNReal
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
    (inferInstanceAs (IsProbabilityMeasure SequentialAnonymousGap.equalRevenueLaw))
  refine ⟨⟨μ, inferInstance⟩, fun p => ?_⟩
  change μ (Ici p) = _
  rcases eq_or_ne p 0 with rfl | hp
  · simp [show Ici (0 : ℝ≥0) = univ by ext; simp]
  have hp' := pos_of_ne_zero hp
  have hpre : Real.toNNReal ⁻¹' Ici p = Ici (p : ℝ) := by
    ext x
    exact Real.le_toNNReal_iff_coe_le' hp'
  have htail : ν.real (Ici (p : ℝ)) = 1 / (1 + (p : ℝ)) :=
    SequentialAnonymousGap.acceptProb_equalRevenueLaw (NNReal.coe_pos.mpr hp')
  rw [show μ = ν.map Real.toNNReal from rfl, Measure.map_apply hm measurableSet_Ici, hpre,
    ← ENNReal.ofReal_toReal (measure_ne_top ν _), ← measureReal_def, htail]
  simpa only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_one] using
    (ENNReal.ofReal_coe_nnreal (p := 1 / (1 + p)))

end MathlibExt.GameTheory.MechanismDesign.AdditiveBuyer
