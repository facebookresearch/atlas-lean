/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.MertonTransactionCosts

/-!
# Tests for the Merton problem with proportional transaction costs

* A buy-and-hold strategy with constant holdings, no trades and no consumption is admissible in
  every market `M` for its bid and ask prices when it starts from the endowment `(η_B, η_S)`.
* For a price that jumps from `1` to `2` at time `1`, used as both bid and ask price, the strategy
  that holds `b` bonds and one share and sells the share just after time `1`, adding `2` bonds (the
  price at time `1`), is self-financing without consumption under every measure.
* In every market, the expected utility of the zero consumption rate is `⊥` and that of the
  constant consumption rate `1` is `0`.
* For holdings `φ⁰ = 3` and `φ¹ = -1` and the prices `S̲ = 1`, `S = 3/2`, `S̄ = 2`, the liquidation
  value is `1`, at most the frictionless value `3/2`.
-/

open MeasureTheory ProbabilityTheory Function Filter Topology
open Domains.Economics.Finance.TransactionCosts
open scoped NNReal ENNReal

namespace DomainsTest.TransactionCosts

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The Lebesgue–Stieltjes measure of a constant path is zero. -/
private theorem pathMeasure_const (b : ℝ) :
    pathMeasure (monotone_const : Monotone fun _ : ℝ≥0 ↦ b) = 0 := by
  rw [pathMeasure_def]
  have h : (monotone_const.comp Real.toNNReal_monotone :
      Monotone ((fun _ : ℝ≥0 ↦ b) ∘ Real.toNNReal)).stieltjesFunction =
      StieltjesFunction.const ℝ b := by
    ext x
    rw [Monotone.stieltjesFunction_eq, StieltjesFunction.const_apply]
    exact rightLim_eq_of_tendsto tendsto_const_nhds
  rw [h, StieltjesFunction.measure_const]

/-- The buy-and-hold strategy with `b` bonds and `s` shares at all times, which never trades. -/
private noncomputable def buyAndHold (F : Filtration ℝ≥0 mΩ) (b s : ℝ) : TradingStrategy F where
  bond _ _ := b
  stock _ _ := s
  buy _ _ := s
  sell _ _ := 0
  isStronglyPredictable_bond := stronglyMeasurable_const
  isStronglyPredictable_stock := stronglyMeasurable_const
  locallyBoundedVariationOn_bond _ := monotoneOn_const.locallyBoundedVariationOn
  monotone_buy _ := monotone_const
  monotone_sell _ := monotone_const
  stock_eq _ _ := (sub_zero s).symm
  isLeftContinuous_buy _ := continuous_const.isLeftContinuous
  isLeftContinuous_sell _ := continuous_const.isLeftContinuous
  mutuallySingular _ := by
    rw [pathMeasure_const]
    exact Measure.MutuallySingular.zero_left

/-- The zero process is a consumption rate. -/
private theorem isConsumptionRate_zero (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    IsConsumptionRate F P 0 :=
  (isConsumptionRate_iff _ _ _).2
    ⟨fun _ _ ↦ le_rfl, isProgressive_const F 0, fun _ ↦ ae_of_all _ fun _ ↦ by simp⟩

/-- The buy-and-hold strategy without consumption is self-financing for any bid and ask prices. -/
private theorem isSelfFinancing_buyAndHold (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) (b s : ℝ)
    (bid ask : ℝ≥0 → Ω → ℝ) : IsSelfFinancing P bid ask (buyAndHold F b s) 0 := by
  refine (isSelfFinancing_iff _ _ _ _ _).2 ⟨isConsumptionRate_zero F P, ae_of_all _ fun ω t ↦ ?_⟩
  have hbuy : pathMeasure ((buyAndHold F b s).monotone_buy ω) = 0 := pathMeasure_const s
  have hsell : pathMeasure ((buyAndHold F b s).monotone_sell ω) = 0 := pathMeasure_const 0
  rw [hbuy, hsell]
  refine ⟨by simp [IntegrableOn], by simp [IntegrableOn], ?_⟩
  simp [buyAndHold]

/-- In every market, buy-and-hold from the endowment with no consumption is admissible for the bid
and ask prices. -/
private theorem isAdmissible_buyAndHold (M : Market Ω) :
    IsAdmissible M M.bid M.ask (buyAndHold M.F M.ηB M.ηS) 0 := by
  refine (isAdmissible_iff _ _ _ _ _).2 ⟨isSelfFinancing_buyAndHold _ _ _ _ _ _,
    ae_of_all _ fun ω ↦ ⟨rfl, rfl, fun t ↦ ?_⟩⟩
  rw [liquidationValue_def]
  have h := M.bid_pos t ω
  simp only [buyAndHold, negPart_eq_zero.2 M.ηS_nonneg, posPart_eq_self.2 M.ηS_nonneg, zero_mul,
    sub_zero]
  exact add_nonneg M.ηB_nonneg (mul_nonneg M.ηS_nonneg h.le)

/-- The path that is `0` up to time `1` and `1` after time `1`. -/
private noncomputable def stepAfterOne (t : ℝ≥0) : ℝ := if 1 < t then 1 else 0

/-- `stepAfterOne` is nondecreasing. -/
private theorem monotone_stepAfterOne : Monotone stepAfterOne := by
  intro s t hst
  simp only [stepAfterOne]
  split_ifs with hs ht
  · exact le_rfl
  · exact absurd (hs.trans_le hst) ht
  · norm_num
  · exact le_rfl

/-- `stepAfterOne` is left-continuous. -/
private theorem isLeftContinuous_stepAfterOne : IsLeftContinuous stepAfterOne := by
  intro a
  by_cases ha : 1 < a
  · refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT ha] with y hy
      simp [stepAfterOne, hy.1]
    · simp [stepAfterOne, ha]
  · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y (hy : y < a)
      simp [stepAfterOne, not_lt.2 (hy.le.trans (not_lt.1 ha))]
    · simp [stepAfterOne, ha]

/-- The right limits of `stepAfterOne`, extended to `ℝ` by its value at `0`: `0` before `1` and
`1` from `1` on. -/
private theorem rightLim_stepAfterOne (x : ℝ) :
    rightLim (stepAfterOne ∘ Real.toNNReal) x = if 1 ≤ x then 1 else 0 := by
  split_ifs with hx
  · refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
    have h : (1 : ℝ≥0) < y.toNNReal := Real.one_lt_toNNReal.2 (hx.trans_lt hy)
    simp [stepAfterOne, h]
  · refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (not_le.1 hx)] with y hy
    have h : ¬ (1 : ℝ≥0) < y.toNNReal := not_lt.2 (Real.toNNReal_le_one.2 hy.2.le)
    simp [stepAfterOne, h]

/-- The Lebesgue–Stieltjes measure of `stepAfterOne` is the unit mass at `1`. -/
private theorem pathMeasure_stepAfterOne :
    pathMeasure monotone_stepAfterOne = Measure.dirac (1 : ℝ) := by
  rw [pathMeasure_def]
  refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
  rw [StieltjesFunction.measure_Ioc, Monotone.stieltjesFunction_eq, Monotone.stieltjesFunction_eq,
    rightLim_stepAfterOne, rightLim_stepAfterOne, Measure.dirac_apply' _ measurableSet_Ioc]
  by_cases ha : 1 ≤ a
  · have hb : 1 ≤ b := ha.trans hab.le
    have hn : (1 : ℝ) ∉ Set.Ioc a b := fun h ↦ absurd h.1 (not_lt.2 ha)
    simp [ha, hb, hn]
  · by_cases hb : 1 ≤ b
    · have hm : (1 : ℝ) ∈ Set.Ioc a b := ⟨not_le.1 ha, hb⟩
      simp [ha, hb, hm]
    · have hn : (1 : ℝ) ∉ Set.Ioc a b := fun h ↦ hb h.2
      simp [ha, hb, hn]

/-- A process that is `a` up to time `1` and `b` after time `1` is predictable. -/
private theorem isStronglyPredictable_stepAfterOne (F : Filtration ℝ≥0 mΩ) (a b : ℝ) :
    IsStronglyPredictable F (fun t (_ : Ω) ↦ if 1 < t then b else a) := by
  have hS : MeasurableSet[F.predictable] {p : ℝ≥0 × Ω | 1 < p.1} := by
    have h := measurableSet_predictable_Ioi_prod (𝓕 := F) (i := (1 : ℝ≥0))
      (s := (Set.univ : Set Ω)) MeasurableSet.univ
    have e : {p : ℝ≥0 × Ω | 1 < p.1} = Set.Ioi (1 : ℝ≥0) ×ˢ (Set.univ : Set Ω) := by
      ext p
      simp
    rw [e]
    exact h
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact (Measurable.ite hS measurable_const measurable_const).stronglyMeasurable

/-- Holding `b` bonds and one share, selling the share just after time `1` and receiving `2` bonds,
the price at time `1` of `jumpPrice`. -/
private noncomputable def sellAfterOne (F : Filtration ℝ≥0 mΩ) (b : ℝ) : TradingStrategy F where
  bond t _ := if 1 < t then b + 2 else b
  stock t _ := if 1 < t then 0 else 1
  buy _ _ := 1
  sell t _ := stepAfterOne t
  isStronglyPredictable_bond := isStronglyPredictable_stepAfterOne F b (b + 2)
  isStronglyPredictable_stock := isStronglyPredictable_stepAfterOne F 1 0
  locallyBoundedVariationOn_bond _ := by
    refine MonotoneOn.locallyBoundedVariationOn fun x _ y _ hxy ↦ ?_
    split_ifs with hx hy
    · exact le_rfl
    · exact absurd (hx.trans_le hxy) hy
    · linarith
    · exact le_rfl
  monotone_buy _ := monotone_const
  monotone_sell _ := monotone_stepAfterOne
  stock_eq t _ := by
    simp only [stepAfterOne]
    split_ifs <;> norm_num
  isLeftContinuous_buy _ := continuous_const.isLeftContinuous
  isLeftContinuous_sell _ := isLeftContinuous_stepAfterOne
  mutuallySingular _ := by
    rw [pathMeasure_const]
    exact Measure.MutuallySingular.zero_left

/-- The price `1` before time `1` and `2` from time `1` on, which jumps at time `1`. -/
private noncomputable def jumpPrice : ℝ≥0 → Ω → ℝ := fun t _ ↦ if 1 ≤ t then 2 else 1

-- With bid = ask = `jumpPrice`, the sale just after time `1` is charged the price `2` at time `1`:
-- `sellAfterOne` is self-financing without consumption.
example (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) (b : ℝ) :
    IsSelfFinancing P jumpPrice jumpPrice (sellAfterOne F b) 0 := by
  refine (isSelfFinancing_iff _ _ _ _ _).2 ⟨isConsumptionRate_zero F P, ae_of_all _ fun ω t ↦ ?_⟩
  have hsell : pathMeasure ((sellAfterOne F b).monotone_sell ω) = Measure.dirac (1 : ℝ) :=
    pathMeasure_stepAfterOne
  have hbuy : pathMeasure ((sellAfterOne F b).monotone_buy ω) = 0 := pathMeasure_const 1
  have hmem : (1 : ℝ) ∈ Set.Ico 0 (t : ℝ) ↔ 1 < t := by
    simp [Set.mem_Ico]
  classical
  rw [hsell, hbuy]
  refine ⟨?_, by simp [IntegrableOn], ?_⟩
  · rw [IntegrableOn, restrict_dirac' measurableSet_Ico]
    split_ifs
    · exact integrable_dirac (by simp)
    · exact integrable_zero_measure
  · rw [restrict_dirac' measurableSet_Ico]
    by_cases ht : 1 < t
    · simp [sellAfterOne, jumpPrice, ht, hmem.2 ht]
    · simp [sellAfterOne, jumpPrice, ht]

-- In every market, the zero consumption rate has expected utility `⊥`.
example (M : Market Ω) : expectedUtility M (fun _ _ ↦ 0) = ⊥ := by
  have := M.isProbabilityMeasure
  have hpath : pathUtility M.δ (fun _ ↦ 0) = ⊥ := by
    rw [pathUtility_def]
    simp
  rw [expectedUtility_def, hpath]
  simp

-- In every market, the constant consumption rate `1` has expected utility `0`.
example (M : Market Ω) : expectedUtility M (fun _ _ ↦ 1) = 0 := by
  have hpath : pathUtility M.δ (fun _ ↦ 1) = 0 := by
    rw [pathUtility_def]
    simp
  rw [expectedUtility_def, hpath]
  simp

-- Holdings `3` and `-1`, bid `1`, ask `2`: the liquidation value is `1`, below `3 + (-1) * 3/2`.
example (F : Filtration ℝ≥0 mΩ) (t : ℝ≥0) (ω : Ω) :
    liquidationValue (fun _ _ ↦ 1) (fun _ _ ↦ 2) (buyAndHold F 3 (-1)) t ω = 1 ∧
      liquidationValue (fun _ _ ↦ 1) (fun _ _ ↦ 2) (buyAndHold F 3 (-1)) t ω ≤
        (buyAndHold F 3 (-1)).bond t ω + (buyAndHold F 3 (-1)).stock t ω * (3 / 2) := by
  refine ⟨?_, liquidationValue_le (S := fun _ _ ↦ 3 / 2) _ (by norm_num) (by norm_num)⟩
  rw [liquidationValue_def]
  simp [buyAndHold]
  norm_num

end DomainsTest.TransactionCosts
