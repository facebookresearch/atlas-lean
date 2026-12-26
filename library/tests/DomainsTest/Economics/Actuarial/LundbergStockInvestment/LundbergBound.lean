/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Actuarial.AdjustmentCoefficient
import Domains.Economics.Actuarial.LundbergStockInvestment.LundbergBound
import MathlibExt.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Exponential

/-!
# Tests for the Lundberg bound with investment in a stock

With exponential claims of mean `1`, intensity `1`, premium rate `1` and `a = b = 1`, the root is
`rHat = 1 / 2`. In general the optimal ruin probability tends to `0` as the initial reserve
grows, and `rHat` exceeds the adjustment coefficient of `Actuarial.exists_adjustmentCoefficient`,
so for nonnegative reserves the bound improves on Lundberg's bound without investment.
-/

open MeasureTheory ProbabilityTheory Filter Topology Actuarial.LundbergStockInvestment
open WantedExt.Economics.LundbergStockInvestmentWanted
open scoped ENNReal NNReal

/-- Exponential claims of mean `1` with `λ = 1`, `c = 1` and `a = b = 1`: here
`h(r) = 1 / (1 - r) - 1` for `r < 1`, which tends to `∞` as `r ↑ 1`, so `rInfinity = 1`; and
`h(1 / 2) = 1 = 1 / 2 + 1 / 2` identifies `rHat = 1 / 2`. The bound is `Ψ*(x) ≤ exp (-x / 2)`,
although `c = λ E[X 0] = 1` leaves no safety loading. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ)
    (hN : IsPoissonProcess N 1 P)
    (hNright : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s ↦ N s ω) (Set.Ici t) t)
    (hXmeas : ∀ i, Measurable (X i)) (hX0 : HasLaw (X 0) (expMeasure 1) P)
    (hXind : iIndepFun X P) (hXlaw : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hNX : IndepFun (fun ω t ↦ N t ω) (fun ω i ↦ X i ω) P) (hW : IsBrownianReal W P)
    (hWR : IndepFun (fun ω t ↦ W t ω) (fun ω t ↦ reserve N X 1 0 t ω) P)
    (hPair : ∀ t, StronglyMeasurable (fun ω ↦ (reserve N X 1 0 t ω, W t ω))) (x : ℝ) :
    optimalRuinProbability P (Filtration.natural (fun t ω ↦ (reserve N X 1 0 t ω, W t ω)) hPair)
      N X W 1 1 1 x ≤ ENNReal.ofReal (Real.exp (-(1 / 2) * x)) := by
  have hmgf : ∀ r : ℝ, r < 1 → mgf (X 0) P r = (1 - r)⁻¹ := by
    intro r hr
    rw [← mgf_id_map hX0.aemeasurable, hX0.map_eq, expMeasure,
      mgf_gammaMeasure_of_lt one_pos one_pos hr, Real.rpow_one, one_div]
  have hcoe : ∀ r : ℝ, (r : EReal) < 1 ↔ r < 1 := fun r ↦ by
    rw [← EReal.coe_one, EReal.coe_lt_coe_iff]
  have hExp : ∀ r : ℝ, (r : EReal) < 1 → Integrable (fun ω ↦ Real.exp (r * X 0 ω)) P := by
    intro r hr
    have hint : Integrable (fun y : ℝ ↦ Real.exp (r * y)) (P.map (X 0)) := by
      rw [hX0.map_eq, expMeasure]
      exact integrable_exp_mul_gammaMeasure one_pos one_pos ((hcoe r).1 hr)
    exact (integrable_map_measure (by fun_prop) hX0.aemeasurable).1 hint
  have hfilter : comap (fun r : ℝ ↦ (r : EReal)) (𝓝[<] 1) = 𝓝[<] (1 : ℝ) := by
    have hpre : (fun r : ℝ ↦ (r : EReal)) ⁻¹' Set.Iio 1 = Set.Iio 1 := by
      ext r
      exact hcoe r
    have h := EReal.isOpenEmbedding_coe.map_nhdsWithin_preimage_eq (Set.Iio 1) (1 : ℝ)
    rw [hpre, EReal.coe_one] at h
    rw [← h, comap_map EReal.isOpenEmbedding_coe.injective]
  have hBlowup : Tendsto (fun r : ℝ ↦ mgf (X 0) P r - 1)
      (comap (fun r : ℝ ↦ (r : EReal)) (𝓝[<] 1)) atTop := by
    rw [hfilter]
    have h0 : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 1) (𝓝 (1 - 1)) :=
          tendsto_const_nhds.sub tendsto_id
        rw [sub_self] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r (hr : r < 1)
        exact sub_pos.2 hr
    refine (tendsto_atTop_add_const_right _ (-1) (tendsto_inv_nhdsGT_zero.comp h0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : r < 1)
    rw [Function.comp_apply, hmgf r hr]
    ring
  have hXpos : ∀ᵐ ω ∂P, 0 < X 0 ω := by
    have h0 : expMeasure 1 {0} = 0 :=
      withDensity_absolutelyContinuous _ _ Real.volume_singleton
    have hlaw : ∀ᵐ y ∂P.map (X 0), 0 < y := by
      rw [hX0.map_eq]
      filter_upwards [ae_nonneg_gammaMeasure 1 1, measure_eq_zero_iff_ae_notMem.1 h0]
        with y hy hy0
      exact lt_of_le_of_ne hy (Ne.symm hy0)
    exact ae_of_ae_map hX0.aemeasurable hlaw
  obtain ⟨rHat, -, huniq, hbound, -⟩ := lundberg_stock_investment' P N X W 1 1 1 1 1 one_pos
    one_ne_zero one_ne_zero hN hNright hXmeas hXpos hXind hXlaw hNX hW hWR hPair
    zero_lt_one hExp hBlowup
  have hhalf : (1 / 2 : ℝ) = rHat := by
    refine huniq (1 / 2) (by norm_num) ((hcoe _).2 (by norm_num)) ?_
    beta_reduce
    rw [hmgf _ (by norm_num)]
    norm_num
  rw [hhalf]
  exact hbound x

/-- Under the hypotheses of `lundberg_stock_investment'`, the optimal ruin probability tends to
`0` as the initial reserve grows. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ)
    (rate : ℝ≥0) (c a b : ℝ) (rInfinity : EReal)
    (hRate : 0 < rate) (ha : a ≠ 0) (hb : b ≠ 0) (hN : IsPoissonProcess N rate P)
    (hNright : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s ↦ N s ω) (Set.Ici t) t)
    (hXmeas : ∀ i, Measurable (X i)) (hXpos : ∀ᵐ ω ∂P, 0 < X 0 ω)
    (hXind : iIndepFun X P) (hXlaw : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hNX : IndepFun (fun ω t ↦ N t ω) (fun ω i ↦ X i ω) P) (hW : IsBrownianReal W P)
    (hWR : IndepFun (fun ω t ↦ W t ω) (fun ω t ↦ reserve N X c 0 t ω) P)
    (hPair : ∀ t, StronglyMeasurable (fun ω ↦ (reserve N X c 0 t ω, W t ω)))
    (hEndpoint : (0 : EReal) < rInfinity)
    (hExp : ∀ r : ℝ, (r : EReal) < rInfinity → Integrable (fun ω ↦ Real.exp (r * X 0 ω)) P)
    (hBlowup : Tendsto (fun r : ℝ ↦ mgf (X 0) P r - 1)
      (comap (fun r : ℝ ↦ (r : EReal)) (𝓝[<] rInfinity)) atTop) :
    Tendsto (fun x : ℝ ↦ optimalRuinProbability P
      (Filtration.natural (fun t ω ↦ (reserve N X c 0 t ω, W t ω)) hPair) N X W c a b x)
      atTop (𝓝 0) := by
  obtain ⟨rHat, ⟨hpos, -, -⟩, -, hbound, -⟩ := lundberg_stock_investment' P N X W rate c a b
    rInfinity hRate ha hb hN hNright hXmeas hXpos hXind hXlaw hNX hW hWR hPair hEndpoint hExp
    hBlowup
  have hexp : Tendsto (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-rHat * x))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hpos)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp (fun _ ↦ zero_le)
    hbound

/-- With a positive safety loading, `Actuarial.exists_adjustmentCoefficient` gives Lundberg's
adjustment coefficient `R ∈ (0, r₀)` of the reserve without investment. It is smaller than
`rHat`, so for `x ≥ 0` the bound `exp (-rHat x)` on `Ψ*(x)` improves on `exp (-R x)`. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ)
    (rate : ℝ≥0) (c a b : ℝ) (rInfinity : EReal)
    (hRate : 0 < rate) (ha : a ≠ 0) (hb : b ≠ 0) (hN : IsPoissonProcess N rate P)
    (hNright : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s ↦ N s ω) (Set.Ici t) t)
    (hXmeas : ∀ i, Measurable (X i)) (hXpos : ∀ᵐ ω ∂P, 0 < X 0 ω)
    (hXind : iIndepFun X P) (hXlaw : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hNX : IndepFun (fun ω t ↦ N t ω) (fun ω i ↦ X i ω) P) (hW : IsBrownianReal W P)
    (hWR : IndepFun (fun ω t ↦ W t ω) (fun ω t ↦ reserve N X c 0 t ω) P)
    (hPair : ∀ t, StronglyMeasurable (fun ω ↦ (reserve N X c 0 t ω, W t ω)))
    (hEndpoint : (0 : EReal) < rInfinity)
    (hExp : ∀ r : ℝ, (r : EReal) < rInfinity → Integrable (fun ω ↦ Real.exp (r * X 0 ω)) P)
    (hBlowup : Tendsto (fun r : ℝ ↦ mgf (X 0) P r - 1)
      (comap (fun r : ℝ ↦ (r : EReal)) (𝓝[<] rInfinity)) atTop)
    (hprofit : (rate : ℝ) * (∫ ω, X 0 ω ∂P) < c) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀R : (r₀ : EReal) < rInfinity)
    (hcross : 0 < Actuarial.adjustmentGap (X 0) P rate c r₀) :
    ∃ R ∈ Set.Ioo 0 r₀, Actuarial.adjustmentGap (X 0) P rate c R = 0 ∧
      ∃ rHat : ℝ, R < rHat ∧ ∀ x : ℝ, 0 ≤ x →
        optimalRuinProbability P
            (Filtration.natural (fun t ω ↦ (reserve N X c 0 t ω, W t ω)) hPair) N X W c a b x ≤
          ENNReal.ofReal (Real.exp (-rHat * x)) ∧
        ENNReal.ofReal (Real.exp (-rHat * x)) ≤ ENNReal.ofReal (Real.exp (-R * x)) := by
  have hp : 0 < P {ω | 0 < X 0 ω} := by
    rw [(prob_compl_eq_zero_iff (measurableSet_lt measurable_const (hXmeas 0))).1
      (ae_iff.1 hXpos)]
    exact one_pos
  obtain ⟨R, ⟨hR0, hRr₀⟩, hRgap, -⟩ := Actuarial.exists_adjustmentCoefficient
    (hXpos.mono fun _ h ↦ h.le) hp (by exact_mod_cast hRate) hprofit hr₀ (hExp r₀ hr₀R) hcross
  obtain ⟨rHat, -, -, hbound, hcomp⟩ := lundberg_stock_investment' P N X W rate c a b rInfinity
    hRate ha hb hN hNright hXmeas hXpos hXind hXlaw hNX hW hWR hPair hEndpoint hExp hBlowup
  have hRR : (R : EReal) < rInfinity := (EReal.coe_lt_coe_iff.2 hRr₀).trans hr₀R
  have hlt : R < rHat := by
    refine hcomp R hR0 (hExp R hRR) ?_
    simp only [Actuarial.adjustmentGap] at hRgap
    beta_reduce
    linarith
  refine ⟨R, ⟨hR0, hRr₀⟩, hRgap, rHat, hlt, fun x hx ↦ ⟨hbound x, ?_⟩⟩
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
