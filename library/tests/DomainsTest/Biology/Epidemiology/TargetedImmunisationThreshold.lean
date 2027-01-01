/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.TargetedImmunisationThreshold
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.InfinitePi

/-!
# Tests for the targeted immunisation thresholds

`DomainsTest.Biology.Epidemiology.TargetedImmunisationThreshold.exists_model` builds a
probability space that satisfies the independence and law hypotheses for any offspring law, and
`DomainsTest.Biology.Epidemiology.TargetedImmunisationThreshold.powLaw` is an offspring law with
the exact tail `P(X ≥ k) = k ^ (-α)` for `α > 0` and `k ≥ 1`. The tests apply the theorem to these laws at one tail
exponent of each regime, `τ = 9/4, 5/2, 3, 4`, with explicit thresholds on both sides of the
critical scale, and for truncation as well as immunisation.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.Epidemiology.TargetedImmunisationThresholdWanted

namespace DomainsTest.Biology.Epidemiology.TargetedImmunisationThreshold

/-- The index of the independent offspring counts and clocks. -/
abbrev Idx := List ℕ ⊕ (EdgeIdx × ℕ) ⊕ (List ℕ × ℕ)

/-- The laws of the coordinates: offspring counts and rate-one exponential times. -/
noncomputable def coordLaw (ν : Measure ℕ) : Idx → Measure ℝ
  | .inl _ => ν.map fun k : ℕ => (k : ℝ)
  | .inr _ => expMeasure 1

instance instProbCoordLaw (ν : Measure ℕ) [IsProbabilityMeasure ν] (i : Idx) :
    IsProbabilityMeasure (coordLaw ν i) := by
  cases i with
  | inl v => exact (Measure.isProbabilityMeasure_map_iff measurable_from_nat.aemeasurable).2 ‹_›
  | inr j => exact isProbabilityMeasure_expMeasure one_pos

/-- The hypotheses of the theorem on the probability space. -/
structure IsModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ν : Measure ℕ)
    (ξ : List ℕ → Ω → ℕ) (arrT : EdgeIdx → ℕ → Ω → ℝ) (recT : List ℕ → ℕ → Ω → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  offspring : ∀ v : List ℕ, HasLaw (ξ v) ν P
  arrow : ∀ (e : EdgeIdx) (n : ℕ), HasLaw (arrT e n) (expMeasure 1) P
  recovery : ∀ (v : List ℕ) (n : ℕ), HasLaw (recT v n) (expMeasure 1) P
  indep : iIndepFun (β := fun _ : List ℕ ⊕ (EdgeIdx × ℕ) ⊕ (List ℕ × ℕ) => ℝ)
    (fun j ω => match j with
      | .inl v => (ξ v ω : ℝ)
      | .inr (.inl (e, n)) => arrT e n ω
      | .inr (.inr (v, n)) => recT v n ω) P

/-- Every offspring law has a model, on a product space. -/
theorem exists_model (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ∃ (P : Measure (Idx → ℝ)) (ξ : List ℕ → (Idx → ℝ) → ℕ)
      (arrT : EdgeIdx → ℕ → (Idx → ℝ) → ℝ) (recT : List ℕ → ℕ → (Idx → ℝ) → ℝ),
      IsModel P ν ξ arrT recT := by
  refine ⟨Measure.infinitePi (coordLaw ν), fun v ω => ⌊ω (.inl v)⌋₊,
    fun e n ω => ω (.inr (.inl (e, n))), fun v n ω => ω (.inr (.inr (v, n))),
    inferInstance, fun v => ⟨?_, ?_⟩, fun e n => ⟨(measurable_pi_apply _).aemeasurable, ?_⟩,
    fun v n => ⟨(measurable_pi_apply _).aemeasurable, ?_⟩, ?_⟩
  · exact (Nat.measurable_floor.comp (measurable_pi_apply _)).aemeasurable
  · refine (Measure.map_map (μ := Measure.infinitePi (coordLaw ν)) (g := fun x : ℝ => ⌊x⌋₊)
      (f := fun ω : Idx → ℝ => ω (.inl v)) Nat.measurable_floor
      (measurable_pi_apply _)).symm.trans ?_
    rw [Measure.infinitePi_map_eval]
    refine (Measure.map_map (μ := ν) (g := fun x : ℝ => ⌊x⌋₊) (f := fun k : ℕ => (k : ℝ))
      Nat.measurable_floor measurable_from_nat).trans ?_
    have h2 : (fun x : ℝ => ⌊x⌋₊) ∘ (fun k : ℕ => (k : ℝ)) = id := by
      funext k
      simp
    rw [h2, Measure.map_id]
  · exact Measure.infinitePi_map_eval (coordLaw ν) (.inr (.inl (e, n)))
  · exact Measure.infinitePi_map_eval (coordLaw ν) (.inr (.inr (v, n)))
  · have h1 := iIndepFun_infinitePi (P := coordLaw ν) (𝓧 := fun _ => ℝ)
      (X := fun i x => match i with
        | .inl _ => ((⌊x⌋₊ : ℕ) : ℝ)
        | .inr _ => x) (by
          intro i
          cases i with
          | inl v => exact measurable_from_nat.comp Nat.measurable_floor
          | inr j => exact measurable_id)
    refine h1.congr fun i => ?_
    rcases i with v | ⟨e, n⟩ | ⟨v, n⟩ <;> rfl

/-- The offspring law with tail `k ^ (-α)` for `α > 0` and `k ≥ 1`, the integer part of a Pareto
variable. -/
noncomputable def powLaw (α : ℝ) : Measure ℕ :=
  (expMeasure α).map fun x => ⌊Real.exp x⌋₊

lemma measurable_floor_exp : Measurable fun x : ℝ => ⌊Real.exp x⌋₊ :=
  Nat.measurable_floor.comp Real.measurable_exp

lemma prob_powLaw {α : ℝ} (hα : 0 < α) : IsProbabilityMeasure (powLaw α) :=
  (Measure.isProbabilityMeasure_map_iff measurable_floor_exp.aemeasurable).2
    (isProbabilityMeasure_expMeasure hα)

/-- The tail of the power law. -/
theorem powLaw_real_Ici {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    (powLaw α).real (Set.Ici k) = (k : ℝ) ^ (-α) := by
  have := isProbabilityMeasure_expMeasure hα
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpre : (fun x : ℝ => ⌊Real.exp x⌋₊) ⁻¹' Set.Ici k = (Set.Iio (Real.log k))ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_compl_iff, Set.mem_Iio, not_lt]
    rw [Nat.le_floor_iff (Real.exp_pos x).le, Real.log_le_iff_le_exp hk0]
  have hatom : expMeasure α {Real.log k} = 0 :=
    withDensity_absolutelyContinuous _ _ (measure_singleton _)
  have hIio : (expMeasure α).real (Set.Iio (Real.log k)) =
      (expMeasure α).real (Set.Iic (Real.log k)) := by
    rw [← Set.Iio_union_right]
    refine congrArg ENNReal.toReal (le_antisymm (measure_mono Set.subset_union_left) ?_)
    exact (measure_union_le _ _).trans (by rw [hatom, add_zero])
  rw [powLaw, map_measureReal_apply measurable_floor_exp MeasurableSet.of_discrete, hpre,
    probReal_compl_eq_one_sub measurableSet_Iio, hIio, ← cdf_eq_real, cdf_expMeasure_eq hα,
    ite_eq_left (Real.log_nonneg hk1), Real.rpow_def_of_pos hk0]
  rw [sub_sub_cancel]
  congr 1
  ring

/-- The power law is supercritical. -/
theorem one_lt_mean_powLaw {α : ℝ} (hα : 0 < α) :
    1 < MathlibExt.Probability.GaltonWatson.mean (powLaw α) := by
  have := prob_powLaw hα
  have h1 : powLaw α (Set.Ici 1) = 1 := by
    rw [← ENNReal.toReal_eq_one_iff]
    simpa [measureReal_def] using powLaw_real_Ici hα le_rfl
  have h2 : powLaw α (Set.Ici 2) ≠ 0 := by
    intro h
    have h3 := powLaw_real_Ici hα (k := 2) (by norm_num)
    rw [measureReal_def, h, ENNReal.toReal_zero] at h3
    exact absurd h3 (ne_of_lt (by positivity))
  calc (1 : ENNReal) < 1 + powLaw α (Set.Ici 2) := ENNReal.lt_add_right ENNReal.one_ne_top h2
    _ = ∫⁻ k, ((Set.Ici 1).indicator 1 k + (Set.Ici 2).indicator 1 k) ∂(powLaw α) := by
        rw [lintegral_add_left measurable_from_nat,
          lintegral_indicator_one MeasurableSet.of_discrete,
          lintegral_indicator_one MeasurableSet.of_discrete, h1]
    _ ≤ _ := by
        refine lintegral_mono fun k => ?_
        rcases k with _ | _ | k
        · simp
        · simp
        · simp only [Set.mem_Ici, Nat.le_add_left, Set.indicator_of_mem, Pi.one_apply]
          rw [one_add_one_eq_two]
          exact_mod_cast Nat.le_add_left 2 k

/-- The tail hypothesis of the theorem, with constant one. -/
theorem tendsto_powLaw {τ : ℝ} (hτ : 2 < τ) :
    Tendsto (fun k : ℕ => (powLaw (τ - 2)).real (Set.Ici k) / (1 * (k : ℝ) ^ (2 - τ)))
      atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [powLaw_real_Ici (by linarith) hk, one_mul, neg_sub, div_self (by positivity)]

lemma tendsto_scale {ρ p : ℝ} (hρ : 0 < ρ) (hp : 0 < p) :
    Tendsto (fun lam : ℝ => ρ * lam ^ (-p)) (𝓝[>] 0) atTop :=
  (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hp)).const_mul_atTop hρ

lemma tendsto_log_inv : Tendsto (fun lam : ℝ => Real.log (1 / lam)) (𝓝[>] 0) atTop := by
  simp only [one_div, Real.log_inv]
  exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

/-- At `τ = 9/4` the critical constant is `3 ^ (4/3)`, which is between `4` and `5`. -/
theorem rhoCrit_nine_quarters : 4 < rhoCrit (9 / 4) 1 ∧ rhoCrit (9 / 4) 1 < 5 := by
  have h : rhoCrit (9 / 4) 1 = 3 ^ (4 / 3 : ℝ) := by
    unfold rhoCrit
    norm_num
  have h3 : ((3 : ℝ) ^ (4 / 3 : ℝ)) ^ 3 = 81 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h0 : (0 : ℝ) ≤ 3 ^ (4 / 3 : ℝ) := by positivity
  rw [h]
  constructor
  · refine lt_of_pow_lt_pow_left₀ 3 h0 ?_
    rw [h3]; norm_num
  · refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    rw [h3]; norm_num

/-- The regime `τ < 5/2`: the process dies out for the threshold `4 λ ^ (-4/3)` and survives with
probability of order `λ ^ (1/3)` for the threshold `5 λ ^ (-4/3)`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : List ℕ → Ω → ℕ}
    {arrT : EdgeIdx → ℕ → Ω → ℝ} {recT : List ℕ → ℕ → Ω → ℝ}
    (h : IsModel P (powLaw (9 / 4 - 2)) ξ arrT recT) :
    (∀ imm : Bool, ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      survProb P ξ arrT recT ⌊4 * lam ^ (-(4 / 3) : ℝ)⌋₊ imm lam = 0) ∧
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ imm : Bool, ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      a * lam ^ (1 / 3 : ℝ) ≤ survProb P ξ arrT recT ⌈5 * lam ^ (-(4 / 3) : ℝ)⌉₊ imm lam ∧
      survProb P ξ arrT recT ⌈5 * lam ^ (-(4 / 3) : ℝ)⌉₊ imm lam ≤ b * lam ^ (1 / 3 : ℝ) := by
  have := h.prob
  have := prob_powLaw (α := 9 / 4 - 2) (by norm_num)
  obtain ⟨h1, h2, -, -, -⟩ := targetedImmunisation_threshold P (powLaw (9 / 4 - 2)) ξ arrT recT
    h.offspring h.arrow h.recovery h.indep (9 / 4) 1 (by norm_num) one_pos
    (tendsto_powLaw (by norm_num)) (one_lt_mean_powLaw (by norm_num))
  have e1 : -(1 / (3 - 9 / 4) : ℝ) = -(4 / 3) := by norm_num
  have e2 : ((9 / 4 - 2) / (3 - 9 / 4) : ℝ) = 1 / 3 := by norm_num
  rw [e1] at h1 h2
  rw [e2] at h2
  constructor
  · intro imm
    filter_upwards [h1 (by norm_num) 4 rhoCrit_nine_quarters.1
      (fun lam => ⌊4 * lam ^ (-(4 / 3) : ℝ)⌋₊)
      (tendsto_nat_floor_atTop.comp (tendsto_scale (by norm_num) (by norm_num))) imm,
      self_mem_nhdsWithin] with lam h3 h4
    exact h3 (Nat.floor_le (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt h4) _)))
  · obtain ⟨a, b, ha, hb, h3⟩ := h2 (by norm_num) 5 rhoCrit_nine_quarters.2
    refine ⟨a, b, ha, hb, fun imm => ?_⟩
    filter_upwards [h3 (fun lam => ⌈5 * lam ^ (-(4 / 3) : ℝ)⌉₊)
      (tendsto_nat_ceil_atTop.comp (tendsto_scale (by norm_num) (by norm_num))) imm] with lam h4
    exact h4 (Nat.le_ceil _)

/-- The regime `τ = 5/2`: thresholds of order `λ ^ (-2)` separate extinction from survival with
probability of order `λ`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : List ℕ → Ω → ℕ}
    {arrT : EdgeIdx → ℕ → Ω → ℝ} {recT : List ℕ → ℕ → Ω → ℝ}
    (h : IsModel P (powLaw (2.5 - 2)) ξ arrT recT) :
    ∃ ρ₁ ρ₂ a b : ℝ, 0 < ρ₁ ∧ 0 < ρ₂ ∧ 0 < a ∧ 0 < b ∧ ∀ imm : Bool, ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      survProb P ξ arrT recT ⌊ρ₁ * lam ^ (-2 : ℝ)⌋₊ imm lam = 0 ∧
      a * lam ≤ survProb P ξ arrT recT ⌈ρ₂ * lam ^ (-2 : ℝ)⌉₊ imm lam ∧
      survProb P ξ arrT recT ⌈ρ₂ * lam ^ (-2 : ℝ)⌉₊ imm lam ≤ b * lam := by
  have := h.prob
  have := prob_powLaw (α := 2.5 - 2) (by norm_num)
  obtain ⟨-, -, h1, -, -⟩ := targetedImmunisation_threshold P (powLaw (2.5 - 2)) ξ arrT recT
    h.offspring h.arrow h.recovery h.indep 2.5 1 (by norm_num) one_pos
    (tendsto_powLaw (by norm_num)) (one_lt_mean_powLaw (by norm_num))
  obtain ⟨ρ₁, ρ₂, a, b, hρ₁, hρ₂, ha, hb, h2⟩ := h1 rfl
  refine ⟨ρ₁, ρ₂, a, b, hρ₁, hρ₂, ha, hb, fun imm => ?_⟩
  filter_upwards [h2 (fun lam => ⌊ρ₁ * lam ^ (-2 : ℝ)⌋₊)
      (tendsto_nat_floor_atTop.comp (tendsto_scale hρ₁ two_pos)) imm,
    h2 (fun lam => ⌈ρ₂ * lam ^ (-2 : ℝ)⌉₊)
      (tendsto_nat_ceil_atTop.comp (tendsto_scale hρ₂ two_pos)) imm,
    self_mem_nhdsWithin] with lam h3 h4 h5
  exact ⟨h3.1 (Nat.floor_le (mul_nonneg hρ₁.le (Real.rpow_nonneg (le_of_lt h5) _))),
    h4.2 (Nat.le_ceil _)⟩

/-- The regime `5/2 < τ ≤ 3`, at `τ = 3` and `δ = 1/2`: the survival probability jumps from at
most `K exp (-λ ^ (-3/2))` to the order `λ ^ 2 / log (1 / λ)`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : List ℕ → Ω → ℕ}
    {arrT : EdgeIdx → ℕ → Ω → ℝ} {recT : List ℕ → ℕ → Ω → ℝ}
    (h : IsModel P (powLaw (3 - 2)) ξ arrT recT) :
    ∃ ρ₁ ρ₂ K a b : ℝ, 0 < ρ₁ ∧ 0 < ρ₂ ∧ 0 < K ∧ 0 < a ∧ 0 < b ∧
      ∀ imm : Bool, ∀ᶠ lam in 𝓝[>] (0 : ℝ),
        survProb P ξ arrT recT ⌊ρ₁ * lam ^ (-2 : ℝ) * Real.log (1 / lam)⌋₊ imm lam ≤
          K * Real.exp (-(lam ^ (-(3 / 2) : ℝ))) ∧
        a * (lam ^ (2 : ℝ) / Real.log (1 / lam)) ≤
          survProb P ξ arrT recT ⌈ρ₂ * lam ^ (-2 : ℝ) * Real.log (1 / lam)⌉₊ imm lam ∧
        survProb P ξ arrT recT ⌈ρ₂ * lam ^ (-2 : ℝ) * Real.log (1 / lam)⌉₊ imm lam ≤
          b * (lam ^ (2 : ℝ) / Real.log (1 / lam)) := by
  have := h.prob
  have := prob_powLaw (α := 3 - 2) (by norm_num)
  obtain ⟨-, -, -, h1, -⟩ := targetedImmunisation_threshold P (powLaw (3 - 2)) ξ arrT recT
    h.offspring h.arrow h.recovery h.indep 3 1 (by norm_num) one_pos
    (tendsto_powLaw (by norm_num)) (one_lt_mean_powLaw (by norm_num))
  obtain ⟨ρ₁, ρ₂, K, a, b, hρ₁, hρ₂, hK, ha, hb, h2⟩ :=
    h1 (by norm_num) le_rfl (1 / 2) (by norm_num)
  have e1 : (-2 + 1 / 2 : ℝ) = -(3 / 2) := by norm_num
  have e2 : (2 * 3 - 4 : ℝ) = 2 := by norm_num
  have e3 : (3 - 2 : ℝ) = 1 := by norm_num
  simp only [e1, e2, e3, Real.rpow_one] at h2
  refine ⟨ρ₁, ρ₂, K, a, b, hρ₁, hρ₂, hK, ha, hb, fun imm => ?_⟩
  filter_upwards [h2 (fun lam => ⌊ρ₁ * lam ^ (-2 : ℝ) * Real.log (1 / lam)⌋₊)
      (tendsto_nat_floor_atTop.comp
        ((tendsto_scale hρ₁ two_pos).atTop_mul_atTop₀ tendsto_log_inv)) imm,
    h2 (fun lam => ⌈ρ₂ * lam ^ (-2 : ℝ) * Real.log (1 / lam)⌉₊)
      (tendsto_nat_ceil_atTop.comp
        ((tendsto_scale hρ₂ two_pos).atTop_mul_atTop₀ tendsto_log_inv)) imm,
    self_mem_nhdsWithin, tendsto_log_inv.eventually_ge_atTop 0] with lam h3 h4 h5 h6
  exact ⟨h3.1 (Nat.floor_le
    (mul_nonneg (mul_nonneg hρ₁.le (Real.rpow_nonneg (le_of_lt h5) _)) h6)),
    h4.2 (Nat.le_ceil _)⟩

/-- The regime `3 < τ`, at `τ = 4` and `C = 5`: the survival probability is at most `K λ ^ 5` below
the critical scale, and of the larger order `λ ^ 4 / log (1 / λ) ^ 4` above it. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : List ℕ → Ω → ℕ}
    {arrT : EdgeIdx → ℕ → Ω → ℝ} {recT : List ℕ → ℕ → Ω → ℝ}
    (h : IsModel P (powLaw (4 - 2)) ξ arrT recT) :
    ∃ ρ₁ ρ₂ K a b : ℝ, 0 < ρ₁ ∧ 0 < ρ₂ ∧ 0 < K ∧ 0 < a ∧ 0 < b ∧
      ∀ imm : Bool, ∀ᶠ lam in 𝓝[>] (0 : ℝ),
        survProb P ξ arrT recT
          ⌊ρ₁ * lam ^ (-2 : ℝ) * Real.log (1 / lam) ^ (2 : ℝ)⌋₊ imm lam ≤ K * lam ^ (5 : ℝ) ∧
        a * (lam ^ (4 : ℝ) / Real.log (1 / lam) ^ (4 : ℝ)) ≤ survProb P ξ arrT recT
          ⌈ρ₂ * lam ^ (-2 : ℝ) * Real.log (1 / lam) ^ (2 : ℝ)⌉₊ imm lam ∧
        survProb P ξ arrT recT
          ⌈ρ₂ * lam ^ (-2 : ℝ) * Real.log (1 / lam) ^ (2 : ℝ)⌉₊ imm lam ≤
            b * (lam ^ (4 : ℝ) / Real.log (1 / lam) ^ (4 : ℝ)) := by
  have := h.prob
  have := prob_powLaw (α := 4 - 2) (by norm_num)
  obtain ⟨-, -, -, -, h1⟩ := targetedImmunisation_threshold P (powLaw (4 - 2)) ξ arrT recT
    h.offspring h.arrow h.recovery h.indep 4 1 (by norm_num) one_pos
    (tendsto_powLaw (by norm_num)) (one_lt_mean_powLaw (by norm_num))
  obtain ⟨ρ₁, ρ₂, K, a, b, hρ₁, hρ₂, hK, ha, hb, h2⟩ := h1 (by norm_num) 5 (by norm_num)
  have e2 : (2 * 4 - 4 : ℝ) = 4 := by norm_num
  simp only [e2] at h2
  have hlog := (tendsto_rpow_atTop (two_pos (α := ℝ))).comp tendsto_log_inv
  refine ⟨ρ₁, ρ₂, K, a, b, hρ₁, hρ₂, hK, ha, hb, fun imm => ?_⟩
  filter_upwards [h2 (fun lam => ⌊ρ₁ * lam ^ (-2 : ℝ) * Real.log (1 / lam) ^ (2 : ℝ)⌋₊)
      (tendsto_nat_floor_atTop.comp ((tendsto_scale hρ₁ two_pos).atTop_mul_atTop₀ hlog)) imm,
    h2 (fun lam => ⌈ρ₂ * lam ^ (-2 : ℝ) * Real.log (1 / lam) ^ (2 : ℝ)⌉₊)
      (tendsto_nat_ceil_atTop.comp ((tendsto_scale hρ₂ two_pos).atTop_mul_atTop₀ hlog)) imm,
    self_mem_nhdsWithin, tendsto_log_inv.eventually_ge_atTop 0] with lam h3 h4 h5 h6
  exact ⟨h3.1 (Nat.floor_le (mul_nonneg (mul_nonneg hρ₁.le (Real.rpow_nonneg (le_of_lt h5) _))
    (Real.rpow_nonneg h6 _))), h4.2 (Nat.le_ceil _)⟩

/-- The hypotheses are satisfiable: for the offspring law with tail `k ^ (-1/4)` there is a model,
and in it the process on the tree immunised at the threshold `5 λ ^ (-4/3)` survives with positive
probability for all small rates `λ`. -/
example : ∃ (P : Measure (Idx → ℝ)) (ξ : List ℕ → (Idx → ℝ) → ℕ)
    (arrT : EdgeIdx → ℕ → (Idx → ℝ) → ℝ) (recT : List ℕ → ℕ → (Idx → ℝ) → ℝ),
    IsModel P (powLaw (9 / 4 - 2)) ξ arrT recT ∧ ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      0 < survProb P ξ arrT recT ⌈5 * lam ^ (-(1 / (3 - 9 / 4)) : ℝ)⌉₊ true lam := by
  have := prob_powLaw (α := 9 / 4 - 2) (by norm_num)
  obtain ⟨P, ξ, arrT, recT, h⟩ := exists_model (powLaw (9 / 4 - 2))
  refine ⟨P, ξ, arrT, recT, h, ?_⟩
  have := h.prob
  obtain ⟨-, h2, -, -, -⟩ := targetedImmunisation_threshold P (powLaw (9 / 4 - 2)) ξ arrT recT
    h.offspring h.arrow h.recovery h.indep (9 / 4) 1 (by norm_num) one_pos
    (tendsto_powLaw (by norm_num)) (one_lt_mean_powLaw (by norm_num))
  obtain ⟨a, b, ha, -, h3⟩ := h2 (by norm_num) 5 rhoCrit_nine_quarters.2
  filter_upwards [h3 (fun lam => ⌈5 * lam ^ (-(1 / (3 - 9 / 4)) : ℝ)⌉₊)
    (tendsto_nat_ceil_atTop.comp (tendsto_scale (by norm_num) (by norm_num))) true,
    self_mem_nhdsWithin] with lam h4 h5
  exact (mul_pos ha (Real.rpow_pos_of_pos h5 _)).trans_le (h4 (Nat.le_ceil _)).1

end DomainsTest.Biology.Epidemiology.TargetedImmunisationThreshold
