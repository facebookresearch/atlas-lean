/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.FoodChainInvasion.Mixing
import MathlibExt.Probability.TotalVariationTestFunctions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The stationary law of the log flow

Uniform approximation on events preserves countable additivity. The resulting
probability is invariant at every time by comparing the two orders of composition
with a fixed transition. The total variation bound transfers the event estimates to tests.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain.FoodChainParams

open MeasureTheory Set Filter Topology
open Real (exp log)
open scoped NNReal ENNReal

variable {p : FoodChainParams} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ≥0} {D : p.Driver P} {r : ℝ} {B : State p → ℝ}

open MathlibExt.Probability.TotalVariationDistance

/-- For probability laws on the log levels, a uniform bound `d` on real event
probability differences bounds the difference of the integrals of each measurable
real test of absolute value at most one by `2d`. This applies
`integral_sub_integral_le_two_mul_totalVariationDist` in both directions. -/
theorem test_bound {μ ν : Measure (State p)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {d : ℝ} (hd : ∀ S, MeasurableSet S → |μ.real S - ν.real S| ≤ d)
    {f : State p → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ 2 * d := by
  have ht : totalVariationDist μ ν ≤ d := ciSup_le fun S => hd S.val S.property
  have hd' : totalVariationDist ν μ ≤ d := totalVariationDist_comm.trans_le ht
  rw [abs_sub_le_iff]
  exact ⟨(integral_sub_integral_le_two_mul_totalVariationDist hf hb).trans
    (mul_le_mul_of_nonneg_left ht (by norm_num)),
    (integral_sub_integral_le_two_mul_totalVariationDist hf hb).trans
      (mul_le_mul_of_nonneg_left hd' (by norm_num))⟩

variable [IsProbabilityMeasure P]

private lemma limit_measure (h : GeometricLimit D L r B) :
    ∃ π : Measure (State p), IsProbabilityMeasure π ∧ ∀ z (n : ℕ) S, MeasurableSet S →
      |(D.law (n • L) z).real S - π.real S| ≤ B z * r ^ n := by
  choose c hc using h.approx
  let μ := fun n : ℕ => D.law (n • L) 0
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one h.rate.1.le h.rate.2).const_mul (B 0)
  rw [mul_zero] at hp
  have hlim (S) (hS : MeasurableSet S) : Tendsto (fun n => (μ n).real S) atTop (𝓝 (c S hS)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (hc S hS 0) hp
  have hn (S) (hS : MeasurableSet S) : 0 ≤ c S hS :=
    ge_of_tendsto' (hlim S hS) fun _ => measureReal_nonneg
  have h0 : c ∅ MeasurableSet.empty = 0 :=
    tendsto_nhds_unique (hlim _ _) (by simp)
  have h1 : c univ MeasurableSet.univ = 1 :=
    tendsto_nhds_unique (hlim _ _) (by simp [μ])
  have hsum {f : ℕ → Set (State p)} (hf : ∀ i, MeasurableSet (f i))
      (hd : Pairwise (Function.onFun Disjoint f)) :
      HasSum (fun i => c (f i) (hf i)) (c (⋃ i, f i) (MeasurableSet.iUnion hf)) := by
    let S (n : ℕ) := ⋃ i ∈ Finset.range n, f i
    have hm (n) : MeasurableSet (S n) :=
      MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hf i
    have he (n) : (∑ i ∈ Finset.range n, c (f i) (hf i)) = c (S n) (hm n) := by
      have ht := tendsto_finsetSum (Finset.range n) (fun i _ => hlim (f i) (hf i))
      apply tendsto_nhds_unique ht
      apply (hlim (S n) (hm n)).congr'
      filter_upwards with k
      exact measureReal_biUnion_finset (fun i _ l _ hil => hd hil) (fun i _ => hf i)
    have hmono : Monotone S := by
      intro m n hmn y hy
      obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion₂.mpr ⟨i, Finset.range_mono hmn hi, hiy⟩
    have hUnion : (⋃ n, S n) = ⋃ i, f i := by
      ext y
      simp only [S, mem_iUnion, Finset.mem_range, exists_prop]
      exact ⟨fun ⟨_, i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i + 1, i, Nat.lt_succ_self i, h⟩⟩
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => hn _ _), Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := (hp.eventually_lt_const (show (0 : ℝ) < ε / 3 by positivity)).exists
    have hu := tendsto_measure_iUnion_atTop (μ := μ k) hmono
    rw [hUnion] at hu
    have hu' := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hu
    filter_upwards [Metric.tendsto_nhds.mp hu' (ε / 3) (by positivity)] with n hclose
    rw [he n, Real.dist_eq]
    change dist ((μ k).real (S n)) ((μ k).real (⋃ i, f i)) < ε / 3 at hclose
    rw [Real.dist_eq, abs_lt] at hclose
    have ha := abs_le.mp (hc (S n) (hm n) 0 k)
    have hb := abs_le.mp (hc (⋃ i, f i) (MeasurableSet.iUnion hf) 0 k)
    unfold μ at hclose
    rw [abs_lt]
    constructor <;> linarith
  let π := Measure.ofMeasurable (fun S hs => ENNReal.ofReal (c S hs)) (by simp [h0])
    (fun {f} hf hd => by
      have hh := hsum hf hd
      rw [← hh.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => hn _ _) hh.summable])
  have he (S) (hS : MeasurableSet S) : π S = ENNReal.ofReal (c S hS) :=
    Measure.ofMeasurable_apply S hS
  refine ⟨π, ⟨by rw [he _ MeasurableSet.univ, h1, ENNReal.ofReal_one]⟩, ?_⟩
  intro z n S hS
  rw [measureReal_def π, he _ hS, ENNReal.toReal_ofReal (hn _ hS)]
  exact hc _ hS z n

variable {π : Measure (State p)} [IsProbabilityMeasure π]

omit [IsProbabilityMeasure π] in
private lemma limit_bind (h : GeometricLimit D L r B)
    (he : ∀ z (n : ℕ) S, MeasurableSet S →
      |(D.law (n • L) z).real S - π.real S| ≤ B z * r ^ n)
    (μ : Measure (State p)) [IsProbabilityMeasure μ] {S : Set (State p)} (hS : MeasurableSet S) :
    Tendsto (fun n : ℕ => (μ.bind (D.law (n • L))).real S) atTop (𝓝 (π.real S)) := by
  simp_rw [D.bind_real _ μ hS]
  have ht (z) : Tendsto (fun n : ℕ => (D.law (n • L) z).real S) atTop (𝓝 (π.real S)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => he z n _ hS)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.rate.1.le h.rate.2).const_mul (B z)
  have hh := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
    (fun n : ℕ => (D.event_measurable (n • L) hS).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one) (Eventually.of_forall ht)
  simpa using hh

private lemma stationary (h : GeometricLimit D L r B)
    (he : ∀ z (n : ℕ) S, MeasurableSet S →
      |(D.law (n • L) z).real S - π.real S| ≤ B z * r ^ n) (t : ℝ≥0) :
    π.bind (D.law t) = π := by
  have hf : IsProbabilityMeasure (π.bind (D.law t)) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ (D.law_measurable t).aemeasurable]
    simp
  ext S hS
  have hu := limit_bind h he (D.law t 0) hS
  have hv : Tendsto (fun n : ℕ => ((D.law t 0).bind (D.law (n • L))).real S) atTop
      (𝓝 ((π.bind (D.law t)).real S)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (show Tendsto (fun n : ℕ => 2 * (B 0 * r ^ n)) atTop (𝓝 0) by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one h.rate.1.le h.rate.2).const_mul
          (B 0)).const_mul 2)
    rw [← D.law_add, add_comm, D.law_add, D.bind_real _ _ hS, D.bind_real _ _ hS, Real.norm_eq_abs]
    apply test_bound (he 0 n) (D.event_measurable t hS)
    intro y
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    congrArg ENNReal.ofReal (tendsto_nhds_unique hv hu)

private lemma all_times (h : GeometricLimit D L r B)
    (he : ∀ z (n : ℕ) S, MeasurableSet S →
      |(D.law (n • L) z).real S - π.real S| ≤ B z * r ^ n)
    (hinv : ∀ t, π.bind (D.law t) = π) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ z, ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, ∀ S, MeasurableSet S →
      |(D.law t z).real S - π.real S| ≤ C * exp (-γ * t) := by
  have hl : 0 < (L : ℝ) := h.time
  let γ := -log r / (L : ℝ)
  have hγ : 0 < γ := div_pos (neg_pos.mpr (Real.log_neg h.rate.1 h.rate.2)) hl
  refine ⟨γ, hγ, fun z => ⟨2 * B z * exp (γ * L), mul_pos (mul_pos (by norm_num) (h.pos z))
    (Real.exp_pos _), ?_⟩⟩
  intro t S hS
  let n := ⌊(t : ℝ) / L⌋₊
  have hn : n • L ≤ t := by
    rw [nsmul_eq_mul, ← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast]
    exact (le_div_iff₀ hl).mp (Nat.floor_le (by positivity))
  have hn' : (t : ℝ) < (n + 1 : ℝ) * L :=
    (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one _)
  let s := t - n • L
  have hs : n • L + s = t := add_tsub_cancel_of_le hn
  have hleft : |(D.law t z).real S - π.real S| ≤ 2 * (B z * r ^ n) := by
    have h1 : D.law t z = (D.law (n • L) z).bind (D.law s) := by rw [← D.law_add, hs]
    have h2 : π.real S = ∫ y, (D.law s y).real S ∂π := by
      rw [← D.bind_real s π hS, hinv]
    rw [h1, D.bind_real _ _ hS, h2]
    apply test_bound (he z n) (D.event_measurable s hS)
    intro x
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  apply hleft.trans
  rw [← mul_assoc, mul_assoc (2 * B z), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (mul_pos (by norm_num) (h.pos z)).le
  have hlog : log r = -(γ * L) := by unfold γ; rw [div_mul_cancel₀ _ hl.ne', neg_neg]
  rw [← Real.exp_log h.rate.1, ← Real.exp_nat_mul, Real.exp_le_exp, hlog]
  linarith [mul_lt_mul_of_pos_left hn' hγ]

/-- For a probability driver, if all invasion rates are positive and the covariance is
positive definite, the log flow has a unique invariant probability. At all nonnegative
times its event probabilities converge to that law with a common positive exponential
rate and positive prefactors depending on the initial log levels. -/
theorem Driver.log_stationary (D : p.Driver P) (hc : p.InvasionCut p.n) (hp : p.cov.PosDef) :
    ∃ π : Measure (State p), IsProbabilityMeasure π ∧ (∀ t, π.bind (D.law t) = π) ∧
      (∀ μ : Measure (State p), IsProbabilityMeasure μ → (∀ t, μ.bind (D.law t) = μ) → μ = π) ∧
      ∃ γ : ℝ, 0 < γ ∧ ∀ z, ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, ∀ S, MeasurableSet S →
        |(D.law t z).real S - π.real S| ≤ C * exp (-γ * t) := by
  obtain ⟨V, K, η, h⟩ := hc.block_control le_rfl
  obtain ⟨a, L, b, hb⟩ := D.moment_bound h
  obtain ⟨r, B, hg⟩ := Driver.geometric_limit h hb hp
  obtain ⟨π, hπ, he⟩ := limit_measure hg
  have hi := stationary hg he
  refine ⟨π, hπ, hi, ?_, all_times hg he hi⟩
  intro μ hμ hstat
  ext S hS
  have hl := limit_bind hg he μ hS
  simp only [hstat] at hl
  have hh : μ.real S = π.real S := tendsto_nhds_unique tendsto_const_nhds hl
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    congrArg ENNReal.ofReal hh

end Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain.FoodChainParams
