/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.OnePeriodNondominatedMarket
import Mathlib.Tactic

/-!
# Tests for one-period nondominated markets

* For the empty set of measures, which `onePeriodNondominatedMarket` cannot take, `vocabulary`
  makes every set polar and every property quasi sure: no arbitrage holds, no probability measure
  is dominated, there is no martingale measure, and every claim has superhedging price `-∞`.
* In the market of all probability measures on two states, with one asset priced `0` that ends at
  `1` or `-1`, only the empty set is polar, so quasi-sure properties hold in both states. No
  arbitrage holds, the uniform measure is a martingale measure, and a claim paying `a` and `b` has
  superhedging price `(a + b) / 2`.
* `onePeriodNondominatedMarket` is `vocabulary` for its set of priors.
-/

namespace DomainsTest.Economics.Finance.OnePeriodNondominatedMarket

open WantedExt.Economics.OnePeriodNondominatedMarket MeasureTheory Set
open scoped NNReal ENNReal

/-! ### The empty set of measures -/

section Empty

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (S₀ : Fin d → ℝ)
  (S₁ : {S : Ω → Fin d → ℝ // Measurable S})

theorem polar_empty (B : Set Ω) : (vocabulary Ω d ∅ S₀ S₁).polar B :=
  ⟨univ, MeasurableSet.univ, subset_univ B, fun _ hP => absurd hP (notMem_empty _)⟩

theorem quasiSure_empty (p : Ω → Prop) : (vocabulary Ω d ∅ S₀ S₁).quasiSure p :=
  polar_empty S₀ S₁ _

example : (vocabulary Ω d ∅ S₀ S₁).noArbitrage := fun _ _ => quasiSure_empty S₀ S₁ _

example (R : ProbabilityMeasure Ω) : ¬ (vocabulary Ω d ∅ S₀ S₁).dominated R :=
  fun ⟨_, hP, _⟩ => hP

example : (vocabulary Ω d ∅ S₀ S₁).martingaleMeasures = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hQ => hQ.1.elim fun _ hP => hP.1

-- In `[-∞, ∞]`, the infimum of all reals is `-∞`.
theorem sInf_range_coe : sInf ((fun x : ℝ ↦ (x : EReal)) '' univ) = ⊥ := by
  refine sInf_eq_bot.2 fun b hb => ?_
  induction b using EReal.rec with
  | bot => exact absurd hb (lt_irrefl _)
  | coe r =>
    exact ⟨((r - 1 : ℝ) : EReal), ⟨r - 1, mem_univ _, rfl⟩, EReal.coe_lt_coe_iff.2 (by linarith)⟩
  | top => exact ⟨((0 : ℝ) : EReal), ⟨0, mem_univ _, rfl⟩, EReal.coe_lt_top 0⟩

example (f : {f : Ω → ℝ // Measurable f}) : (vocabulary Ω d ∅ S₀ S₁).superhedgingPrice f = ⊥ := by
  have huniv : {x : ℝ | ∃ H : Fin d → ℝ, (vocabulary Ω d ∅ S₀ S₁).quasiSure
      (fun ω ↦ f.val ω ≤ x + ∑ j, H j * (S₁.val ω - S₀) j)} = univ :=
    eq_univ_of_forall fun _ => ⟨0, quasiSure_empty S₀ S₁ _⟩
  change sInf ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | ∃ H : Fin d → ℝ,
    (vocabulary Ω d ∅ S₀ S₁).quasiSure (fun ω ↦ f.val ω ≤ x + ∑ j, H j * (S₁.val ω - S₀) j)}) = ⊥
  rw [huniv, sInf_range_coe]

end Empty

/-! ### All probability measures on two states -/

section TwoStates

-- All probability measures on `Bool`.
def allPriors : {P : Set (Measure Bool) //
    P.Nonempty ∧ Convex ℝ≥0 P ∧ ∀ R ∈ P, IsProbabilityMeasure R} :=
  ⟨{P | IsProbabilityMeasure P}, ⟨Measure.dirac true, inferInstanceAs (IsProbabilityMeasure _)⟩,
    fun P hP Q hQ a b _ _ hab => by
      have : IsProbabilityMeasure P := hP
      have : IsProbabilityMeasure Q := hQ
      refine ⟨?_⟩
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
        ENNReal.smul_def, smul_eq_mul, mul_one]
      rw [← ENNReal.coe_add, hab, ENNReal.coe_one],
    fun _ hR => hR⟩

-- One asset priced `0` that ends at `1` in state `true` and at `-1` in state `false`.
def terminal : {S : Bool → Fin 1 → ℝ // Measurable S} :=
  ⟨fun ω _ => if ω then 1 else -1, measurable_of_countable _⟩

-- The market.
noncomputable abbrev market : MarketVocabulary Bool 1 :=
  (onePeriodNondominatedMarket Bool 1 allPriors 0 terminal).val

example : market = vocabulary Bool 1 {P | IsProbabilityMeasure P} 0 terminal := rfl

-- Only the empty set is polar.
theorem polar_iff (B : Set Bool) : market.polar B ↔ B = ∅ := by
  obtain ⟨-, -, -, hpolar, -⟩ := (onePeriodNondominatedMarket Bool 1 allPriors 0 terminal).property
  rw [hpolar]
  constructor
  · rintro ⟨A, -, hBA, hnull⟩
    refine eq_empty_iff_forall_notMem.2 fun ω hω => ?_
    have h1 := hnull (Measure.dirac ω) (by
      show IsProbabilityMeasure (Measure.dirac ω)
      infer_instance)
    rw [Measure.dirac_apply_of_mem (hBA hω)] at h1
    exact one_ne_zero h1
  · rintro rfl
    exact ⟨∅, MeasurableSet.empty, subset_rfl, fun _ _ => measure_empty⟩

-- So quasi-sure properties hold in both states.
theorem quasiSure_iff (p : Bool → Prop) : market.quasiSure p ↔ ∀ ω, p ω := by
  obtain ⟨-, -, -, -, hqs, -⟩ := (onePeriodNondominatedMarket Bool 1 allPriors 0 terminal).property
  rw [hqs, polar_iff, eq_empty_iff_forall_notMem]
  simp

-- The gain of a portfolio.
theorem gain_eq (H : Fin 1 → ℝ) (ω : Bool) :
    ∑ j, H j * market.priceIncrement.val ω j = H 0 * (if ω then 1 else -1) := by
  obtain ⟨-, -, hΔ, -⟩ := (onePeriodNondominatedMarket Bool 1 allPriors 0 terminal).property
  rw [hΔ, Fin.sum_univ_one]
  simp [terminal]

example : market.noArbitrage := by
  obtain ⟨-, -, -, -, -, hNA, -⟩ :=
    (onePeriodNondominatedMarket Bool 1 allPriors 0 terminal).property
  rw [hNA]
  intro H hH
  beta_reduce at hH ⊢
  rw [quasiSure_iff] at hH ⊢
  have ht := hH true
  have hf := hH false
  simp only [gain_eq, ↓reduceIte, Bool.false_eq_true] at ht hf ⊢
  intro ω
  have h0 : H 0 = 0 := by linarith
  simp [h0]

-- The uniform measure on the two states.
noncomputable def uniform : ProbabilityMeasure Bool :=
  ⟨(2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false), ⟨by
    simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, measure_univ,
      smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩⟩

-- It is a martingale measure.
example : uniform ∈ market.martingaleMeasures := by
  obtain ⟨-, -, hΔ, -, -, -, hdom, hexp, hmart, -⟩ :=
    (onePeriodNondominatedMarket Bool 1 allPriors 0 terminal).property
  rw [hmart]
  refine ⟨(hdom _).2 ⟨uniform, uniform.prop, Measure.AbsolutelyContinuous.refl _⟩, fun j => ?_⟩
  rw [hexp]
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  simp only [hΔ, sub_zero]
  simp only [uniform, ProbabilityMeasure.coe_mk, lintegral_smul_measure, lintegral_add_measure,
    lintegral_dirac, terminal]
  norm_num [EReal.toENNReal_coe]

-- The claim paying `a` in state `true` and `b` in state `false`.
def claim (a b : ℝ) : {f : Bool → ℝ // Measurable f} :=
  ⟨fun ω => if ω then a else b, measurable_of_countable _⟩

-- Its superhedging price is `(a + b) / 2`.
example (a b : ℝ) : market.superhedgingPrice (claim a b) = (((a + b) / 2 : ℝ) : EReal) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hsup⟩ :=
    (onePeriodNondominatedMarket Bool 1 allPriors 0 terminal).property
  rw [hsup]
  beta_reduce
  have hset : {x : ℝ | ∃ H : Fin 1 → ℝ, market.quasiSure
      (fun ω ↦ (claim a b).val ω ≤ x + ∑ j, H j * market.priceIncrement.val ω j)} =
      Ici ((a + b) / 2) := by
    ext x
    simp only [mem_ofPred_eq, quasiSure_iff, gain_eq, Bool.forall_bool, claim, mem_Ici,
      Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨H, hf, ht⟩
      linarith
    · intro hx
      exact ⟨fun _ => (a - b) / 2, by linarith, by linarith⟩
  rw [hset]
  exact le_antisymm (sInf_le ⟨_, mem_Ici.2 le_rfl, rfl⟩) (le_sInf (by
    rintro _ ⟨y, hy, rfl⟩
    exact EReal.coe_le_coe_iff.2 hy))

end TwoStates

end DomainsTest.Economics.Finance.OnePeriodNondominatedMarket
