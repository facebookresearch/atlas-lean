/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bayesian.HindsightReweighting
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-!
# Tests for the hindsight reweighting of the effect of an action

The action and the outcome are the two coordinates of `Bool × Bool`, and the action is `true`.

* Two actions of probability `1/2`, and an outcome equal to the action with probability `3/4`: the
  hindsight probability is `3/4` when the outcome is `true` and `1/4` otherwise. For the indicator
  of the outcome `true`, the reweighted mean is `3/4`, the unconditional mean `1/2` is recovered
  by reweighting with `π / h`, and the advantage is `1/4`.
* An outcome independent of the action: the hindsight probability is `π = 1/2`, and the advantage
  of the action is `0` for every function of the outcome.
* An outcome equal to the action: the hindsight probability is `1` or `0`, and reweighting with
  `π / h` only recovers the part of the mean where the outcome is `true`.
-/

open MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.Bayesian.HindsightReweighting

namespace CSLibExtTest.MachineLearning.Bayesian.HindsightReweighting

/-! ### Finite laws of an action and an outcome -/

-- The law on `Bool × Bool` with the weights `q`.
private noncomputable def law (q : Bool × Bool → ℝ) (hq : ∀ x, 0 ≤ q x) (h1 : ∑ x, q x = 1) :
    Measure (Bool × Bool) :=
  (PMF.ofFintype (fun x => ENNReal.ofReal (q x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hq x, h1, ENNReal.ofReal_one])).toMeasure

private instance {q : Bool × Bool → ℝ} (hq : ∀ x, 0 ≤ q x) (h1 : ∑ x, q x = 1) :
    IsProbabilityMeasure (law q hq h1) := by
  unfold law
  infer_instance

private theorem integral_law {q : Bool × Bool → ℝ} (hq : ∀ x, 0 ≤ q x) (h1 : ∑ x, q x = 1)
    (f : Bool × Bool → ℝ) : ∫ x, f x ∂law q hq h1 = ∑ x, q x * f x := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [measureReal_def, law, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq x), smul_eq_mul]

private theorem integral_cond_law {q : Bool × Bool → ℝ} (hq : ∀ x, 0 ≤ q x)
    (h1 : ∑ x, q x = 1) (s : Set (Bool × Bool)) (f : Bool × Bool → ℝ) :
    ∫ x, f x ∂(law q hq h1)[|s] =
      (∑ x, q x * s.indicator 1 x)⁻¹ * ∑ x, q x * s.indicator f x := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    ← integral_indicator (Set.toFinite s).measurableSet, integral_law, ENNReal.toReal_inv,
    ← measureReal_def, ← integral_indicator_one (Set.toFinite s).measurableSet, integral_law]

-- The event that the action is `true`.
private abbrev act : Set (Bool × Bool) := Prod.fst ⁻¹' {true}

private theorem measurableSet_act : MeasurableSet act := (Set.toFinite _).measurableSet

private theorem real_act {q : Bool × Bool → ℝ} (hq : ∀ x, 0 ≤ q x) (h1 : ∑ x, q x = 1) :
    (law q hq h1).real act = q (true, true) + q (true, false) := by
  rw [← integral_indicator_one measurableSet_act, integral_law]
  simp [Fintype.sum_prod_type]

private theorem act_ne_zero {q : Bool × Bool → ℝ} (hq : ∀ x, 0 ≤ q x) (h1 : ∑ x, q x = 1)
    (hs : 0 < q (true, true) + q (true, false)) : law q hq h1 act ≠ 0 := fun h => by
  rw [← real_act hq h1, measureReal_def, h, ENNReal.toReal_zero] at hs
  exact lt_irrefl _ hs

-- The hindsight probability of the action `true` is the ratio of the weights, by item 2.
private theorem hindsight_law {q : Bool × Bool → ℝ} (hq : ∀ x, 0 ≤ q x) (h1 : ∑ x, q x = 1)
    (hs : 0 < q (true, true) + q (true, false)) (w : Bool → ℝ)
    (hw : ∀ y, w y * (q (true, y) + q (false, y)) = q (true, y)) :
    hindsight (law q hq h1) act Prod.snd =ᵐ[law q hq h1] fun ω => w ω.2 := by
  have h := (integral_cond_eq_integral_hindsight_mul measurableSet_act (act_ne_zero hq h1 hs)
    measurable_snd).2.1 (fun ω => w ω.2 / (q (true, true) + q (true, false)))
    ((measurable_of_finite (fun y : Bool => w y / (q (true, true) + q (true, false)))).comp
      (comap_measurable Prod.snd)).stronglyMeasurable Integrable.of_finite (fun t _ => by
      have ht : MeasurableSet (Prod.snd ⁻¹' t : Set (Bool × Bool)) := (Set.toFinite _).measurableSet
      rw [← integral_indicator_one ht, ← integral_indicator ht, integral_cond_law, integral_law]
      have e1 := hw true
      have e2 := hw false
      have hne := hs.ne'
      by_cases k1 : true ∈ t <;> by_cases k2 : false ∈ t <;>
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, Set.indicator, Set.mem_preimage,
          Set.mem_singleton_iff, k1, k2, ite_true, ite_false, Pi.one_apply, Bool.false_eq_true,
          mul_one, mul_zero, add_zero, zero_add] <;> field_simp <;> linarith)
  rw [real_act hq h1] at h
  filter_upwards [h] with ω hω
  have := congrArg (· * (q (true, true) + q (true, false))) hω
  rw [div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne'] at this
  exact this.symm

-- The indicator of the outcome `true`.
private def ind : Bool → ℝ := fun y => if y then 1 else 0

/-! ### An outcome equal to the action with probability `3/4` -/

private noncomputable def q₁ : Bool × Bool → ℝ := fun x => if x.1 = x.2 then 3 / 8 else 1 / 8

private theorem q₁_nonneg : ∀ x, 0 ≤ q₁ x := fun x => by unfold q₁; split_ifs <;> norm_num

private theorem q₁_sum : ∑ x, q₁ x = 1 := by
  simp [q₁, Fintype.sum_prod_type]
  norm_num

private noncomputable abbrev P₁ : Measure (Bool × Bool) := law q₁ q₁_nonneg q₁_sum

example :
    (hindsight P₁ act Prod.snd =ᵐ[P₁] fun ω => if ω.2 then 3 / 4 else 1 / 4) ∧
      ∫ ω, hindsight P₁ act Prod.snd ω / (1 / 2) * ind ω.2 ∂P₁ = 3 / 4 ∧
      ∫ ω, (1 / 2) / hindsight P₁ act Prod.snd ω * ind ω.2 ∂P₁[|act] = 1 / 2 ∧
      ∫ ω, (1 - (1 / 2) / hindsight P₁ act Prod.snd ω) * ind ω.2 ∂P₁[|act] = 1 / 4 := by
  have hs : 0 < q₁ (true, true) + q₁ (true, false) := by norm_num [q₁]
  have hh : hindsight P₁ act Prod.snd =ᵐ[P₁] fun ω => if ω.2 then 3 / 4 else 1 / 4 :=
    hindsight_law _ _ hs (fun y => if y then 3 / 4 else 1 / 4)
      (fun y => by cases y <;> norm_num [q₁])
  have hr : P₁.real act = 1 / 2 := by
    rw [real_act]
    norm_num [q₁]
  obtain ⟨h1, -, -, h4⟩ := integral_cond_eq_integral_hindsight_mul measurableSet_act
    (act_ne_zero q₁_nonneg q₁_sum hs) measurable_snd
  simp only [hr] at h1 h4
  have hpos : ∀ᵐ ω ∂P₁, 0 < hindsight P₁ act Prod.snd ω := by
    filter_upwards [hh] with ω hω
    rw [hω]
    split_ifs <;> norm_num
  have hcond : ∫ ω, ind ω.2 ∂P₁[|act] = 3 / 4 := by
    rw [integral_cond_law]
    simp [q₁, ind, Fintype.sum_prod_type]
    norm_num
  have hmean : ∫ ω, ind ω.2 ∂P₁ = 1 / 2 := by
    rw [integral_law]
    simp [q₁, ind, Fintype.sum_prod_type]
    norm_num
  obtain ⟨h4a, h4b⟩ := (h4 ind (measurable_of_finite _) Integrable.of_finite).2 hpos
  refine ⟨hh, ?_, ?_, ?_⟩
  · rw [← h1 ind (measurable_of_finite _) Integrable.of_finite, hcond]
  · rw [← h4a, hmean]
  · rw [← h4b, hcond, hmean]
    norm_num

/-! ### An outcome independent of the action -/

private noncomputable def q₂ : Bool × Bool → ℝ := fun _ => 1 / 4

private theorem q₂_nonneg : ∀ x, 0 ≤ q₂ x := fun _ => by unfold q₂; norm_num

private theorem q₂_sum : ∑ x, q₂ x = 1 := by
  simp [q₂]

private noncomputable abbrev P₂ : Measure (Bool × Bool) := law q₂ q₂_nonneg q₂_sum

-- The hindsight probability is `π = 1/2`, and the advantage of the action is `0`.
example (g : Bool → ℝ) :
    (hindsight P₂ act Prod.snd =ᵐ[P₂] fun _ => 1 / 2) ∧
      ∫ ω, (1 - (1 / 2) / hindsight P₂ act Prod.snd ω) * g ω.2 ∂P₂[|act] = 0 := by
  have hs : 0 < q₂ (true, true) + q₂ (true, false) := by norm_num [q₂]
  have hh : hindsight P₂ act Prod.snd =ᵐ[P₂] fun _ => 1 / 2 :=
    hindsight_law _ _ hs (fun _ => 1 / 2) (fun _ => by norm_num [q₂])
  have hr : P₂.real act = 1 / 2 := by
    rw [real_act]
    norm_num [q₂]
  have h4 := (integral_cond_eq_integral_hindsight_mul measurableSet_act
    (act_ne_zero q₂_nonneg q₂_sum hs) measurable_snd).2.2.2 g (measurable_of_finite _)
    Integrable.of_finite
  simp only [hr] at h4
  refine ⟨hh, ?_⟩
  rw [← (h4.2 (hh.mono fun ω hω => by rw [hω]; norm_num)).2, integral_cond_law, integral_law]
  simp [q₂, Fintype.sum_prod_type]
  ring

/-! ### An outcome equal to the action -/

private noncomputable def q₃ : Bool × Bool → ℝ := fun x => if x.1 = x.2 then 1 / 2 else 0

private theorem q₃_nonneg : ∀ x, 0 ≤ q₃ x := fun x => by unfold q₃; split_ifs <;> norm_num

private theorem q₃_sum : ∑ x, q₃ x = 1 := by
  simp [q₃, Fintype.sum_prod_type]

private noncomputable abbrev P₃ : Measure (Bool × Bool) := law q₃ q₃_nonneg q₃_sum

-- The hindsight probability is `1` or `0`, and reweighting with `π / h` gives `g(true) / 2`, the
-- part of the mean `(g(true) + g(false)) / 2` where the outcome is `true`.
example (g : Bool → ℝ) :
    (hindsight P₃ act Prod.snd =ᵐ[P₃] fun ω => if ω.2 then 1 else 0) ∧
      ∫ ω, (1 / 2) / hindsight P₃ act Prod.snd ω * g ω.2 ∂P₃[|act] = g true / 2 := by
  have hs : 0 < q₃ (true, true) + q₃ (true, false) := by norm_num [q₃]
  have hh : hindsight P₃ act Prod.snd =ᵐ[P₃] fun ω => if ω.2 then 1 else 0 :=
    hindsight_law _ _ hs (fun y => if y then 1 else 0) (fun y => by cases y <;> norm_num [q₃])
  have hr : P₃.real act = 1 / 2 := by
    rw [real_act]
    norm_num [q₃]
  have h4 := ((integral_cond_eq_integral_hindsight_mul measurableSet_act
    (act_ne_zero q₃_nonneg q₃_sum hs) measurable_snd).2.2.2 g (measurable_of_finite _)
    Integrable.of_finite).1
  simp only [hr] at h4
  refine ⟨hh, ?_⟩
  rw [h4, ← integral_indicator (Set.toFinite _).measurableSet]
  have e : ∀ᵐ ω ∂P₃, {ω | 0 < hindsight P₃ act Prod.snd ω}.indicator (fun ω => g ω.2) ω =
      if ω.2 then g true else 0 := by
    filter_upwards [hh] with ω hω
    rcases ω with ⟨x, y⟩
    cases y <;> simp_all
  rw [integral_congr_ae e, integral_law]
  simp [q₃, Fintype.sum_prod_type]
  ring

end CSLibExtTest.MachineLearning.Bayesian.HindsightReweighting
