/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RevenueCurveLawLimit
import Mathlib.Topology.Order.Compact

/-! # A best feasible parameter for two bidders with point-mass values

The curve `u ↦ a u` has value law the point mass at `a` (`valueLaw_mul`). Two bidders have the
curves `u ↦ t u` and `u ↦ u`, so their values are `t` and `1`, and the parameter is `t`. At a price
`p > 1` the expected receipt, ties accepting, is `p` if `p ≤ t` and `0` otherwise. The parameters
`t ∈ [0, 5]` meeting the bound `2` at every price `p > 1` form `[0, 2]`, and the largest one is `2`,
found by `exists_isMaxOn_anonymousFeasible`. At `t = 2` the price `2` sells to the tied bidder.

Along `tₙ = 2 - 1/(n+1)` the laws converge weakly (`tendsto_valueLawPM`). The receipt at the
fixed price `2` is `0` along the sequence and `2` at the limit, while the bound at every price
`p > 1` holds along the sequence and at the limit.

Controls, each with one hypothesis of `exists_isMaxOn_anonymousFeasible` removed:
* a parameter set `(0, 1)` that is not compact: `t ↦ t` has no maximum;
* a first bidder whose value jumps from `2` to `5` at `t = 2`, so the laws are not weakly continuous:
  the feasible set is `[0, 2)` and `t ↦ t` has no maximum;
* an objective that drops at `t = 2`: no maximum on `[0, 2]`;
* a negative bound: no parameter is feasible.
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace RevenueCurveLawLimitTest

-- The unconditional wrapper is a probability measure even outside the a.e.-measurable domain.
-- Mathlib then substitutes a chosen Dirac mass; this is not a sampled-price interpretation.
example (r : ℝ → ℝ) (h : ¬ AEMeasurable (fun u => r u / u) quantileLaw) :
    ∃ a : ℝ, (valueLawPM r : Measure ℝ) = Measure.dirac a := by
  exact ⟨_, Measure.map_of_not_aemeasurable_of_ne_zero h (NeZero.ne quantileLaw)⟩

/-- The curve `u ↦ a u` has the point mass at `a` as its value law. -/
lemma valueLaw_mul (a : ℝ) : valueLaw (fun u => a * u) = Measure.dirac a := by
  have h : (fun u : ℝ => a * u / u) =ᵐ[quantileLaw] fun _ => a := by
    rw [quantileLaw]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    field_simp [hu.1.ne']
  rw [valueLaw, Measure.map_congr h, Measure.map_const, measure_univ, one_smul]

lemma dirac_real_Iio (b p : ℝ) :
    (Measure.dirac b).real (Iio p) = if b < p then 1 else 0 := by
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]
  by_cases h : b < p <;> simp [indicator, h]

/-- The two bidders' curves: `u ↦ a u` for bidder `0` and `u ↦ u` for bidder `1`. -/
def curves (a : ℝ) : Fin 2 → ℝ → ℝ := fun i u => (if i = 0 then a else 1) * u

/-- The expected receipt at price `p` for values `a` and `1`, ties accepting. -/
noncomputable def receipt (a p : ℝ) : ℝ :=
  ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (curves a i))

lemma receipt_eq (a p : ℝ) :
    receipt a p = p * (1 - (if a < p then 1 else 0) * (if (1 : ℝ) < p then 1 else 0)) := by
  have hl : (fun i => valueLaw (curves a i)) = fun i : Fin 2 =>
      Measure.dirac (if i = 0 then a else 1) := by
    funext i; exact valueLaw_mul _
  rw [receipt, hl, expectedAnonymousRevenue_eq, Fin.prod_univ_two, dirac_real_Iio, dirac_real_Iio]
  simp

/-- Above the price `1`, the receipt is `p` if `p ≤ a` and `0` otherwise. -/
lemma receipt_of_one_lt {a p : ℝ} (hp : 1 < p) : receipt a p = if p ≤ a then p else 0 := by
  rw [receipt_eq, ite_eq_left hp]
  by_cases h : a < p
  · rw [ite_eq_left h, ite_eq_right (not_le.2 h)]; ring
  · rw [ite_eq_right h, ite_eq_left (not_lt.1 h)]; ring

/-- For a bound `B ≥ 1`, the bound holds at every price `p > 1` exactly when `a ≤ B`. -/
lemma feasible_iff {a B : ℝ} (hB : 1 ≤ B) : (∀ p > 1, receipt a p ≤ B) ↔ a ≤ B := by
  constructor
  · intro h
    by_contra ha
    push Not at ha
    have := h a (by linarith)
    rw [receipt_of_one_lt (by linarith), ite_eq_left le_rfl] at this
    linarith
  · intro ha p hp
    rw [receipt_of_one_lt hp]
    split_ifs with h
    · linarith
    · linarith

/-- For a negative bound no value of `a` is feasible: the receipt at `p = 2` is nonnegative. -/
lemma not_feasible {a B : ℝ} (hB : B < 0) : ¬ ∀ p > 1, receipt a p ≤ B := by
  intro h
  have := h 2 (by norm_num)
  rw [receipt_of_one_lt (by norm_num)] at this
  split_ifs at this <;> linarith

lemma continuity (i : Fin 2) (u : ℝ) : Continuous fun t : ℝ => curves t i u := by
  unfold curves
  split_ifs
  · exact continuous_id.mul continuous_const
  · exact continuous_const

lemma measurability (t : ℝ) (i : Fin 2) : AEMeasurable (curves t i) quantileLaw :=
  (continuous_const.mul continuous_id).aemeasurable

/-! ### The best feasible parameter -/

lemma feasibleSet : (Icc (0 : ℝ) 5 ∩ {t | ∀ p > 1,
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (curves t i)) ≤ 2}) = Icc 0 2 := by
  ext t
  simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq]
  rw [show (∀ p > (1 : ℝ), ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (curves t i))
      ≤ 2) ↔ t ≤ 2 from feasible_iff (by norm_num)]
  constructor
  · rintro ⟨⟨h0, -⟩, h2⟩; exact ⟨h0, h2⟩
  · rintro ⟨h0, h2⟩; exact ⟨⟨h0, by linarith⟩, h2⟩

/-- **The theorem applies, and the best parameter is `2`.** -/
example : ∃ t ∈ Icc (0 : ℝ) 5 ∩ {t | ∀ p > 1,
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (curves t i)) ≤ 2},
    IsMaxOn id (Icc (0 : ℝ) 5 ∩ {t | ∀ p > 1,
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (curves t i)) ≤ 2}) t ∧ t = 2 := by
  obtain ⟨t, ht, hmax⟩ := exists_isMaxOn_anonymousFeasible measurability (fun i u _ => continuity i u)
    isCompact_Icc 1 2 (f := id) (by rw [feasibleSet]; exact ⟨0, by norm_num, by norm_num⟩)
    continuous_id.continuousOn
  refine ⟨t, ht, hmax, ?_⟩
  rw [feasibleSet] at ht hmax
  exact le_antisymm ht.2 (hmax (show (2 : ℝ) ∈ Icc 0 2 by norm_num))

/-- At the best parameter the tie at price `2` sells; above `2` nothing sells. -/
example : receipt 2 2 = 2 ∧ receipt 2 (5 / 2) = 0 := by
  rw [receipt_of_one_lt (by norm_num), receipt_of_one_lt (by norm_num)]
  norm_num

/-! ### A weak limit -/

/-- Along `tₙ = 2 - 1/(n+1)` the value laws of the first bidder converge weakly to the point
mass at `2`, the receipt at the fixed price `2` is `0` along the sequence and `2` at the limit,
and the bound at every price above `1` holds along the sequence and at the limit. -/
example : Tendsto (fun n : ℕ => valueLawPM (curves (2 - 1 / ((n : ℝ) + 1)) 0)) atTop
      (𝓝 (valueLawPM (curves 2 0))) ∧
    (∀ n : ℕ, receipt (2 - 1 / ((n : ℝ) + 1)) 2 = 0) ∧ receipt 2 2 = 2 ∧
    (∀ n : ℕ, ∀ p > 1, receipt (2 - 1 / ((n : ℝ) + 1)) p ≤ 2) ∧ ∀ p > 1, receipt 2 p ≤ 2 := by
  have hpos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  refine ⟨?_, fun n => ?_, ?_, fun n => (feasible_iff (by norm_num)).2 (by linarith [hpos n]),
    (feasible_iff (by norm_num)).2 le_rfl⟩
  · refine tendsto_valueLawPM (fun n => measurability _ 0) (measurability 2 0)
      (Eventually.of_forall fun u => ?_)
    have ht : Tendsto (fun n : ℕ => 2 - 1 / ((n : ℝ) + 1)) atTop (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [curves] using ht.mul_const u
  · rw [receipt_of_one_lt (by norm_num), ite_eq_right (by linarith [hpos n])]
  · rw [receipt_of_one_lt (by norm_num), ite_eq_left le_rfl]

/-! ### Controls -/

/-- **Without compactness.** On the parameter set `(0, 1)`, every parameter meets the bound `10`,
and `t ↦ t` has no maximum. -/
example : ¬ ∃ t ∈ Ioo (0 : ℝ) 1 ∩ {t | ∀ p > 1,
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (curves t i)) ≤ 10},
    IsMaxOn id (Ioo (0 : ℝ) 1 ∩ {t | ∀ p > 1,
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (curves t i)) ≤ 10}) t := by
  have hF : Ioo (0 : ℝ) 1 ∩ {t | ∀ p > 1,
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (curves t i)) ≤ 10} = Ioo 0 1 := by
    refine inter_eq_left.2 fun t ht => ?_
    exact (feasible_iff (a := t) (by norm_num)).2 (by linarith [ht.2])
  rw [hF]
  rintro ⟨t, ht, hmax⟩
  have := hmax (show (t + 1) / 2 ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  simp only [mem_ofPred_eq, id] at this
  linarith [ht.2]

/-- A first bidder whose value jumps from `t` to `5` at `t = 2`. -/
noncomputable def jumpCurves (t : ℝ) : Fin 2 → ℝ → ℝ := curves (if t < 2 then t else 5)

/-- **Without weak continuity of the laws.** The feasible parameters of `[0, 5]` for the bound `2`
form `[0, 2)`, and `t ↦ t` has no maximum there. -/
example : ¬ ∃ t ∈ Icc (0 : ℝ) 5 ∩ {t | ∀ p > 1,
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (jumpCurves t i)) ≤ 2},
    IsMaxOn id (Icc (0 : ℝ) 5 ∩ {t | ∀ p > 1,
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (jumpCurves t i)) ≤ 2}) t := by
  have hF : Icc (0 : ℝ) 5 ∩ {t | ∀ p > 1,
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (jumpCurves t i)) ≤ 2} =
        Ico 0 2 := by
    ext t
    simp only [mem_inter_iff, mem_Icc, mem_Ico, mem_ofPred_eq, jumpCurves]
    rw [show (∀ p > (1 : ℝ), ∫ v, anonymousReceipt p v ∂Measure.pi
        (fun i => valueLaw (curves (if t < 2 then t else 5) i)) ≤ 2) ↔
        (if t < 2 then t else 5) ≤ 2 from feasible_iff (by norm_num)]
    by_cases h : t < 2
    · rw [ite_eq_left h]
      exact ⟨fun ⟨⟨h0, _⟩, _⟩ => ⟨h0, h⟩, fun ⟨h0, _⟩ => ⟨⟨h0, by linarith⟩, h.le⟩⟩
    · rw [ite_eq_right h]
      exact ⟨fun ⟨_, h5⟩ => by norm_num at h5, fun ⟨_, h2⟩ => absurd h2 h⟩
  rw [hF]
  rintro ⟨t, ht, hmax⟩
  have := hmax (show (t + 2) / 2 ∈ Ico (0 : ℝ) 2 from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  simp only [mem_ofPred_eq, id] at this
  linarith [ht.2]

/-- **Without continuity of the objective.** On the feasible set `[0, 2]`, the objective `t` for
`t < 2` and `0` at `t = 2` has no maximum. -/
example : ¬ ∃ t ∈ Icc (0 : ℝ) 5 ∩ {t | ∀ p > 1,
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (curves t i)) ≤ 2},
    IsMaxOn (fun t : ℝ => if t < 2 then t else 0) (Icc (0 : ℝ) 5 ∩ {t | ∀ p > 1,
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (curves t i)) ≤ 2}) t := by
  rw [feasibleSet]
  rintro ⟨t, ht, hmax⟩
  by_cases h : t < 2
  · have := hmax (show (t + 2) / 2 ∈ Icc (0 : ℝ) 2 from ⟨by linarith [ht.1], by linarith⟩)
    simp only [mem_ofPred_eq, ite_eq_left h, ite_eq_left (show (t + 2) / 2 < 2 by linarith)] at this
    linarith
  · have := hmax (show (1 : ℝ) ∈ Icc (0 : ℝ) 2 by norm_num)
    simp only [mem_ofPred_eq, ite_eq_right h, ite_eq_left (show (1 : ℝ) < 2 by norm_num)] at this
    linarith

/-- **Without a feasible parameter.** For the bound `-1` no parameter is feasible. -/
example : Icc (0 : ℝ) 5 ∩ {t | ∀ p > 1,
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (curves t i)) ≤ -1} = ∅ :=
  eq_empty_of_forall_notMem fun _ ht => not_feasible (by norm_num) ht.2

end RevenueCurveLawLimitTest

/--
info: 'MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.exists_isMaxOn_anonymousFeasible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isMaxOn_anonymousFeasible

/--
info: 'MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.tendsto_valueLawPM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_valueLawPM

/--
info: 'MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.continuous_valueLawPM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_valueLawPM
