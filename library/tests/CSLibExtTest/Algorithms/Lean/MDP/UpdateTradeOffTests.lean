/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.UpdateTradeOff
import Mathlib.Tactic

/-!
# Variance, contraction and bias of an evaluation update: tests

* The rule that keeps the present estimate `q`: its variance is `0` and its contraction rate is
  `1`, so for one of the two rewards `2 R / (1 - γ)` plus its bias is at least
  `(1 - δ) R d_y(O) / (1 - γ)`.
* A rule that observes no reward (`Z = ∅`, so `δ = 0`) and the set `O = {y}`: for one of the two
  rewards `± R 1_{y}` the mean error is at least `R`, since `d_y({y}) ≥ 1 - γ`.
* The rule that observes every reward and returns `Q_r`: it is local, its error is `0`, and
  with `δ = 1` the lower bound is `0`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.UpdateTradeOffTests

open Finset Matrix MeasureTheory ProbabilityTheory Cslib.Algorithms.Lean.MarkovDecision
  Cslib.Algorithms.Lean.MarkovDecision.Simplex

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {K : Matrix Y Y ℝ} (hK : K ∈ rowStochastic ℝ Y)
  {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

include hK hγ0 hγ1 in
/-- The rule that keeps `q`: for one of the two rewards `± R 1_O`, `2 R / (1 - γ)` plus the bias
`‖Q̃ - Q_r‖` is at least `(1 - δ) R d_y(O) / (1 - γ)`, for every `Q̃` of norm at most
`R / (1 - γ)`. -/
theorem keep_tradeOff {Z : Ω → Set Y} (q : Y → ℝ) {R δ : ℝ} (hR : 0 ≤ R) {O : Finset Y}
    (hδ : μ.real {ω | ∃ y ∈ O, y ∈ Z ω} ≤ δ) (hq : ‖q‖ ≤ R / (1 - γ)) (Qt : Y → ℝ)
    (hQt : ‖Qt‖ ≤ R / (1 - γ)) (y : Y) :
    (1 - δ) * R * occupancyOn hK hγ0 hγ1 y O / (1 - γ) ≤
        2 * R / (1 - γ) + ‖Qt - mrpValue K hK hγ0 hγ1 (rewardOn O R)‖ ∨
      (1 - δ) * R * occupancyOn hK hγ0 hγ1 y O / (1 - γ) ≤
        2 * R / (1 - γ) + ‖Qt - mrpValue K hK hγ0 hγ1 (rewardOn O (-R))‖ := by
  have hloc : ∀ (r r' : Y → ℝ) (ω : Ω), (∀ y ∈ Z ω, r y = r' y) →
      (fun _ _ ↦ q : (Y → ℝ) → Ω → Y → ℝ) r ω = (fun _ _ ↦ q) r' ω := fun _ _ _ _ ↦ rfl
  have hU : ∀ (r : Y → ℝ) y, MemLp (fun ω ↦ (fun _ _ ↦ q : (Y → ℝ) → Ω → Y → ℝ) r ω y) 2 μ :=
    fun _ y ↦ memLp_const (q y)
  have hmean : ∀ r : Y → ℝ, (fun y ↦ ∫ _ω, (fun _ _ ↦ q : (Y → ℝ) → Ω → Y → ℝ) r _ω y ∂μ) = q :=
    fun r ↦ by funext y; simp
  have hc : ∀ r : Y → ℝ,
      ‖(fun y ↦ ∫ ω, (fun _ _ ↦ q : (Y → ℝ) → Ω → Y → ℝ) r ω y ∂μ) - Qt‖ ≤ 1 * ‖q - Qt‖ :=
    fun r ↦ by rw [hmean r, one_mul]
  have hvar : ∑ y', variance (fun _ : Ω ↦ q y') μ = 0 :=
    sum_eq_zero fun y' _ ↦ by
      rw [variance_eq_integral aemeasurable_const]
      simp
  have h := (variance_add_contraction_add_bias_ge hK hγ0 hγ1 hloc hU).2.2 q Qt Qt 1 1 hR hδ
    hq
    hQt hQt zero_le_one zero_le_one (hc (rewardOn O R)) (hc (rewardOn O (-R))) y
  rw [hvar, Real.sqrt_zero, zero_add, mul_one] at h
  exact h

include hK hγ0 hγ1 in
/-- A local rule that observes no reward: for one of the two rewards `± R 1_{y}`, the mean error
at the pair `y` itself is at least `R`. -/
theorem error_ge_of_observes_nothing {U : (Y → ℝ) → Ω → Y → ℝ}
    (hloc : ∀ (r r' : Y → ℝ) (ω : Ω), (∀ y ∈ (∅ : Set Y), r y = r' y) → U r ω = U r' ω)
    (hU : ∀ r y, MemLp (fun ω ↦ U r ω y) 2 μ) {R : ℝ} (hR : 0 ≤ R) (y : Y) :
    R ≤ ∫ ω, ‖U (rewardOn {y} R) ω - mrpValue K hK hγ0 hγ1 (rewardOn {y} R)‖ ∂μ ∨
      R ≤ ∫ ω, ‖U (rewardOn {y} (-R)) ω -
        mrpValue K hK hγ0 hγ1 (rewardOn {y} (-R))‖ ∂μ := by
  have hδ : μ.real {ω : Ω | ∃ y' ∈ ({y} : Finset Y), y' ∈ (∅ : Set Y)} ≤ 0 := by simp
  have h := (variance_add_contraction_add_bias_ge (Z := fun _ ↦ ∅) hK hγ0 hγ1 hloc hU).1 hR hδ y
  have hd : 1 - γ ≤ occupancyOn hK hγ0 hγ1 y {y} := by
    simp only [occupancyOn, sum_singleton]
    exact one_sub_le_visitation_self hK hγ0 hγ1 y
  have h1γ : 0 < 1 - γ := by linarith
  have hb : R ≤ (1 - 0) * R * occupancyOn hK hγ0 hγ1 y {y} / (1 - γ) := by
    rw [le_div_iff₀ h1γ, sub_zero, one_mul]
    exact mul_le_mul_of_nonneg_left hd hR
  rcases h with h | h
  · exact Or.inl (hb.trans h)
  · exact Or.inr (hb.trans h)

omit [IsProbabilityMeasure μ] in
include hK hγ0 hγ1 in
/-- The rule that observes every reward and returns `Q_r` is local, and its error is `0`;
accordingly, with `δ = 1` the lower bound `(1 - δ) R d_y(O) / (1 - γ)` is `0`. -/
theorem exact_rule (R : ℝ) (O : Finset Y) (y : Y) :
    (∀ (r r' : Y → ℝ) (_ω : Ω), (∀ y ∈ (Set.univ : Set Y), r y = r' y) →
      mrpValue K hK hγ0 hγ1 r = mrpValue K hK hγ0 hγ1 r') ∧
    (∀ r : Y → ℝ, ∫ _ω, ‖mrpValue K hK hγ0 hγ1 r - mrpValue K hK hγ0 hγ1 r‖ ∂μ = 0) ∧
    (1 - 1) * R * occupancyOn hK hγ0 hγ1 y O / (1 - γ) = 0 := by
  refine ⟨fun r r' _ω h ↦ ?_, fun r ↦ by simp, by ring⟩
  congr 1
  funext y'
  exact h y' (Set.mem_univ y')

end CSLibExtTest.Algorithms.Lean.MDP.UpdateTradeOffTests
