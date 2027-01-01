/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.OptimalReturnLaw
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the existence of optimal laws of the return

* Attainment can fail without semicontinuity: in a process with a state where one
  may wait (reward `0`) or stop (reward `1`, then an absorbing state with reward `0`), with
  `γ = 1/2`, the objective `K(μ) = ∫ f dμ` with `f(0) = -1` and `f(y) = -min(|y|, 1)` otherwise
  is negative for every policy, while stopping at time `T` gives `-(1/2)^T`.
* An optimal policy may need to randomize: after one decision with returns `0` and `1`, the
  objective `-|mean - 1/2|` is at most `0`; it is `0` for the policy that plays both actions with
  probability `1/2`, and exactly for the policies whose first action has probability `1/2`; it
  is `-1/2` for both deterministic first actions.
-/

open Finset MeasureTheory Filter Topology Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.Algorithms.Lean.MDP.OptimalReturnLaw

/-! ### Almost every trajectory has histories of positive mass -/

variable {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S] [MeasurableSpace A] [MeasurableSingletonClass A]

-- Almost every trajectory has histories of positive mass at all times.
theorem ae_law_ne_zero {available : S → Set A} (M : MDP S A ℝ) (hM : M.Stochastic)
    (π : HistoryPolicy available) (s₀ : S) :
    ∀ᵐ ω ∂HistoryPolicy.trajectoryMeasure M hM π s₀,
      ∀ t, HistoryPolicy.law M hM π s₀ t (History.ofTrajectory ω t) ≠ 0 := by
  rw [ae_all_iff]
  intro t
  rw [ae_iff]
  simp only [ne_eq, not_not]
  refine measure_mono_null (t := ⋃ h ∈ univ.filter fun h => HistoryPolicy.law M hM π s₀ t h = 0,
    {ω | History.ofTrajectory ω t = h}) (fun ω hω => ?_) ?_
  · simp only [Set.mem_iUnion, mem_filter, mem_univ, true_and]
    exact ⟨_, hω, rfl⟩
  · refine (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun h hh => ?_
    rw [HistoryPolicy.trajectoryMeasure_ofTrajectory_eq]
    exact (mem_filter.1 hh).2

omit [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
  [MeasurableSingletonClass A] in
-- A history of positive mass: its initial state, and its actions and transitions have positive
-- probability.
theorem step_of_law_ne_zero {available : S → Set A} (M : MDP S A ℝ) (hM : M.Stochastic)
    (π : HistoryPolicy available) (s₀ : S) (ω : ℕ → S × A)
    (hω : ∀ t, HistoryPolicy.law M hM π s₀ t (History.ofTrajectory ω t) ≠ 0) :
    (ω 0).1 = s₀ ∧ ∀ t, π.actionLaw t (History.ofTrajectory ω t) (ω t).2 ≠ 0 ∧
      M.prob (ω t).1 (ω t).2 (ω (t + 1)).1 ≠ 0 := by
  have hreal : ∀ t, (HistoryPolicy.law M hM π s₀ t (History.ofTrajectory ω t)).toReal ≠ 0 :=
    fun t => ENNReal.toReal_ne_zero.2 ⟨hω t, PMF.apply_ne_top _ _⟩
  refine ⟨?_, fun t => ?_⟩
  · have h0 := hreal 0
    rw [HistoryPolicy.law_toReal_apply, HistoryPolicy.weight, HistoryPolicy.factors,
      History.origin, List.prod_nil, mul_one] at h0
    by_contra hne
    exact h0 (by simp only [ite_eq_right_iff, one_ne_zero, imp_false]; exact hne)
  · have h := hreal (t + 1)
    change (HistoryPolicy.law M hM π s₀ (t + 1)
      (History.ofTrajectory ω t, (ω t).2, (ω (t + 1)).1)).toReal ≠ 0 at h
    rw [HistoryPolicy.law_toReal_apply_succ, History.last_ofTrajectory] at h
    refine ⟨fun h0 => h ?_, fun h0 => h ?_⟩
    · rw [h0, ENNReal.toReal_zero, mul_zero, zero_mul]
    · rw [h0, mul_zero]

/-! ### Attainment can fail without semicontinuity -/

/-- The process with a state `0` where action `0` waits (reward `0`) and action `1` stops
(reward `1`), and an absorbing state `1` with reward `0`. -/
noncomputable def stopMDP : MDP (Fin 2) (Fin 2) ℝ where
  reward s a := if s = 0 ∧ a = 1 then 1 else 0
  prob s a y := if s = 0 ∧ a = 0 then (if y = 0 then 1 else 0) else (if y = 1 then 1 else 0)

theorem stopMDP_stochastic : stopMDP.Stochastic := by
  refine ⟨fun s a y => ?_, fun s a => ?_⟩
  · simp only [stopMDP]
    split_ifs <;> norm_num
  · fin_cases s <;> fin_cases a <;> simp [stopMDP]

/-- The utility: `-1` at `0` and `-min(|y|, 1)` elsewhere; it is not upper semicontinuous at
`0`. -/
noncomputable def f (y : ℝ) : ℝ := if y = 0 then -1 else -min |y| 1

theorem f_neg (y : ℝ) : f y < 0 := by
  unfold f
  split_ifs with h
  · norm_num
  · exact neg_neg_of_pos (lt_min (abs_pos.2 h) one_pos)

theorem measurable_f : Measurable f :=
  Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

theorem abs_f_le (y : ℝ) : |f y| ≤ 1 := by
  unfold f
  split_ifs
  · norm_num
  · rw [abs_neg, abs_of_nonneg (le_min (abs_nonneg y) zero_le_one)]
    exact min_le_right _ _

/-- The policy that waits until time `T` and stops at time `T`. -/
noncomputable def stopAt (T : ℕ) : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set (Fin 2))) where
  actionLaw t _ := PMF.pure (if t = T then 1 else 0)
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

-- The trajectory of `stopAt T`.
theorem stopAt_trajectory (T : ℕ) (ω : ℕ → Fin 2 × Fin 2)
    (hω : ∀ t, HistoryPolicy.law stopMDP stopMDP_stochastic (stopAt T) 0 t
      (History.ofTrajectory ω t) ≠ 0) :
    ∀ t, (ω t).1 = (if t ≤ T then 0 else 1) ∧ (ω t).2 = (if t = T then 1 else 0) := by
  obtain ⟨h0, hstep⟩ := step_of_law_ne_zero stopMDP stopMDP_stochastic (stopAt T) 0 ω hω
  have hact : ∀ t, (ω t).2 = (if t = T then 1 else 0) := fun t => by
    have := (hstep t).1
    simp only [stopAt, PMF.pure_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at this
    exact this
  intro t
  refine ⟨?_, hact t⟩
  induction t with
  | zero => simp [h0]
  | succ t ih =>
    have hp := (hstep t).2
    rw [ih, hact t] at hp
    simp only [stopMDP] at hp
    by_cases htT : t + 1 ≤ T
    · have h1 : t ≤ T := by omega
      have h2 : t ≠ T := by omega
      simp only [htT, h1, h2, ↓reduceIte] at hp ⊢
      simpa using hp
    · by_cases ht : t = T
      · subst ht
        simp only [htT, le_refl, ↓reduceIte, Fin.isValue] at hp ⊢
        simpa using hp
      · have h1 : ¬ t ≤ T := by omega
        simp only [htT, h1, ↓reduceIte] at hp ⊢
        simpa using hp

/-- **Attainment can fail without semicontinuity.** In the stopping process with
`γ = 1/2`, the objective `K(μ) = ∫ f dμ` is negative for every policy, and stopping at time `T`
gives `-(1/2)^T`; so its supremum `0` is not attained. -/
example (η : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set (Fin 2))) → ProbabilityMeasure ℝ)
    (hη : ∀ π, (η π : Measure ℝ) =
      (HistoryPolicy.trajectoryMeasure stopMDP stopMDP_stochastic π 0).map
        fun ω => ∑' t, (1 / 2 : ℝ) ^ t * stopMDP.reward (ω t).1 (ω t).2) :
    (∀ π, ∫ y, f y ∂(η π : Measure ℝ) < 0) ∧
      ∀ T : ℕ, ∫ y, f y ∂(η (stopAt T) : Measure ℝ) = -(1 / 2) ^ T := by
  constructor
  · intro π
    have hint : Integrable (fun y => -f y) (η π : Measure ℝ) :=
      Integrable.of_bound measurable_f.neg.aestronglyMeasurable 1
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_neg]; exact abs_f_le y)
    have hpos : 0 < ∫ y, -f y ∂(η π : Measure ℝ) := by
      refine (integral_pos_iff_support_of_nonneg (fun y => (neg_pos.2 (f_neg y)).le) hint).2 ?_
      rw [Function.support_eq_univ fun y => (neg_pos.2 (f_neg y)).ne', measure_univ]
      exact one_pos
    rw [integral_neg] at hpos
    linarith
  · intro T
    have hG : ∀ᵐ ω ∂HistoryPolicy.trajectoryMeasure stopMDP stopMDP_stochastic (stopAt T) 0,
        ∑' t, (1 / 2 : ℝ) ^ t * stopMDP.reward (ω t).1 (ω t).2 = (1 / 2) ^ T := by
      filter_upwards [ae_law_ne_zero stopMDP stopMDP_stochastic (stopAt T) 0] with ω hω
      have htraj := stopAt_trajectory T ω hω
      have hr : ∀ t, (1 / 2 : ℝ) ^ t * stopMDP.reward (ω t).1 (ω t).2 =
          if t = T then (1 / 2) ^ T else 0 := fun t => by
        rw [(htraj t).1, (htraj t).2]
        by_cases ht : t = T
        · subst ht
          simp [stopMDP]
        · simp [stopMDP, ht]
      simp only [hr]
      exact tsum_ite_eq T _
    have hmeas : AEMeasurable (fun ω : ℕ → Fin 2 × Fin 2 =>
        ∑' t, (1 / 2 : ℝ) ^ t * stopMDP.reward (ω t).1 (ω t).2)
        (HistoryPolicy.trajectoryMeasure stopMDP stopMDP_stochastic (stopAt T) 0) :=
      aemeasurable_const.congr (hG.mono fun ω hω => hω.symm)
    rw [hη, integral_map hmeas measurable_f.aestronglyMeasurable,
      integral_congr_ae (hG.mono fun ω hω => congrArg f hω), integral_const, probReal_univ,
      one_smul, f]
    simp only [pow_ne_zero T (by norm_num : (1 / 2 : ℝ) ≠ 0), ↓reduceIte]
    rw [abs_of_nonneg (pow_nonneg (by norm_num) T),
      min_eq_left (pow_le_one₀ (by norm_num) (by norm_num))]

/-- **With a continuous utility the supremum is attained.** For a bounded continuous utility `g`,
the objective `μ ↦ ∫ g dμ` is continuous for the weak convergence, so by the first item of the
theorem some policy of the stopping process maximizes `∫ g dη^π`. -/
example (η : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set (Fin 2))) → ProbabilityMeasure ℝ)
    (hη : ∀ π, (η π : Measure ℝ) =
      (HistoryPolicy.trajectoryMeasure stopMDP stopMDP_stochastic π 0).map
        fun ω => ∑' t, (1 / 2 : ℝ) ^ t * stopMDP.reward (ω t).1 (ω t).2)
    (g : BoundedContinuousFunction ℝ ℝ) :
    ∃ π, ∀ π', ∫ y, g y ∂(η π' : Measure ℝ) ≤ ∫ y, g y ∂(η π : Measure ℝ) :=
  (exists_optimal_return_law stopMDP stopMDP_stochastic (by norm_num) (by norm_num) 0 η hη).1
    (fun μ => ∫ y, g y ∂(μ : Measure ℝ))
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).upperSemicontinuous
      |>.upperSemicontinuousOn _)

/-! ### An optimal policy may need to randomize -/

/-- One decision at state `0`: action `a` earns `a`; every transition goes to the absorbing
state `1`, with reward `0`. -/
noncomputable def coinMDP : MDP (Fin 2) (Fin 2) ℝ where
  reward s a := if s = 0 ∧ a = 1 then 1 else 0
  prob _ _ y := if y = 1 then 1 else 0

theorem coinMDP_stochastic : coinMDP.Stochastic := by
  refine ⟨fun s a y => ?_, fun s a => ?_⟩
  · simp only [coinMDP]
    split_ifs <;> norm_num
  · simp [coinMDP]

-- The mean of the return is the probability of the action `1` at the start.
theorem integral_coin (η : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set (Fin 2))) →
      ProbabilityMeasure ℝ)
    (hη : ∀ π, (η π : Measure ℝ) =
      (HistoryPolicy.trajectoryMeasure coinMDP coinMDP_stochastic π 0).map
        fun ω => ∑' t, (1 / 2 : ℝ) ^ t * coinMDP.reward (ω t).1 (ω t).2)
    (π : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set (Fin 2)))) :
    ∫ y, y ∂(η π : Measure ℝ) = (π.actionLaw 0 0 1).toReal := by
  set g : History (Fin 2) (Fin 2) 1 → ℝ := fun h => coinMDP.reward h.1 h.2.1
  have hG : ∀ᵐ ω ∂HistoryPolicy.trajectoryMeasure coinMDP coinMDP_stochastic π 0,
      ∑' t, (1 / 2 : ℝ) ^ t * coinMDP.reward (ω t).1 (ω t).2 = g (History.ofTrajectory ω 1) := by
    filter_upwards [ae_law_ne_zero coinMDP coinMDP_stochastic π 0] with ω hω
    obtain ⟨h0, hstep⟩ := step_of_law_ne_zero coinMDP coinMDP_stochastic π 0 ω hω
    have hz : ∀ t, (ω (t + 1)).1 = 1 := fun t => by
      have := (hstep t).2
      simp only [coinMDP, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at this
      exact this
    have hr : ∀ t, (1 / 2 : ℝ) ^ t * coinMDP.reward (ω t).1 (ω t).2 =
        if t = 0 then coinMDP.reward (ω 0).1 (ω 0).2 else 0 := fun t => by
      cases t with
      | zero => simp
      | succ t => simp [coinMDP, hz t]
    simp only [hr]
    rw [tsum_ite_eq]
    rfl
  have hmeas : AEMeasurable (fun ω : ℕ → Fin 2 × Fin 2 =>
      ∑' t, (1 / 2 : ℝ) ^ t * coinMDP.reward (ω t).1 (ω t).2)
      (HistoryPolicy.trajectoryMeasure coinMDP coinMDP_stochastic π 0) :=
    (HistoryPolicy.measurable_comp_ofTrajectory 1 g).aemeasurable.congr
      (hG.mono fun ω hω => hω.symm)
  rw [hη, integral_map (f := fun y : ℝ => y) hmeas measurable_id.aestronglyMeasurable,
    integral_congr_ae hG,
    HistoryPolicy.integral_comp_ofTrajectory]
  have hl0 : ∀ s : Fin 2, (HistoryPolicy.law coinMDP coinMDP_stochastic π 0 0 s).toReal =
      if s = 0 then 1 else 0 := fun s => by
    rw [HistoryPolicy.law_toReal_apply, HistoryPolicy.weight, HistoryPolicy.factors,
      History.origin, List.prod_nil, mul_one]
  have hl1 : ∀ s a y : Fin 2, (HistoryPolicy.law coinMDP coinMDP_stochastic π 0 1
      (s, a, y)).toReal = (if s = 0 then 1 else 0) * (π.actionLaw 0 s a).toReal *
        (if y = 1 then 1 else 0) := fun s a y => by
    rw [HistoryPolicy.law_toReal_apply_succ, hl0]
    rfl
  change ∑ h : Fin 2 × (Fin 2 × Fin 2), (HistoryPolicy.law coinMDP coinMDP_stochastic π 0 1
    h).toReal * coinMDP.reward h.1 h.2.1 = _
  simp only [Fintype.sum_prod_type, hl1]
  simp only [coinMDP, Fin.sum_univ_two]
  norm_num

/-- **An optimal policy may need to randomize.** With the objective `K(μ) = -|mean(μ) - 1/2|`,
every policy has `K(η^π) ≤ 0`, with equality exactly when its first action is `1` with
probability `1/2`, and both deterministic first actions give `-1/2`. -/
example (η : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set (Fin 2))) → ProbabilityMeasure ℝ)
    (hη : ∀ π, (η π : Measure ℝ) =
      (HistoryPolicy.trajectoryMeasure coinMDP coinMDP_stochastic π 0).map
        fun ω => ∑' t, (1 / 2 : ℝ) ^ t * coinMDP.reward (ω t).1 (ω t).2)
    (π : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set (Fin 2)))) :
    -|∫ y, y ∂(η π : Measure ℝ) - 1 / 2| ≤ 0 ∧
      (-|∫ y, y ∂(η π : Measure ℝ) - 1 / 2| = 0 ↔ (π.actionLaw 0 0 1).toReal = 1 / 2) ∧
      (∀ a, π.actionLaw 0 0 = PMF.pure a → -|∫ y, y ∂(η π : Measure ℝ) - 1 / 2| = -1 / 2) := by
  rw [integral_coin η hη π]
  refine ⟨neg_nonpos.2 (abs_nonneg _), ⟨fun h => ?_, fun h => by rw [h]; norm_num⟩,
    fun a ha => ?_⟩
  · have := abs_eq_zero.1 (neg_eq_zero.1 h)
    linarith
  · rw [ha, PMF.pure_apply]
    fin_cases a <;> norm_num

/-- The policy that plays both actions with probability `1/2` after every history. -/
noncomputable def fairPolicy : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set (Fin 2))) where
  actionLaw _ _ := PMF.ofFintype (fun _ => 2⁻¹) (by
    rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

/-- **The fair policy is optimal.** It gives `K(η^π) = 0`, the largest value, so the maximum is
attained, and only by the policies whose first action is `1` with probability `1/2`. -/
example (η : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set (Fin 2))) → ProbabilityMeasure ℝ)
    (hη : ∀ π, (η π : Measure ℝ) =
      (HistoryPolicy.trajectoryMeasure coinMDP coinMDP_stochastic π 0).map
        fun ω => ∑' t, (1 / 2 : ℝ) ^ t * coinMDP.reward (ω t).1 (ω t).2) :
    -|∫ y, y ∂(η fairPolicy : Measure ℝ) - 1 / 2| = 0 ∧
      ∀ π, -|∫ y, y ∂(η π : Measure ℝ) - 1 / 2| ≤
        -|∫ y, y ∂(η fairPolicy : Measure ℝ) - 1 / 2| := by
  have h0 : -|∫ y, y ∂(η fairPolicy : Measure ℝ) - 1 / 2| = 0 := by
    rw [integral_coin η hη fairPolicy]
    simp only [fairPolicy, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  refine ⟨h0, fun π => ?_⟩
  rw [h0]
  exact neg_nonpos.2 (abs_nonneg _)

end CSLibExtTest.Algorithms.Lean.MDP.OptimalReturnLaw
