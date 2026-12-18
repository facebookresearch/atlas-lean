/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.LinearBandit.SeededPolicy

/-!
# Seeded linear-bandit policy tests

Checks of runs and seeded policies of stochastic linear bandits on concrete instances: the actions
and rewards of a run whose second action reads the first reward; a policy that draws a fair seed
`r ∈ {0, 1}` and then always plays the basis vector `e_r` of `ℝ²`, which is `0`-replicable and has
expected regret `n / 2` for the parameter `e_0`; the trivial range `ρ ≥ 1`; the measurability of
runs; and a policy whose second action depends on the sign of its first reward, which is not
`1/4`-replicable when the noise is a fair random sign.
-/

namespace CSLibExtTest.MachineLearning.LinearBandit.SeededPolicyTests

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning.LinearBandit
open scoped ENNReal

/-! ## Runs -/

/-- In dimension `1`: play `1` at the first round and then the first reward. -/
noncomputable def readFirst : (t : ℕ) → History 1 t → Fin 1 → ℝ :=
  fun t h ↦ if ht : 0 < t then fun _ ↦ (h ⟨0, ht⟩).2 else fun _ ↦ 1

/-- With parameter `3` and noises `1, -1, 0, 0, …`, the first reward is `3 · 1 + 1 = 4`, the second
action is `4` and the second reward is `3 · 4 - 1 = 11`. -/
example : (run readFirst (fun _ ↦ 3) (fun t ↦ if t = 0 then 1 else if t = 1 then -1 else 0) 2
      0).2 = 4 ∧
    (run readFirst (fun _ ↦ 3) (fun t ↦ if t = 0 then 1 else if t = 1 then -1 else 0) 2 1).1 =
      (fun _ ↦ 4) ∧
    (run readFirst (fun _ ↦ 3) (fun t ↦ if t = 0 then 1 else if t = 1 then -1 else 0) 2
      1).2 = 11 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [run_apply_fst, run_apply_snd, readFirst, dotProduct] <;> norm_num

/-- The history of a run is a measurable function of the noise sequence. -/
example (θ : Fin 1 → ℝ) (n : ℕ) : Measurable fun η : ℕ → ℝ ↦ run readFirst θ η n := by
  have hG : ∀ t, Measurable fun p : Unit × History 1 t ↦ readFirst t p.2 := fun t ↦ by
    by_cases ht : 0 < t
    · simp only [readFirst, ht, ↓reduceDIte]
      fun_prop
    · simp only [readFirst, ht, ↓reduceDIte]
      exact measurable_const
  exact (measurable_run (G := fun _ ↦ readFirst) hG θ n).comp (measurable_prodMk_left (x := ()))

/-! ## A uniformly random fixed action -/

/-- The uniform law on the two seeds `0` and `1`. -/
noncomputable def fairSeed : Measure (Fin 2) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1

instance : IsProbabilityMeasure fairSeed :=
  ⟨by simp [fairSeed, ENNReal.inv_two_add_inv_two]⟩

/-- Draw a fair seed `r ∈ {0, 1}`, then play the basis vector `e_r` of `ℝ²` at every round, on the
action set `{e_0, e_1}`. -/
noncomputable def fixedAction : SeededPolicy (Fin 2) 2 {Pi.single 0 1, Pi.single 1 1} where
  seedLaw := fairSeed
  isProbabilityMeasure_seedLaw := inferInstance
  action r _ _ := Pi.single r 1
  action_mem r _ _ := by fin_cases r <;> simp
  measurable_action _ := (measurable_of_finite fun r : Fin 2 ↦ (Pi.single r 1 : Fin 2 → ℝ)).comp
    measurable_fst

/-- Its actions ignore the history, so it is `0`-replicable for every parameter and all noise
laws that are probability measures. -/
example (θ : Fin 2 → ℝ) (N : ℕ → Measure ℝ) [∀ t, IsProbabilityMeasure (N t)] (n : ℕ) :
    fixedAction.IsReplicable θ N n 0 :=
  fixedAction.isReplicable_zero_of_action_eq (fun _ _ _ _ ↦ rfl) θ N n

/-- Every seeded policy is `ρ`-replicable for `ρ ≥ 1`. -/
example (θ : Fin 2 → ℝ) (N : ℕ → Measure ℝ) (n : ℕ) : fixedAction.IsReplicable θ N n 1 :=
  fixedAction.isReplicable_of_one_le θ N n le_rfl

/-- For the parameter `e_0`, the best action is `e_0`, and half of the seeds play `e_1` at every
round: the expected regret at horizon `n` is `n / 2`. -/
example (N : ℕ → Measure ℝ) [∀ t, IsProbabilityMeasure (N t)] (n : ℕ) :
    fixedAction.expectedRegret (Pi.single 0 1) N n = n / 2 := by
  rw [fixedAction.expectedRegret_of_action_eq (g := fun r _ ↦ Pi.single r 1) (fun _ _ _ ↦ rfl)]
  have hsup : sSup ((fun b ↦ (Pi.single 0 1 : Fin 2 → ℝ) ⬝ᵥ b) ''
      {Pi.single 0 1, Pi.single 1 1}) = 1 := by
    rw [Set.image_pair]
    simp
  have hc : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  change n * sSup ((fun b ↦ (Pi.single 0 1 : Fin 2 → ℝ) ⬝ᵥ b) '' {Pi.single 0 1, Pi.single 1 1}) -
    ∫ r, ∑ _t : Fin n, (Pi.single 0 1 : Fin 2 → ℝ) ⬝ᵥ Pi.single r 1 ∂fairSeed = n / 2
  rw [hsup, fairSeed, integral_add_measure (Integrable.of_finite.smul_measure hc)
    (Integrable.of_finite.smul_measure hc), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp
  ring

/-! ## A policy that follows the sign of its first reward -/

/-- The law of a fair random sign, `±1` with probability `1/2` each. -/
noncomputable def signNoise : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1)

instance : IsProbabilityMeasure signNoise :=
  ⟨by simp [signNoise, ENNReal.inv_two_add_inv_two]⟩

/-- In dimension `1` and with a trivial seed: play `1` at the first round, and from then on `1` if
the first reward is nonnegative and `0` otherwise. -/
noncomputable def followSign : SeededPolicy Unit 1 Set.univ where
  seedLaw := Measure.dirac ()
  isProbabilityMeasure_seedLaw := inferInstance
  action _ t h := if ht : 0 < t then (if 0 ≤ (h ⟨0, ht⟩).2 then 1 else 0) else 1
  action_mem _ _ _ := Set.mem_univ _
  measurable_action t := by
    by_cases ht : 0 < t
    · simp only [ht, ↓reduceDIte]
      exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const
        measurable_const
    · simp only [ht, ↓reduceDIte]
      exact measurable_const

/-- With parameter `0`, the first reward is the first noise. Two executions play the same second
action only when their first noises have the same sign, which has probability `1/2` for fair random
signs: the policy is not `1/4`-replicable at horizon `2`. -/
example : ¬ followSign.IsReplicable 0 (fun _ ↦ signNoise) 2 (1 / 4) := by
  set Q := Measure.infinitePi fun _ : ℕ ↦ signNoise
  set B := {η : ℕ → ℝ | 0 ≤ η 0}
  have hBm : MeasurableSet B := measurableSet_le measurable_const (measurable_pi_apply 0)
  have hB : Q B = 2⁻¹ := by
    rw [show B = (fun η : ℕ → ℝ ↦ η 0) ⁻¹' Set.Ici 0 from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ici, Measure.infinitePi_map_eval]
    simp [signNoise, Measure.dirac_apply' _ measurableSet_Ici]
  have hBc : Q Bᶜ = 2⁻¹ := by rw [prob_compl_eq_one_sub hBm, hB, ENNReal.one_sub_inv_two]
  have hset : {p : (ℕ → ℝ) × (ℕ → ℝ) | ∀ t, (run (followSign.action ()) 0 p.1 2 t).1 =
      (run (followSign.action ()) 0 p.2 2 t).1} = B ×ˢ B ∪ Bᶜ ×ˢ Bᶜ := by
    ext p
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, run_apply_fst, run_apply_snd, followSign,
      Fin.isValue, Fin.val_zero, Fin.val_one, lt_irrefl, Nat.lt_add_one, ↓reduceDIte,
      zero_dotProduct, zero_add, true_and, Set.mem_union, Set.mem_prod, Set.mem_compl_iff, B]
    by_cases a : 0 ≤ p.1 0 <;> by_cases b : 0 ≤ p.2 0 <;> simp [a, b]
  intro h
  rw [SeededPolicy.IsReplicable] at h
  change ENNReal.ofReal (1 - 1 / 4) ≤ ∫⁻ r, _ ∂Measure.dirac () at h
  rw [lintegral_dirac, hset] at h
  have hbound : (Q.prod Q) (B ×ˢ B ∪ Bᶜ ×ˢ Bᶜ) ≤ 2⁻¹ := by
    calc (Q.prod Q) (B ×ˢ B ∪ Bᶜ ×ˢ Bᶜ) ≤ (Q.prod Q) (B ×ˢ B) + (Q.prod Q) (Bᶜ ×ˢ Bᶜ) :=
          measure_union_le _ _
      _ = 2⁻¹ := by
          rw [Measure.prod_prod, Measure.prod_prod, hB, hBc, ← mul_add,
            ENNReal.inv_two_add_inv_two, mul_one]
  have h2 := h.trans hbound
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h2
  norm_num at h2

end CSLibExtTest.MachineLearning.LinearBandit.SeededPolicyTests
