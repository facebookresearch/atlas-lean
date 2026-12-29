/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.SampleComplexityOfExploration
import all CSLibExt.Algorithms.Lean.MDP.SampleComplexityOfExploration

/-!
# Tests for the sample complexity of exploration

One state and one action, with reward `1/2` surely:

* every learning algorithm takes the only action with probability `1` after every history;
* for every discount `0 ≤ γ < 1`, the value of the only stationary policy is the optimal value;
* every learning algorithm has sample complexity `0` on every run, for every discount
  `0 ≤ γ < 1` and every `ε ≥ 0`.

One state and two actions `0` and `1`, paying `0` and `1` surely:

* with discount `1/2`, the stationary policy that always takes action `a` has value `2 a`, for
  `a = 0, 1`;
* with discount `1/2`, the algorithm that always takes action `1` has continuation value `2`
  after every history.

The algorithm that always takes action `0`, on every number of states, every positive number of
actions and all inputs `γ`, `ε` and `δ`, is not PAC-MDP.
-/

public section

namespace Cslib.Algorithms.Lean.MarkovDecision.SampleComplexityOfExplorationTests

open MeasureTheory ProbabilityTheory

/-- One state and one action, with reward `1/2` surely. -/
noncomputable def oneArm : RewardMDP Unit Unit where
  reward _ _ := 1 / 2
  prob _ _ _ := 1
  stochastic := ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp⟩
  rewardLaw _ _ := Measure.dirac (1 / 2)
  isProbabilityMeasure_rewardLaw _ _ := inferInstance
  ae_mem_Icc_rewardLaw _ _ := by
    rw [ae_dirac_iff (p := fun r => r ∈ Set.Icc (0 : ℝ) 1) measurableSet_Icc]
    norm_num
  integral_rewardLaw _ _ := integral_dirac _ _

-- Every action law on the only action is the point mass at it.
private theorem actionKernel_eq_dirac (ρ : RewardHistoryPolicy Unit Unit) (t : ℕ)
    (x : Π i : Finset.Iic t, RunPoint Unit Unit i) : ρ.actionKernel t x = Measure.dirac () := by
  ext s hs
  rcases Set.eq_empty_or_nonempty s with rfl | hne
  · simp
  · rw [hne.eq_univ]
    simp

-- The value of the only policy is the optimal value.
private theorem policyValue_eq_optimalValue {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    policyValue oneArm.toMDP γ oneArm.stochastic hγ0 hγ1 (fun _ => ()) =
      optimalValue oneArm.toMDP γ oneArm.stochastic hγ0 hγ1 := by
  refine (eq_policyValue_of_policyBellman_eq _ hγ0 hγ1 _ ?_).symm
  conv_rhs => rw [← bellman_optimalValue oneArm.stochastic hγ0 hγ1]
  funext s
  simp [policyBellman, bellman]

-- Every learning algorithm has sample complexity `0`: it takes the only action, whose stationary
-- policy has the optimal value (`RewardMDP.sampleComplexity_eq_zero_of_policyValue_eq`).
example (ρ : RewardHistoryPolicy Unit Unit) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {ε : ℝ}
    (hε : 0 ≤ ε) (ω : Π n, RunPoint Unit Unit n) : oneArm.sampleComplexity γ hγ0 hγ1 ρ ε ω = 0 :=
  RewardMDP.sampleComplexity_eq_zero_of_policyValue_eq hγ0 hγ1
    (policyValue_eq_optimalValue hγ0 hγ1) (fun t x => actionKernel_eq_dirac ρ t x) hε ω

/-- One state and two actions: action `a` pays `a` surely, for `a = 0, 1`. -/
noncomputable def coinMDP : RewardMDP (Fin 1) (Fin 2) where
  reward _ a := (a.val : ℝ)
  prob _ _ _ := 1
  stochastic := ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp⟩
  rewardLaw _ a := Measure.dirac (a.val : ℝ)
  isProbabilityMeasure_rewardLaw _ _ := inferInstance
  ae_mem_Icc_rewardLaw _ a := by
    rw [ae_dirac_iff (p := fun r => r ∈ Set.Icc (0 : ℝ) 1) measurableSet_Icc]
    fin_cases a <;> simp
  integral_rewardLaw _ _ := integral_dirac _ _

-- The values of the two stationary policies with discount `1/2`: `a / (1 - 1/2) = 2 a`.
private theorem coinMDP_policyValue (a : Fin 2) :
    policyValue coinMDP.toMDP (1 / 2) coinMDP.stochastic (by norm_num) (by norm_num)
      (fun _ => a) = fun _ => 2 * (a.val : ℝ) := by
  refine (eq_policyValue_of_policyBellman_eq _ _ _ _ (funext fun s => ?_)).symm
  simp only [policyBellman, qValue, coinMDP, Finset.univ_unique, Finset.sum_singleton]
  ring

/-- The learning algorithm on `coinMDP` that always takes action `1`. -/
noncomputable def alwaysOne : RewardHistoryPolicy (Fin 1) (Fin 2) :=
  ⟨fun _ => Kernel.const _ (Measure.dirac 1), fun _ => inferInstance⟩

-- With discount `1/2`, continuing `alwaysOne` after any history is worth `2`.
example (t : ℕ) (x : Π i : Finset.Iic t, RunPoint (Fin 1) (Fin 2) i) :
    coinMDP.continuationValue (1 / 2) alwaysOne t x = 2 := by
  rw [RewardMDP.continuationValue_eq_policyValue (σ := fun _ => 1) (by norm_num) (by norm_num)
    (fun _ _ => rfl), coinMDP_policyValue]
  norm_num

/-- The learning algorithm that always takes action `0`, whatever its inputs. -/
noncomputable def alwaysZero :
    (n m : ℕ) → [NeZero m] → ℝ → ℝ → ℝ → RewardHistoryPolicy (Fin n) (Fin m) :=
  fun _ _ _ _ _ _ => ⟨fun _ => Kernel.const _ (Measure.dirac 0), fun _ => inferInstance⟩

-- The algorithm that always takes action `0` is not PAC-MDP. Witness: `coinMDP`, discount `1/2`,
-- `ε = δ = 1/2` and start state `0`. There its continuation value is `0` after every history and
-- the optimal value is at least `2`, so its sample complexity is infinite on every run (`htop`),
-- while `IsPACMDP` would give probability at least `1/2` to a natural-number count.
example : ¬IsPACMDP alwaysZero := by
  rintro ⟨p, hp⟩
  have hγ0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have h := hp 1 2 coinMDP (1 / 2) hγ0 hγ1 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) 0
  have hopt (s : Fin 1) :
      (2 : ℝ) ≤ optimalValue coinMDP.toMDP (1 / 2) coinMDP.stochastic hγ0 hγ1 s := by
    have hle := policyValue_le_optimalValue coinMDP.stochastic hγ0 hγ1 (fun _ => 1) s
    rw [coinMDP_policyValue] at hle
    norm_num at hle
    exact hle
  have htop (ω : Π n, RunPoint (Fin 1) (Fin 2) n) :
      coinMDP.sampleComplexity (1 / 2) hγ0 hγ1 (alwaysZero 1 2 (1 / 2) (1 / 2) (1 / 2))
        (1 / 2) ω = ⊤ := by
    rw [RewardMDP.sampleComplexity, Set.encard_eq_top_iff]
    refine Set.infinite_univ.mono fun t _ => ?_
    rw [Set.mem_ofPred_eq, RewardMDP.continuationValue_eq_policyValue (σ := fun _ => 0) hγ0 hγ1
      (fun _ _ => rfl), coinMDP_policyValue]
    norm_num
    linarith [hopt (RunPoint.state t (ω t))]
  simp only [htop] at h
  norm_num at h

end Cslib.Algorithms.Lean.MarkovDecision.SampleComplexityOfExplorationTests
