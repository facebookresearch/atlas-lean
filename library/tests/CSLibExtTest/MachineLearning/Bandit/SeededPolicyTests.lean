/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.SeededPolicy
import CSLibExtTest.MachineLearning.Bandit.CanonicalModelTests

/-!
# Seeded bandit policy tests

Checks of seeded policies on concrete instances: the kernels of the policy of a seed; a policy that
draws a fair seed `r ∈ {0, 1}` and then always pulls arm `r`, which is `0`-replicable on every
two-armed bandit and has expected regret `n / 2` on a bandit whose arms pay `0` and `1`; the
trivial range `ρ ≥ 1`; and a policy whose second arm depends on its first reward, which is not
`1/4`-replicable on a bandit whose first arm pays a fair coin.
-/

namespace CSLibExtTest.MachineLearning.Bandit.SeededPolicyTests

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning.Bandit
open scoped ENNReal

/-! ## A uniformly random fixed arm -/

/-- The uniform law on the two seeds `0` and `1`. -/
noncomputable def fairSeed : Measure (Fin 2) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1

instance : IsProbabilityMeasure fairSeed :=
  ⟨by simp [fairSeed, ENNReal.inv_two_add_inv_two]⟩

/-- Draw a fair seed `r ∈ {0, 1}`, then pull arm `r` at every round. -/
noncomputable def fixedArm : SeededPolicy (Fin 2) 2 where
  seedLaw := fairSeed
  isProbabilityMeasure_seedLaw := inferInstance
  arm r _ _ := r
  measurable_arm _ := measurable_fst

/-- The policy of the seed `r` puts mass `1` on arm `r` after every history. -/
example (r : Fin 2) (t : ℕ) (h : History 2 t) :
    (fixedArm.policy r).kernel t h = Measure.dirac r := by
  rw [SeededPolicy.policy_kernel, Kernel.deterministic_apply]
  rfl

/-- Its arms ignore the history, so it is `0`-replicable on every two-armed bandit. -/
example (ν : StochasticBandit 2) (n : ℕ) : fixedArm.IsReplicable ν n 0 :=
  fixedArm.isReplicable_zero_of_arm_eq (fun _ _ _ _ ↦ rfl) ν n

/-- Every seeded policy is `ρ`-replicable for `ρ ≥ 1`. -/
example (ν : StochasticBandit 2) (n : ℕ) : fixedArm.IsReplicable ν n 1 :=
  fixedArm.isReplicable_of_one_le ν n le_rfl

/-- On the bandit whose arm `0` pays `0` and arm `1` pays `1`, half of the seeds pull the worse
arm at every round: the expected regret at horizon `n` is `n / 2`. -/
example (n : ℕ) : fixedArm.expectedRegret (diracBandit ![0, 1]) n = n / 2 := by
  have hfin : (diracBandit ![0, 1]).HasFiniteMeans := fun _ ↦ integrable_dirac (by simp)
  have hmean : ∀ i, (diracBandit ![0, 1]).mean i = ![0, 1] i := fun i ↦ by
    simp [StochasticBandit.mean, diracBandit]
  have hmax : (diracBandit ![0, 1]).maxMean = 1 := by
    refine le_antisymm (sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp [hmean]
    · simpa [hmean] using (diracBandit ![0, 1]).mean_le_maxMean 1
  rw [SeededPolicy.expectedRegret]
  simp_rw [fixedArm.regret_policy_of_arm_eq _ hfin (g := fun r _ ↦ r) (fun _ _ _ ↦ rfl), hmax,
    hmean]
  change ∫ r, ∑ _t : Fin n, (1 - ![(0 : ℝ), 1] r) ∂fairSeed = n / 2
  have hc : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  rw [fairSeed, integral_add_measure (Integrable.of_finite.smul_measure hc)
    (Integrable.of_finite.smul_measure hc), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp
  ring

/-! ## A policy that follows its first reward -/

/-- The reward law of a fair coin with faces `0` and `1`. -/
noncomputable def fairCoin : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1

instance : IsProbabilityMeasure fairCoin :=
  ⟨by simp [fairCoin, ENNReal.inv_two_add_inv_two]⟩

/-- Arm `0` pays a fair coin and arm `1` pays `0`. -/
noncomputable def coinBandit : StochasticBandit 2 where
  law i := if i = 0 then fairCoin else Measure.dirac 0
  isProbabilityMeasure_law i := by split_ifs <;> infer_instance

/-- With a trivial seed: pull arm `0` at the first round, and from then on arm `0` if the first
reward is at least `1/2` and arm `1` otherwise. -/
noncomputable def followFirst : SeededPolicy Unit 2 where
  seedLaw := Measure.dirac ()
  isProbabilityMeasure_seedLaw := inferInstance
  arm _ t h := if ht : 0 < t then (if (2 : ℝ)⁻¹ ≤ (h ⟨0, ht⟩).2 then 0 else 1) else 0
  measurable_arm t := by
    by_cases ht : 0 < t
    · simp only [ht, ↓reduceDIte]
      exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const
        measurable_const
    · simp only [ht, ↓reduceDIte]
      exact measurable_const

/- After one round, the policy `followFirst` pulls arm `0` if the first reward is at least `1/2`
and arm `1` otherwise. -/
theorem followFirst_arm_one (h : History 2 1) :
    followFirst.arm () 1 h = if 2⁻¹ ≤ (h 0).2 then 0 else 1 :=
  rfl

/- The first reward of the policy `followFirst` on `coinBandit` is at least `1/2` with
probability `1/2`. -/
theorem canonicalLaw_followFirst_reward_zero :
    canonicalLaw coinBandit (followFirst.policy ()) 2 {h | 2⁻¹ ≤ (h 0).2} = 2⁻¹ := by
  have hF := History.measurable_take_action_reward (k := 2) (0 : Fin 2)
  have hE : MeasurableSet {q : (History 2 ((0 : Fin 2) : ℕ) × Fin 2) × ℝ | 2⁻¹ ≤ q.2} :=
    measurableSet_le measurable_const measurable_snd
  have h1 := Measure.map_apply hF hE (μ := canonicalLaw coinBandit (followFirst.policy ()) 2)
  rw [map_take_action_reward_canonicalLaw, Measure.compProd_apply hE] at h1
  have hpre : (fun h : History 2 2 ↦ ((Fin.take ((0 : Fin 2) : ℕ) (0 : Fin 2).isLt.le h,
      (h 0).1), (h 0).2)) ⁻¹' {q | 2⁻¹ ≤ q.2} = {h : History 2 2 | 2⁻¹ ≤ (h 0).2} := rfl
  rw [← hpre, ← h1]
  have hfirst : canonicalLaw coinBandit (followFirst.policy ()) ((0 : Fin 2) : ℕ) ⊗ₘ
      (followFirst.policy ()).kernel ((0 : Fin 2) : ℕ) = Measure.dirac (default, 0) := by
    rw [SeededPolicy.policy_kernel, Measure.compProd_deterministic]
    simp only [Fin.val_zero, canonicalLaw_zero]
    rw [Measure.map_dirac' (f := fun h ↦ (h, followFirst.arm () 0 h))
      (measurable_id.prodMk (followFirst.measurable_arm_apply () 0))]
    exact congrArg Measure.dirac (Prod.ext (Subsingleton.elim _ _) rfl)
  rw [hfirst, lintegral_dirac]
  have hset : Prod.mk ((default : History 2 0), (0 : Fin 2)) ⁻¹'
      {q : (History 2 ((0 : Fin 2) : ℕ) × Fin 2) × ℝ | 2⁻¹ ≤ q.2} = Set.Ici 2⁻¹ := rfl
  rw [StochasticBandit.rewardKernel_apply, hset]
  simp [coinBandit, fairCoin, Measure.dirac_apply' _ measurableSet_Ici]
  rw [Set.indicator_of_mem (Set.mem_Ici.2 (by norm_num)), Pi.one_apply, mul_one]

/-- Two executions pull the same second arm only when their first rewards fall on the same side of
`1/2`, which happens with probability `1/2`: the policy is not `1/4`-replicable at horizon `2`. -/
example : ¬ followFirst.IsReplicable coinBandit 2 (1 / 4) := by
  set P := canonicalLaw coinBandit (followFirst.policy ()) 2
  set G := {h : History 2 2 | 2⁻¹ ≤ (h 0).2}
  have hGm : MeasurableSet G := measurableSet_le measurable_const (measurable_pi_apply 0).snd
  have hG : P G = 2⁻¹ := canonicalLaw_followFirst_reward_zero
  have hGc : P Gᶜ = 2⁻¹ := by rw [prob_compl_eq_one_sub hGm, hG, ENNReal.one_sub_inv_two]
  set A := {h : History 2 2 | ∀ t : Fin 2, (h t).1 = followFirst.arm () t (Fin.take t t.isLt.le h)}
  have hA : P Aᶜ = 0 := mem_ae_iff.1 (followFirst.ae_arm_eq coinBandit () 2)
  have hsub : {p : History 2 2 × History 2 2 | ∀ t, (p.1 t).1 = (p.2 t).1} ⊆
      (G ×ˢ G ∪ Gᶜ ×ˢ Gᶜ) ∪ (Aᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ Aᶜ) := by
    intro p hp
    by_cases h1 : p.1 ∈ A
    · by_cases h2 : p.2 ∈ A
      · left
        have harm : ∀ h ∈ A, (h 1).1 = if 2⁻¹ ≤ (h 0).2 then 0 else 1 := fun h hh ↦ by
          rw [hh 1]
          exact followFirst_arm_one _
        have e := hp 1
        rw [harm _ h1, harm _ h2] at e
        by_cases a : 2⁻¹ ≤ (p.1 0).2 <;> by_cases b : 2⁻¹ ≤ (p.2 0).2
        · exact Or.inl ⟨a, b⟩
        · simp [a, b] at e
        · simp [a, b] at e
        · exact Or.inr ⟨a, b⟩
      · exact Or.inr (Or.inr ⟨Set.mem_univ _, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, Set.mem_univ _⟩)
  have hbound : (P.prod P) {p | ∀ t, (p.1 t).1 = (p.2 t).1} ≤ 2⁻¹ := by
    calc (P.prod P) {p | ∀ t, (p.1 t).1 = (p.2 t).1}
        ≤ (P.prod P) ((G ×ˢ G ∪ Gᶜ ×ˢ Gᶜ) ∪ (Aᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ Aᶜ)) :=
          measure_mono hsub
      _ ≤ ((P.prod P) (G ×ˢ G) + (P.prod P) (Gᶜ ×ˢ Gᶜ)) +
          ((P.prod P) (Aᶜ ×ˢ Set.univ) + (P.prod P) (Set.univ ×ˢ Aᶜ)) :=
          (measure_union_le _ _).trans
            (add_le_add (measure_union_le _ _) (measure_union_le _ _))
      _ = 2⁻¹ := by
          simp only [Measure.prod_prod, hG, hGc, hA, measure_univ, zero_mul, mul_zero, add_zero]
          rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  intro h
  rw [SeededPolicy.IsReplicable] at h
  change ENNReal.ofReal (1 - 1 / 4) ≤ ∫⁻ r, _ ∂Measure.dirac () at h
  rw [lintegral_dirac] at h
  have h2 := h.trans hbound
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h2
  norm_num at h2

end CSLibExtTest.MachineLearning.Bandit.SeededPolicyTests
