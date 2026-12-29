/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.ArmsNotAlwaysAvailable
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-!
# Tests for bandits in which some arms are not available

* Three Bernoulli arms of means `3/4`, `1/2`, `1/4`, with all arms available after an even number
  of plays and only the last two after an odd number: the run with fixed choices exists; the
  expected number of plays of the third arm while an arm of mean at least `1/2` is available is at
  most `128 log n + 3/2`; the expected regret against the best available arm is at most
  `128 log n + 9/8`.
* One Bernoulli arm of mean `1/2`: the expected regret is `0`.
-/

namespace CSLibExtTest.MachineLearning.Bandit.ArmsNotAlwaysAvailable

open MeasureTheory ProbabilityTheory Real Finset
open Cslib.MachineLearning.Bandit.ArmsNotAlwaysAvailable
open scoped ENNReal

-- The Bernoulli law of mean `q` on the reals.
private noncomputable def bern (q : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - q) • Measure.dirac 0 + ENNReal.ofReal q • Measure.dirac 1

-- A Bernoulli law with a mean in `[0, 1]` is a probability measure.
private theorem isProbabilityMeasure_bern {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bern q) := by
  constructor
  simp only [bern, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith [hq.2]) hq.1]
  simp

-- A Bernoulli law gives mass one to `[0, 1]`.
private theorem ae_mem_Icc_bern (q : ℝ) : ∀ᵐ x ∂bern q, x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  have hm : MeasurableSet {x : ℝ | ¬x ∈ Set.Icc (0 : ℝ) 1} := measurableSet_Icc.compl
  simp only [bern, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ hm, smul_eq_mul]
  simp

-- The mean of a Bernoulli law of mean `q`.
private theorem integral_bern {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) : ∫ x, x ∂bern q = q := by
  rw [bern, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hq.1]
  simp

-- Independent Bernoulli stacks: the coordinate `(j, m)` is the `m`-th reward of arm `j`.
private noncomputable def stackLaw {K : ℕ} (q : Fin K → ℝ) : Measure (Fin K × ℕ → ℝ) :=
  Measure.infinitePi fun p : Fin K × ℕ ↦ bern (q p.1)

-- The facts about Bernoulli stacks with means in `[0, 1]` that the theorems need.
private theorem stackLaw_facts {K : ℕ} {q : Fin K → ℝ} (hq : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (stackLaw q) ∧
    (∀ j, iIndepFun (fun m (ω : Fin K × ℕ → ℝ) ↦ ω (j, m)) (stackLaw q)) ∧
    (∀ j m, ∀ᵐ ω ∂stackLaw q, ω (j, m) ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ j m, ∫ ω, ω (j, m) ∂stackLaw q = q j) := by
  have : ∀ p : Fin K × ℕ, IsProbabilityMeasure (bern (q p.1)) := fun p ↦
    isProbabilityMeasure_bern (hq p.1)
  have hmap : ∀ p : Fin K × ℕ, (stackLaw q).map (fun ω ↦ ω p) = bern (q p.1) := fun p ↦
    Measure.infinitePi_map_eval _ p
  refine ⟨by unfold stackLaw; infer_instance, fun j ↦ ?_, fun j m ↦ ?_, fun j m ↦ ?_⟩
  · have h := iIndepFun_infinitePi (P := fun p : Fin K × ℕ ↦ bern (q p.1))
      (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
    exact h.precomp (g := fun m : ℕ ↦ (j, m)) fun m m' h ↦ (Prod.mk.inj h).2
  · have h := ae_mem_Icc_bern (q (j, m).1)
    rw [← hmap (j, m)] at h
    exact (ae_map_iff (measurable_pi_apply _).aemeasurable measurableSet_Icc).mp h
  · have h := integral_map (μ := stackLaw q) (f := fun x : ℝ ↦ x)
      (measurable_pi_apply (j, m)).aemeasurable aestronglyMeasurable_id
    rw [hmap (j, m), integral_bern (hq j)] at h
    exact h.symm

-- The means `3/4`, `1/2`, `1/4`.
private noncomputable def means : Fin 3 → ℝ := ![3 / 4, 1 / 2, 1 / 4]

-- The means lie in `[0, 1]`.
private theorem means_mem (j : Fin 3) : means j ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases j <;> norm_num [means]

-- All arms after an even number of plays, the last two after an odd number.
private def avail (t : ℕ) : Finset (Fin 3) := if t % 2 = 0 then univ else {1, 2}

-- Every set of available arms is nonempty.
private theorem avail_nonempty (t : ℕ) : (avail t).Nonempty := by
  unfold avail; split_ifs <;> simp

/-- Three Bernoulli arms, the first available only after an even number of plays: the expected
number of plays of the third arm while an arm of mean at least `1/2` is available is at most
`128 log n + 3/2`. -/
example (n : ℕ) :
    ∫⁻ ω, (((range n).filter fun t ↦
        availableUCB1Arm avail (fun j m ↦ ω (j, m)) t = 2 ∧
          ∃ i ∈ avail t, 1 / 4 ≤ means i - means 2).card : ℝ≥0∞) ∂stackLaw means ≤
      ENNReal.ofReal (128 * log n + 3 / 2) := by
  obtain ⟨hP, hind, hrange, hmean⟩ := stackLaw_facts means_mem
  have h := lintegral_card_gap_le (P := stackLaw means) (X := fun j m ω ↦ ω (j, m))
    (fun j m ↦ measurable_pi_apply _) hind hrange hmean
    (fun ω ↦ isAvailableUCB1Run_availableUCB1Arm avail_nonempty _) 2 (g := 1 / 4)
    (by norm_num) n
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  ring

/-- Three Bernoulli arms, the first available only after an even number of plays: the expected
regret against the best available arm is at most `128 log n + 9/8`. -/
example (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (∑ t ∈ range n, ((avail t).sup' (avail_nonempty t) means -
        means (availableUCB1Arm avail (fun j m ↦ ω (j, m)) t))) ∂stackLaw means ≤
      ENNReal.ofReal (128 * log n + 9 / 8) := by
  obtain ⟨hP, hind, hrange, hmean⟩ := stackLaw_facts means_mem
  have h := lintegral_regret_le (P := stackLaw means) (X := fun j m ω ↦ ω (j, m))
    (fun j m ↦ measurable_pi_apply _) hind hrange hmean avail_nonempty
    (fun ω ↦ isAvailableUCB1Run_availableUCB1Arm avail_nonempty _) (δ := ![1, 1 / 4, 1 / 4])
    (fun i j hij ↦ by
      revert hij
      fin_cases i <;> fin_cases j <;> norm_num [means]) n
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have hsup : (⨆ i, means i) = 3 / 4 := by
    refine le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> norm_num [means]) ?_
    exact le_ciSup_of_le (Set.finite_range means).bddAbove 0 (by norm_num [means])
  have hfilter : (univ.filter fun j ↦ ∃ i, means j < means i) = {1, 2} := by
    ext j
    fin_cases j
    · simp only [mem_filter, mem_univ, true_and, Fin.zero_eta, mem_insert, mem_singleton]
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i <;> norm_num [means] at hi
      · intro h; simp at h
    · simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨0, by norm_num [means]⟩⟩
    · simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨0, by norm_num [means]⟩⟩
  rw [hfilter, hsup, sum_pair (by decide)]
  norm_num [means]
  ring

/-- One Bernoulli arm: the expected regret is `0`. -/
example (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (∑ t ∈ range n, (({0} : Finset (Fin 1)).sup' (singleton_nonempty 0)
        ![1 / 2] - ![1 / 2] (availableUCB1Arm (fun _ ↦ {0}) (fun j m ↦ ω (j, m)) t)))
      ∂stackLaw ![(1 / 2 : ℝ)] = 0 := by
  have hq : ∀ j : Fin 1, (![1 / 2] : Fin 1 → ℝ) j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    fin_cases j; norm_num
  obtain ⟨hP, hind, hrange, hmean⟩ := stackLaw_facts hq
  have h := lintegral_regret_le (P := stackLaw ![(1 / 2 : ℝ)]) (X := fun j m ω ↦ ω (j, m))
    (S := fun _ ↦ {0}) (fun j m ↦ measurable_pi_apply _) hind hrange hmean
    (fun _ ↦ singleton_nonempty 0)
    (fun ω ↦ isAvailableUCB1Run_availableUCB1Arm (fun _ ↦ singleton_nonempty 0) _)
    (δ := fun _ ↦ 1) (fun i j hij ↦ by fin_cases i; fin_cases j; norm_num at hij) n
  have hE : (univ.filter fun j : Fin 1 ↦ ∃ i, (![1 / 2] : Fin 1 → ℝ) j < ![1 / 2] i) = ∅ := by
    ext j
    simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_exists]
    intro i
    fin_cases i; fin_cases j; norm_num
  rw [hE, sum_empty, ENNReal.ofReal_zero] at h
  exact le_antisymm h (zero_le)

end CSLibExtTest.MachineLearning.Bandit.ArmsNotAlwaysAvailable
