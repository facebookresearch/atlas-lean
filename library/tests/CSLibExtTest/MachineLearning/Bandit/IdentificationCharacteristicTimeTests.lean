/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.GaussianIdentificationCharacteristicTime
import CSLibExtTest.MachineLearning.Bandit.CanonicalModelTests

public section

open MeasureTheory Cslib.MachineLearning.Bandit
open scoped ENNReal

namespace CSLibExtTest.MachineLearning.Bandit.IdentificationCharacteristicTimeTests

-- With only one possible winner the alternative class is empty: no samples are needed.
example (μ : BernoulliIdentificationInstance 1) : μ.characteristicTime = 0 := by
  let : IsEmpty {l : BernoulliIdentificationInstance 1 // l.best ≠ μ.best} :=
    ⟨fun l ↦ l.property (Subsingleton.elim _ _)⟩
  simp [BernoulliIdentificationInstance.characteristicTime, identificationCharacteristicTime]

-- A concrete separated two-arm instance uses the Bernoulli parameter as the reward mean.
private noncomputable def exampleInstance : BernoulliIdentificationInstance 2 where
  prob := ![⟨3/4, by constructor <;> norm_num⟩, ⟨1/4, by constructor <;> norm_num⟩]
  interior a := by fin_cases a <;> norm_num
  best := 0
  uniqueBest a h := by fin_cases a <;> norm_num at *

example : exampleInstance.bandit.mean 0 - exampleInstance.bandit.mean 1 = 1/2 := by
  simp [BernoulliIdentificationInstance.mean_bandit, exampleInstance]; norm_num

-- A one-arm procedure can stop at time zero on every instance and never err.
/-- A concrete one-arm best-arm identification procedure can return immediately with zero error
for every interior success probability and every risk level. -/
theorem oneArmIdentification (π : Policy 1) (δ : unitInterval) :
    IsCorrectBernoulliIdentification π (fun _ ↦ 0) (fun _ ↦ 0) δ where
  stopping := isStoppingTime_const (observationFiltration 1) 0
  observed := measurable_const
  finite _ := ae_of_all _ fun _ ↦ WithTop.zero_ne_top
  error μ := by simp [Subsingleton.elim μ.best 0, δ.2.1]

-- A unit gap and a doubled gap give identification times eight and two, respectively.
example : GaussianMeanPair.characteristicTime ⟨(1, 0), by norm_num⟩ = 8 := by
  rw [GaussianMeanPair.characteristicTime_eq _ (by norm_num)]; norm_num

example : GaussianMeanPair.characteristicTime ⟨(2, 0), by norm_num⟩ = 2 := by
  rw [GaussianMeanPair.characteristicTime_eq _ (by norm_num)]; norm_num

-- The one-arm witness discharges every hypothesis of the sample floor without assuming a rule
-- is correct. The true success probability and risk are both strictly interior.
private noncomputable def singleArm : BernoulliIdentificationInstance 1 where
  prob _ := ⟨3 / 4, by constructor <;> norm_num⟩
  interior _ := by norm_num
  best := 0
  uniqueBest i hi := (hi (Subsingleton.elim _ _)).elim

example : singleArm.characteristicTime * MathlibExt.InformationTheory.binaryRelativeEntropy
    ⟨1 / 4, by constructor <;> norm_num⟩
    (unitInterval.symm ⟨1 / 4, by constructor <;> norm_num⟩) ≤
    ∫⁻ _ : Trajectory 1, ENat.toENNReal (0 : WithTop ℕ)
      ∂trajectoryLaw singleArm.bandit (constPolicy 0) := by
  exact characteristicTime_mul_binaryRelativeEntropy_le_expectedStop singleArm
    (oneArmIdentification (constPolicy 0) ⟨1 / 4, by constructor <;> norm_num⟩)
    (by norm_num) (by norm_num)

-- A separated two-arm use at 25% risk, together with a check that its information factor is
-- strictly positive. The Bernoulli correctness premise is global, not local to this example.
example {π : Policy 2} {τ : Trajectory 2 → WithTop ℕ} {r : Trajectory 2 → Fin 2}
    (h : IsCorrectBernoulliIdentification π τ r ⟨1 / 4, by constructor <;> norm_num⟩) :
    let δ : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
    let b := MathlibExt.InformationTheory.binaryRelativeEntropy δ (unitInterval.symm δ)
    0 < b ∧ exampleInstance.characteristicTime * b ≤
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂trajectoryLaw exampleInstance.bandit π := by
  intro δ b
  refine ⟨?_, characteristicTime_mul_binaryRelativeEntropy_le_expectedStop exampleInstance h
    (by norm_num) (by norm_num)⟩
  change 0 < MathlibExt.InformationTheory.binaryRelativeEntropy δ (unitInterval.symm δ)
  apply pos_iff_ne_zero.2
  intro heq
  have he := (MathlibExt.InformationTheory.binaryRelativeEntropy_eq_zero_iff _ _).mp heq
  have := congrArg Subtype.val he
  norm_num [δ, unitInterval.coe_symm_eq] at this

end CSLibExtTest.MachineLearning.Bandit.IdentificationCharacteristicTimeTests
