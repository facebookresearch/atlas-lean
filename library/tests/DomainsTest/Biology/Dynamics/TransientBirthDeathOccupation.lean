/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.TransientBirthDeathOccupation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for occupation laws of an immigration–death process

Use an initially empty population, a nonuniform atomic observation law, and both signs of
the exponential-integral argument. A signed generating series at `z = -1` detects swapping the
weights assigned to the two times or losing the initial atom.
-/

namespace DomainsTest.Biology.Dynamics.TransientBirthDeathOccupation

open Filter Real Set MeasureTheory ProbabilityTheory Topology
open WantedExt.Biology.TransientBirthDeathOccupationWanted
open scoped ENNReal NNReal

noncomputable section

private lemma log_two : 0 < log 2 := Real.log_pos (by norm_num)

private lemma half_life : exp (-log 2) = 1 / 2 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]

-- No division by the initial mean: at state one the initial influx is exactly two.
example : HasDerivWithinAt (fun t ↦ transientPMF 2 1 0 t 1) 2 (Ici 0) 0 := by
  have h := (occupation_generating_function 2 1 0 1 0 (by norm_num) one_pos le_rfl one_pos).2.1
    1 0 le_rfl
  simpa [transientPMF, meanTraj, immigrationDeathFlow, poissonMeasure_real_singleton] using h

-- Observe at time zero with probability 1/3 and at the half-life with probability 2/3.
private def sample : Measure ℝ :=
  (ENNReal.ofReal (1 / 3)) • Measure.dirac 0 + (ENNReal.ofReal (2 / 3)) • Measure.dirac (log 2)

private instance isProbabilityMeasure_sample : IsProbabilityMeasure sample where
  measure_univ := by
    simp only [sample, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

private lemma sample_nonneg : ∀ᵐ t ∂sample, 0 ≤ t := by
  rw [ae_iff]; change sample {t : ℝ | ¬ 0 ≤ t} = 0
  simp [sample, log_two.le]

private lemma integrate_sample (g : ℝ → ℝ) :
    ∫ u, g u ∂sample = (1 / 3) * g 0 + (2 / 3) * g (log 2) := by
  unfold sample
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  all_goals exact (integrable_dirac (by finiteness)).smul_measure (by finiteness)

private lemma mean_at_half : meanTraj 2 1 0 (log 2) = 1 := by
  norm_num [meanTraj, half_life]

example : mixturePMF 2 1 0 sample 0 = 1 / 3 + (2 / 3) * exp (-1) ∧
    HasSum (fun n ↦ mixturePMF 2 1 0 sample n * (-1 : ℝ) ^ n)
      (1 / 3 + (2 / 3) * exp (-2)) := by
  constructor
  · unfold mixturePMF
    rw [integrate_sample]
    simp only [transientPMF, mean_at_half, show meanTraj 2 1 0 0 = 0 by norm_num [meanTraj],
      poissonMeasure_real_singleton]; norm_num
  · have h := (occupation_generating_function 2 1 0 1 (-1) (by norm_num) one_pos le_rfl one_pos)
      |>.2.2.2.2.2.2.1 sample inferInstance sample_nonneg
    convert h using 1
    unfold mixturePGF
    rw [integrate_sample]
    simp only [transientPGF, mean_at_half, show meanTraj 2 1 0 0 = 0 by norm_num [meanTraj]]
    norm_num

-- With mean 1 - exp(-t), z=0 and z=2 use opposite real branches of Ei.
example :
    occupationPGF 1 1 0 (log 2) 0 = exp (-1) / log 2 *
      (MetaMathlibExt.realExponentialIntegral 1 - MetaMathlibExt.realExponentialIntegral (1 / 2)) ∧
    occupationPGF 1 1 0 (log 2) 2 = exp 1 / log 2 *
      (MetaMathlibExt.realExponentialIntegral (-1) -
       MetaMathlibExt.realExponentialIntegral (-1 / 2)) := by
  have e (z : ℝ) := (occupation_generating_function 1 1 0 (log 2) z one_pos one_pos le_rfl log_two)
    |>.2.2.2.2.2.1.1
  constructor
  · convert e 0 (by norm_num) using 1; norm_num [half_life]
  · convert e 2 (by norm_num) using 1; norm_num [half_life]

-- At the stationary initial mean the removable branch is constant even for z ≠ 1.
example : occupationPGF 6 2 3 11 (-1) = exp (-6) := by
  have h := (occupation_generating_function 6 2 3 11 (-1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.2.2.1.2 (by norm_num)
  norm_num at h ⊢; exact h

-- The empty-state probability averaged over any finite window is above the equilibrium
-- value when the process starts empty. Its limit, however, is exactly the equilibrium value.
example : (∀ T : ℝ, 0 < T → exp (-1) < occupationPMF 1 1 0 T 0) ∧
    Tendsto (fun T ↦ occupationPMF 1 1 0 T 0) atTop (𝓝 (exp (-1))) := by
  constructor
  · intro T hT
    let f (t : ℝ) := transientPMF 1 1 0 t 0
    have cf : Continuous f := by
      simp only [f, transientPMF, poissonMeasure_real_singleton, meanTraj]; fun_prop
    have larger (t : ℝ) (ht : 0 ≤ t) : exp (-1) < f t := by
      have le : exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
      have hm : meanTraj 1 1 0 t = 1 - exp (-t) := by simp [meanTraj]; ring
      simp only [f, transientPMF, poissonMeasure_real_singleton, hm,
        Real.coe_toNNReal _ (sub_nonneg.mpr le), pow_zero, mul_one, Nat.factorial_zero,
        Nat.cast_one, div_one, Real.exp_lt_exp]; linarith [exp_pos (-t)]
    have strict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ ↦ exp (-1)) (g := f) hT continuousOn_const cf.continuousOn
      (fun s hs ↦ (larger s hs.1.le).le) ⟨0, ⟨le_rfl, hT.le⟩, larger 0 le_rfl⟩
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at strict
    change exp (-1) < 1 / T * ∫ t in (0 : ℝ)..T, f t
    rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ hT, mul_comm]; exact strict
  · have h := (occupation_generating_function 1 1 0 1 0 one_pos one_pos le_rfl one_pos)
      |>.2.2.2.2.2.2.2.2 0
    simpa [poissonMeasure_real_singleton] using h

end
end DomainsTest.Biology.Dynamics.TransientBirthDeathOccupation
