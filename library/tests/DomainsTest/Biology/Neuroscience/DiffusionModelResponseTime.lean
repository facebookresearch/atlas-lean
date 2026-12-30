/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.DiffusionModelResponseTime
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.HasLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Checks for the response time and nondecision time of the diffusion model

The special cases recorded on the repository page, checked against the definitions: the uniform
law with range zero is the point mass, it is a probability law with mean $T_{er}$, it is Mathlib's
uniform distribution for a positive range, a uniform random variable with $s_t \le 2 T_{er}$
independent of the driver is a nondecision time, the choice does not depend on the nondecision
time, the constant nondecision time bounds every response time from below, and a start on a
boundary gives response time $U$ almost surely. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open WantedExt.Biology.TwoBoundaryWienerDiffusionWanted
open Domains.Biology.Neuroscience.DiffusionModelResponseTime

namespace DomainsTest.Biology.Neuroscience.DiffusionModelResponseTime

-- Range zero is the constant case.
example (Ter : ℝ) : uniformNondecisionLaw Ter 0 = Measure.dirac Ter := by
  simp [uniformNondecisionLaw]

-- For a positive range the uniform law is a probability law
-- (`cond_isProbabilityMeasure_of_finite`).
example (Ter : ℝ) (st : ℝ≥0) (hst : st ≠ 0) :
    IsProbabilityMeasure (uniformNondecisionLaw Ter st) := by
  have hlen : Ter + st / 2 - (Ter - st / 2) = st := by ring
  have hpos : (0 : ℝ) < st :=
    lt_of_le_of_ne (NNReal.coe_nonneg st) (NNReal.coe_ne_zero.mpr hst).symm
  rw [uniformNondecisionLaw, ite_eq_right hst]
  exact cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Icc, hlen]; exact (ENNReal.ofReal_pos.mpr hpos).ne')
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

-- The uniform law on `[T_er - s_t / 2, T_er + s_t / 2]` has mean `T_er`.
example (Ter : ℝ) (st : ℝ≥0) : ∫ x, x ∂(uniformNondecisionLaw Ter st) = Ter := by
  rcases eq_or_ne st 0 with h | h
  · subst h
    simp [uniformNondecisionLaw]
  · have hne : (st : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr h
    have hlen : Ter + st / 2 - (Ter - st / 2) = st := by ring
    rw [uniformNondecisionLaw, ite_eq_right h, ProbabilityTheory.cond, Real.volume_Icc, hlen,
      integral_smul_measure, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [NNReal.coe_nonneg st]), integral_id,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal (NNReal.coe_nonneg st), smul_eq_mul]
    field_simp
    ring

-- For a positive range, having the uniform law is Mathlib's uniform distribution on the interval.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ} (Ter : ℝ) (st : ℝ≥0)
    (hst : st ≠ 0) :
    HasLaw U (uniformNondecisionLaw Ter st) P ↔
      pdf.IsUniform U (Set.Icc (Ter - st / 2) (Ter + st / 2)) P := by
  rw [uniformNondecisionLaw, ite_eq_right hst]
  rfl

-- A uniform `U` with `s_t ≤ 2 T_er`, independent of the driver, is a nondecision time.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → ℝ} {U : Ω → ℝ}
    {Ter : ℝ} {st : ℝ≥0} (hst2 : (st : ℝ) ≤ 2 * Ter)
    (hU : HasLaw U (uniformNondecisionLaw Ter st) P) (hUW : IndepFun U (fun ω t => W t ω) P) :
    IsNondecisionTime P W U := by
  refine ⟨hU.aemeasurable, ?_, hUW⟩
  have hlaw : ∀ᵐ x ∂(uniformNondecisionLaw Ter st), 0 ≤ x := by
    rcases eq_or_ne st 0 with h | h
    · subst h
      rw [uniformNondecisionLaw, ite_eq_left rfl]
      exact (ae_dirac_iff (measurableSet_le measurable_const measurable_id)).mpr
        (by simp only [id]; simp only [NNReal.coe_zero] at hst2; linarith)
    · rw [uniformNondecisionLaw, ite_eq_right h, ProbabilityTheory.cond]
      refine Measure.ae_smul_measure ?_ _
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      linarith [hx.1]
  rw [← hU.map_eq] at hlaw
  exact ae_of_ae_map hU.aemeasurable hlaw

-- With the constant nondecision time `0.3`, every response time is at least `0.3`, and the choice
-- is the boundary choice of the decision process.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (v s : ℝ)
    (hs : 0 < s) (W : ℝ → Ω → ℝ) (hW : StatMech.SLE.IsStandardBrownianMotion W P) (ω : Ω) :
    ENNReal.ofReal (3 / 10) ≤ responseTime P v 1 (1 / 2) s one_pos (by norm_num) hs W hW
        (constantNondecisionTime P W (3 / 10) (by norm_num)) ω ∧
      (observation P v 1 (1 / 2) s one_pos (by norm_num) hs W hW
          (constantNondecisionTime P W (3 / 10) (by norm_num)) ω).1 =
        ((twoBoundaryWienerDiffusionDecisionProcess Ω P v 1 (1 / 2) s one_pos (by norm_num) hs W
          hW).1 ω).1 :=
  ⟨le_add_self, rfl⟩

-- With a start on the lower boundary, the decision time is `0` and the response time is `U`.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (v s : ℝ)
    (hs : 0 < s) (W : ℝ → Ω → ℝ) (hW : StatMech.SLE.IsStandardBrownianMotion W P)
    (U : {U : Ω → ℝ // IsNondecisionTime P W U}) :
    ∀ᵐ ω ∂P, responseTime P v 1 0 s one_pos ⟨le_rfl, zero_le_one⟩ hs W hW U ω =
      ENNReal.ofReal (U.1 ω) := by
  filter_upwards [(twoBoundaryWienerDiffusionDecisionProcess Ω P v 1 0 s one_pos
    ⟨le_rfl, zero_le_one⟩ hs W hW).2.lower_start rfl] with ω hω
  simp [responseTime, hω]

end DomainsTest.Biology.Neuroscience.DiffusionModelResponseTime
