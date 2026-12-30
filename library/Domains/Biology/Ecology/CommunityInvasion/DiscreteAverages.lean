/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.CommunityInvasion.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MathlibExt.Dynamics.Ergodic.SemiflowInvariantMeasures
import Mathlib.Tactic.FieldSimp

/-! # Log-growth telescoping and finite occupation averages -/

open MeasureTheory Finset
open scoped ENNReal NNReal

@[expose] public section

namespace Domains.Biology.Ecology.CommunityInvasion

/-- The logarithmic density along a positive multiplicative trajectory is the initial
logarithmic density plus the accumulated logarithmic fitnesses of transitions `0,…,T−1`.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, (2.1), (2.3), and (B.3)](https://arxiv.org/abs/2007.09025v2).

The pathwise finite telescoping identity is derived here. -/
theorem log_growth_telescope (x F : ℕ → ℝ) (hx : 0 < x 0) (hF : ∀ t, 0 < F t)
    (hstep : ∀ t, x (t + 1) = x t * F t) (T : ℕ) :
    Real.log (x T) = Real.log (x 0) + ∑ t ∈ range T, Real.log (F t) := by
  have hp (t : ℕ) : 0 < x t := by
    induction t with
    | zero => exact hx
    | succ t ih => simpa only [hstep] using mul_pos ih (hF t)
  induction T with
  | zero => simp
  | succ T ih =>
    rw [hstep, Real.log_mul (hp T).ne' (hF T).ne', ih, sum_range_succ, add_assoc]

/-- Multiplication by a strictly positive fitness preserves the zero coordinate on each
species trajectory. Positivity of the next density is therefore equivalent to positivity now.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, (2.1) and §2.1 species support](https://arxiv.org/abs/2007.09025v2).

The finite-step equivalence is derived here. -/
theorem mul_fitness_pos_iff (x F : ℝ≥0) (hF : 0 < F) : 0 < x * F ↔ 0 < x := by
  constructor
  · intro h
    by_contra hx
    have he : x = 0 := le_antisymm (not_lt.mp hx) bot_le
    simp [he] at h
  · exact fun h => mul_pos h hF

/-- A stationary shift makes the integral of a one-step log increment zero whenever the
increment is integrable. The logarithm of density itself need not be integrable.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, Proposition 2.1 and proof of Lemma A.1](https://arxiv.org/abs/2007.09025v2).

This stationary part of the argument follows from the existing integrable-coboundary lemma. -/
theorem stationary_increment_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (T : Ω → Ω) (hT : MeasurePreserving T P P) (logDensity : Ω → ℝ)
    (h : Measurable logDensity)
    (hi : Integrable (fun ω => logDensity (T ω) - logDensity ω) P) :
    ∫ ω, (logDensity (T ω) - logDensity ω) ∂P = 0 :=
  MathlibExt.Dynamics.Ergodic.integral_coboundary_eq_zero hT h hi

/-- The unnormalized counting measure of observations `1,…,T+1` on a discrete path;
observation zero is not included, and repeated states each count once per visit.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §2, random occupation measures](https://arxiv.org/abs/2007.09025v2). -/
noncomputable def visitMeasure {S : Type*} [MeasurableSpace S] (z : ℕ → S) (T : ℕ) : Measure S :=
  ∑ j : Fin (T + 1), Measure.dirac (z (j.val + 1))

/-- The empirical probability measure at time `T+1`, with one unit of normalized weight per
visit, as in the source's convention of counting observations from time one.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §2, random occupation measures](https://arxiv.org/abs/2007.09025v2). -/
noncomputable def discreteOccupation {S : Type*} [MeasurableSpace S] (z : ℕ → S) (T : ℕ) :
    ProbabilityMeasure S := by
  let c : ℝ≥0∞ := (T + 1 : ℕ)
  have hc0 : c ≠ 0 := by simp [c]
  have hcT : c ≠ ⊤ := by simp [c]
  refine ⟨c⁻¹ • visitMeasure z T, ⟨?_⟩⟩
  rw [smul_apply, smul_eq_mul]
  have hm (s : Finset (Fin (T + 1))) :
      (∑ j ∈ s, Measure.dirac (z (j.val + 1))) Set.univ = (s.card : ℝ≥0∞) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp [sum_insert hi, ih, Finset.card_insert_of_notMem hi, add_comm]
  rw [visitMeasure, hm]
  simpa [c] using ENNReal.inv_mul_cancel hc0 hcT

/-- Integration against the discrete occupation law computes the empirical mean of the
observable. Its domain needs measurable singletons to evaluate the Dirac integrals here.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §2, random occupation measures](https://arxiv.org/abs/2007.09025v2).

The integration formula is derived here from the finite sum of point masses. -/
theorem integral_discreteOccupation {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (z : ℕ → S) (T : ℕ) (f : S → ℝ) :
    ∫ x, f x ∂(discreteOccupation z T : Measure S) =
      (∑ j : Fin (T + 1), f (z (j.val + 1))) / (T + 1 : ℕ) := by
  rw [discreteOccupation, ProbabilityMeasure.coe_mk, integral_smul_measure, visitMeasure,
    integral_finsetSum_measure]
  · simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_mul_inv, mul_comm,
      integral_dirac]
  · intro i hi
    exact integrable_dirac (by simp)

end Domains.Biology.Ecology.CommunityInvasion
