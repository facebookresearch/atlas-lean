/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Probability.Process.PoissonProcess
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-!
# One-dimensional run-and-tumble motion

A particle moves at positive speed along a line. Its orientation reverses at the arrivals
of an independent homogeneous Poisson clock. No law for the initial sign is prescribed.
-/

@[expose] public section

set_option autoImplicit false

namespace ProbabilityTheory

open Filter MeasureTheory Set
open scoped NNReal Interval

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **One-dimensional run-and-tumble (telegrapher) process.** On a probability space with law `P`,
fix a positive speed `v`, a positive reversal rate `γ` and an initial position `x₀`. A measurable
initial orientation takes values in `{-1, 1}` and is independent of the whole rate-`γ` Poisson
counting path `N`. The initial sign may be deterministic or random, with no balance condition.
The orientation is `RunAndTumble.orientation` and the position is `RunAndTumble.position`.

Source: K. Malakar et al., *Steady state, relaxation and first-passage properties of a run-and-
tumble particle in one-dimension*, J. Stat. Mech. (2018), 043215, §2, Eq. (1) with `D = 0`,
https://doi.org/10.1088/1742-5468/aab84f. -/
structure RunAndTumble (P : Measure Ω) where
  /-- The law on the sample space. -/
  probability : IsProbabilityMeasure P
  /-- The positive speed of the particle. -/
  speed : ℝ
  /-- The speed is strictly positive. -/
  speed_pos : 0 < speed
  /-- The rate of reversals, not twice that rate. -/
  rate : ℝ≥0
  /-- The Poisson clock has strictly positive rate. -/
  rate_pos : 0 < rate
  /-- The initial position. -/
  start : ℝ
  /-- The initial orientation. -/
  initial : Ω → ℝ
  /-- The initial orientation is a measurable real random variable. -/
  measurable_initial : Measurable initial
  /-- The initial orientation is either negative or positive unit sign. -/
  initial_sign : ∀ ω, initial ω = -1 ∨ initial ω = 1
  /-- The number of reversals by time `t`. -/
  count : ℝ≥0 → Ω → ℕ
  /-- Reversals are counted by a homogeneous Poisson clock of rate `rate`. -/
  poisson_count : IsPoissonProcess count rate P
  /-- The initial orientation is independent of the entire counting path. -/
  independent_initial : IndepFun initial (fun ω t => count t ω) P

namespace RunAndTumble

variable {P : Measure Ω} (R : RunAndTumble P)

/-- The orientation at nonnegative time `t` is the initial sign times `(-1) ^ N(t)`. -/
def orientation (t : ℝ≥0) (ω : Ω) : ℝ := R.initial ω * (-1 : ℝ) ^ R.count t ω

/-- The position at time `t` is $x_0 + v \int_0^t \sigma(s)\,ds$. The real-time integrand
uses `Real.toNNReal` to evaluate the orientation at nonnegative times. -/
noncomputable def position (t : ℝ≥0) (ω : Ω) : ℝ :=
  R.start + R.speed * ∫ s in (0 : ℝ)..(t : ℝ), R.orientation s.toNNReal ω

/-- The orientation has norm one. Source: derived here. -/
theorem norm_orientation (t : ℝ≥0) (ω : Ω) : ‖R.orientation t ω‖ = 1 := by
  rcases R.initial_sign ω with h | h <;> simp [orientation, h, norm_pow]

/-- The initial position is `x₀`. Source: derived here. -/
@[simp] theorem position_zero (ω : Ω) : R.position 0 ω = R.start := by
  simp [position]

/-- The orientation at time zero agrees almost surely with the initial sign. Source: derived
here. -/
theorem ae_orientation_zero : ∀ᵐ ω ∂P, R.orientation 0 ω = R.initial ω := by
  filter_upwards [R.poisson_count.ae_zero] with ω h
  simp [orientation, h]

private theorem intervalIntegrable_of_monotone {ω : Ω}
    (hm : Monotone fun t => R.count t ω) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => R.orientation s.toNNReal ω) volume a b := by
  have hc : Measurable (fun s : ℝ => R.count s.toNNReal ω) :=
    (hm.comp Real.toNNReal_monotone).measurable
  have hg : Measurable (fun s : ℝ => R.orientation s.toNNReal ω) :=
    (measurable_of_countable (fun n : ℕ => R.initial ω * (-1 : ℝ) ^ n)).comp hc
  exact (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hg.aestronglyMeasurable
    (Eventually.of_forall fun s => by simp [R.norm_orientation])

/-- Almost every orientation path is Lebesgue integrable over every bounded time interval.
Source: derived here. -/
theorem ae_intervalIntegrable_orientation : ∀ᵐ ω ∂P, ∀ a b : ℝ≥0,
    IntervalIntegrable (fun s : ℝ => R.orientation s.toNNReal ω) volume (a : ℝ) (b : ℝ) := by
  filter_upwards [R.poisson_count.ae_monotone] with ω hω a b
  exact R.intervalIntegrable_of_monotone hω a b

/-- Almost every position trajectory is continuous as a function of nonnegative time.
Source: derived here. -/
theorem ae_continuous_position : ∀ᵐ ω ∂P, Continuous (fun t => R.position t ω) := by
  filter_upwards [R.poisson_count.ae_monotone] with ω hω
  have h := intervalIntegral.continuous_primitive (R.intervalIntegrable_of_monotone hω) 0
  exact continuous_const.add (continuous_const.mul (h.comp NNReal.continuous_coe))

/-- On a nondecreasing counting path, the position is affine between times `a ≤ b` with the same
count: its displacement is the signed speed at `a` times the elapsed time. Source: derived here. -/
theorem position_sub_eq_of_count_eq {ω : Ω} (hm : Monotone fun t => R.count t ω)
    {a b : ℝ≥0} (hab : a ≤ b) (hc : R.count a ω = R.count b ω) :
    R.position b ω - R.position a ω =
      R.speed * R.orientation a ω * ((b : ℝ) - (a : ℝ)) := by
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (R.intervalIntegrable_of_monotone hm 0 a) (R.intervalIntegrable_of_monotone hm a b)
  have hconst : (∫ s in (a : ℝ)..(b : ℝ), R.orientation s.toNNReal ω) =
      ((b : ℝ) - (a : ℝ)) * R.orientation a ω := by
    calc
      _ = ∫ _s in (a : ℝ)..(b : ℝ), R.orientation a ω := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le (show (a : ℝ) ≤ (b : ℝ) from hab)] at hs
        have ha : a ≤ s.toNNReal := by simpa using Real.toNNReal_monotone hs.1
        have hb : s.toNNReal ≤ b := by simpa using Real.toNNReal_monotone hs.2
        have he : R.count s.toNNReal ω = R.count a ω :=
          le_antisymm ((hm hb).trans_eq hc.symm) (hm ha)
        simp [orientation, he]
      _ = _ := by simp [intervalIntegral.integral_const, smul_eq_mul]
  unfold position
  rw [← hi, hconst]
  ring

/-- On a nondecreasing counting path, only finitely many counts occur up to each finite time.
Source: derived here. -/
theorem finite_count_image_of_monotone {ω : Ω} (hm : Monotone fun t => R.count t ω)
    (T : ℝ≥0) : ((fun t => R.count t ω) '' Iic T).Finite := by
  apply (Set.finite_Iic (R.count T ω)).subset
  rintro _ ⟨t, ht, rfl⟩
  exact hm ht

end RunAndTumble
end ProbabilityTheory
