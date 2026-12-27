/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake

/-! # Quasi-stationarity and the mean time to extinction

State `0` represents extinction. The distribution at time `t` from initial law `ν` is the
mixture `ν.bind (P t)` of the transition rows. All probabilities below are for this full law,
not for a row that has already been conditioned on survival.
-/

@[expose] public section

namespace PopulationDynamics.BirthDeath

open MeasureTheory Set

/-- The transition law of a birth-and-death chain on `ℕ` has point-mass initial rows,
absorbs at zero and obeys the semigroup law for nonnegative times. At each positive population
`i = n + 1`, the time derivative of a transition column `pᵢ(t)` on `[0,∞)` is
`birth i * (pᵢ₊₁(t) - pᵢ(t)) + death i * (pᵢ₋₁(t) - pᵢ(t))`. The rows are probability
mass functions, not merely formal solutions of the backward equations. Rates at zero and
transition values at negative times are not used.
Sources: Chazottes, Collet and Méléard, arXiv:1406.1742v2, §3.1, equation (3.1) and the
Kolmogorov equation immediately following it (here including the absorbing state). -/
def IsAbsorbedBirthDeathTransition (birth death : ℕ → ℝ) (P : ℝ → ℕ → PMF ℕ) : Prop :=
  (∀ i, P 0 i = PMF.pure i) ∧ (∀ t ≥ 0, P t 0 = PMF.pure 0) ∧
  (∀ s ≥ 0, ∀ t ≥ 0, ∀ i, P (s + t) i = (P s i).bind (P t)) ∧
  ∀ n j, ∀ t ≥ 0, HasDerivWithinAt (fun s => (P s (n + 1) j).toReal)
    (birth (n + 1) * ((P t (n + 2) j).toReal - (P t (n + 1) j).toReal) +
      death (n + 1) * ((P t n j).toReal - (P t (n + 1) j).toReal)) (Ici 0) t

/-- The extinction barrier `∫₀ˣˢᵗᵃʳ log(b/d)` is strictly positive if `xstar > 0`, the
per-capita rates `b,d` are continuous and positive on `[0,xstar]`, `b(0) > d(0)`, the rates
agree at `xstar`, and `log(d/b)` is nondecreasing on the interval. Positivity at the left
endpoint suffices; strict monotonicity and transversality are not needed.
Sources: Chazottes, Collet and Méléard, arXiv:1406.1742v2, §3.2, equation (3.4). -/
theorem extinctionBarrier_pos {b d : ℝ → ℝ} {xstar : ℝ} (hx : 0 < xstar)
    (hb : ContinuousOn b (Icc 0 xstar)) (hd : ContinuousOn d (Icc 0 xstar))
    (hbpos : ∀ x ∈ Icc 0 xstar, 0 < b x) (hdpos : ∀ x ∈ Icc 0 xstar, 0 < d x)
    (hzero : d 0 < b 0) (heq : b xstar = d xstar)
    (hmono : MonotoneOn (fun x => Real.log (d x / b x)) (Icc 0 xstar)) :
    0 < ∫ x in (0 : ℝ)..xstar, Real.log (b x / d x) := by
  have hxmem : xstar ∈ Icc 0 xstar := ⟨hx.le, le_rfl⟩
  have hlog : Real.log (d xstar / b xstar) = 0 := by
    rw [heq, div_self (hdpos _ hxmem).ne', Real.log_one]
  apply intervalIntegral.integral_pos hx
    ((hb.div hd fun x h => (hdpos x h).ne').log fun x h =>
      (div_pos (hbpos x h) (hdpos x h)).ne')
  · intro x h
    have hle := hmono (show x ∈ Icc 0 xstar from ⟨h.1.le, h.2⟩) hxmem h.2
    change 0 ≤ Real.log (b x / d x)
    rw [← inv_div (d x) (b x), Real.log_inv]
    exact neg_nonneg.mpr (hle.trans_eq hlog)
  · exact ⟨0, ⟨le_rfl, hx.le⟩, Real.log_pos ((one_lt_div₀ (hdpos 0 ⟨le_rfl, hx.le⟩)).2 hzero)⟩

/-- The law `ν` is quasi-stationary for the transition rows `P` killed at zero if it is
concentrated on positive populations and, at each strictly positive time, has positive
survival probability and the same conditional distribution on positive populations.
For any set `A` of positive populations this says `Pr(Xₜ ∈ A) = Pr(Xₜ > 0) ν(A)`.
Sources: Chazottes, Collet and Méléard, arXiv:1406.1742v2, proof of Proposition 3.4. -/
def IsExtinctionQSD (P : ℝ → ℕ → PMF ℕ) (ν : PMF ℕ) : Prop :=
  ν.toMeasure.real (Ioi 0) = 1 ∧ ∀ t > 0,
    0 < (ν.bind (P t)).toMeasure.real (Ioi 0) ∧ ∀ A ⊆ Ioi 0,
      (ν.bind (P t)).toMeasure.real A = (ν.bind (P t)).toMeasure.real (Ioi 0) * ν.toMeasure.real A

/-- The integrated survival probability `∫₀^∞ Pr_ν(Xₜ > 0) dt`, using the full transition
rows `P` and initial population law `ν`. For a process absorbed at zero with integrable
extinction time this is its mean extinction time. The real integral is totalized at zero
for a nonintegrable survival function.
Sources: Chazottes, Collet and Méléard, arXiv:1406.1742v2, §3.3 after Proposition 3.4. -/
noncomputable def meanExtinctionTime (P : ℝ → ℕ → PMF ℕ) (ν : PMF ℕ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (ν.bind (P t)).toMeasure.real (Ioi 0)

/-- For an integrable, almost surely nonnegative time `T` on a measure space, if its
strict tail at each positive `t` is the mass on positive populations of the transition rows
`P` started at `ν`, then the integral of `T` equals their integrated survival probability
(and hence is the expectation on a probability space).
Sources: Chazottes, Collet and Méléard, arXiv:1406.1742v2, §3.3 after Proposition 3.4;
the identity follows here by the layer-cake formula. -/
theorem integral_eq_meanExtinctionTime {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : Ω → ℝ} (hT : Integrable T μ)
    (hpos : 0 ≤ᵐ[μ] T) {P : ℝ → ℕ → PMF ℕ} {ν : PMF ℕ}
    (htail : ∀ t > 0, μ.real {ω | t < T ω} = (ν.bind (P t)).toMeasure.real (Ioi 0)) :
    ∫ ω, T ω ∂μ = meanExtinctionTime P ν := by
  rw [hT.integral_eq_integral_meas_lt hpos]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => htail t ht

/-- Fix `ρ > 0`. If `ν` gives mass one to positive populations and, for every `t > 0` and
every set `A` of positive populations, the time-`t` mass of `A` is `exp (-ρ t) ν(A)`, then `ν` is
quasi-stationary and the integrated survival probability is `1 / ρ`.
Sources: Chazottes, Collet and Méléard, arXiv:1406.1742v2, Proposition 3.4 and the mean-time
identity immediately following its proof. -/
theorem qsd_and_mean_of_killed_eigenlaw {P : ℝ → ℕ → PMF ℕ} {ν : PMF ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hν : ν.toMeasure.real (Ioi 0) = 1)
    (hlaw : ∀ t > 0, ∀ A ⊆ Ioi 0,
      (ν.bind (P t)).toMeasure.real A = Real.exp (-ρ * t) * ν.toMeasure.real A) :
    IsExtinctionQSD P ν ∧ meanExtinctionTime P ν = 1 / ρ := by
  have hs (t : ℝ) (ht : 0 < t) : (ν.bind (P t)).toMeasure.real (Ioi 0) = Real.exp (-ρ * t) := by
    simpa only [hν, mul_one] using hlaw t ht (Ioi 0) Subset.rfl
  constructor
  · refine ⟨hν, fun t ht => ?_⟩
    rw [hs t ht]
    exact ⟨Real.exp_pos _, hlaw t ht⟩
  · calc
      meanExtinctionTime P ν = ∫ t in Ioi (0 : ℝ), Real.exp (-ρ * t) :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht => hs t ht
      _ = 1 / ρ := by simpa using integral_exp_mul_Ioi (neg_neg_of_pos hρ) 0

end PopulationDynamics.BirthDeath
