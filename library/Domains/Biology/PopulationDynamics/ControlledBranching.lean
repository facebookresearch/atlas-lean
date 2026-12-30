/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.ControlledBranching.Controls
public import Domains.Biology.PopulationDynamics.ControlledBranching.Geometric
public import Domains.Biology.PopulationDynamics.ControlledBranching.Poisson
import MathlibExt.Probability.Percolation.TreePercolation
import Mathlib.Tactic.Linarith

/-!
# Controlled and population-size-dependent branching processes

`sameLaw_iff` reduces equivalence to the one-step laws at attainable sizes.
`sizeStep_as_controlled` and `DivisibleControl.representable` compare the two models.
For binomial controls the converse to the divisibility criterion depends on the family
size law. With Poisson offspring of positive rate it holds. With geometric offspring
it fails, even when the initial size is two and the control uses just one trial.

## References

* Peter Braunsteins, Sophie Hautphenne and James Kerlidis, *Linking population-size-dependent
  and controlled branching processes*, Stochastic Processes and their Applications 181 (2025),
  104556, <https://doi.org/10.1016/j.spa.2024.104556>, Lemma 3.1, Remark 3.2, Definition 3.3,
  Proposition 3.4, Corollaries 3.5–3.6 and Propositions 3.7–3.8 in arXiv:2308.01150
  (not read; unverified).
-/

@[expose] public noncomputable section

namespace Domains.Biology.PopulationDynamics.ControlledBranching

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {start : ℕ} {m : ℕ → ℕ} {p : ℕ → unitInterval} {ν : Measure ℕ}

/-- A binomial control at each population size `z` with `m z` trials of success
probability `p z`. -/
def binControl (m : ℕ → ℕ) (p : ℕ → unitInterval) (z : ℕ) := binomial (m z) (p z)

/-- With any fixed offspring law, a binomial control is divisible if it has zero trials
at zero and `z` divides the trial count at each attainable positive size `z`. -/
theorem binControl_divisible (h₀ : m 0 = 0)
    (h : ∀ z, 0 < z → Attainable (controlledStep (binControl m p) ν) start z → z ∣ m z) :
    DivisibleControl start (binControl m p) ν := by
  exact ⟨by rw [binControl, h₀, binomial_zero], fun z hz hr => binomial_splits (h z hz hr) _⟩

/-- A binomial control with no trials at zero and trial count divisible by each attainable
positive size has an equivalent size-dependent process for any offspring probability law. -/
theorem binomial_control [IsProbabilityMeasure ν] (h₀ : m 0 = 0)
    (h : ∀ z, 0 < z → Attainable (controlledStep (binControl m p) ν) start z → z ∣ m z) :
    Representable start (controlledStep (binControl m p) ν) := by
  have hφ (z) : IsProbabilityMeasure (binControl m p z) := by unfold binControl; infer_instance
  exact (binControl_divisible h₀ h).representable

private lemma poisson_zero {r : ℝ≥0} (z : ℕ) :
    (controlledStep (binControl m p) (poissonMeasure r) z).real {0} =
      (1 - (p z : ℝ) + p z * Real.exp (-r)) ^ m z := by
  rw [controlled_zero, binControl, StatMech.Percolation.pgf_binomial_eq_treeGF,
    StatMech.Percolation.treeGF, poissonMeasure_real_singleton]
  simp

/-- With positive Poisson offspring rate and `0 < p z < 1` at every size, a binomial
control admits a size-dependent representation from `start` exactly when the control is
divisible for this process. In particular, infinite divisibility of the offspring law
does not remove the obstruction of a nondivisible control. -/
theorem poisson_offspring_iff {r : ℝ≥0} (hr : 0 < (r : ℝ))
    (hp : ∀ z, 0 < (p z : ℝ)) (hp' : ∀ z, (p z : ℝ) < 1) :
    Representable start (controlledStep (binControl m p) (poissonMeasure r)) ↔
      DivisibleControl start (binControl m p) (poissonMeasure r) := by
  have hφ (z) : IsProbabilityMeasure (binControl m p z) := by unfold binControl; infer_instance
  refine ⟨fun h => ?_, fun h => h.representable⟩
  have := controlled_probability (binControl m p) (poissonMeasure r)
  have pos (z : ℕ) : 0 < 1 - (p z : ℝ) + p z * Real.exp (-r) :=
    add_pos (sub_pos.mpr (hp' z)) (mul_pos (hp z) (Real.exp_pos _))
  have h₀ : m 0 = 0 := by
    have he := zero_absorbing h (by rw [poisson_zero]; exact pow_pos (pos _) _)
    rw [poisson_zero] at he
    have lt : 1 - (p 0 : ℝ) + p 0 * Real.exp (-r) < 1 := by
      linarith [mul_lt_of_lt_one_right (hp 0) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr))]
    by_contra hn
    exact (pow_lt_one₀ (pos 0).le lt hn).ne he
  apply binControl_divisible h₀
  intro z hz ha
  exact dvd_of_poisson_split hz (hp z) (hp' z) hr (representable_iff.mp h z ha)

/-- For geometric offspring on the nonnegative integers with success probability
`0 < q ≤ 1`, zero trials at zero suffice for equivalence. No divisibility of the binomial
control at positive population sizes is needed. -/
theorem geometric_offspring {q : unitInterval} (hq : 0 < (q : ℝ)) (h₀ : m 0 = 0) :
    Representable start (controlledStep (binControl m p) (geometricMeasure q)) := by
  have hφ (z) : IsProbabilityMeasure (binControl m p z) := by unfold binControl; infer_instance
  have := controlled_probability (binControl m p) (geometricMeasure q)
  refine representable_iff.mpr fun z _ => ?_
  cases z with
  | zero =>
    refine ⟨Measure.dirac 0, inferInstance, ?_⟩
    rw [controlledStep, binControl, h₀, binomial_zero, Measure.dirac_bind measurable_from_nat,
      Measure.convPow_zero, Measure.convPow_zero]
  | succ z => exact geometric_infinitelyDivisible _ _ _ hq _ (Nat.succ_pos _)

/-- Starting at two, one binomial trial at every positive size and none at zero gives
a nondivisible control. For `0 < p < 1` this control admits a size-dependent representation
with geometric offspring (`0 < q ≤ 1`) but not with Poisson offspring of rate one, even
though that Poisson law is infinitely divisible. -/
theorem nondivisible_example {p q : unitInterval} (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hq : 0 < (q : ℝ)) :
    let φ := binControl (fun z => if z = 0 then 0 else 1) (fun _ => p)
    ¬DivisibleControl 2 φ (geometricMeasure q) ∧
      Representable 2 (controlledStep φ (geometricMeasure q)) ∧
      (poissonMeasure 1).IsInfinitelyDivisible ∧
      ¬Representable 2 (controlledStep φ (poissonMeasure 1)) := by
  intro φ
  have hn (ν : Measure ℕ) : ¬DivisibleControl 2 φ ν := by
    intro h
    have hs : Splits 2 (binomial 1 p) := h.2 2 (by decide) .refl
    have hd := dvd_of_poisson_split (by decide : 0 < 2) hp hp' (r := 1) (by simp)
      (hs.compound (poissonMeasure 1))
    exact (by decide : ¬2 ∣ 1) hd
  refine ⟨hn _, geometric_offspring hq rfl, Measure.isInfinitelyDivisible_poissonMeasure _, ?_⟩
  exact fun h => hn _ ((poisson_offspring_iff (r := 1) (by simp)
    (p := fun _ => p) (fun _ => hp) (fun _ => hp')).mp h)

end Domains.Biology.PopulationDynamics.ControlledBranching
