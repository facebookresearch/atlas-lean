/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.ControlledBranching.Transforms
public import MathlibExt.Probability.FiniteTerminalWalkBridges

/-!
# Comparing controlled and size-dependent branching processes

A transition law at size `z` is a measure on the next size. Thus a process is specified by
a deterministic initial count and a family of probability laws on the nonnegative integers.
We compare all finite path probabilities, without requiring agreement at unreachable states.

## References

* Peter Braunsteins, Sophie Hautphenne and James Kerlidis, *Linking population-size-dependent
  and controlled branching processes*, Stochastic Processes and their Applications 181 (2025),
  104556, <https://doi.org/10.1016/j.spa.2024.104556>, Lemma 3.1, Remark 3.2, Definition 3.3
  and Proposition 3.4 in arXiv:2308.01150 (not read; unverified).
-/

@[expose] public noncomputable section

namespace Domains.Biology.PopulationDynamics.ControlledBranching

open MeasureTheory MathlibExt.Probability.FiniteTerminalWalkBridges

/-- With offspring law `ξ z` at population size `z`, the next size is the sum of `z`
independent copies of this law. At zero it is zero, irrespective of `ξ 0`. -/
def sizeStep (ξ : ℕ → Measure ℕ) (z : ℕ) := (ξ z).convPow z

/-- Given a probability law `φ z` for the number of reproducing individuals at size `z`
and a fixed offspring law `ν`, draw that count, then sum that many independent copies of `ν`. -/
def controlledStep (φ : ℕ → Measure ℕ) (ν : Measure ℕ) (z : ℕ) := (φ z).bind ν.convPow

/-- A size is attainable from `start` if a finite sequence of positive-mass transitions
under `P` leads to it. This includes `start` itself. -/
def Attainable (P : ℕ → Measure ℕ) (start z : ℕ) :=
  Relation.ReflTransGen (fun x y => 0 < (P x).real {y}) start z

/-- Equivalence of two Markov chains with deterministic initial count `start` and probability
transition laws `P`, `Q`: every finite sequence of subsequent sizes has the same probability. -/
def SameLaw (start : ℕ) (P Q : ℕ → Measure ℕ) : Prop :=
  ∀ xs, pathMass (fun _ i j => (P i).real {j}) start xs =
    pathMass (fun _ i j => (Q i).real {j}) start xs

/-- A chain started from `start` admits a size-dependent representation if some family of
offspring distributions gives the same law at every finite horizon. -/
def Representable (start : ℕ) (P : ℕ → Measure ℕ) : Prop :=
  ∃ ξ : ℕ → Measure ℕ, (∀ z, IsProbabilityMeasure (ξ z)) ∧ SameLaw start P (sizeStep ξ)

/-- The control is divisible for the controlled process from `start` if it vanishes at
zero and, at each attainable positive size `z`, splits into `z` i.i.d. counts. -/
def DivisibleControl (start : ℕ) (φ : ℕ → Measure ℕ) (ν : Measure ℕ) : Prop :=
  φ 0 = Measure.dirac 0 ∧ ∀ z, 0 < z → Attainable (controlledStep φ ν) start z → Splits z (φ z)

variable {P Q φ : ℕ → Measure ℕ} {start : ℕ} {ν : Measure ℕ}

/-- The controlled transitions are probability measures for probability control and
offspring laws. -/
theorem controlled_probability (φ : ℕ → Measure ℕ) (ν : Measure ℕ)
    [∀ z, IsProbabilityMeasure (φ z)] [IsProbabilityMeasure ν] (z : ℕ) :
    IsProbabilityMeasure (controlledStep φ ν z) :=
  compound_probability (φ z) ν

/-- For probability transition laws, agreement on all finite paths from `start` is equivalent
to agreement of the one-step laws at exactly the states one needs to check: those attainable
from `start` under the first chain. -/
theorem sameLaw_iff [∀ z, IsProbabilityMeasure (P z)] [∀ z, IsProbabilityMeasure (Q z)] :
    SameLaw start P Q ↔ ∀ z, Attainable P start z → P z = Q z := by
  constructor
  · intro h z hz
    have agree : SameLaw z P Q := by
      induction hz with
      | refl => exact h
      | @tail x y _ hxy ih =>
        have e : (P x).real {y} = (Q x).real {y} := by simpa [pathMass] using ih [y]
        intro xs
        apply mul_left_cancel₀ hxy.ne'
        simpa only [pathMass, ← e] using ih (y :: xs)
    apply Measure.ext_of_singleton
    intro y
    apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
    simpa [pathMass] using agree [y]
  · intro h xs
    suffices ∀ z, Attainable P start z →
        pathMass (fun _ i j => (P i).real {j}) z xs =
          pathMass (fun _ i j => (Q i).real {j}) z xs from this start .refl
    induction xs with
    | nil => exact fun _ _ => rfl
    | cons y ys ih =>
      intro z hz
      rw [pathMass, pathMass, ← h z hz]
      rcases (measureReal_nonneg (μ := P z) (s := {y})).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul]
      · rw [ih y (.tail hz h0)]

/-- A chain with probability transition laws has an equivalent size-dependent process
if and only if its transition at each attainable size `z` splits into `z` i.i.d. counts.
At an attainable zero this requires absorption. -/
theorem representable_iff [∀ z, IsProbabilityMeasure (P z)] :
    Representable start P ↔ ∀ z, Attainable P start z → Splits z (P z) := by
  constructor
  · rintro ⟨ξ, hξ, h⟩ z hz
    have hq (x : ℕ) : IsProbabilityMeasure (sizeStep ξ x) := Measure.isProbabilityMeasure_convPow x
    exact ⟨ξ z, hξ z, sameLaw_iff.mp h z hz⟩
  · intro h
    have roots (z : ℕ) : ∃ ρ : Measure ℕ, IsProbabilityMeasure ρ ∧
        (Attainable P start z → P z = ρ.convPow z) := by
      by_cases hz : Attainable P start z
      · obtain ⟨ρ, hρ, he⟩ := h z hz
        exact ⟨ρ, hρ, fun _ => he⟩
      · exact ⟨Measure.dirac 0, inferInstance, fun e => (hz e).elim⟩
    choose ξ hξ he using roots
    have hq (x : ℕ) : IsProbabilityMeasure (sizeStep ξ x) := Measure.isProbabilityMeasure_convPow x
    exact ⟨ξ, hξ, sameLaw_iff.mpr he⟩

/-- Every size-dependent process with probability offspring laws is a controlled process
with deterministic family size one. The control draws the entire next generation, and its
law at each population size is a probability measure. -/
theorem sizeStep_as_controlled (ξ : ℕ → Measure ℕ) [∀ z, IsProbabilityMeasure (ξ z)] :
    (∀ z, IsProbabilityMeasure (sizeStep ξ z)) ∧
      controlledStep (sizeStep ξ) (Measure.dirac 1) = sizeStep ξ := by
  refine ⟨fun z => Measure.isProbabilityMeasure_convPow z, ?_⟩
  funext z
  have e : (Measure.dirac (1 : ℕ)).convPow = Measure.dirac := by
    funext k
    simp [Measure.convPow_dirac]
  rw [controlledStep, e, Measure.bind_dirac]

/-- If zero is attainable and can give rise to a positive population, there is no
size-dependent representation of the chain from this initial size. -/
theorem not_representable_of_revival [∀ z, IsProbabilityMeasure (P z)]
    (h₀ : Attainable P start 0) (h : 0 < (P 0).real {z | 0 < z}) : ¬Representable start P := by
  intro he
  obtain ⟨ρ, _, hp⟩ := representable_iff.mp he 0 h₀
  rw [hp, Measure.convPow_zero] at h
  simp [measureReal_def] at h

/-- Fix probability control laws `φ` with `φ 0` concentrated at zero and a probability
offspring law `ν`. For any probability laws `ρ z` whose `z`-fold convolution is `φ z` at
each attainable positive size `z`, the equivalent size-dependent process can use exactly
`(ρ z).bind ν.convPow` as its offspring law at `z`: draw the family count from `ρ z`,
then sum that many independent copies of `ν`. No root condition is needed at other sizes. -/
theorem sameLaw_of_control_roots (ρ : ℕ → Measure ℕ) [∀ z, IsProbabilityMeasure (ρ z)]
    [∀ z, IsProbabilityMeasure (φ z)] [IsProbabilityMeasure ν] (h₀ : φ 0 = Measure.dirac 0)
    (h : ∀ z, 0 < z → Attainable (controlledStep φ ν) start z → φ z = (ρ z).convPow z) :
    SameLaw start (controlledStep φ ν) (sizeStep (controlledStep ρ ν)) := by
  have := controlled_probability φ ν
  have := controlled_probability ρ ν
  have hs (z) : IsProbabilityMeasure (sizeStep (controlledStep ρ ν) z) :=
    Measure.isProbabilityMeasure_convPow z
  refine sameLaw_iff.mpr fun z hz => ?_
  rcases z.eq_zero_or_pos with rfl | hp
  · rw [controlledStep, h₀, Measure.dirac_bind measurable_from_nat, sizeStep,
      Measure.convPow_zero, Measure.convPow_zero]
  refine eq_of_pgf fun s hmem => ?_
  have hi := MathlibExt.Probability.integrable_pow_of_abs_le_one (μ := ν) measurable_id
    (show |s| ≤ 1 by rw [abs_of_nonneg hmem.1]; exact hmem.2)
  unfold controlledStep sizeStep
  rw [pgf_compound _ _ hmem.1 hi, h z hp hz, pgf_convPow _ _ hmem.1,
    pgf_compound _ _ hmem.1 hi]
  exact pgf_convPow (ρ z) z (integral_nonneg fun k => pow_nonneg hmem.1 k)

/-- A control with probability laws at every size that is divisible from `start` admits
a size-dependent representation for the fixed offspring probability law `ν`. -/
theorem DivisibleControl.representable [∀ z, IsProbabilityMeasure (φ z)] [IsProbabilityMeasure ν]
    (h : DivisibleControl start φ ν) : Representable start (controlledStep φ ν) := by
  have := controlled_probability φ ν
  refine representable_iff.mpr fun z hz => ?_
  cases z with
  | zero =>
    refine ⟨ν, inferInstance, ?_⟩
    rw [controlledStep, h.1, Measure.dirac_bind measurable_from_nat]
  | succ z => exact (h.2 _ (Nat.succ_pos _) hz).compound ν

end Domains.Biology.PopulationDynamics.ControlledBranching
