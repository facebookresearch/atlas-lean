/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Vaccination in a finite set of age classes

The state is `((S, I), (R, D))`. Only the first pair drives the infections. The other pair
records the two removal channels, with effective vaccinations counted among recoveries.
`Parameters.field` allows arbitrary rates; in particular `IsSolutionOn` does not presuppose
positivity, invariance, differentiability of the input or convergence of the state.

The two coordinates per class for feedback design are the infected count and `Parameters.slope`.
The drift of the latter uses the slopes of **all** classes, whereas its input coefficient
involves only the class's own vaccination rate. The quotient defining `Parameters.law` is used
on `Parameters.domain`, not as a prescription for continuing through a singularity.

Source: ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*
(model, exponential decay theorem and expansion). The bibliography there is not verified here.
-/

public section

open MeasureTheory Set Filter Topology

namespace Domains.Biology.Epidemiology.AgeStructuredSIRD

/-- The two interacting counts (susceptible, infected) and two cumulative counts
(recovered including immunisations, deceased), all indexed by age class. -/
abbrev State (n : ℕ) := ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) × (Fin n → ℝ)

/-- Constant SIRD data for a nonempty population of age classes. Transmission and efficacy
are positive probabilities. Class sizes are positive. Recovery and death rates are nonnegative
with positive sum in each class. Contacts are nonnegative; a class may have no contacts with
some or all classes. -/
structure Parameters (n : ℕ) where
  /-- At least one class. -/
  classes : 0 < n
  /-- Population sizes, including the deceased. -/
  size : Fin n → ℝ
  /-- Row `k` gives contacts of a susceptible in class `k` with each class. -/
  contact : Fin n → Fin n → ℝ
  /-- Chance of infection per infectious contact. -/
  transmission : ℝ
  /-- Recovery rates. -/
  recovery : Fin n → ℝ
  /-- Death rates. -/
  mortality : Fin n → ℝ
  /-- Chances that vaccination immunises. -/
  efficacy : Fin n → ℝ
  size_pos : ∀ k, 0 < size k
  contact_nonneg : ∀ k j, 0 ≤ contact k j
  transmission_mem : transmission ∈ Ioc 0 1
  recovery_nonneg : ∀ k, 0 ≤ recovery k
  mortality_nonneg : ∀ k, 0 ≤ mortality k
  removal_pos : ∀ k, 0 < recovery k + mortality k
  efficacy_mem : ∀ k, efficacy k ∈ Ioc 0 1

/-- Positive coefficients on the infected count and its time derivative, respectively. -/
structure Gains (n : ℕ) where
  /-- Coefficient of the count. -/
  α₁ : Fin n → ℝ
  /-- Coefficient of its derivative. -/
  α₂ : Fin n → ℝ
  first_pos : ∀ k, 0 < α₁ k
  second_pos : ∀ k, 0 < α₂ k

noncomputable section

variable {n : ℕ} (m : Parameters n)

namespace Parameters

/-- The admissible box `B`: nonnegative counts partition each fixed class size. Equivalently
for the interacting pair, `S, I ≥ 0` and `S + I ≤ N`, with the balance split between `R, D`. -/
def box : Set (State n) :=
  {x | ∀ k, 0 ≤ x.1.1 k ∧ 0 ≤ x.1.2 k ∧ 0 ≤ x.2.1 k ∧ 0 ≤ x.2.2 k ∧
    x.1.1 k + x.1.2 k + x.2.1 k + x.2.2 k = m.size k}

/-- Total rate of exit from infection. -/
def removal (k : Fin n) : ℝ := m.recovery k + m.mortality k

/-- Infection hazard per susceptible given the infected counts `i`. The linear expression
also evaluates the time derivative of the hazard when fed the derivatives of those counts. -/
def force (i : Fin n → ℝ) (k : Fin n) : ℝ :=
  m.transmission * ∑ j, m.contact k j * i j / m.size j

/-- New cases less removals, the second coordinate of the normal form. -/
def slope (x : State n) (k : Fin n) : ℝ :=
  x.1.1 k * m.force x.1.2 k - m.removal k * x.1.2 k

/-- SIRD vector field at state `x` with vaccination rates `u`. Each effective vaccination
transfers a susceptible to the recovered compartment without changing the infected count. -/
def field (x : State n) (u : Fin n → ℝ) : State n :=
  let vaccinated := fun k => m.efficacy k * u k * x.1.1 k
  ((fun k => -(x.1.1 k * m.force x.1.2 k) - vaccinated k, m.slope x),
    (fun k => m.recovery k * x.1.2 k + vaccinated k, fun k => m.mortality k * x.1.2 k))

/-- Integral solution from time zero on an interval `J` starting there. The right hand side
must be integrable on every initial segment. -/
def IsSolutionOn (u : ℝ → Fin n → ℝ) (x : ℝ → State n) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, IntervalIntegrable (fun s => m.field (x s) (u s)) volume 0 t ∧
    x t = x 0 + ∫ s in (0 : ℝ)..t, m.field (x s) (u s)

/-- Convergence to one admissible equilibrium, with no infections and no further effective
vaccinations. The equilibrium can depend on the trajectory. -/
def TendsToDiseaseFree (θ : State n → Fin n → ℝ) (x : ℝ → State n) : Prop :=
  ∃ y ∈ m.box, (∀ k, y.1.2 k = 0 ∧ θ y k * y.1.1 k = 0) ∧ Tendsto x atTop (𝓝 y)

/-- The regularity domain `𝒟`: neither the susceptible count nor infectious contact pressure
vanishes in any class. The positive transmission probability does not affect this test. -/
def domain : Set (State n) := {x | ∀ k, x.1.1 k ≠ 0 ∧ m.force x.1.2 k ≠ 0}

/-- Uncontrolled second derivative of the infected count, including the change in hazard
caused by infection and removal in every class. -/
def drift (x : State n) (k : Fin n) : ℝ :=
  -(x.1.1 k * m.force x.1.2 k ^ 2) + x.1.1 k * m.force (m.slope x) k -
    m.removal k * m.slope x k

/-- Diagonal entry of the matrix multiplying vaccination rates in the second derivative. -/
def coefficient (x : State n) (k : Fin n) : ℝ :=
  -(m.efficacy k * x.1.1 k * m.force x.1.2 k)

/-- Feedback fixing the acceleration at `-α₂ I' - α₁ I`. The quotient is zero when its
denominator vanishes by the real division convention; linearisation only uses regular states. -/
def law (a : Gains n) (x : State n) (k : Fin n) : ℝ :=
  (-(a.α₂ k * m.slope x k) - a.α₁ k * x.1.2 k - m.drift x k) / m.coefficient x k

/-- Gain prescription for nonnegative vaccination. Write `Γ` for the largest removal rate,
and `b` for `Γ` plus the class's contact row sum. Then `α₁ > γ b` and `α₂ = γ + b`,
where `γ` is the class's own removal rate. -/
def GainCondition (a : Gains n) : Prop :=
  let Γ := Finset.univ.sup' ⟨⟨0, m.classes⟩, Finset.mem_univ _⟩ m.removal
  ∀ k, let b := Γ + ∑ j, m.contact k j
       m.removal k * b < a.α₁ k ∧ a.α₂ k = m.removal k + b

/-- A Lipschitz saturation of `law` with positive cutoffs and cap. Each class must have room
in the box to exceed both cutoffs. On the box we clip the raw rate symmetrically at a moving
bound: the least of `cap`, a positive multiple of the smaller excess over the two cutoffs
(positive part), and a positive multiple of infection pressure. The slopes are fixed per class.
In the interior with positive pressure it preserves the sign of every nonzero rate and agrees
with the raw rate whenever its magnitude is within the moving bound. -/
def IsSaturation (a : Gains n) (s i : Fin n → ℝ) (cap : ℝ) (θ : State n → Fin n → ℝ) : Prop :=
  (∀ k, 0 < s k ∧ 0 < i k ∧ s k + i k < m.size k) ∧ 0 < cap ∧ (∃ K, LipschitzWith K θ) ∧
    ∃ c d : Fin n → ℝ, (∀ k, 0 < c k ∧ 0 < d k) ∧ ∀ y ∈ m.box, ∀ k,
      let gap := max 0 (min (y.1.1 k - s k) (y.1.2 k - i k))
      let b := min cap (min (c k * gap) (d k * m.force y.1.2 k))
      θ y k = max (-b) (min b (m.law a y k))

end Parameters

end

end Domains.Biology.Epidemiology.AgeStructuredSIRD
