/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Testing and quarantine in an activity-driven SIS model

Coordinates `0, 1, 2` represent susceptibility, mild infection and quarantine. Only mild
infections transmit. A new severe case enters quarantine directly, and testing moves a mild
case into quarantine. Recovery from either infected compartment restores susceptibility.

`Parameters.drift` separates these transfers from the choice of contact partner. For a finite
population, a partner is drawn uniformly from the other individuals. In the limiting equations
for the population fractions, the partner's probability of mild infection is the mild fraction.

## References

* [K. Frieswijk, L. Zino and M. Cao, *Modelling the Effect of Vaccination and Human Behaviour
  on the Spread of Epidemic Diseases on Temporal Networks* (ECC 2022,
  pp. 2291–2296)][frieswijk2022modelling] (not read; unverified).
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.ActivityDrivenTesting

open scoped BigOperators

/-- Controls and disease parameters, leaving the testing rate free. The first seven entries
are probabilities or fractions in `[0, 1]`, and recovery has positive rate in the model. -/
structure Parameters where
  /-- Transmission probability per close contact before interventions. -/
  lam : ℝ
  /-- Effectiveness of non-pharmaceutical interventions. -/
  η : ℝ
  /-- Probability that a mildly infectious individual keeps distance. -/
  σ : ℝ
  /-- Fraction vaccinated. -/
  v : ℝ
  /-- Vaccine effectiveness against transmission. -/
  γt : ℝ
  /-- Probability of a severe infection without vaccination. -/
  pq : ℝ
  /-- Vaccine effectiveness against severe disease. -/
  γq : ℝ
  /-- Recovery rate from either mild infection or quarantine. -/
  β : ℝ

namespace Parameters

noncomputable section

variable (P : Parameters)

/-- Transmission coefficient `Θ`. Each endpoint initiates contacts at unit rate. -/
def transmission : ℝ := 2 * (1 - P.η) * (1 - P.σ) * P.lam * (1 - P.γt * P.v)

/-- Fraction `π` of new infections entering the transmitting compartment. -/
def mild : ℝ := 1 - P.pq * (1 - P.γq * P.v)

/-- Critical testing rate `Θπ - β`, not truncated at zero. -/
def testingThreshold : ℝ := P.transmission * P.mild - P.β

/-- Drift of `(S, I, Q)` at testing rate `c` when a contact partner has probability `i` of
mild infection. Incidence `Θ S i` splits between `I` and `Q` in proportions `π` and `1 - π`. -/
def drift (c i : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let incidence := P.transmission * x 0 * i
  ![P.β * (x 1 + x 2) - incidence,
    P.mild * incidence - (P.β + c) * x 1,
    (1 - P.mild) * incidence + c * x 1 - P.β * x 2]

/-- Individual mean-field equations for `n ≥ 2`: individual `j` meets a uniformly random
partner among the `n - 1` individuals other than `j`. -/
def finiteField (c : ℝ) {n : ℕ} (x : Fin n → Fin 3 → ℝ) (j : Fin n) : Fin 3 → ℝ :=
  P.drift c (𝔼 k ∈ Finset.univ.erase j, x k 1) (x j)

/-- Large-population field for the averaged state `(y_s, y_i, y_q)`. -/
def limitingField (c : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ := P.drift c (y 1) y

/-- Endemic fractions `(S, I, Q)` for a testing rate `0 ≤ c < Θπ - β`. In this regime
`Θπ`, `Θ` and `β + c` are positive for physical parameters. Outside it the expression is
just an algebraic formula, with Lean's convention `x / 0 = 0`. -/
def endemic (c : ℝ) : Fin 3 → ℝ :=
  let s := (P.β + c) / (P.transmission * P.mild)
  let a := P.β * P.mild / (P.β + c)
  ![s, a - P.β / P.transmission, (1 - a) * (1 - s)]

/-- The transfers balance for every partner prevalence, including the individual and
population choices of prevalence. -/
theorem sum_drift (c i : ℝ) (x : Fin 3 → ℝ) : ∑ k, P.drift c i x k = 0 := by
  simp [Fin.sum_univ_succ, drift]
  ring

/-- The wholly susceptible population is stationary at every testing rate. -/
theorem limitingField_diseaseFree (c : ℝ) : P.limitingField c ![1, 0, 0] = 0 := by
  funext k
  fin_cases k <;> simp [limitingField, drift]

end

end Parameters

end Domains.Biology.Epidemiology.ActivityDrivenTesting
