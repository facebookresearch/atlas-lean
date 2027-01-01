/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The private and social phases of a commuting SIS model

The two triples of the state give susceptible and infected counts, respectively. Within each
triple the order is non-commuters, commuters at home, commuters at the central meeting place.
The time fractions determine constant transition rates, not periodic coefficients.
-/

public section

namespace Domains.Biology.Epidemiology.CommutingPhaseSIS

/-- **Private and social phase equations for a commuting SIS model.**
The right-hand side of the commuting SIS equations, in susceptible and infected triples.
Each triple lists non-commuters, private-phase commuters and social-phase commuters. The forces
`Λ` and `Λc` take the susceptible and infected totals in their respective phases. Private
infection pools the first two groups; recovery at rate `ρ` occurs only there. For each status
with social time fraction `τ` (`τS` or `τI`), commuters leave home at rate `1/(1-τ)` and
return at rate `1/τ` per day. The model uses fractions strictly between zero and one.

Source: [H. Seno, *An SIS model for the epidemic dynamics with two phases of the human day-to-day
activity* (model (3), constraints (4)–(5))][seno2020sis] (not read; unverified). -/
noncomputable def commutingField (ρ τS τI : ℝ) (Λ Λc : ℝ → ℝ → ℝ)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  let S := x.1
  let I := x.2
  let L := Λ (S 0 + S 1) (I 0 + I 1)
  let C := Λc (S 2) (I 2)
  let s := S 1 / (1 - τS) - S 2 / τS
  let i := I 1 / (1 - τI) - I 2 / τI
  (![-L * S 0 + ρ * I 0, -L * S 1 + ρ * I 1 - s, -C * S 2 + s],
   ![L * S 0 - ρ * I 0, L * S 1 - ρ * I 1 - i, C * S 2 + i])

/-- **Disease-free susceptible counts in the commuting-phase SIS model.**
Disease-free susceptible counts for population `N`, commuter fraction `p` and susceptible
social time fraction `τS`: `(1-p)N` non-commuters, `(1-τS)pN` commuters at home and `τS p N`
commuters at the meeting place.

Source: [H. Seno, *An SIS model for the epidemic dynamics with two phases of the human day-to-day
activity* (equation (12))][seno2020sis] (not read; unverified). -/
noncomputable abbrev commutingSusceptiblesAtDFE (N p τS : ℝ) : Fin 3 → ℝ :=
  ![(1 - p) * N, (1 - τS) * p * N, τS * p * N]

/-- **Disease-free equilibrium of the commuting-phase SIS model.**
With no infections and susceptible counts `((1-p)N, (1-τS)pN, τS p N)`, all six rates of
change vanish if the two forces vanish at zero infectives and `0 < τS < 1`. This identity holds
for all real `N, p, ρ, τI`, including the endpoints `p = 0, 1`. Division by zero gives zero.

Source: [H. Seno, *An SIS model for the epidemic dynamics with two phases of the human day-to-day
activity* (model (3), equilibrium (12))][seno2020sis] (not read; unverified).
The unrestricted algebraic identity is derived here. -/
theorem commutingField_diseaseFree (N p ρ τS τI : ℝ) (Λ Λc : ℝ → ℝ → ℝ)
    (hτ : τS ∈ Set.Ioo (0 : ℝ) 1) (hΛ : ∀ s, Λ s 0 = 0) (hΛc : ∀ s, Λc s 0 = 0) :
    commutingField ρ τS τI Λ Λc (commutingSusceptiblesAtDFE N p τS, 0) = 0 := by
  have hs : (1 - τS) * p * N / (1 - τS) - τS * p * N / τS = 0 := by
    have ht := hτ.1.ne'
    have ht' := sub_ne_zero.mpr hτ.2.ne'
    field_simp
    ring
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [commutingField, commutingSusceptiblesAtDFE, hΛ, hΛc, hs]

end Domains.Biology.Epidemiology.CommutingPhaseSIS
