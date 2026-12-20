/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Matrix.Mul

/-!
# Two-patch SIR dynamics with permanent residents and commuters

A cohort is indexed first by **where it is now**. This makes transmission local to a patch,
whereas movement couples the two cohorts of commuters with the same home. We use the same
matrices for the nonlinear equations and for the infected block at full susceptibility.

Source: ATLAS, *Reproduction number of the two-patch commuter SIR model*
(`af_b273a2c9cb5d47407d384b69`, model and explicit threshold), which credits
A. Rapaport and I. Mimouni (not read; unverified).
-/

@[expose] public noncomputable section

namespace Domains.Biology.Epidemiology.TwoPatchCommuterSIR

open scoped Matrix

/-- Patches one and two are `false` and `true`. In patch `i`, `(i, none)` denotes permanent
residents and `(i, some j)` denotes commuters whose home is `j`, including `j = i`. -/
abbrev Cohort := Bool × Option Bool

/-- Counts `(S, I)` by cohort. At demographic balance the recovered count is the cohort's
fixed size minus `S + I`. -/
abbrev State := (Cohort → ℝ) × (Cohort → ℝ)

/-- Census and rates of the two patches, before imposing sign or denominator conditions. -/
structure Parameters where
  /-- Total population by home patch. -/
  home : Bool → ℝ
  /-- Number of commuters by home patch. -/
  commuters : Bool → ℝ
  /-- Rate of leaving home, by home patch. -/
  leave : Bool → ℝ
  /-- Rate of returning home, by home patch. -/
  returnRate : Bool → ℝ
  /-- Transmission rate by current patch. -/
  β : Bool → ℝ
  /-- Common recovery rate. -/
  γ : ℝ

namespace Parameters

variable (p : Parameters)

/-- Balanced cohort sizes. Commuters spend the fraction `μ / (λ + μ)` at home and
`λ / (λ + μ)` away, with `λ` the departure and `μ` the return rate of their home patch.
Division by zero gives zero outside the model's domain. -/
def population (g : Cohort) : ℝ :=
  match g.2 with
  | none => p.home g.1 - p.commuters g.1
  | some i => (if g.1 = i then p.returnRate i else p.leave i) /
      (p.leave i + p.returnRate i) * p.commuters i

/-- Total physically present in patch `i`, including visitors but excluding absentees. -/
def present (i : Bool) : ℝ := ∑ j, p.population (i, j)

/-- Net movement matrix acting on counts in any one compartment. Each commuter column
transfers mass to the other patch at the applicable departure or return rate, keeping the
home label. Permanent residents have zero rows and columns. -/
def movement : Matrix Cohort Cohort ℝ :=
  Matrix.of fun g h =>
    match h.2 with
    | none => 0
    | some i =>
      let rate := if h.1 = i then p.leave i else p.returnRate i
      if g.2 = some i then (if g.1 = h.1 then -rate else rate) else 0

/-- New infections per infective at susceptible counts `S`. Only pairs in the same patch
contribute, at the local transmission rate times the susceptible cohort's share of the
population present there. An empty patch gives zero by the division convention. -/
def infection (S : Cohort → ℝ) : Matrix Cohort Cohort ℝ :=
  Matrix.of fun g h => if g.1 = h.1 then p.β g.1 * S g / p.present g.1 else 0

/-- Net loss from the infected compartments other than new infections: recovery minus
net movement. -/
def transition : Matrix Cohort Cohort ℝ := p.γ • 1 - p.movement

/-- SIR vector field at balanced cohort sizes. Infection moves susceptibles to the infected
compartment; recovery removes infectives. Both compartments undergo the same movement. -/
def field (x : State) : State :=
  let incidence := p.infection x.1 *ᵥ x.2
  (p.movement *ᵥ x.1 - incidence, incidence - p.transition *ᵥ x.2)

/-- Isolated patch reproduction number `βᵢ / γ`, zero by convention when `γ = 0`. -/
def isolated (i : Bool) : ℝ := p.β i / p.γ

/-- Entry in row `k`, column `i` of the two-patch reduction. Weight the isolated number
of patch `i` by the fractions of infectious time spent in `k`, averaging over the cohorts
present in `i` at infection. A zero denominator gives zero for that quotient. -/
def q (k i : Bool) : ℝ :=
  let j := !i
  let share := fun tag => p.population (i, tag) / p.present i
  let d := fun a => p.γ + p.leave a + p.returnRate a
  p.isolated i * (if k = i then
    share none + share (some i) * ((p.γ + p.returnRate i) / d i) +
      share (some j) * ((p.γ + p.leave j) / d j)
    else share (some i) * (p.leave i / d i) + share (some j) * (p.returnRate j / d j))

/-- Larger-root formula for the commuter threshold. For arbitrary inputs `Real.sqrt` gives
zero on a negative discriminant. -/
def threshold : ℝ :=
  let a := p.q false false
  let d := p.q true true
  (a + d + Real.sqrt ((d - a) ^ 2 + 4 * p.q false true * p.q true false)) / 2

end Parameters

end Domains.Biology.Epidemiology.TwoPatchCommuterSIR
