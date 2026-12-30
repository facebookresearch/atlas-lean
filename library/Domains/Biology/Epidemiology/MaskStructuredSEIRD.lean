/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Mask effects in a two-group SEIRD model

Mask status is `false` for a non-wearer and `true` for a wearer. The same two multipliers
act on instantaneous transmission and on the expected infections over an infectious lifetime.
The former takes the unmasked contributions of the three infectious stages as rates; the latter
uses the unmasked basic reproduction number, without specifying stage transition rates.

Source: ATLAS, *Relative susceptibility and transmissibility of mask wearers*, Model,
Demand model and Expansion.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.MaskStructuredSEIRD

open scoped NNReal unitInterval

/-- Residual susceptibility and transmissibility of a wearer relative to a non-wearer.
Both range independently over the closed unit interval. -/
structure Mask where
  /-- Relative susceptibility of a susceptible wearer. -/
  rs : I
  /-- Relative transmissibility of an infectious wearer. -/
  rt : I

/-- The fraction `1 - rs` of susceptibility removed by the mask. -/
def Mask.protection (m : Mask) : I := σ m.rs

/-- The fraction `1 - rt` of transmissibility removed by the mask. -/
def Mask.containment (m : Mask) : I := σ m.rt

/-- Susceptibility multiplier for a recipient: `rs` for a wearer and `1` otherwise. -/
def Mask.susceptibility (m : Mask) (i : Bool) : ℝ := if i then m.rs else 1

/-- Transmissibility multiplier for a source: `rt` for a wearer and `1` otherwise. -/
def Mask.transmissibility (m : Mask) (j : Bool) : ℝ := if j then m.rt else 1

/-- A state of a closed population of fixed size `N`. Each compartment has a non-wearing
(`false`) and a mask-wearing (`true`) part. Deaths remain in the population accounting. -/
structure State (N : ℝ≥0) where
  /-- Susceptible. -/
  S : Bool → ℝ≥0
  /-- Exposed. -/
  E : Bool → ℝ≥0
  /-- Presymptomatic. -/
  IP : Bool → ℝ≥0
  /-- Asymptomatic or mildly ill. -/
  IA : Bool → ℝ≥0
  /-- Symptomatic. -/
  IS : Bool → ℝ≥0
  /-- Recovered. -/
  R : Bool → ℝ≥0
  /-- Dead. -/
  D : Bool → ℝ≥0
  /-- The fourteen counts sum to `N`. -/
  total : ∑ j, (S j + E j + IP j + IA j + IS j + R j + D j) = N

/-- Force of infection on a susceptible of status `i` under random mixing. For each source
status `j`, weight the presymptomatic, asymptomatic or mild, and symptomatic counts by their
unmasked transmission rates `βP`, `βA`, `βS`. Scale that contribution by `rt` if `j` wears a
mask, sum over both sources, divide by `N` and scale by `rs` if `i` wears a mask. The formula
extends by zero to the empty population. -/
noncomputable def forceOfInfection {N : ℝ≥0} (m : Mask) (x : State N) (βP βA βS : ℝ≥0)
    (i : Bool) : ℝ :=
  m.susceptibility i * (∑ j, m.transmissibility j *
    ((βP * x.IP j + βA * x.IA j + βS * x.IS j : ℝ≥0) : ℝ)) / N

/-- Expected new infections of status `i` from one infective of fixed status `j`. With mask
coverage `f` independent of infection and proportional mixing, the recipient shares are `1 - f`
and `f`. Multiply each share by the unmasked basic reproduction number `R₀`, the recipient's
susceptibility multiplier and the source's transmissibility multiplier. -/
def nextGenerationMatrix (m : Mask) (R₀ : ℝ≥0) (f : I) : Matrix Bool Bool ℝ :=
  Matrix.vecMulVec (fun i => (R₀ : ℝ) * m.susceptibility i * (if i then (f : ℝ) else 1 - f))
    m.transmissibility

/-- Basic reproduction number at independent coverage `f` under proportional mixing, given
the unmasked number `R₀`. The matrix already counts infections per generation, so taking the
transfer matrix to be the identity gives its spectral radius. -/
noncomputable def reproductionNumber (m : Mask) (R₀ : ℝ≥0) (f : I) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 (nextGenerationMatrix m R₀ f) 1

/-- Per-capita mask demand among healthy and asymptomatic people as a function of the reported
symptomatic count: `1 / (1 + exp (-k₁ * (reported - k₂)))`. The rate parameter is `k₁` and
`k₂` is the count at half demand. -/
noncomputable def maskDemand (k₁ k₂ : ℝ) (reported : ℝ≥0) : I :=
  unitInterval.sigmoid (k₁ * (reported - k₂))

end Domains.Biology.Epidemiology.MaskStructuredSEIRD
