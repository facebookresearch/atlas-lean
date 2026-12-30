/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Drug resistance in two equally sized demes

Deme `0` is untreated and deme `1` always treats infections. Rows of each infection matrix
index recipients and columns index donors. Multiplication by the susceptible fraction in the
recipient deme gives the incidence away from the infection-free state.

## References

* [M. S. Krieger et al., *Population structure across scales facilitates coexistence and
  spatial heterogeneity of antibiotic-resistant infections* (Methods,
  Equation 2)][krieger2020population] (not read; unverified).
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.TwoDemeDrugResistance

open Matrix

/-- Within-deme prevalences of the sensitive strain (`x.1`) and resistant strain (`x.2`),
each in untreated, treated order. -/
abbrev State := (Fin 2 → ℝ) × (Fin 2 → ℝ)

/-- Both prevalences are nonnegative and their sum in each deme is at most one. -/
def stateSpace : Set State :=
  {x | ∀ i, 0 ≤ x.1 i ∧ 0 ≤ x.2 i ∧ x.1 i + x.2 i ≤ 1}

/-- Sensitive new-infection matrix at zero prevalence. Transmission within a deme (`κ`) and
between demes (`β`) is reduced by the factor `1 - ε` for donors in the treated deme. Each
source deme accounts for half the population. -/
noncomputable def sensitiveInfections (κ β ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • !![κ, β * (1 - ε); β, κ * (1 - ε)]

/-- Resistant new-infection matrix at zero prevalence. Each source deme has weight `1/2`;
the cost `c` reduces both within-deme (`κ`) and between-deme (`β`) transmission. -/
noncomputable def resistantInfections (κ β c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((1 - c) / 2) • !![κ, β; β, κ]

/-- Two-deme SIS vector field with within- and between-deme rates `κ` and `β`, recovery
rate `g`, treatment efficacy `ε` and resistance cost `c`. Only uninfected hosts in each
deme are susceptible to either strain. -/
noncomputable def field (κ β g ε c : ℝ) (x : State) : State :=
  let s := fun i => 1 - x.1 i - x.2 i
  (fun i => (sensitiveInfections κ β ε *ᵥ x.1) i * s i - g * x.1 i,
   fun i => (resistantInfections κ β c *ᵥ x.2) i * s i - g * x.2 i)

end Domains.Biology.Epidemiology.TwoDemeDrugResistance
