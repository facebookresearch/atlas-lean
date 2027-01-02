/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.UnitInterval
public import MathlibExt.MeasureTheory.OptimalTransport.MongeKantorovich

/-!
# Static and dynamic Schrödinger bridge problems

For a topological state space `E`, paths are the continuous maps `C(I, E)` from the unit interval,
with the Borel σ-algebra of the compact-open topology (uniform convergence for Polish `E` with
a compatible metric). Given a reference path measure `R` and
prescribed initial and final laws `μ₀` and `μ₁`, the dynamic Schrödinger problem minimizes the
relative entropy `klDiv P R` over path probability measures `P` with time-`0` law `μ₀` and
time-`1` law `μ₁`, and the static problem minimizes `klDiv π R₀₁` over the couplings `π` of `μ₀`
and `μ₁`, where `R₀₁` is the joint law of the endpoints under `R`. This module gives the endpoint
map and law, the values of the two problems, and I-projections. That the static problem with a
finite value has exactly one minimizer, the I-projection of `R₀₁` on the couplings, is the target
statement `existsUnique_isIProjection_of_staticValue_lt_top`.

## Implementation notes

* The reference path measure `R` is meant to be a probability measure, as on the page. Léonard
  allows any σ-finite `R`; for measures that are not probability measures, Mathlib's `klDiv`
  adds a mass correction and differs from his relative entropy `H`.

Source: C. Léonard, “A survey of the Schrödinger problem and some of its connections with
optimal transport”, Discrete and Continuous Dynamical Systems 34(4):1533–1574 (2014),
https://doi.org/10.3934/dcds.2014.34.1533, §2.1, p. 1539, and §2.4, Definitions 2.1 and 2.2,
p. 1540; I. Csiszár, “I-divergence geometry of probability distributions and minimization
problems”, Annals of Probability 3(1):146–158 (1975), https://doi.org/10.1214/aop/1176996454,
(1.5), p. 147.
-/

@[expose] public section

open MeasureTheory InformationTheory
open scoped ENNReal unitInterval

namespace MathlibExt.MeasureTheory.OptimalTransport.SchrodingerBridge

open MathlibExt.Analysis.OptimalTransportWanted.Analysis (Couplings)

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

/-- **Endpoints of a path.**
The pair `(ω 0, ω 1)` of the positions of the path `ω` at times `0` and `1`.

Source: C. Léonard, “A survey of the Schrödinger problem and some of its connections with
optimal transport”, Discrete and Continuous Dynamical Systems 34(4):1533–1574 (2014),
https://doi.org/10.3934/dcds.2014.34.1533, §2.1, p. 1539 (the map `(X₀, X₁)`). -/
def endpoints (ω : C(I, E)) : E × E :=
  (ω 0, ω 1)

/-- **Endpoint law of a path measure.**
`R₀₁ = (X₀, X₁)_# R`, the image of the path measure `R` under `endpoints`.

This is the ordinary image measure when `E` carries its Borel σ-algebra, as everywhere in this
module: both endpoint evaluations are then continuous, so `endpoints` is measurable. The definition
itself does not ask for this. If `endpoints` were not almost everywhere measurable for a nonzero
`R`, `Measure.map` would return an arbitrarily chosen Dirac mass instead.

Source: C. Léonard, “A survey of the Schrödinger problem and some of its connections with
optimal transport”, Discrete and Continuous Dynamical Systems 34(4):1533–1574 (2014),
https://doi.org/10.3934/dcds.2014.34.1533, §2.1, p. 1539, and §2.4, p. 1540 (the projection
`R₀₁ = (X₀, X₁)_# R`). -/
noncomputable def endpointLaw (R : Measure C(I, E)) : Measure (E × E) :=
  R.map endpoints

/-- **Value of the dynamic Schrödinger problem.**
The infimum of the relative entropy `klDiv P R` over the path probability measures `P` whose
time-`0` law is `μ₀` and whose time-`1` law is `μ₁`.

The two constraints are about the ordinary laws of `ω 0` and `ω 1` when `E` carries its Borel
σ-algebra, as everywhere in this module: the evaluations are then continuous, hence measurable. The
definition itself does not ask for this. For an evaluation that is not almost everywhere measurable
under `P`, `Measure.map` would return an arbitrarily chosen Dirac mass instead of a law.

Source: C. Léonard, “A survey of the Schrödinger problem and some of its connections with
optimal transport”, Discrete and Continuous Dynamical Systems 34(4):1533–1574 (2014),
https://doi.org/10.3934/dcds.2014.34.1533, §2.4, Definition 2.1, p. 1540 (the problem
`(S_dyn)`). -/
noncomputable def dynamicValue (μ₀ μ₁ : Measure E) (R : Measure C(I, E)) : ℝ≥0∞ :=
  ⨅ (P : Measure C(I, E))
    (_ : IsProbabilityMeasure P ∧ P.map (fun ω => ω 0) = μ₀ ∧ P.map (fun ω => ω 1) = μ₁),
    klDiv P R

/-- **Value of the static Schrödinger problem.**
The infimum of the relative entropy `klDiv π ρ` over the couplings `π` of `μ₀` and `μ₁`, the
probability measures on `E × E` with marginals `μ₀` and `μ₁`.

Source: C. Léonard, “A survey of the Schrödinger problem and some of its connections with
optimal transport”, Discrete and Continuous Dynamical Systems 34(4):1533–1574 (2014),
https://doi.org/10.3934/dcds.2014.34.1533, §2.4, Definition 2.2, p. 1540 (the problem `(S)`,
with `ρ = R₀₁`). -/
noncomputable def staticValue (μ₀ μ₁ : Measure E) (ρ : Measure (E × E)) : ℝ≥0∞ :=
  ⨅ π ∈ Couplings μ₀ μ₁, klDiv π ρ

/-- **I-projection.**
A measure `π ∈ S` with finite relative entropy with respect to `ν` is an I-projection of `ν` on
`S` when that relative entropy is the least over `S`: `klDiv π ν = ⨅ ρ ∈ S, klDiv ρ ν`.

Source: I. Csiszár, “I-divergence geometry of probability distributions and minimization
problems”, Annals of Probability 3(1):146–158 (1975), https://doi.org/10.1214/aop/1176996454,
(1.5), p. 147. -/
def IsIProjection {α : Type*} [MeasurableSpace α] (S : Set (Measure α)) (ν π : Measure α) :
    Prop :=
  π ∈ S ∧ klDiv π ν < ∞ ∧ klDiv π ν = ⨅ ρ ∈ S, klDiv ρ ν

end MathlibExt.MeasureTheory.OptimalTransport.SchrodingerBridge
