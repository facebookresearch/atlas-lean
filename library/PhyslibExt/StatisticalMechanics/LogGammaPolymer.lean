/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Probability.HasLaw
public import MathlibExt.Probability.Distributions.InverseGamma

/-!
# The log-gamma polymer with stationary boundary weights

## i. Overview

A site field `Y` assigns a multiplicative weight to each point of the nonnegative quadrant
in each outcome. In terms of a potential, this is its exponential. The boundary model starts
at `(0, 0)`; the model without boundary starts at `(1, 1)` and needs no law on the axes.

## ii. Key definitions

`IsStationaryEnvironment` and `IsBulkEnvironment` specify the two laws. Both use the same
`partition`, `quenchedMass` and `annealedMass` for arbitrary rectangles. The definitions fix
the gamma rate at one; the source also discusses changing the common parameter after (2.4).

## iii. Table of contents

* A. Laws of the environment
* B. Paths and polymer masses

## iv. References

* [T. Seppäläinen, *Scaling for a one-dimensional directed polymer with boundary conditions
  (revised)* (arXiv:0911.2446v4, 2015, §2, pp. 5–9)][seppalainen2015scalingv4].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace StatMech.LogGammaPolymer

variable {Ω : Type*}

/-!
## A. Laws of the environment
-/

/-- Under the probability measure `P`, the weights `Y` are independent positive random
variables on the nonnegative quadrant, with weight one at the origin. For `0 < θ < μ`,
the reciprocals have unit-rate gamma laws of shape `θ` on the positive horizontal axis
(the `U` weights), `μ - θ` on the positive vertical axis (the `V` weights), and `μ` in
the interior. The origin is excluded from these gamma laws.

Source: [T. Seppäläinen, *Scaling for a one-dimensional directed polymer with boundary
conditions (revised)* (arXiv:0911.2446v4, 2015, §2,
pp. 5–6, (2.1), (2.2), (2.4))][seppalainen2015scalingv4]. -/
def IsStationaryEnvironment [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ × ℕ → Ω → ℝ)
    (θ μ : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ 0 < θ ∧ θ < μ ∧ (∀ ω, Y (0, 0) ω = 1) ∧ iIndepFun Y P ∧
    ∀ x ≠ (0, 0), Measurable (Y x) ∧ (∀ ω, 0 < Y x ω) ∧
      HasLaw (Y x) (invGammaMeasure (if x.2 = 0 then θ else if x.1 = 0 then μ - θ else μ) 1) P

/-- The boundary-free law requires a probability measure `P` and `μ > 0`. Only the sites
with both coordinates positive are constrained: their weights are independent positive
random variables whose reciprocals all have the gamma law of shape `μ` and rate one.

Source: [T. Seppäläinen, *Scaling for a one-dimensional directed polymer with boundary
conditions (revised)* (arXiv:0911.2446v4, 2015, §2,
p. 8, (2.14))][seppalainen2015scalingv4]. -/
def IsBulkEnvironment [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ × ℕ → Ω → ℝ) (μ : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ 0 < μ ∧
    iIndepFun (fun x : ℕ × ℕ => Y (x.1 + 1, x.2 + 1)) P ∧
    ∀ i j : ℕ, Measurable (Y (i + 1, j + 1)) ∧ (∀ ω, 0 < Y (i + 1, j + 1) ω) ∧
      HasLaw (Y (i + 1, j + 1)) (invGammaMeasure μ 1) P

/-!
## B. Paths and polymer masses
-/

/-- Up-right paths from `a` to `b` in the nonnegative quadrant, encoded by the set of
zero-based steps that go right. All remaining steps go up. There are no paths unless
`a ≤ b` coordinatewise.

Source: [T. Seppäläinen, *Scaling for a one-dimensional directed polymer with boundary
conditions (revised)* (arXiv:0911.2446v4, 2015, §2,
pp. 5, 8, (2.1), (2.13))][seppalainen2015scalingv4]. -/
def upRightPaths (a b : ℕ × ℕ) : Finset (Finset ℕ) :=
  if a ≤ b then powersetCard (b.1 - a.1) (range (b.1 - a.1 + (b.2 - a.2))) else ∅

variable (Y : ℕ × ℕ → Ω → ℝ) (a b : ℕ × ℕ)

/-- Multiply the weights in outcome `ω` after each of `t` steps from `a`, omitting `a`.
The horizontal displacement after `i` steps counts the elements of `p` strictly below `i`;
the other steps give the vertical displacement. At `t = 0` the product is one.

Source: [T. Seppäläinen, *Scaling for a one-dimensional directed polymer with boundary
conditions (revised)* (arXiv:0911.2446v4, 2015, §2,
p. 8, (2.13))][seppalainen2015scalingv4]. -/
noncomputable def pathWeight (p : Finset ℕ) (t : ℕ) (ω : Ω) : ℝ :=
  ∏ i ∈ range t,
    let h := (range (i + 1) ∩ p).card
    Y (a.1 + h, a.2 + (i + 1 - h)) ω

/-- The partition function in outcome `ω` sums the path products from `a` to `b`, excluding
the starting weight. It is one at `a = b` and zero if `a ≤ b` fails. Take `a = (0, 0)` with
stationary boundary weights and `a = (1, 1)` for the bulk model.

Source: [T. Seppäläinen, *Scaling for a one-dimensional directed polymer with boundary
conditions (revised)* (arXiv:0911.2446v4, 2015, §2,
pp. 5, 8, (2.1), (2.13))][seppalainen2015scalingv4]. -/
noncomputable def partition (ω : Ω) : ℝ :=
  ∑ p ∈ upRightPaths a b, pathWeight Y a p (b.1 - a.1 + (b.2 - a.2)) ω

/-- The quenched mass of `p` in outcome `ω` is its product of site weights after the start
divided by the partition function from `a` to `b`. It is zero for an inadmissible path or a
zero denominator. For positive weights and ordered corners this is the polymer probability
of the path.

Source: [T. Seppäläinen, *Scaling for a one-dimensional directed polymer with boundary
conditions (revised)* (arXiv:0911.2446v4, 2015, §2,
pp. 7, 9, (2.8), (2.20))][seppalainen2015scalingv4]. -/
noncomputable def quenchedMass (p : Finset ℕ) (ω : Ω) : ℝ :=
  if p ∈ upRightPaths a b then
    pathWeight Y a p (b.1 - a.1 + (b.2 - a.2)) ω / partition Y a b ω
  else 0

/-- The annealed mass of the path encoded by `p` from `a` to `b` is the integral of its
quenched mass over the environment under `P`, with value zero for a nonintegrable function.

Source: [T. Seppäläinen, *Scaling for a one-dimensional directed polymer with boundary
conditions (revised)* (arXiv:0911.2446v4, 2015, §2,
pp. 7, 9, after (2.8), (2.20))][seppalainen2015scalingv4]. -/
noncomputable def annealedMass [MeasurableSpace Ω] (P : Measure Ω) (p : Finset ℕ) : ℝ :=
  ∫ ω, quenchedMass Y a b p ω ∂P

end StatMech.LogGammaPolymer
