/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Genic selection weight of a frequency path

`genicSelectionWeight α z t` is the weight $W^\alpha_t(z)$ of a continuous allele-frequency path
$z$ up to time $t$ for a scaled genic selection coefficient $\alpha$.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.Diffusion.GenicSelectionPathWeight

open scoped NNReal unitInterval

/-- **Genic selection weight of a frequency path.** Let $z : [0, \infty) \to [0, 1]$ be a
continuous allele-frequency path. For a scaled genic selection coefficient $\alpha \in \mathbb{R}$
and a time $t \ge 0$, the weight of the path up to $t$ is

$$
W^\alpha_t(z) = \exp\left(\alpha \bigl(z(t) - z(0)\bigr) -
\frac{\alpha^2}{2} \int_0^t z(s) \bigl(1 - z(s)\bigr) \, ds\right),
$$

where the integral is with respect to time, not the increments of $z$.

Source: as defined on the repository page `graph/roadmap/Biology/population-genetics/`
`diffusion-theory/construction-and-markov-properties-of-wright-fisher/`
`construction-of-the-neutral-wright-fisher-diffus/genic-selection-path-weight.md`, which credits
[J. G. Schraiber, *A path integral formulation of the Wright–Fisher process with genic selection*
(§2.2, equation (3) in the author manuscript)][schraiber2014path] (not read; unverified). -/
noncomputable def genicSelectionWeight (α : ℝ) (z : C(ℝ≥0, I)) (t : ℝ≥0) : ℝ :=
  Real.exp (α * ((z t : ℝ) - z 0) -
    α ^ 2 / 2 * ∫ s in (0 : ℝ)..t, (z s.toNNReal : ℝ) * (1 - z s.toNNReal))

end Domains.Biology.PopulationGenetics.Diffusion.GenicSelectionPathWeight
