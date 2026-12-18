/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Supercritical sequences -/

@[expose] public section

open scoped ENNReal Topology

namespace PowerSeries

/-- The sequence relation between real generating series `F` and `G` is supercritical if
`G` has nonnegative coefficients, zero constant coefficient and positive convergence radius,
`F` is the formal inverse of `1 - G`, and the radial limit of `G` is strictly greater than one.
The sum is taken along nonnegative real radii from below, with both the radius and the limit
in the extended nonnegative reals. At infinite radius, the interior approach is along finite
radii tending to infinity. The product equation represents the reciprocal relation at zero,
not an equality of total functions outside their convergence discs.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge
University Press, 2009, §V.2.1–2, pp. 293–294, Definition V.1 and the following radial-limit
paragraph, https://algo.inria.fr/flajolet/Publications/book.pdf. -/
noncomputable def IsSupercriticalSequence (F G : PowerSeries ℝ) : Prop :=
  let p := FormalMultilinearSeries.ofScalars ℝ (fun n => coeff n G)
  (∀ n, 0 ≤ coeff n G) ∧ constantCoeff G = 0 ∧ 0 < p.radius ∧ (1 - G) * F = 1 ∧
    ∃ L : ℝ≥0∞, 1 < L ∧
      Filter.Tendsto (fun x : ℝ≥0∞ => ENNReal.ofReal (p.sum x.toReal))
        (𝓝[Set.Iio p.radius] p.radius) (𝓝 L)

end PowerSeries
