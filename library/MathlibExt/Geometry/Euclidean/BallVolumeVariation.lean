/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Ball volumes with a common squared-radius increment

Fix a motion `c(t) = (c₁(t), …, c_N(t))` of `N` centers in `ℝᵐ` and positive base radii
`r₁, …, r_N`. For a common parameter `s ≥ 0`, the incremented radii are `rᵢ(s) = √(rᵢ² + s)`;
they do not depend on `t`. `U_m(t; s)` and `I_m(t; s)` are the `m`-dimensional volumes of the
union and of the common intersection of the closed balls with centers `cᵢ(t)` and radii `rᵢ(s)`.
Bezdek and Connelly introduce this parametrization of the radii to deform the radii with the
configuration fixed, in their proof of the Kneser–Poulsen conjecture in the plane.

The space `ℝᵐ` is `EuclideanSpace ℝ (Fin m)` with its Lebesgue measure `volume`, and the volumes
are real numbers (`Measure.real`); the sets are bounded, so the values are their volumes.

## References

* K. Bezdek and R. Connelly, *Pushing disks apart—the Kneser–Poulsen conjecture in the plane*,
  J. reine angew. Math. 553 (2002), 221–236, §3, p. 226 (the union `Xₙ(p, r)` and the
  intersection `Xⁿ(p, r)`) and §6, p. 228 (the radii `rᵢ(s)`, equation (4), and the volumes
  `Vₙ(t, s)` and `Vⁿ(t, s)`).
-/

namespace MetaMathlibExt.BallVolumeVariation

open MeasureTheory Metric

@[expose] public noncomputable section

/-- **Radii with a common squared-radius increment.** For base radii `r₁, …, r_N` and a common
parameter `s`, the radius `rᵢ(s) = √(rᵢ² + s)`, where `√` is the real square root. In the
source the base radii are positive and `s ≥ 0`. The radii do not depend on the time of a motion
of the centers.

Source: K. Bezdek and R. Connelly, *Pushing disks apart—the Kneser–Poulsen conjecture in the
plane*, J. reine angew. Math. 553 (2002), 221–236, §6, p. 228, the definition of `rᵢ(s)` before
equation (4). -/
public def incrementedRadius {N : ℕ} (r : Fin N → ℝ) (s : ℝ) (i : Fin N) : ℝ :=
  Real.sqrt (r i ^ 2 + s)

/-- **Union volume `U_m(t; s)`.** For a motion `c` of `N` centers in `ℝᵐ`, base radii `r` and a
common parameter `s`, the `m`-dimensional volume of the union of the closed balls with centers
`cᵢ(t)` and radii `rᵢ(s) = √(rᵢ² + s)`. In the source `m ≥ 2`, `N ≥ 1`, `0 ≤ t ≤ 1`, every
`rᵢ > 0` and `s ≥ 0`.

Source: K. Bezdek and R. Connelly, *Pushing disks apart—the Kneser–Poulsen conjecture in the
plane*, J. reine angew. Math. 553 (2002), 221–236, §3, p. 226 (the union `Xₙ(p, r)`) and §6,
p. 228 (`Vₙ(t, s) = Volₙ Xₙ(p(t), r(s))`). -/
public def unionVolume {m N : ℕ} (c : ℝ → Fin N → EuclideanSpace ℝ (Fin m)) (r : Fin N → ℝ)
    (t s : ℝ) : ℝ :=
  volume.real (⋃ i, closedBall (c t i) (incrementedRadius r s i))

/-- **Intersection volume `I_m(t; s)`.** For a motion `c` of `N` centers in `ℝᵐ`, base radii `r`
and a common parameter `s`, the `m`-dimensional volume of the common intersection of the closed
balls with centers `cᵢ(t)` and radii `rᵢ(s) = √(rᵢ² + s)`. In the source `m ≥ 2`, `N ≥ 1`,
`0 ≤ t ≤ 1`, every `rᵢ > 0` and `s ≥ 0`. (For `N = 0` the empty intersection is the whole space,
whose volume is infinite, and `Measure.real` gives `0`.)

Source: K. Bezdek and R. Connelly, *Pushing disks apart—the Kneser–Poulsen conjecture in the
plane*, J. reine angew. Math. 553 (2002), 221–236, §3, p. 226 (the intersection `Xⁿ(p, r)`) and
§6, p. 228 (`Vⁿ(t, s) = Volₙ Xⁿ(p(t), r(s))`). -/
public def interVolume {m N : ℕ} (c : ℝ → Fin N → EuclideanSpace ℝ (Fin m)) (r : Fin N → ℝ)
    (t s : ℝ) : ℝ :=
  volume.real (⋂ i, closedBall (c t i) (incrementedRadius r s i))

end

end MetaMathlibExt.BallVolumeVariation
