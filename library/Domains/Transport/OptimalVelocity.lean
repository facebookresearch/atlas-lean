/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The Optimal Velocity car-following model on a ring road

The Optimal Velocity model of Bando, Hasebe, Nakayama, Shibata and Sugiyama for `N` vehicles on
a ring road, in headway and velocity coordinates: its vector field `ovField`, the linearized
field `linearizedField`, and the discrete Fourier modes `fourierMode` on `Fin N`. The
declarations keep the namespace of `WantedExt.Analysis.OptimalVelocityWanted`, whose statement
uses them.

## References

- M. Bando, K. Hasebe, A. Nakayama, A. Shibata and Y. Sugiyama, Dynamical model of traffic
  congestion and numerical simulation, *Physical Review E* 51 (1995), 1035–1042.
-/

@[expose] public section

namespace MathlibExt.Analysis.ODE.OptimalVelocityWanted

/-- The Optimal Velocity field in headway and velocity coordinates on a ring of `N` vehicles:
`ovField N α V (h, v) = (fun i => v (finRotate N i) - v i, fun i => α * (V (h i) - v i))`,
where `finRotate N` is the cyclic successor. -/
noncomputable def ovField (N : ℕ) (α : ℝ) (V : ℝ → ℝ)
    (z : (Fin N → ℝ) × (Fin N → ℝ)) : (Fin N → ℝ) × (Fin N → ℝ) :=
  (fun i => z.2 (finRotate N i) - z.2 i,
   fun i => α * (V (z.1 i) - z.2 i))

/-- The linearized Optimal Velocity field:
`linearizedField N α β (u, w) =
(fun i => w (finRotate N i) - w i, fun i => α * (β * u i - w i))`. -/
def linearizedField {𝕜 : Type*} [CommRing 𝕜] (N : ℕ) (α β : 𝕜)
    (z : (Fin N → 𝕜) × (Fin N → 𝕜)) : (Fin N → 𝕜) × (Fin N → 𝕜) :=
  (fun i => z.2 (finRotate N i) - z.2 i,
   fun i => α * (β * z.1 i - z.2 i))

/-- The `k`-th discrete Fourier mode on `Fin N`:
`fourierMode N k j = Complex.exp ((2 * π * k * j / N : ℝ) * I)`. -/
noncomputable def fourierMode (N k : ℕ) (j : Fin N) : ℂ :=
  Complex.exp (((2 * Real.pi * (k : ℝ) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)

end MathlibExt.Analysis.ODE.OptimalVelocityWanted
