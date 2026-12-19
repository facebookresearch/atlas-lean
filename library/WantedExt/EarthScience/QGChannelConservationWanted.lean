/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.QGChannel
import Batteries.Util.ProofWanted

/-!
# Integrated quasigeostrophic conservation in a channel

The channel model supplies derivatives and integrals of the same streamfunction. This is the
integrated conservation statement for an existing classical solution, not an existence theorem.
-/

public section

namespace EarthScience.QGChannel

/-- **Energy and enstrophy conservation in a quasigeostrophic channel.** Let the channel lengths
and deformation radius be positive. Suppose a streamfunction extends jointly `C³` to a
neighborhood of the channel on an open time interval, matches periodically in the zonal direction
through order three, and vanishes on the southern wall (`y = 0`) and the northern wall (`y = Ly`).
If its full beta-plane potential vorticity is advected by `(-ψ_y, ψ_x)`, its total energy and
total potential enstrophy have the same values at any two times in the interval.

Source: G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., §§5.3 and 5.6; MIT
OpenCourseWare 12.820, *Turbulence in the Ocean and Atmosphere*, spring 2007, chapter 7,
“Conserved properties”. -/
theorem_wanted energy_enstrophy_conservation {I : Set ℝ} (hopen : IsOpen I)
    (hinterval : I.OrdConnected) {Lx Ly Ld β : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (hd : 0 < Ld)
    (ψ : Field) (hs : SmoothNear I Lx Ly ψ) (hp : PeriodicSeam I Lx Ly ψ)
    (hw : ZeroWalls I Lx Ly ψ)
    (hq : ∀ t ∈ I, ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly,
      transportResidual ψ (potentialVorticity Ld β ψ) t x y = 0) :
    ∀ s ∈ I, ∀ t ∈ I,
      energy Lx Ly Ld ψ s = energy Lx Ly Ld ψ t ∧
      enstrophy Lx Ly Ld β ψ s = enstrophy Lx Ly Ld β ψ t

end EarthScience.QGChannel
