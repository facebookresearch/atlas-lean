/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.HeatStationaryProfile

/-!
# Tests for the stationary profile of a forced Dirichlet heat flow

* Without a source the profile is the affine interpolation of the endpoint temperatures, and its
  value at the midpoint is the mean of the two temperatures.
* The profile of the constant source $f = 2k$ on $[0, 1]$ with zero endpoint temperatures solves
  $-k v'' = 2k$, so its second derivative is $-2$ at every interior point.
-/

namespace MathlibExtTest.Analysis.PDE.HeatStationaryProfile

open Set MathlibExt.Analysis.PDE.HeatStationaryProfile

/-- Without a source, the profile at the midpoint of $[0, 2]$ is the mean of the endpoint
temperatures. -/
example (a b k : ℝ) :
    a * (1 - 1 / 2) + b * 1 / 2 +
      1 / k * ∫ y in (0 : ℝ)..2, min 1 y * (1 - max 1 y / 2) * (fun _ => (0 : ℝ)) y =
      (a + b) / 2 := by
  simp
  ring

/-- The profile takes the endpoint temperatures, here for the source $f = 2k$ on $[0, 1]$. -/
example (k : ℝ) (hk : k ≠ 0) :
    let v : ℝ → ℝ := fun x => 3 * (1 - x / 1) + 5 * x / 1 +
      1 / k * ∫ y in (0 : ℝ)..1, min x y * (1 - max x y / 1) * (fun _ => 2 * k) y
    v 0 = 3 ∧ v 1 = 5 := by
  obtain ⟨h0, h1, -⟩ := stationaryProfile_spec (L := 1) (a := 3) (b := 5) one_pos hk
    (f := fun _ => 2 * k) continuousOn_const
  exact ⟨h0, h1⟩

/-- For the source $f = 2k$ on $[0, 1]$, the profile has second derivative $-2$ inside. -/
example (k : ℝ) (hk : k ≠ 0) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    let v : ℝ → ℝ := fun x => 0 * (1 - x / 1) + 0 * x / 1 +
      1 / k * ∫ y in (0 : ℝ)..1, min x y * (1 - max x y / 1) * (fun _ => 2 * k) y
    deriv (deriv v) x = -2 := by
  intro v
  obtain ⟨-, -, h⟩ := stationaryProfile_spec (L := 1) (a := 0) (b := 0) one_pos hk
    (f := fun _ => 2 * k) continuousOn_const
  have h' : -k * deriv (deriv v) x = 2 * k := (h x hx).2.2
  have h2 : k * (deriv (deriv v) x + 2) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 hk
  · linarith

end MathlibExtTest.Analysis.PDE.HeatStationaryProfile
