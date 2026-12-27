/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.TidalEquilibrium.Basic
public import Mathlib.Data.Set.Card
import PhyslibExt.EarthScience.TidalEquilibrium.Counting
import PhyslibExt.EarthScience.TidalEquilibrium.Energy

/-!
# Counting physical tidal equilibria

At fixed nonzero total angular momentum, the physical and reduced critical sets have equal size.

## i. Overview

The orbital vector, spin difference and signed eccentricity determine the full
physical state once the total angular momentum is fixed. The coordinate map and
its inverse preserve admissibility and criticality, so the count for the reduced
energy transfers to the original states.

## ii. Key results

- `equilibrium_finite` proves finiteness on each nonzero angular momentum level.
- `equilibrium_count` gives the count on both sides of the threshold and at equality.

## iii. Table of contents

- A. Bijection at fixed angular momentum
- B. Number of physical equilibria

## iv. References

- `PhyslibExt.EarthScience.TidalEquilibrium.Coordinates`, `recover_coordinates`
  and `coordinates_recover`.
- `PhyslibExt.EarthScience.TidalEquilibrium.Energy`, `critical_iff`.
- `PhyslibExt.EarthScience.TidalEquilibrium.Counting`, `reduced_finite` and `reduced_count`.
-/

namespace PhyslibExt.EarthScience.TidalEquilibrium

open Matrix Set

/-! ## A. Bijection at fixed angular momentum -/

private lemma equilibrium_bijOn {G m₁ m₂ C₁ C₂ : ℝ} (L : Fin 3 → ℝ)
    (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hC : 0 < C₁ + C₂) :
    BijOn (coordinates G m₁ m₂)
      {x | IsTidalEquilibrium G m₁ m₂ C₁ C₂ x ∧ tidalAngMom G m₁ m₂ C₁ C₂ x = L}
      {z : OrbitCoord | OrbitCoord.Valid z ∧
        IsReducedCritical (C₁ + C₂) (C₁ * C₂ / (C₁ + C₂)) (tidalH G m₁ m₂ ^ 3) L z} := by
  refine BijOn.mk ?_ ?_ ?_
  · rintro x ⟨hx, hL⟩
    exact ⟨coordinates_valid hG hm₁ hm₂ hx.1, (critical_iff hG hm₁ hm₂ hC hx.1 hL).mp hx⟩
  · rintro x ⟨hx, hxL⟩ y ⟨hy, hyL⟩ he
    calc
      x = recover G m₁ m₂ C₁ C₂ L (coordinates G m₁ m₂ x) :=
        (recover_coordinates hG hm₁ hm₂ hC hx.1 hxL).symm
      _ = recover G m₁ m₂ C₁ C₂ L (coordinates G m₁ m₂ y) := congrArg _ he
      _ = y := recover_coordinates hG hm₁ hm₂ hC hy.1 hyL
  · rintro z ⟨hz, hc⟩
    have ha := recover_admissible C₁ C₂ L hG hm₁ hm₂ hz
    have hm := recover_momentum G m₁ m₂ L hG hm₁ hm₂ hC hz
    have he := coordinates_recover L hG hm₁ hm₂ hC hz
    refine ⟨recover G m₁ m₂ C₁ C₂ L z, ⟨(critical_iff hG hm₁ hm₂ hC ha hm).mpr ?_, hm⟩, he⟩
    rwa [he]

/-! ## B. Number of physical equilibria -/

/-- For positive gravitational constant, masses and moments of inertia, only finitely
many admissible tidal equilibria have a given nonzero total angular momentum `L`. -/
public lemma equilibrium_finite {G m₁ m₂ C₁ C₂ : ℝ} {L : Fin 3 → ℝ}
    (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hL : L ≠ 0) :
    {x | IsTidalEquilibrium G m₁ m₂ C₁ C₂ x ∧ tidalAngMom G m₁ m₂ C₁ C₂ x = L}.Finite := by
  have hC := add_pos hC₁ hC₂
  exact (equilibrium_bijOn L hG hm₁ hm₂ hC).finite_iff_finite.mpr
    (reduced_finite hC (div_pos (mul_pos hC₁ hC₂) hC) (tidalH_pos hG hm₁ hm₂) hL)

/-- For positive gravitational constant, masses and moments of inertia, fix a nonzero
total angular momentum vector `L`. There are zero, one or two tidal equilibria according
as its Euclidean length is below, equal to or above `4 ((C₁ + C₂) h³ / 27)^(1/4)`,
where `h = tidalH G m₁ m₂`. -/
public theorem equilibrium_count {G m₁ m₂ C₁ C₂ : ℝ} {L : Fin 3 → ℝ}
    (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hL : L ≠ 0) :
    {x | IsTidalEquilibrium G m₁ m₂ C₁ C₂ x ∧ tidalAngMom G m₁ m₂ C₁ C₂ x = L}.ncard =
      if Real.sqrt (L ⬝ᵥ L) < 4 * ((C₁ + C₂) * tidalH G m₁ m₂ ^ 3 / 27) ^ ((1 : ℝ) / 4)
      then 0
      else if Real.sqrt (L ⬝ᵥ L) =
          4 * ((C₁ + C₂) * tidalH G m₁ m₂ ^ 3 / 27) ^ ((1 : ℝ) / 4)
        then 1 else 2 := by
  have hC := add_pos hC₁ hC₂
  exact (equilibrium_bijOn L hG hm₁ hm₂ hC).ncard_eq.trans
    (reduced_count hC (div_pos (mul_pos hC₁ hC₂) hC) (tidalH_pos hG hm₁ hm₂) hL)

end PhyslibExt.EarthScience.TidalEquilibrium
