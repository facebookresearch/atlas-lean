/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.EarthScience.TidalEquilibrium.Energy
import PhyslibExt.EarthScience.TidalEquilibrium.Stationary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circularity and synchronism of tidal equilibria

Both spin vectors must equal the orbital angular velocity.

## i. Overview

The reduced first variation identifies the direction of the angular momentum
and forces zero eccentricity and equal spins. Taking out the orbital contribution
then determines the common spin without choosing a coordinate axis.

## ii. Key results

`equilibrium_motion` proves circularity, synchronism, alignment and the scalar
angular momentum equation for every equilibrium.

## iii. Table of contents

- A. Circular states at fixed momentum
- B. Equilibrium motion

## iv. References

- [P. Hut, *Stability of Tidal Equilibrium* (p. 168, (2.5)–(2.8))][hut1980tidal]
  derives the stationary equations in normalized units. Here both moments
  of inertia, the two masses and the gravitational constant stay explicit.
-/

namespace PhyslibExt.EarthScience.TidalEquilibrium

open Matrix

noncomputable section

/-! ## A. Circular states at fixed momentum -/

variable {G m₁ m₂ C₁ C₂ : ℝ} {x : TidalState}

private lemma magnitude_of_aligned {a : ℝ} {u : Fin 3 → ℝ}
    (ha : 0 < a) (hu : u ⬝ᵥ u = 1) : Real.sqrt ((a • u) ⬝ᵥ (a • u)) = a := by
  rw [smul_dotProduct, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul, mul_one, ← sq,
    Real.sqrt_sq ha.le]

private lemma common_spin (hC : 0 < C₁ + C₂) (hd : x.1 - x.2.1 = 0)
    (hL : tidalAngMom G m₁ m₂ C₁ C₂ x =
      ((C₁ + C₂) * meanMotion (G * (m₁ + m₂)) x.2.2.2.1 +
        orbitalScale G m₁ m₂ x) • x.2.2.1) :
    x.1 = meanMotion (G * (m₁ + m₂)) x.2.2.2.1 • x.2.2.1 := by
  have hs := sub_eq_zero.mp hd
  change C₁ • x.1 + C₂ • x.2.1 + orbitalScale G m₁ m₂ x • x.2.2.1 = _ at hL
  rw [← hs, ← add_smul, add_smul (_ * _), mul_smul] at hL
  exact smul_right_injective _ hC.ne' (add_right_cancel hL)

/-! ## B. Equilibrium motion -/

/-- With positive masses, moments of inertia and gravitational constant, a tidal
equilibrium is circular. Both spins equal the mean motion along the orbit normal.
The length of the total momentum vector is the sum of the spin and orbit terms.

Source: [P. Hut, *Stability of Tidal Equilibrium* (p. 168, (2.5)–(2.8))][hut1980tidal]. -/
public theorem equilibrium_motion (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hx : IsTidalEquilibrium G m₁ m₂ C₁ C₂ x) :
    x.2.2.2.2 = 0 ∧
    x.1 = meanMotion (G * (m₁ + m₂)) x.2.2.2.1 • x.2.2.1 ∧
    x.2.1 = meanMotion (G * (m₁ + m₂)) x.2.2.2.1 • x.2.2.1 ∧
    (C₁ + C₂) * meanMotion (G * (m₁ + m₂)) x.2.2.2.1 +
        tidalH G m₁ m₂ * meanMotion (G * (m₁ + m₂)) x.2.2.2.1 ^ (-(1 : ℝ) / 3) =
      Real.sqrt (tidalAngMom G m₁ m₂ C₁ C₂ x ⬝ᵥ tidalAngMom G m₁ m₂ C₁ C₂ x) := by
  have hC := add_pos hC₁ hC₂
  have hh := tidalH_pos hG hm₁ hm₂
  have hz := coordinates_valid hG hm₁ hm₂ hx.1
  have hc := (critical_iff hG hm₁ hm₂ hC hx.1 rfl).mp hx
  obtain ⟨hd, he, hL⟩ := (reduced_critical_iff hC (div_pos (mul_pos hC₁ hC₂) hC)
    (pow_pos hh 3) hz).mp hc
  have hJ := orbitalScale_pos hG hm₁ hm₂ hx.1
  obtain ⟨hn, hs⟩ := circular_motion hG hm₁ hm₂ hx.1 he
  rw [coordinates_sq G m₁ m₂ hx.1] at hL
  have hsum : tidalAngMom G m₁ m₂ C₁ C₂ x =
      ((C₁ + C₂) * meanMotion (G * (m₁ + m₂)) x.2.2.2.1 +
        orbitalScale G m₁ m₂ x) • x.2.2.1 := by
    rw [hL, hn, coordinates, smul_smul]
    congr 1
    field_simp
    ring
  have hω := common_spin hC hd hsum
  have hnpos : 0 < meanMotion (G * (m₁ + m₂)) x.2.2.2.1 := hn.symm ▸ div_pos
    (pow_pos hh 3) (pow_pos hJ 3)
  refine ⟨he, hω, (sub_eq_zero.mp hd).symm.trans hω, ?_⟩
  rw [hs, hsum, magnitude_of_aligned (add_pos (mul_pos hC hnpos) hJ) hx.1.2.2]

end

end PhyslibExt.EarthScience.TidalEquilibrium
