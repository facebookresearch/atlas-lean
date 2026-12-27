/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.EarthScience.TidalEquilibrium.Variation
import PhyslibExt.EarthScience.TidalEquilibrium.Stability
import PhyslibExt.EarthScience.TidalEquilibrium.Stationary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The orbital and spin angular momentum criterion

A factor of three separates strict energy minima from the inner saddles.

## i. Overview

Write J for the magnitude of the orbital momentum and C for the sum of
the moments of inertia. The radial comparison in orbital coordinates uses
the sign of J⁴ − 3Ch³. At a circular equilibrium the mean motion is h³/J³.
Multiplication by the positive factor J³ converts the sign test into the
comparison of J with three times the spin angular momentum.

## ii. Key results

`equilibrium_stability` proves strict minimality exactly above the threshold.
Below the threshold it provides higher and lower energies in every neighborhood
on the same level set. Equality fails the strict minimum test.

## iii. Table of contents

- A. Comparing the thresholds
- B. Stability in the original variables

## iv. References

- [P. Hut, *Stability of Tidal Equilibrium* (p. 169, (3.5)–(3.6), (4.2))][hut1980tidal]
  discusses the degenerate case and gives the factor of three.
-/

namespace PhyslibExt.EarthScience.TidalEquilibrium

open Matrix

noncomputable section

/-! ## A. Comparing the thresholds -/

private lemma threshold_iff {C h J : ℝ} (hJ : 0 < J) :
    (3 * C * (h ^ 3 / J ^ 3) < J ↔ 3 * C * h ^ 3 < (J ^ 2) ^ 2) ∧
    (J < 3 * C * (h ^ 3 / J ^ 3) ↔ (J ^ 2) ^ 2 < 3 * C * h ^ 3) := by
  constructor <;> field_simp

/-! ## B. Stability in the original variables -/

/-- For a tidal equilibrium with positive masses, moments of inertia and gravitational
constant, the energy at fixed total angular momentum has a strict local minimum
exactly when orbital angular momentum exceeds three times the total spin angular
momentum. The opposite strict inequality gives a saddle.

Source: [P. Hut, *Stability of Tidal Equilibrium* (p. 169, (3.6), (4.2))][hut1980tidal]. -/
public theorem equilibrium_stability {G m₁ m₂ C₁ C₂ : ℝ} {x : TidalState}
    (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hx : IsTidalEquilibrium G m₁ m₂ C₁ C₂ x) :
    ((∃ δ > 0, ∀ y : TidalState, TidalAdmissible y →
        tidalAngMom G m₁ m₂ C₁ C₂ y = tidalAngMom G m₁ m₂ C₁ C₂ x → y ≠ x →
        dist y x < δ → tidalEnergy G m₁ m₂ C₁ C₂ x < tidalEnergy G m₁ m₂ C₁ C₂ y) ↔
      3 * (C₁ + C₂) * meanMotion (G * (m₁ + m₂)) x.2.2.2.1 <
        tidalH G m₁ m₂ * meanMotion (G * (m₁ + m₂)) x.2.2.2.1 ^ (-(1 : ℝ) / 3)) ∧
    (tidalH G m₁ m₂ * meanMotion (G * (m₁ + m₂)) x.2.2.2.1 ^ (-(1 : ℝ) / 3) <
        3 * (C₁ + C₂) * meanMotion (G * (m₁ + m₂)) x.2.2.2.1 →
      ∀ δ > 0,
        (∃ y : TidalState, TidalAdmissible y ∧
          tidalAngMom G m₁ m₂ C₁ C₂ y = tidalAngMom G m₁ m₂ C₁ C₂ x ∧ dist y x < δ ∧
          tidalEnergy G m₁ m₂ C₁ C₂ y < tidalEnergy G m₁ m₂ C₁ C₂ x) ∧
        (∃ y : TidalState, TidalAdmissible y ∧
          tidalAngMom G m₁ m₂ C₁ C₂ y = tidalAngMom G m₁ m₂ C₁ C₂ x ∧ dist y x < δ ∧
          tidalEnergy G m₁ m₂ C₁ C₂ x < tidalEnergy G m₁ m₂ C₁ C₂ y)) := by
  have hC := add_pos hC₁ hC₂
  have hD := div_pos (mul_pos hC₁ hC₂) hC
  have hH := pow_pos (tidalH_pos hG hm₁ hm₂) 3
  have hz := coordinates_valid hG hm₁ hm₂ hx.1
  have hc := (critical_iff hG hm₁ hm₂ hC hx.1 rfl).mp hx
  obtain ⟨hd, he, hL⟩ := (reduced_critical_iff hC hD hH hz).mp hc
  obtain ⟨hmin, hsad⟩ := reduced_stability hC hD hH hz hd he hL
  obtain ⟨hn, hs⟩ := circular_motion hG hm₁ hm₂ hx.1 he
  obtain ⟨h₁, h₂⟩ := threshold_iff (C := C₁ + C₂) (h := tidalH G m₁ m₂)
    (orbitalScale_pos hG hm₁ hm₂ hx.1)
  rw [coordinates_sq G m₁ m₂ hx.1] at hmin hsad
  rw [hs, hn, h₁, h₂]
  exact ⟨(minimum_iff hG hm₁ hm₂ hC hx.1).trans hmin,
    fun h => saddle_of_reduced hG hm₁ hm₂ hC hx.1 (hsad h)⟩

end

end PhyslibExt.EarthScience.TidalEquilibrium
