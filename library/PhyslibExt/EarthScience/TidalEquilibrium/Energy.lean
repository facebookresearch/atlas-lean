/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.TidalEquilibrium.Coordinates
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Energy and critical points in orbital coordinates

Changing coordinates on a fixed angular momentum level preserves stationarity.

## i. Overview

The weighted sum of the two spin vectors is the difference between total and
orbital angular momentum. Completing the square separates the contribution
of this sum from that of the spin difference. The magnitude of the orbital
momentum then eliminates the semi-major axis from the binding energy.

## ii. Key results

- `energy_coordinates` identifies the physical and reduced energies.
- `critical_iff` transports the derivative condition along the two coordinate maps.

## iii. Table of contents

- A. Energy on a level set
- B. Transfer of the first variation

## iv. References

- [P. Hut, *Stability of Tidal Equilibrium* (pp. 167–168, (2.1)–(2.3))][hut1980tidal]
  gives the physical momentum and energy. We derive the reduction and the
  equivalence of the curve tests here.
- Mathlib, `Analysis.Calculus.FDeriv.Comp`, for composition at a point.
-/

namespace PhyslibExt.EarthScience.TidalEquilibrium

open Matrix

noncomputable section

/-! ## A. Energy on a level set -/

private lemma spin_energy {C₁ C₂ : ℝ} (hC : 0 < C₁ + C₂) (u v : Fin 3 → ℝ) :
    C₁ * (u ⬝ᵥ u) / 2 + C₂ * (v ⬝ᵥ v) / 2 =
      ((C₁ • u + C₂ • v) ⬝ᵥ (C₁ • u + C₂ • v)) / (2 * (C₁ + C₂)) +
        C₁ * C₂ / (C₁ + C₂) * ((u - v) ⬝ᵥ (u - v)) / 2 := by
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm v u]
  field_simp
  ring

/-- For positive masses, gravitational constant and sum of moments, the energy of an
admissible binary with total angular momentum `L` equals the reduced energy of its
coordinates at `L`, including the binding term. -/
public lemma energy_coordinates {G m₁ m₂ C₁ C₂ : ℝ} {x : TidalState} {L : Fin 3 → ℝ}
    (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hC : 0 < C₁ + C₂)
    (hx : TidalAdmissible x) (hxL : tidalAngMom G m₁ m₂ C₁ C₂ x = L) :
    tidalEnergy G m₁ m₂ C₁ C₂ x =
      reducedEnergy (C₁ + C₂) (C₁ * C₂ / (C₁ + C₂)) (tidalH G m₁ m₂ ^ 3) L
        (coordinates G m₁ m₂ x) := by
  have hL : C₁ • x.1 + C₂ • x.2.1 + (coordinates G m₁ m₂ x).1 = L := hxL
  have hv : (coordinates G m₁ m₂ x).1 - L = -(C₁ • x.1 + C₂ • x.2.1) := by
    rw [← hL, add_comm (C₁ • x.1 + C₂ • x.2.1), ← sub_sub, sub_self, zero_sub]
  rw [tidalEnergy, reducedEnergy, hv, neg_dotProduct, dotProduct_neg, neg_neg,
    coordinates_sq G m₁ m₂ hx, orbitalScale_sq hG hm₁ hm₂ hx, tidalH_cube hG hm₁ hm₂]
  refine congrArg₂ (· - ·) (spin_energy hC x.1 x.2.1) ?_
  dsimp only [coordinates]
  have ha := hx.1
  have he := sub_pos.mpr hx.2.1
  field_simp

/-! ## B. Transfer of the first variation -/

/-- For positive masses, gravitational constant and sum of moments, an admissible
state of total angular momentum `L` is a tidal equilibrium exactly when its coordinates
are critical for the reduced energy at `L`. In both tests, curves are admissible
at all times and differentiable at zero. -/
public lemma critical_iff {G m₁ m₂ C₁ C₂ : ℝ} {x : TidalState} {L : Fin 3 → ℝ}
    (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hC : 0 < C₁ + C₂)
    (hx : TidalAdmissible x) (hxL : tidalAngMom G m₁ m₂ C₁ C₂ x = L) :
    IsTidalEquilibrium G m₁ m₂ C₁ C₂ x ↔
      IsReducedCritical (C₁ + C₂) (C₁ * C₂ / (C₁ + C₂)) (tidalH G m₁ m₂ ^ 3) L
        (coordinates G m₁ m₂ x) := by
  constructor
  · intro hc γ h0 hd hγ
    have ha (t : ℝ) := recover_admissible C₁ C₂ L hG hm₁ hm₂ (hγ t)
    have hL (t : ℝ) := recover_momentum G m₁ m₂ L hG hm₁ hm₂ hC (hγ t)
    have hE : (fun t => tidalEnergy G m₁ m₂ C₁ C₂ (recover G m₁ m₂ C₁ C₂ L (γ t))) =
        fun t => reducedEnergy (C₁ + C₂) (C₁ * C₂ / (C₁ + C₂)) (tidalH G m₁ m₂ ^ 3) L
          (γ t) := by
      funext t
      rw [energy_coordinates hG hm₁ hm₂ hC (ha t) (hL t), coordinates_recover L hG hm₁ hm₂ hC
        (hγ t)]
    rw [← hE]
    refine hc.2 (recover G m₁ m₂ C₁ C₂ L ∘ γ) ?_ ?_ ha (fun t => (hL t).trans hxL.symm)
    · rw [Function.comp_apply, h0]
      exact recover_coordinates hG hm₁ hm₂ hC hx hxL
    · exact (recover_differentiableAt C₁ C₂ L hG hm₁ hm₂ (hγ 0)).comp 0 hd
  · intro hc
    refine ⟨hx, ?_⟩
    intro γ h0 hd hγ hL
    have hE : (fun t => tidalEnergy G m₁ m₂ C₁ C₂ (γ t)) =
        fun t => reducedEnergy (C₁ + C₂) (C₁ * C₂ / (C₁ + C₂)) (tidalH G m₁ m₂ ^ 3) L
          (coordinates G m₁ m₂ (γ t)) := by
      funext t
      exact energy_coordinates hG hm₁ hm₂ hC (hγ t) ((hL t).trans hxL)
    rw [hE]
    exact hc (coordinates G m₁ m₂ ∘ γ) (congrArg (coordinates G m₁ m₂) h0)
      ((coordinates_differentiableAt hG hm₁ hm₂ (hγ 0)).comp 0 hd)
      (fun t => coordinates_valid hG hm₁ hm₂ (hγ t))

end

end PhyslibExt.EarthScience.TidalEquilibrium
