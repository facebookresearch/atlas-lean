/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.EarthScience.TidalEquilibrium.Energy

/-!
# Local energy comparisons at fixed angular momentum

The coordinate maps preserve strict minima and nearby energy comparisons.

## i. Overview

A neighborhood of a physical state pulls back to a neighborhood in the open
coordinate domain. The reverse inclusion follows from the forward map.
All energy comparisons use states with exactly the prescribed total momentum.

## ii. Key results

`minimum_iff` transfers strict minimality in both directions.
`saddle_of_reduced` lifts pairs of nearby witnesses with opposite energy changes.

## iii. Table of contents

- A. Strict minima
- B. Higher and lower energies

## iv. References

- `PhyslibExt.EarthScience.TidalEquilibrium.Coordinates`, for both inverse laws.
- `PhyslibExt.EarthScience.TidalEquilibrium.Energy`, for the energy identity.
- Mathlib, `Metric.continuousAt_iff`, for transfer of metric neighborhoods.
-/

namespace PhyslibExt.EarthScience.TidalEquilibrium

open Matrix

noncomputable section

variable {G m₁ m₂ C₁ C₂ : ℝ} {x : TidalState}

/-! ## A. Strict minima -/

private lemma recover_energy (L : Fin 3 → ℝ) {z : OrbitCoord}
    (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hC : 0 < C₁ + C₂) (hz : z.Valid) :
    tidalEnergy G m₁ m₂ C₁ C₂ (recover G m₁ m₂ C₁ C₂ L z) =
      reducedEnergy (C₁ + C₂) (C₁ * C₂ / (C₁ + C₂)) (tidalH G m₁ m₂ ^ 3) L z := by
  have hy := recover_admissible C₁ C₂ L hG hm₁ hm₂ hz
  have hyL := recover_momentum G m₁ m₂ L hG hm₁ hm₂ hC hz
  rw [energy_coordinates hG hm₁ hm₂ hC hy hyL, coordinates_recover L hG hm₁ hm₂ hC hz]

/-- For positive masses, gravitational constant and sum of moments, an admissible
state is a strict energy minimum locally at fixed total angular momentum precisely
when its coordinates are a strict local minimum among valid coordinates. -/
public lemma minimum_iff (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hC : 0 < C₁ + C₂) (hx : TidalAdmissible x) :
    let L := tidalAngMom G m₁ m₂ C₁ C₂ x
    let z := coordinates G m₁ m₂ x
    let F := reducedEnergy (C₁ + C₂) (C₁ * C₂ / (C₁ + C₂)) (tidalH G m₁ m₂ ^ 3) L
    (∃ δ > 0, ∀ y : TidalState, TidalAdmissible y →
      tidalAngMom G m₁ m₂ C₁ C₂ y = L → y ≠ x →
      dist y x < δ → tidalEnergy G m₁ m₂ C₁ C₂ x < tidalEnergy G m₁ m₂ C₁ C₂ y) ↔
    (∃ δ > 0, ∀ w : OrbitCoord, w.Valid → w ≠ z → dist w z < δ → F z < F w) := by
  intro L z F
  have hz := coordinates_valid hG hm₁ hm₂ hx
  have hL : tidalAngMom G m₁ m₂ C₁ C₂ x = L := rfl
  have hrec := recover_coordinates hG hm₁ hm₂ hC hx hL
  have hE := energy_coordinates hG hm₁ hm₂ hC hx hL
  constructor
  · rintro ⟨δ, hδ, hmin⟩
    obtain ⟨ε, hε, hdist⟩ := Metric.continuousAt_iff.mp
      (recover_differentiableAt C₁ C₂ L hG hm₁ hm₂ hz).continuousAt δ hδ
    refine ⟨ε, hε, fun w hw hwz hwε => ?_⟩
    have hne : recover G m₁ m₂ C₁ C₂ L w ≠ x := by
      intro heq
      exact hwz ((coordinates_recover L hG hm₁ hm₂ hC hw).symm.trans
        (congrArg (coordinates G m₁ m₂) heq))
    have hclose := hdist hwε
    rw [hrec] at hclose
    have h := hmin _ (recover_admissible C₁ C₂ L hG hm₁ hm₂ hw)
      (recover_momentum G m₁ m₂ L hG hm₁ hm₂ hC hw) hne hclose
    rw [hE, recover_energy L hG hm₁ hm₂ hC hw] at h
    exact h
  · rintro ⟨δ, hδ, hmin⟩
    obtain ⟨ε, hε, hdist⟩ := Metric.continuousAt_iff.mp
      (coordinates_differentiableAt hG hm₁ hm₂ hx).continuousAt δ hδ
    refine ⟨ε, hε, fun y hy hyL hyx hyε => ?_⟩
    have hne : coordinates G m₁ m₂ y ≠ z := by
      intro heq
      apply hyx
      rw [← recover_coordinates hG hm₁ hm₂ hC hy hyL, heq]
      exact hrec
    rw [hE, energy_coordinates hG hm₁ hm₂ hC hy hyL]
    exact hmin _ (coordinates_valid hG hm₁ hm₂ hy) hne (hdist hyε)

/-! ## B. Higher and lower energies -/

/-- For positive masses, gravitational constant and sum of moments, let the base
state be admissible. If every neighborhood of its coordinates contains valid
points of higher and lower reduced energy, then every neighborhood of the state
contains physical states with the same total angular momentum and both signs
of the energy change. -/
public lemma saddle_of_reduced (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hC : 0 < C₁ + C₂) (hx : TidalAdmissible x) :
    let L := tidalAngMom G m₁ m₂ C₁ C₂ x
    let z := coordinates G m₁ m₂ x
    let F := reducedEnergy (C₁ + C₂) (C₁ * C₂ / (C₁ + C₂)) (tidalH G m₁ m₂ ^ 3) L
    (∀ δ > 0,
      (∃ w : OrbitCoord, w.Valid ∧ dist w z < δ ∧ F w < F z) ∧
      (∃ w : OrbitCoord, w.Valid ∧ dist w z < δ ∧ F z < F w)) →
    ∀ δ > 0,
      (∃ y : TidalState, TidalAdmissible y ∧ tidalAngMom G m₁ m₂ C₁ C₂ y = L ∧
        dist y x < δ ∧ tidalEnergy G m₁ m₂ C₁ C₂ y < tidalEnergy G m₁ m₂ C₁ C₂ x) ∧
      (∃ y : TidalState, TidalAdmissible y ∧ tidalAngMom G m₁ m₂ C₁ C₂ y = L ∧
        dist y x < δ ∧ tidalEnergy G m₁ m₂ C₁ C₂ x < tidalEnergy G m₁ m₂ C₁ C₂ y) := by
  intro L z F h δ hδ
  have hz := coordinates_valid hG hm₁ hm₂ hx
  have hL : tidalAngMom G m₁ m₂ C₁ C₂ x = L := rfl
  have hrec := recover_coordinates hG hm₁ hm₂ hC hx hL
  obtain ⟨ε, hε, hdist⟩ := Metric.continuousAt_iff.mp
    (recover_differentiableAt C₁ C₂ L hG hm₁ hm₂ hz).continuousAt δ hδ
  rw [hrec] at hdist
  obtain ⟨⟨w, hw, hwε, hlow⟩, ⟨v, hv, hvε, hhigh⟩⟩ := h ε hε
  constructor
  · refine ⟨_, recover_admissible C₁ C₂ L hG hm₁ hm₂ hw,
      recover_momentum G m₁ m₂ L hG hm₁ hm₂ hC hw, hdist hwε, ?_⟩
    rw [recover_energy L hG hm₁ hm₂ hC hw, energy_coordinates hG hm₁ hm₂ hC hx hL]
    exact hlow
  · refine ⟨_, recover_admissible C₁ C₂ L hG hm₁ hm₂ hv,
      recover_momentum G m₁ m₂ L hG hm₁ hm₂ hC hv, hdist hvε, ?_⟩
    rw [recover_energy L hG hm₁ hm₂ hC hv, energy_coordinates hG hm₁ hm₂ hC hx hL]
    exact hhigh

end

end PhyslibExt.EarthScience.TidalEquilibrium
