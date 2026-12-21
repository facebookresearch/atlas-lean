/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Resources.CapitalResourceDirectedTechnicalChange

/-!
# Tests for directed technical change in a capital–resource economy
-/

open WantedExt.Economics.CapitalResourceDirectedTechnicalChangeWanted

variable (γ β σ : ℝ) (C : EconomyPath → Prop) (p : EconomyPath)

-- A contradictory household condition does not change the production side.
example (h : ProductionConditions γ β σ p) :
    (capitalResourceDirectedTechnicalChange γ β σ (fun _ => False)).val.1 p :=
  ((capitalResourceDirectedTechnicalChange γ β σ (fun _ => False)).property.1 p).mpr h

-- It does rule out balanced growth.
example : ¬ (capitalResourceDirectedTechnicalChange γ β σ (fun _ => False)).val.2 p := by
  intro h
  exact ((capitalResourceDirectedTechnicalChange γ β σ (fun _ => False)).property.2 p |>.mp h).2.1

-- The production predicate excludes unit elasticity.
example : ¬ (capitalResourceDirectedTechnicalChange γ β 1 C).val.1 p := by
  intro h
  have hp := (capitalResourceDirectedTechnicalChange γ β 1 C).property.1 p |>.mp h
  exact lt_irrefl _ hp.sigma_bounds.2

-- Every additional level must be nonzero even at the initial time.
example (z : ℝ → ℝ) (hz : z ∈ p.otherEndogenous)
    (h : (capitalResourceDirectedTechnicalChange γ β σ C).val.2 p) : z 0 ≠ 0 := by
  obtain ⟨_, _, hg⟩ := (capitalResourceDirectedTechnicalChange γ β σ C).property.2 p |>.mp h
  obtain ⟨_, hrate⟩ := hg.1 z (Or.inr hz)
  exact (hrate 0 le_rfl).1

-- A resource variety at the endpoint of the active interval is included.
example (t : ℝ) (ht : 0 ≤ t)
    (h : (capitalResourceDirectedTechnicalChange γ β σ C).val.2 p) :
    0 < p.resourceVariety t (p.m t) := by
  obtain ⟨hp, _, hg⟩ := (capitalResourceDirectedTechnicalChange γ β σ C).property.2 p |>.mp h
  have prod := (capitalResourceDirectedTechnicalChange γ β σ C).property.1 p |>.mp hp
  have hm := (prod.interior t ht).2.2.2.1.le
  obtain ⟨_, hrate⟩ := hg.2.2 (p.m t) hm (fun s => p.resourceVariety s (p.m t)) (by simp)
  exact lt_of_le_of_ne (prod.resource_monopolies t ht _ ⟨hm, le_rfl⟩).1
    (hrate t ⟨ht, le_rfl⟩).1.symm
