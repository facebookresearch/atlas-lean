/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.OffEquatorialEqualAreaClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Checks for the off-equatorial closure

Fix a nonzero forcing latitude and three distinct interior latitudes. Test elimination
of the ascent temperature, then check uniqueness and rejected boundary cases.
-/

open EarthScience Real

-- For this geometry the four unknowns reduce to three equalities between explicit values.
example :
    let B : ℝ → ℝ := fun φ =>
      300 * (1 + ((1 : ℝ) / 10) / 3 * (1 - 3 * (sin φ - sin (1 / 16)) ^ 2)) +
      300 * (((1 : ℝ) / 32000) ^ 2 * 6400000 ^ 2 / (2 * 10 * 10000)) *
        ((cos (1 / 4) ^ 2 - cos φ ^ 2) ^ 2 / cos φ ^ 2)
    let W := fun l r => (∫ φ in l..r, B φ * cos φ) / (sin r - sin l)
    (∃ T, OffEquatorialEqualAreaClosure 6400000 (1 / 32000) 10 10000 300 (1 / 10) 86400
      (1 / 16) (-(3 / 5)) (1 / 4) (1 / 2) T) ↔
      B (-(3 / 5)) = B (1 / 2) ∧ B (-(3 / 5)) = W (-(3 / 5)) (1 / 4) ∧
        B (-(3 / 5)) = W (1 / 4) (1 / 2) := by
  intro B W
  have criterion := OffEquatorialEqualAreaClosure.reduce 6400000 (1 / 32000) 10 10000 300
    (1 / 10) 86400 (1 / 16) (-(3 / 5)) (1 / 4) (1 / 2)
  constructor
  · rintro ⟨T, h⟩
    obtain ⟨_, _, _, ⟨hw, hs⟩, hi, hj⟩ := (criterion T).mp h
    exact ⟨hw.symm.trans hs, hw.symm.trans hi, hw.symm.trans hj⟩
  · rintro ⟨hs, hi, hj⟩
    refine ⟨B (-(3 / 5)), (criterion _).mpr ?_⟩
    refine ⟨by norm_num, ⟨by norm_num, by linarith [Real.two_le_pi]⟩, ?_, ⟨rfl, hs⟩, hi, hj⟩
    exact ⟨by linarith [Real.two_le_pi], by norm_num, by norm_num, by norm_num,
      by linarith [Real.two_le_pi]⟩

-- The winter mean independently fixes the ascent temperature.
example (a Ω g H θ₀ Δ τ φm φw φa φs T U : ℝ)
    (hT : OffEquatorialEqualAreaClosure a Ω g H θ₀ Δ τ φm φw φa φs T)
    (hU : OffEquatorialEqualAreaClosure a Ω g H θ₀ Δ τ φm φw φa φs U) : T = U := by
  have criterion := OffEquatorialEqualAreaClosure.reduce a Ω g H θ₀ Δ τ φm φw φa φs
  obtain ⟨_, _, _, _, ht, _⟩ := (criterion T).mp hT
  obtain ⟨_, _, _, _, hu, _⟩ := (criterion U).mp hU
  exact ht.trans hu.symm

-- All latitudes are interior, but reflected edges are incompatible with displaced heating.
example (T : ℝ) :
    ¬ OffEquatorialEqualAreaClosure 1 1 1 1 300 (1 / 10) 1
      (π / 12) (-(π / 4)) (π / 6) (π / 4) T :=
  fun h => h.asymmetric rfl

-- A polar outer edge and zero relaxation time both violate the domain conditions.
example (a Ω g H θ₀ Δ τ φm φw φa T : ℝ) :
    ¬ OffEquatorialEqualAreaClosure a Ω g H θ₀ Δ τ φm φw φa (π / 2) T := by
  rintro ⟨_, _, ⟨_, _, _, _, h⟩, _⟩
  exact lt_irrefl _ h

example (a Ω g H θ₀ Δ φm φw φa φs T : ℝ) :
    ¬ OffEquatorialEqualAreaClosure a Ω g H θ₀ Δ 0 φm φw φa φs T := by
  rintro ⟨⟨_, _, _, _, _, _, h⟩, _⟩
  exact lt_irrefl _ h
