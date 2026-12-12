/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ReservationSignal
public import DomainsTest.Economics.AcceptanceCurse

/-!
# Optimal acceptance in a market with linear signal densities

In the market of `DomainsTest.Economics.AcceptanceCurse`, with types in `[1, 2]`, signals in
`[0, 1]` and signal densities `1 + (x - 3/2)(s - 1/2)`, let every woman accept exactly the
signals `s ≥ 1/2`. Each woman's acceptance set `[1/2, 1]` has positive measure, so the hypothesis
of item 2 of `reservationSignal_optimal` holds, and both items apply: the man's functional
equation has a nonnegative bounded solution, and every type of man has an optimal
reservation signal below the top signal.
-/

@[expose] public section

namespace DomainsTest.Economics.ReservationSignal

open MeasureTheory Set Domains.Economics.MarriageMarketWithNoisySignals
  DomainsTest.Economics.AcceptanceCurse

theorem acceptanceSet_above (x : ℝ) :
    acceptanceSet pop (above (1 / 2)) x = Icc (1 / 2) 1 := by
  ext s
  simp only [acceptanceSet, above, decide_eq_true_eq, mem_Icc, Population.signals, pop]
  constructor
  · rintro ⟨⟨_, h1⟩, h⟩
    exact ⟨h, h1⟩
  · rintro ⟨h, h1⟩
    exact ⟨⟨by linarith, h1⟩, h⟩

-- Every woman's acceptance set has positive measure.
theorem acceptsSome_above :
    0 < volume {x ∈ market.women.types |
      0 < volume (acceptanceSet market.men (above (1 / 2)) x)} := by
  have h : {x ∈ market.women.types | 0 < volume (acceptanceSet market.men (above (1 / 2)) x)} =
      market.women.types := by
    ext x
    change x ∈ pop.types ∧ 0 < volume (acceptanceSet pop (above (1 / 2)) x) ↔ x ∈ pop.types
    rw [acceptanceSet_above, Real.volume_Icc]
    norm_num
  rw [h]
  change 0 < volume (Icc (1 : ℝ) 2)
  rw [Real.volume_Icc]
  norm_num

-- Item 1: the man's functional equation has a nonnegative bounded solution.
example : ∃ v : ℝ → ℝ → ℝ, (∀ θ ∈ pop.signals, ∀ y ∈ pop.types, 0 ≤ v θ y) ∧
    ∃ C, ∀ θ ∈ pop.signals, ∀ y ∈ pop.types, |v θ y| ≤ C := by
  obtain ⟨v, ⟨hv0, hvb, -⟩, -⟩ := (reservationSignal_optimal market (above (1 / 2))).1
  exact ⟨v, hv0, hvb⟩

-- Item 2: every type of man has an optimal reservation signal in `[0, 1)`.
example : ∀ y ∈ pop.types, ∃ θhat ∈ Ico (0 : ℝ) 1, ∀ H : StationaryProfile,
    (∀ θ ∈ pop.signals, H.strategy y θ = true ↔ θhat ≤ θ) →
      Admissible (stationaryPolicy H y) ∧ ∀ π : Policy, Admissible π →
        expectedUtility pop pop (1 / 2) (above (1 / 2)) y π ≤
          expectedUtility pop pop (1 / 2) (above (1 / 2)) y (stationaryPolicy H y) :=
  (reservationSignal_optimal market (above (1 / 2))).2 acceptsSome_above

-- When the women accept only the top signal, no man is ever accepted, and item 1's solution is
-- zero: `0` solves the functional equation, so the uniqueness of item 1 makes the solution vanish.
example : ∃ v : ℝ → ℝ → ℝ, (∀ θ ∈ pop.signals, ∀ y ∈ pop.types, 0 ≤ v θ y) ∧
    ∀ θ ∈ pop.signals, ∀ y ∈ pop.types, v θ y = 0 := by
  obtain ⟨v, ⟨hv0, -, -⟩, huniq⟩ := (reservationSignal_optimal market (above 1)).1
  refine ⟨v, hv0, fun θ hθ y hy => (huniq (fun _ _ => 0) (fun _ _ _ _ => le_rfl)
    ⟨0, fun _ _ _ _ => by simp⟩ (fun y' _ => ⟨integrableOn_zero.congr_fun (fun _ _ => by simp)
      measurableSet_Icc, fun θ' _ => ?_⟩) θ hθ y hy).symm⟩
  change (0 : ℝ) = max (acceptanceProbability pop pop (above 1) θ' y' * _ +
    (1 - acceptanceProbability pop pop (above 1) θ' y') * (1 / 2) *
      ∫ s in pop.signals, (0 : ℝ) * pop.marginal s) ((1 / 2) * ∫ s in pop.signals,
        (0 : ℝ) * pop.marginal s)
  simp [acceptanceProbability_above_one]

end DomainsTest.Economics.ReservationSignal
