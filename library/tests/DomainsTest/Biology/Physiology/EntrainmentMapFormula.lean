/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.EntrainmentMapFormula

/-!
# Tests for the entrainment map

`DomainsTest.Biology.Physiology.EntrainmentMapFormula.phaseHours_cases` derives phase bounds
and tests no wrap, one wrap, multiple wraps, and the 24-hour endpoint under the oscillator,
stimulus, section, restart, and first-return hypotheses.

## Main results

`DomainsTest.Biology.Physiology.EntrainmentMapFormula.phaseHours_cases` applies the
entrainment-map theorem to return times 2, 26, and 50 at phase 5, and return time 7 at phase 24.

Source: C. O. Diekman and A. Bose, "Entrainment Maps", Journal of Biological Rhythms
31(6) (2016), 598–616, Introduction, Eq. (1), and Model and Methods,
"The Entrainment Map Π", https://doi.org/10.1177/0748730416662965.
-/

@[expose] public section

namespace DomainsTest.Biology.Physiology.EntrainmentMapFormula

open scoped Topology ContDiff
open Domains.Biology.Physiology.EntrainmentMap
open WantedExt.Biology.EntrainmentMapWanted

/-- `DomainsTest.Biology.Physiology.EntrainmentMapFormula.phaseHours_cases` derives canonical
phase bounds and conditional evaluations with no wrap, one wrap, multiple wraps, and at phase 24,
retaining the entrainment-map theorem's biological hypotheses. -/
theorem phaseHours_cases (n : ℕ) (N : ℝ)
    (F : (Fin n → ℝ) → ℝ → Fin n → ℝ) (f : ℝ → ℝ)
    (hStimulus : IsSmoothLightDarkApproximation N f)
    (P : Set (Fin n → ℝ)) (i : Fin n) (c direction : ℝ)
    (hSection : P ⊆ {u | u i = c}) (hDirection : direction = 1 ∨ direction = -1)
    (orbit : ℝ → Fin n → ℝ) (uStar : Fin n → ℝ) (tStar : ℝ)
    (hOrbit : IsIntegralCurve orbit (fun t u => F u (f t)))
    (hPeriod : Function.Periodic orbit 24) (hPhase : tStar ∈ Set.Ico (0 : ℝ) 24)
    (hState : orbit tStar = uStar)
    (hCrossing : ∀ t ∈ Set.Ico (0 : ℝ) 24,
      CrossesSection P i c direction orbit t ↔ t = tStar)
    (trajectory : AddCircle (24 : ℝ) → ℝ → Fin n → ℝ)
    (hRestart : ∀ x, trajectory x 0 = uStar)
    (hTrajectory : ∀ x, IsIntegralCurveOn (trajectory x)
      (fun t u => F u (f (phaseHours x + t))) (Set.Ici 0))
    (ρ : AddCircle (24 : ℝ) → ℝ)
    (hReturn : ∀ x, IsFirstReturn P i c direction (trajectory x) (ρ x)) :
    (∀ x, phaseHours (entrainmentMap ρ x) ∈ Set.Ico (0 : ℝ) 24) ∧
    (ρ ((5 : ℝ) : AddCircle (24 : ℝ)) = 2 →
      phaseHours (entrainmentMap ρ ((5 : ℝ) : AddCircle (24 : ℝ))) = 7) ∧
    (ρ ((5 : ℝ) : AddCircle (24 : ℝ)) = 26 →
      phaseHours (entrainmentMap ρ ((5 : ℝ) : AddCircle (24 : ℝ))) = 7) ∧
    (ρ ((5 : ℝ) : AddCircle (24 : ℝ)) = 50 →
      phaseHours (entrainmentMap ρ ((5 : ℝ) : AddCircle (24 : ℝ))) = 7) ∧
    (ρ ((24 : ℝ) : AddCircle (24 : ℝ)) = 7 →
      phaseHours (entrainmentMap ρ ((24 : ℝ) : AddCircle (24 : ℝ))) = 7) := by
  obtain ⟨hMod, hPeriods⟩ := phaseHours_entrainmentMap n N F f hStimulus P i c direction
    hSection hDirection orbit uStar tStar hOrbit hPeriod hPhase hState hCrossing
    trajectory hRestart hTrajectory ρ hReturn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hMod]
    simpa using toIcoMod_mem_Ico (by norm_num : (0 : ℝ) < 24) 0 (phaseHours x + ρ x)
  · intro hρ
    convert hPeriods 5 (by norm_num [Set.mem_Icc]) 0
      (by norm_num [hρ]) (by norm_num [hρ]) using 1
    norm_num [hρ]
  · intro hρ
    convert hPeriods 5 (by norm_num [Set.mem_Icc]) 1
      (by norm_num [hρ]) (by norm_num [hρ]) using 1
    norm_num [hρ]
  · intro hρ
    convert hPeriods 5 (by norm_num [Set.mem_Icc]) 2
      (by norm_num [hρ]) (by norm_num [hρ]) using 1
    norm_num [hρ]
  · intro hρ
    convert hPeriods 24 (by norm_num [Set.mem_Icc]) 1
      (by norm_num [hρ]) (by norm_num [hρ]) using 1
    norm_num [hρ]

end DomainsTest.Biology.Physiology.EntrainmentMapFormula
