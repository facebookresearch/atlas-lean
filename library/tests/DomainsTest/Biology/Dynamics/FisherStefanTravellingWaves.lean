/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.FisherStefanTravellingWaves

@[expose] public section

open WantedExt.Biology.FisherStefanTravellingWavesWanted

namespace DomainsTest.Biology.Dynamics.FisherStefanTravellingWaves

/-- An invading wave exists at the speed `c = 1`, below the Fisher–KPP minimal speed `2`. -/
example : ∃ (κ : ℝ) (U V : ℝ → ℝ), IsFisherStefanWave 1 κ U V :=
  (exists_fisherStefanWave_iff 1).1.2 (by norm_num)

/-- A receding wave exists at the fast receding speed `c = -10`. -/
example : ∃ (κ : ℝ) (U V : ℝ → ℝ), IsFisherStefanWave (-10) κ U V :=
  (exists_fisherStefanWave_iff (-10)).1.2 (by norm_num)

/-- A stationary wave exists. -/
example : ∃ (κ : ℝ) (U V : ℝ → ℝ), IsFisherStefanWave 0 κ U V :=
  (exists_fisherStefanWave_iff 0).1.2 (by norm_num)

/-- No wave travels at the Fisher–KPP minimal speed `c = 2`. -/
example : ¬ ∃ (κ : ℝ) (U V : ℝ → ℝ), IsFisherStefanWave 2 κ U V := fun h =>
  lt_irrefl _ ((exists_fisherStefanWave_iff 2).1.1 h)

/-- No wave travels at a speed above `2`. -/
example (κ : ℝ) (U V : ℝ → ℝ) : ¬ IsFisherStefanWave 3 κ U V := fun h => by
  have := (exists_fisherStefanWave_iff 3).1.1 ⟨κ, U, V, h⟩
  norm_num at this

/-- A stationary wave has Stefan parameter `0`. -/
example (κ : ℝ) (U V : ℝ → ℝ) (h : IsFisherStefanWave 0 κ U V) : κ = 0 :=
  ((exists_fisherStefanWave_iff 0).2 κ U V h).2.2.2.1 rfl

/-- A receding wave has negative Stefan parameter. -/
example (κ : ℝ) (U V : ℝ → ℝ) (h : IsFisherStefanWave (-1) κ U V) : κ < 0 :=
  ((exists_fisherStefanWave_iff (-1)).2 κ U V h).2.2.1.1 (by norm_num)

/-- The Stefan parameter of a wave is recovered from its speed and edge slope. -/
example (c κ : ℝ) (U V : ℝ → ℝ) (h : IsFisherStefanWave c κ U V) : κ = -c / V 0 :=
  ((exists_fisherStefanWave_iff c).2 κ U V h).1

end DomainsTest.Biology.Dynamics.FisherStefanTravellingWaves
