/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Physiology.SmoothMuscleActiveEnergy
public import Mathlib.Tactic.NormNum

/-!
# Tests for the active energy of a smooth-muscle contractile unit

1. A unit with `L = 2`, `Lm = h = Nf = Ef = 1`, `nC = nD = 1 / 2`, `uRs = 1 / 2` and `Pf = 1`:
   each definition evaluated, and `eq_activeStress_of_crossbridgeElongation` giving back `Pf`.
2. Without load-bearing crossbridges, `nC = nD = 0`, the same data give active stress `0 ≠ 1`, so
   the hypothesis `0 < nC + nD` of `eq_activeStress_of_crossbridgeElongation` is needed.
3. The active stress and the active energy vanish at the slack stretch `1 - uBar`.
4. An integral of the active stress evaluated through `activeEnergy_eq_integral_activeStress`.
5. The values the docstrings give outside the model's domain: `stretch` and `normalizedSliding`
   at `L = 0`, `activeStiffness` at `h = 0`, and `crossbridgeElongation` at `Nf = 0`, at `h = 0`
   and at `(nC + nD) * Lm * Ef = 0`.
-/

open Domains.Biology.Physiology.SmoothMuscleActiveEnergy

namespace DomainsTest.Biology.Physiology.SmoothMuscleActiveEnergy

-- 1. The crossbridges elongate by 2, so the stretch is 7 / 4; the stiffness constant is 1 and the
-- contraction variable 1 / 4, and the active stress formula gives back the stress 1.
example : crossbridgeElongation 1 1 1 1 (1 / 2) (1 / 2) 1 = 2 := by
  norm_num [crossbridgeElongation]

example : stretch 2 (1 / 2) 2 = 7 / 4 := by
  norm_num [stretch]

example : activeStiffness 2 1 1 1 1 = 1 := by
  norm_num [activeStiffness]

example : normalizedSliding 2 (1 / 2) = 1 / 4 := by
  norm_num [normalizedSliding]

example : activeStress 1 (1 / 2) (1 / 2) (1 / 4) (7 / 4) = 1 := by
  norm_num [activeStress]

example : (1 : ℝ) = activeStress (activeStiffness 2 1 1 1 1) (1 / 2) (1 / 2)
    (normalizedSliding 2 (1 / 2))
    (stretch 2 (1 / 2) (crossbridgeElongation 1 1 1 1 (1 / 2) (1 / 2) 1)) :=
  eq_activeStress_of_crossbridgeElongation (by norm_num) one_pos one_pos one_pos one_pos
    (by norm_num) rfl rfl

-- 2. With `nC = nD = 0` the active stress vanishes, so it is not the stress 1 the unit carries.
example : activeStress (activeStiffness 2 1 1 1 1) 0 0 (normalizedSliding 2 (1 / 2))
    (stretch 2 (1 / 2) (crossbridgeElongation 1 1 1 1 0 0 1)) ≠ 1 := by
  norm_num [activeStress]

-- 3. The slack stretch.
example (μa nC nD uBar : ℝ) : activeStress μa nC nD uBar (1 - uBar) = 0 := by
  simp [activeStress]

example (μa nC nD uBar : ℝ) : activeEnergy μa nC nD uBar (1 - uBar) = 0 := by
  simp [activeEnergy]

-- 4. With `μa = 2`, `nC = 1`, `nD = 0` and `uBar = 1` the slack stretch is 0, and the integral of
-- the active stress from 0 to 1 is the active energy at 1, namely 1.
example : ∫ x in (0 : ℝ)..1, activeStress 2 1 0 1 x = 1 := by
  have h := activeEnergy_eq_integral_activeStress 2 1 0 1 1
  rw [sub_self] at h
  rw [← h]
  norm_num [activeEnergy]

-- 5. Lean's convention that division by zero gives zero.
example (uRs uCb : ℝ) : stretch 0 uRs uCb = 0 := by
  simp [stretch]

example (uRs : ℝ) : normalizedSliding 0 uRs = 0 := by
  simp [normalizedSliding]

example (L Lm Nf Ef : ℝ) : activeStiffness L Lm 0 Nf Ef = 0 := by
  simp [activeStiffness]

example (Lm h Ef nC nD Pf : ℝ) : crossbridgeElongation Lm h 0 Ef nC nD Pf = 0 := by
  simp [crossbridgeElongation]

example (Lm Nf Ef nC nD Pf : ℝ) : crossbridgeElongation Lm 0 Nf Ef nC nD Pf = 0 := by
  simp [crossbridgeElongation]

example (Lm h Nf Ef nC nD Pf : ℝ) (hz : (nC + nD) * Lm * Ef = 0) :
    crossbridgeElongation Lm h Nf Ef nC nD Pf = 0 := by
  have hD : (nC + nD) * (Lm / h) * Ef = 0 := by
    rw [mul_div_assoc', div_mul_eq_mul_div, hz, zero_div]
  simp [crossbridgeElongation, hD]

end DomainsTest.Biology.Physiology.SmoothMuscleActiveEnergy
