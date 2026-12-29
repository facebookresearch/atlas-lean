/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Labor.UrnBallProbabilityProperties
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the urn-ball hiring probabilities

Length two distinguishes the firm's hiring probability from the applicant's probability.
A nonunit application cost checks the cutoff at equality. The other tests compare queues
on opposite sides of a common cutoff and show what goes wrong at zero.
-/

open WantedExt.Economics.UrnBallHiringEmploymentWanted Domains.Economics.Labor

namespace DomainsTest.Economics.Labor.UrnBallProbabilityProperties

-- The two marginal responses at length two have opposite signs.
example :
    let m := urnBallHiringEmployment 1 3 one_pos (by norm_num)
    deriv m.1.applicantHireProb 2 < 0 ∧ 0 < deriv m.1.hireProb 2 ∧
    m.1.hireProb 2 = 2 * m.1.applicantHireProb 2 ∧
    m.1.hireProb 2 = 2 * (-m.1.hireProb 2 / Real.log (1 - m.1.hireProb 2)) := by
  obtain ⟨⟨dh, dq⟩, hp, hl, -⟩ :=
    urnBallProbabilityProperties 1 3 one_pos (by norm_num) 2 (by norm_num)
  exact ⟨dq, dh, hp, hp.trans (congrArg (fun y : ℝ => 2 * y) hl)⟩

-- The application cost is met exactly at a queue of length two.
example :
    let C : ℝ := 3 * (Real.exp 2 - 3)
    let hC : 0 < C := mul_pos (by norm_num : (0 : ℝ) < 3)
      (show 0 < Real.exp 2 - 3 by
        linarith only [Real.add_one_lt_exp (x := 2) (by norm_num)])
    let m := urnBallHiringEmployment C 3 hC (by norm_num)
    C * m.1.applicantHireProb 2 / m.1.offerValue 2 = 3 ∧ 2 ≤ m.1.maxQueueLength := by
  intro C hC m
  obtain ⟨-, -, -, hr, hcut⟩ :=
    urnBallProbabilityProperties C 3 hC (by norm_num) 2 (by norm_num)
  have heq : C * m.1.applicantHireProb 2 / m.1.offerValue 2 = 3 := by
    have hd : 0 < Real.exp 2 - 1 - 2 := by
      linarith only [Real.add_one_lt_exp (x := 2) (by norm_num)]
    have hmul : 3 * (Real.exp 2 - 3) = 3 * (Real.exp 2 - 1 - 2) := by ring
    exact hr.trans ((div_eq_iff hd.ne').mpr hmul)
  exact ⟨heq, hcut.mp heq.ge⟩

-- Halving and doubling the same positive cutoff give opposite participation decisions.
example (C S : ℝ) (hC : 0 < C) (hS : 0 < S) :
    let m := urnBallHiringEmployment C S hC hS
    let a := m.1.maxQueueLength
    S ≤ C * m.1.applicantHireProb (a / 2) / m.1.offerValue (a / 2) ∧
    C * m.1.applicantHireProb (2 * a) / m.1.offerValue (2 * a) < S := by
  intro m a
  have ha : 0 < a := m.2.2.2.2.2.1
  obtain ⟨-, -, -, -, hlo⟩ := urnBallProbabilityProperties C S hC hS (a / 2) (half_pos ha)
  obtain ⟨-, -, -, -, hhi⟩ :=
    urnBallProbabilityProperties C S hC hS (2 * a) (mul_pos two_pos ha)
  have hlt : a < 2 * a := by linarith
  exact ⟨hlo.mpr (half_le_self ha.le), lt_of_not_ge fun h => hlt.not_ge (hhi.mp h)⟩

-- At zero, total division gives zero for each displayed quotient, while q(0) is one.
example :
    let m := urnBallHiringEmployment 1 3 one_pos (by norm_num)
    m.1.applicantHireProb 0 ≠ -m.1.hireProb 0 / Real.log (1 - m.1.hireProb 0) ∧
    ¬ (3 ≤ 1 * m.1.applicantHireProb 0 / m.1.offerValue 0 ↔ 0 ≤ m.1.maxQueueLength) := by
  intro m
  obtain ⟨hh, -, hq, hf, hmax, -⟩ := m.2
  constructor
  · rw [hq, hh 0 le_rfl]
    norm_num
  · intro hcut
    have h := hcut.mpr hmax.le
    rw [hf 0 le_rfl, hq] at h
    norm_num at h

end DomainsTest.Economics.Labor.UrnBallProbabilityProperties
