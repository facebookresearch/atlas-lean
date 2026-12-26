/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ProfessionalManager
import Mathlib.Tactic.NormNum

/-!
# Tests for professional management

Concrete theorem applications cover all three legal-cap regimes, both regime thresholds,
zero legal cap, zero outside utility, and a feasible choice with strictly smaller welfare.

Source: M. Burkart, F. Panunzi and A. Shleifer, "Family Firms", Journal of Finance
58(5):2167–2201 (2003), doi:10.1111/1540-6261.00601. Locators refer to the authors'
accepted manuscript, LSE Research Online eprint 69549, http://eprints.lse.ac.uk/69549/:
Lemma 2 and the analysis before it in Section II.B, pp. 13–17, and the proofs of
Lemmas 2 and 3 in the appendix, pp. 49 and 51. Lemma 2 gives an optimal stake in each regime. It
does not prove the two boundary descriptions of all optimal stakes. Footnote 6 assumes that the
legal diversion cap plus the wage rate is less than one; the comparison here imposes no such upper
bound.
-/

@[expose] public section

namespace DomainsTest.Economics.ProfessionalManager

open MathlibExt.Economics
open ProfessionalManagerWanted FamilyFirmsWanted

example : managerParticipates 2 (1 / 2) (1 / 8) (1 / 8) 0 ∧
    professionalWelfare 2 8 (1 / 8) (1 / 8) 0 = 3 / 2 := by
  have h := (professionalManager_stake_wage_and_monitoring 2 (1 / 2) 8 (1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (by norm_num)
  have hp := h.2.1
  have he := h.2.2.2.1
  norm_num at hp he
  exact ⟨hp, he⟩

example : managerParticipates 2 (1 / 2) 0 (3 / 8) (1 / 8) ∧
    professionalWelfare 2 8 0 (3 / 8) (1 / 8) = 23 / 16 := by
  have h := (professionalManager_stake_wage_and_monitoring 2 (1 / 2) 8 (3 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
    (by norm_num) (by norm_num)
  have hp := h.2.1
  have he := h.2.2.2.1
  norm_num at hp he
  exact ⟨hp, he⟩

example : professionalWelfare 2 8 0 (3 / 4) (1 / 4) = 3 / 4 ∧
    managerPayoff 2 0 (3 / 4) (1 / 4) - 1 / 2 = 1 / 2 ∧
    0 < managerPayoff 2 0 (3 / 4) (1 / 4) - 1 / 2 := by
  have h := (professionalManager_stake_wage_and_monitoring 2 (1 / 2) 8 (3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2
    (by norm_num)
  have he := h.2.2.2.1
  have hr := h.2.2.2.2.2.2.2.1
  norm_num at he hr
  exact ⟨he, hr, by rw [hr]; norm_num⟩

example : professionalWelfare 2 8 0 (1 / 4) 0 = 3 / 2 := by
  have h := (professionalManager_stake_wage_and_monitoring 2 (1 / 2) 8 (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (by norm_num)
  have he := h.2.2.2.1
  norm_num at he
  exact he

example : professionalWelfare 2 8 0 (1 / 2) (1 / 4) = 5 / 4 := by
  have h := (professionalManager_stake_wage_and_monitoring 2 (1 / 2) 8 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
    (by norm_num) (by norm_num)
  have he := h.2.2.2.1
  norm_num at he
  exact he

example : professionalWelfare 2 8 (1 / 4) 0 (min 0 ((3 / 4) * 2 / 8)) = 3 / 2 := by
  have h := (professionalManager_stake_wage_and_monitoring 2 (1 / 2) 8 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (by norm_num)
  have hz := h.2.2.2.2.2.2.2 rfl (3 / 4) (by norm_num)
  norm_num at hz ⊢
  exact hz.2

example : professionalWelfare 2 8 0 (1 / 8) (min (1 / 8) ((3 / 4) * 2 / 8)) =
    professionalWelfare 2 8 0 (1 / 8) (min (1 / 8) ((1 / 2) * 2 / 8)) := by
  have h := (professionalManager_stake_wage_and_monitoring 2 0 8 (1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
    (by norm_num) (by norm_num)
  have hleft := h.2.2.2.2.2.2.2 rfl (3 / 4) (by norm_num)
  have hright := h.2.2.2.2.2.2.2 rfl (1 / 2) (by norm_num)
  exact hleft.2.trans hright.2.symm

example : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Ici (0 : ℝ),
    ∀ m ∈ Set.Icc (0 : ℝ) (3 / 8), managerParticipates 2 (1 / 2) w (3 / 8) m →
    m = min (3 / 8) (α * 2 / 8) →
    professionalWelfare 2 8 w (3 / 8) m = 23 / 16 →
    (1 / 2 : ℝ) ≤ α ∧ w = 0 ∧ m = 1 / 8 := by
  have h := (professionalManager_stake_wage_and_monitoring 2 (1 / 2) 8 (3 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
    (by norm_num) (by norm_num)
  have hleast := h.2.2.2.2.2.1
  have hunique := h.2.2.2.2.2.2.1
  intro α hα w hw m hm hp hmon he
  have he' : professionalWelfare 2 8 w (3 / 8) m =
      2 - 1 / 2 - 8 / 2 * (3 / 8 - (1 / 2) / 2) ^ 2 := by
    norm_num
    exact he
  have hαmin := hleast α hα w hw m hm hp hmon he'
  have hwm := hunique α hα w hw m hm hp hmon he'
  norm_num at hαmin hwm
  exact ⟨hαmin, hwm⟩

example : managerParticipates 2 (1 / 2) (1 / 8) (3 / 8) (1 / 4) ∧
    (1 / 4 : ℝ) = min (3 / 8) (1 * 2 / 8) ∧
    professionalWelfare 2 8 (1 / 8) (3 / 8) (1 / 4) <
      professionalWelfare 2 8 0 (3 / 8) (1 / 8) := by
  have h := (professionalManager_stake_wage_and_monitoring 2 (1 / 2) 8 (3 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
    (by norm_num) (by norm_num)
  have he := h.2.2.2.1
  norm_num at he
  rw [he]
  norm_num [managerParticipates, managerPayoff, professionalWelfare]

end DomainsTest.Economics.ProfessionalManager
