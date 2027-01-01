/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.AllostericEnsemble
import Mathlib.Tactic.NormNum

/-!
# Tests for effective cooperativity
-/

namespace DomainsTest.Biology.Biochemistry.AllostericEnsemble

open Domains.Biology.Biochemistry.AllostericEnsemble

private noncomputable def twoAffinity (c : Fin 2) : ℝ := if c = 0 then 1 else 3

private noncomputable def twoStateEnsemble : BindingEnsemble 3 2 where
  prob _ := 1 / 2
  prob_pos _ := by norm_num
  prob_sum := by norm_num [Fin.sum_univ_two]
  K c _ _ _ := twoAffinity c
  K_pos c _ _ _ := by unfold twoAffinity; split <;> norm_num
  μ c S := twoAffinity c ^ S.card
  empty _ := by simp
  step c i S h := by rw [Finset.card_insert_of_notMem h, pow_succ']

-- Equal mixing of affinities one and three gives moments 1, 2, 5 and 14.
example : twoStateEnsemble.effectiveAssociation 0 ∅ (by simp) = 2 ∧
    twoStateEnsemble.effectiveHOC 0 {1} (by decide) = 5 / 4 ∧
    twoStateEnsemble.effectiveHOC 0 {1, 2} (by decide) = 7 / 5 := by
  have h := twoStateEnsemble.mwcLike_cooperativity twoAffinity
    (by intro c; unfold twoAffinity; split <;> norm_num) (fun _ _ _ _ ↦ rfl)
  rw [(twoStateEnsemble.effectiveParameters_empty 0).1, h.1, h.1]
  norm_num [twoStateEnsemble, twoAffinity, Fin.sum_univ_two]

example : 1 < twoStateEnsemble.effectiveHOC 0 {1} (by decide) ∧
    twoStateEnsemble.effectiveHOC 0 {1} (by decide) <
      twoStateEnsemble.effectiveHOC 0 {1, 2} (by decide) := by
  have h := twoStateEnsemble.mwcLike_cooperativity twoAffinity
    (by intro c; unfold twoAffinity; split <;> norm_num) (fun _ _ _ _ ↦ rfl)
  have hs := h.2.2.2.2 ⟨0, 1, by norm_num [twoAffinity]⟩
  rw [h.1, h.1, ← h.2.1]
  exact ⟨hs (by decide), hs (by decide)⟩

-- With one conformation, a fall from two to one at the second binding gives HOC one half.
example : ∃ E : BindingEnsemble 2 1, E.effectiveHOC 0 {1} (by decide) = 1 / 2 := by
  let E : BindingEnsemble 2 1 := {
    prob := fun _ ↦ 1
    prob_pos := fun _ ↦ one_pos
    prob_sum := by simp
    K := fun _ _ S _ ↦ if S = ∅ then 2 else 1
    K_pos := by intros; split <;> norm_num
    μ := fun _ S ↦ if S = ∅ then 1 else 2
    empty := by simp
    step := by intros; split_ifs <;> simp_all }
  refine ⟨E, ?_⟩
  rw [(E.effectiveParameters_single 0 {1} (by decide)).2]
  simp [E]

end DomainsTest.Biology.Biochemistry.AllostericEnsemble
