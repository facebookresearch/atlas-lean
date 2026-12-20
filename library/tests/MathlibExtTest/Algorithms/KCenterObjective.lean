/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algorithms.KCenterObjective
import Mathlib.Tactic.NormNum

open MathlibExt.KCenterObjective
open scoped NNReal

namespace MathlibExtTest.KCenterObjective

private def V : Finset ℕ := {0, 1}
private def d (v c : ℕ) : ℝ≥0 := if v = c then 0 else 3

private theorem near_one {v c : ℕ} (h : d v c ≤ 1) : v = c := by
  by_contra hne
  norm_num [d, hne] at h

example : radius d V (∅ : Finset ℕ) = ⊤ :=
  radius_empty_centers ⟨0, by simp [V]⟩ d

example : radius d (∅ : Finset ℕ) (∅ : Finset ℕ) = ⊥ :=
  radius_empty_demands d ∅

example : radius d V {0} = ((3 : ℝ≥0) : WithTop ℝ≥0) := by
  apply le_antisymm
  · apply radius_le_iff.mpr
    intro v hv
    refine ⟨0, by simp, ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hv
    · norm_num [d]
    · have : v = 1 := Finset.mem_singleton.mp hv
      subst v
      norm_num [d]
  · rw [radius_eq]
    simpa [d] using (Finset.le_sup (s := V)
      (f := fun v => ({0} : Finset ℕ).inf fun c => (d v c : WithTop ℝ≥0))
      (b := 1) (by simp [V]))

example : ¬ optimum d V 1 ≤ ((1 : ℝ≥0) : WithTop ℝ≥0) := by
  intro h
  obtain ⟨S, _, hcard, hcov⟩ := optimum_le_iff.mp h
  obtain ⟨c, hc, h0⟩ := hcov 0 (by simp [V])
  obtain ⟨e, he, h1⟩ := hcov 1 (by simp [V])
  have hc0 := near_one h0
  have he1 := near_one h1
  have hce := Finset.card_le_one.mp hcard c hc e he
  omega

example : optimum d V 2 = ((0 : ℝ≥0) : WithTop ℝ≥0) := by
  apply le_antisymm
  · exact optimum_le_iff.mpr ⟨V, fun _ hx => hx, by decide, fun v hv => ⟨v, hv, by simp [d]⟩⟩
  · exact bot_le

example : HasPseudometricLaws d V := by
  apply hasPseudometricLaws_iff.mpr
  refine ⟨fun v _ => by simp [d], fun v _ w _ => by simp [d, eq_comm], ?_⟩
  intro v _ w _ u _
  by_cases h : v = w
  · subst w
    simp [d]
  · by_cases hvu : v = u <;> simp [d, h, hvu]

end MathlibExtTest.KCenterObjective
