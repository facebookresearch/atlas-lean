/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.OctagonNormalForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CSLibExtTest.Languages.StaticAnalysis.OctagonNormalFormTests

open Cslib.StaticAnalysis

-- The pass on zero variables performs no updates.
example (m : Matrix (Fin 0 × Bool) (Fin 0 × Bool) (WithTop ℚ)) : IsStronglyClosed m := by
  have hc : IsCoherent m := isCoherent_def.mpr fun i => Fin.elim0 i.1
  have hne : (octagonDomain m).Nonempty :=
    ⟨0, mem_octagonDomain.mpr (mem_dbmDomain.mpr fun i => Fin.elim0 i.1)⟩
  exact ((octagon_strongClosure_normalForm 0).1 m hc hne).1.mp rfl

-- A one-sided, nonintegral endpoint. The two indices used in saturation are opposites.
private def upper : Matrix (Fin 1 × Bool) (Fin 1 × Bool) (WithTop ℚ) :=
  fun i j => if i.2 && !j.2 then ↑(5 : ℚ) else ⊤

example : ∃ s ∈ octagonDomain upper, s 0 = 5 / 2 := by
  have hc : IsCoherent upper := by
    apply isCoherent_def.mpr
    rintro ⟨i, u⟩ ⟨j, v⟩
    cases u <;> cases v <;> rfl
  have hne : (octagonDomain upper).Nonempty := by
    refine ⟨0, ?_⟩
    norm_num [mem_octagonDomain_iff, upper]
  have h : strongClosure upper (0, true) (0, false) = ↑(5 : ℚ) := by
    norm_num [strongClosure, show List.finRange 1 = [0] from rfl, octagonTighten,
      octagonClosureStep, upper, ← WithTop.coe_add]
  obtain ⟨s, hs, he⟩ := ((octagon_strongClosure_normalForm 1).1 upper hc hne).2.1 _ _ 5 h
  refine ⟨s, hs, ?_⟩
  simp at he
  linarith

-- Distinct vacuous real constraints must have equal normal forms, even though the
-- original matrices disagree everywhere on the diagonal and have infinite off-diagonals.
private def slack (q : WithTop ℝ) : Matrix (Fin 1 × Bool) (Fin 1 × Bool) (WithTop ℝ) :=
  fun i j => if i.2 = j.2 then q else ⊤

private lemma coherent_slack (q : WithTop ℝ) : IsCoherent (slack q) := by
  apply isCoherent_def.mpr
  rintro ⟨i, u⟩ ⟨j, v⟩
  cases u <;> cases v <;> rfl

private lemma domain_slack (q : WithTop ℝ) (hq : 0 ≤ q) : octagonDomain (slack q) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro s
  apply mem_octagonDomain.mpr
  apply mem_dbmDomain.mpr
  rintro ⟨i, u⟩ ⟨j, v⟩
  rw [Subsingleton.elim j i]
  cases u <;> cases v <;> simp [slack, hq]

example : slack 0 ≠ slack ⊤ ∧ strongClosure (slack 0) = strongClosure (slack ⊤) := by
  constructor
  · intro he
    have h := congrArg (fun m => m (0, false) (0, false)) he
    simp [slack] at h
  · have h₀ := domain_slack 0 le_rfl
    have h₁ := domain_slack ⊤ le_top
    have hn₀ : (octagonDomain (slack 0)).Nonempty := h₀.symm ▸ Set.univ_nonempty
    have hn₁ : (octagonDomain (slack ⊤)).Nonempty := h₁.symm ▸ Set.univ_nonempty
    exact (((octagon_strongClosure_normalForm 1).2 _ (coherent_slack 0) hn₀).2.2.2
      _ (coherent_slack ⊤) hn₁).2.mp (h₀.trans h₁.symm)

end CSLibExtTest.Languages.StaticAnalysis.OctagonNormalFormTests
