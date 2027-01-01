/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.Certificates.RupResolution

open Cslib.Logic.LegacyPL

-- An immediate conflict allows a strict weakening without a resolution.
example : ∃ D, ∃ t : CNF.TreeDerivation [[]] D,
    t.resolutionSteps ≤ 0 ∧ CNF.ResolutionDerivable [[]] D ∧ D ⊆ [(1, true)] := by
  have h : CNF.IsRUPIn [[]] [(1, true)] 0 := .empty (by decide)
  exact h.exists_short_resolution (by simp [CNF.Blocked.IsTautology])

private def opposed : CNF := [[(0, true)], [(0, false)]]

-- Either unit can be propagated first.
example : opposed.IsRUPIn [] 1 := .step (l := (0, true)) (by decide) (.empty (by decide))
example : opposed.IsRUPIn [] 1 := .step (l := (0, false)) (by decide) (.empty (by decide))

private def refutation : CNF.TreeDerivation opposed [] :=
  CNF.TreeDerivation.resolve 0 (C := [(0, true)]) (D := [(0, false)])
    (.ax (by decide)) (.ax (by decide)) (by decide) (by decide)

example : refutation.resolutionSteps = 1 := rfl
example : refutation.size = 3 := rfl

-- Repeated literals on both sides. The original input has no singleton clause.
private def repeated : CNF := [[(0, true), (0, true)], [(0, false), (1, true), (1, true)]]

private def target : CNFClause := [(1, true), (1, true), (2, true)]

private theorem counted : repeated.IsRUPIn target 2 :=
  .step (l := (0, true)) (by decide) (.step (l := (1, true)) (by decide) (.empty (by decide)))

example : repeated.IsRUP target := CNF.isRUP_iff_exists_isRUPIn.mpr ⟨2, counted⟩

example : ∃ D, ∃ t : CNF.TreeDerivation repeated D,
    t.resolutionSteps ≤ 2 ∧ repeated.ResolutionDerivable D ∧ D ⊆ target := by
  exact counted.exists_short_resolution (by simp [CNF.Blocked.IsTautology, target])

-- Negating a tautology supplies a conflict even without any input axiom.
example : CNF.IsRUPIn [] [(0, true), (0, false)] 1 :=
  .step (l := (0, false)) (by decide) (.empty (by decide))

example : CNF.Blocked.IsTautology [(0, true), (0, false)] := ⟨0, by decide, by decide⟩

example : ¬ ∃ D, CNF.ResolutionDerivable [] D := by
  rintro ⟨D, h⟩
  induction h with
  | ax h => cases h
  | resolve _ _ _ _ _ ih _ => exact ih
