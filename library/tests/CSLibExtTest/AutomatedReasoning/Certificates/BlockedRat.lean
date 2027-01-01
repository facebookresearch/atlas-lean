/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.Certificates.BlockedRat

/-!
# Blocking and RAT on concrete clauses

The negative pivot $\neg x$ blocks $\neg x \lor y$ against $x \lor \neg y$: the sole resolvent
contains both signs of $y$. Dropping $y$ and $\neg y$ from the parents instead leaves the empty
resolvent, which is not a tautology.
-/

open Cslib.Logic.LegacyPL Cslib.Logic.LegacyPL.CNF.Blocked

namespace CSLibExtTest.AutomatedReasoning.Certificates.BlockedRat

local notation "F₀" => ([[(0, true), (1, false)]] : CNF)
local notation "C₀" => ([(0, false), (1, true)] : CNFClause)

/-- **A negative blocking pivot.** Against $x \lor \neg y$, the clause $\neg x \lor y$ is both
blocked and RAT on $\neg x$. -/
public theorem negativePivot :
    IsBlockedBy {D | D ∈ F₀} C₀ (0, false) ∧ CNF.IsRAT F₀ C₀ (0, false) := by
  have h : IsBlockedBy {D | D ∈ F₀} C₀ (0, false) := by
    refine ⟨by decide, fun D hD _ ↦ ?_⟩
    obtain rfl : D = [(0, true), (1, false)] := List.mem_singleton.mp hD
    exact ⟨1, by decide, by decide⟩
  exact ⟨h, h.isRAT⟩

example : ∃ p, IsBlockedBy {D | D ∈ F₀} C₀ p ∧ CNF.IsRAT F₀ C₀ p := by
  have h : IsBlocked {D | D ∈ F₀} C₀ := ⟨(0, false), negativePivot.1⟩
  exact h.isRAT

/-- **Opposite unit clauses do not block.** The unit clause $\neg x$ is not blocked against $x$:
its only possible pivot gives the empty resolvent. -/
public theorem oppositeUnits : ¬ IsBlocked {D | D ∈ ([[(0, true)]] : CNF)} [(0, false)] := by
  rintro ⟨p, hp, hres⟩
  obtain rfl : p = (0, false) := List.mem_singleton.mp hp
  obtain ⟨x, hx, _⟩ := hres [(0, true)] (by decide) (by decide)
  exact List.not_mem_nil hx

end CSLibExtTest.AutomatedReasoning.Certificates.BlockedRat
