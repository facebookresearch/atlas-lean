/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.AccessControl.ChineseWall

/-! # Regressions for the basic Chinese Wall read-access policy -/

namespace Cslib.Security.AccessControl.ChineseWall.Tests

private inductive File where
  | oilAReport | oilASummary | oilBReport | bankReport
  deriving DecidableEq

private inductive Company where
  | oilA | oilB | bank
  deriving DecidableEq

private def company : File → Company
  | .oilAReport | .oilASummary => .oilA
  | .oilBReport => .oilB
  | .bankReport => .bank

private def coi (c : File) : Bool := company c == .bank

private theorem sameClass : coi.FactorsThrough company := by
  intro _ _ h
  exact congrArg (fun d : Company => d == .bank) h

private abbrev fixture := model Bool coi company sameClass

private def history (seen : List (Bool × File)) (u : Bool) (c : File) : Bool :=
  decide ((u, c) ∈ seen)

private abbrev afterFirst : Bool → File → Bool := history [(false, .oilAReport)]

private theorem history_cons_of_ne (seen : List (Bool × File)) {u v : Bool} {c r : File}
    (hne : (v, c) ≠ (u, r)) : history ((u, r) :: seen) v c = history seen v c := by
  simp only [history, List.mem_cons, hne, false_or]

private theorem eq_report_of_access {c : File} (h : afterFirst false c = true) :
    c = .oilAReport := by
  cases c <;> first | rfl | contradiction

-- The two oil companies share a class, but their datasets differ.
example : coi .oilAReport = coi .oilBReport ∧ company .oilAReport ≠ company .oilBReport := by
  decide

-- The start state has no accesses, and a first read records only the requested cell.
example (u : Bool) (c : File) : fixture.1 u c = false := rfl

example : fixture.2.Tr fixture.1 (false, .oilAReport, true) afterFirst := by
  refine ⟨⟨?_, fun _ => rfl⟩, by decide, ?_⟩
  · intro _ _ h
    cases h
  · intro v c hne
    simpa only [history, List.not_mem_nil, decide_false, model] using history_cons_of_ne [] hne

-- A second file in the chosen dataset is granted without losing the first access.
example : fixture.2.Tr afterFirst (false, .oilASummary, true)
    (history [(false, .oilASummary), (false, .oilAReport)]) :=
  ⟨⟨fun _ _ h => by obtain rfl := eq_report_of_access h; exact Or.inr rfl, fun _ => rfl⟩,
    by decide, fun _ _ => history_cons_of_ne [(false, .oilAReport)]⟩

-- A new class is still available after an access in the oil class.
example : fixture.2.Tr afterFirst (false, .bankReport, true)
    (history [(false, .bankReport), (false, .oilAReport)]) :=
  ⟨⟨fun _ _ h => by obtain rfl := eq_report_of_access h; exact Or.inl (by decide), fun _ => rfl⟩,
    by decide, fun _ _ => history_cons_of_ne [(false, .oilAReport)]⟩

private theorem not_competing :
    ¬ (∀ c, afterFirst false c = true → coi c ≠ coi .oilBReport ∨ company c = company .oilBReport) :=
  fun h => (by decide : ¬ (coi .oilAReport ≠ coi .oilBReport ∨
    company .oilAReport = company .oilBReport)) (h .oilAReport (by decide))

-- There is no grant to the competitor, and exactly the unchanged state can follow a denial.
example (N' : Bool → File → Bool) : ¬ fixture.2.Tr afterFirst (false, .oilBReport, true) N' :=
  fun h => not_competing (h.1.mp rfl)

example (N' : Bool → File → Bool) :
    fixture.2.Tr afterFirst (false, .oilBReport, false) N' ↔ N' = afterFirst := by
  constructor
  · exact And.right
  · intro h
    refine ⟨⟨?_, fun hgrant => (not_competing hgrant).elim⟩, h⟩
    intro hfalse
    cases hfalse

-- A repeated read is a grant even though it leaves the state unchanged.
example : fixture.2.Tr afterFirst (false, .oilAReport, true) afterFirst :=
  ⟨⟨fun _ _ h => by obtain rfl := eq_report_of_access h; exact Or.inr rfl, fun _ => rfl⟩,
    by decide, fun _ _ _ => rfl⟩

example (N' : Bool → File → Bool) : ¬ fixture.2.Tr afterFirst (false, .oilAReport, false) N' := by
  intro h
  have hfalse := h.1.mpr (fun _ hc => by obtain rfl := eq_report_of_access hc; exact Or.inr rfl)
  cases hfalse

-- Another subject can independently choose the competing dataset.
example : fixture.2.Tr afterFirst (true, .oilBReport, true)
    (history [(true, .oilBReport), (false, .oilAReport)]) := by
  refine ⟨⟨?_, fun _ => rfl⟩, by decide, fun _ _ => history_cons_of_ne [(false, .oilAReport)]⟩
  intro _ c h
  cases c <;> contradiction

-- Client use of the first-access lemma: every object can be the second subject's first read.
example (r : File) : ∃ N', fixture.2.Tr afterFirst (true, r, true) N' :=
  exists_granted_transition_of_empty_row sameClass (fun c => by cases c <;> decide) r

end Cslib.Security.AccessControl.ChineseWall.Tests
