/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.TemporalStreamLogic

namespace Cslib.Logic.TSL.Tests

open FirstOrder

private def L : _root_.FirstOrder.Language := ⟨Fin, Fin⟩

private instance : L.Structure ℕ where
  funMap f xs := xs f + 1
  RelMap r xs := xs r = 1

private abbrev F := Formula L Bool

private def initial (x : Bool) : ℕ := if x then 1 else 0
private def uniform (_ : Bool) : ℕ := 1

private def exchange : Computation L Bool := ⟨fun _ x => .var (!x)⟩

private def unary : L.Functions 1 := (0 : Fin 1)
private def increment : L.Term Bool := .func unary (fun _ => .var false)
private def counters : Computation L Bool := ⟨fun _ _ => increment⟩

private def isOne : F := .atom (.check (n := 1) (0 : Fin 1) (fun _ => .var false))
private def sendTrue : F := .atom (.update false (.var true))
private def keepFalse : F := .atom (.update false (.var false))

-- These two opposite updates use the same preceding valuation, not an in-place sequence.
example : exchange.cellValue initial 1 false = 1 := rfl
example : exchange.cellValue initial 1 true = 0 := rfl
example : exchange.cellValue initial 2 true = 1 := rfl

-- Unfolding below a function records both steps, rather than only the latest update.
example : counters.unfoldCells 2 false = .func unary (fun _ => increment) := rfl
example : counters.cellValue initial 2 false = 2 := rfl

-- The current assignment contains an update even when the old and new values coincide.
example : exchange.SatisfiesAt uniform 0 sendTrue := by
  exact (Computation.satisfiesAt_update ..).mpr rfl

-- The two cell terms have equal values here, but a syntactically different update is false.
example : ¬exchange.SatisfiesAt uniform 0 keepFalse := by
  intro h
  have h' := (Computation.satisfiesAt_update ..).mp h
  change (_root_.FirstOrder.Language.Term.var true : L.Term Bool) = .var false at h'
  exact Bool.noConfusion (_root_.FirstOrder.Language.Term.var.inj h')

example : ¬exchange.SatisfiesAt initial 0 isOne := by
  intro h
  have he := (Computation.satisfiesAt_check ..).mp h
  change (0 : ℕ) = 1 at he
  exact Nat.zero_ne_one he

example : exchange.SatisfiesAt initial 1 isOne := by
  exact (Computation.satisfiesAt_check ..).mpr rfl

example : exchange.SatisfiesAt initial 0 (.next isOne) := by
  change exchange.SatisfiesAt initial 1 isOne
  exact (Computation.satisfiesAt_check ..).mpr rfl

-- A finitary computation permits self-updates even without an update atom in the formula.
example : Computation.Finitary (⟨fun _ x => .var x⟩ : Computation L Bool) .top :=
  fun _ _ => Or.inl rfl

-- Otherwise the exact cell and term must occur; being an update to the other cell is not enough.
example : exchange.Finitary (.and sendTrue (.next (.atom (.update true (.var false))))) := by
  intro i x
  cases x
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

example : ¬exchange.Finitary sendTrue := by
  intro h
  rcases h 0 true with h' | h'
  · change (_root_.FirstOrder.Language.Term.var false : L.Term Bool) = .var true at h'
    exact Bool.noConfusion (_root_.FirstOrder.Language.Term.var.inj h')
  · exact Bool.noConfusion h'.1

-- Having the right term in one atom and the right cell in another is not enough.
example : ¬exchange.Finitary (.and keepFalse (.atom (.update true (.var true)))) := by
  intro h
  rcases h 0 true with hself | hwrongCell | hwrongTerm
  · change (_root_.FirstOrder.Language.Term.var false : L.Term Bool) = .var true at hself
    exact Bool.noConfusion (_root_.FirstOrder.Language.Term.var.inj hself)
  · exact Bool.noConfusion hwrongCell.1
  · exact Bool.noConfusion (_root_.FirstOrder.Language.Term.var.inj hwrongTerm.2)

private def phased : Computation L Bool :=
  ⟨fun i x => if i = 0 then .var x else if i = 1 then .var (!x) else increment⟩

-- Step zero uses only self-updates; the first unmentioned update occurs at step one.
example : ¬phased.Finitary .top := by
  intro h
  rcases h 1 true with hself | hmissing
  · change (_root_.FirstOrder.Language.Term.var false : L.Term Bool) = .var true at hself
    exact Bool.noConfusion (_root_.FirstOrder.Language.Term.var.inj hself)
  · exact hmissing

-- Finitariness sees updates in both operands of until.
example : exchange.Finitary (.until sendTrue (.atom (.update true (.var false)))) := by
  intro i x
  cases x
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

-- The update atom reads the indexed assignment, not the preceding or following one.
example : phased.SatisfiesAt initial 1 sendTrue := by
  rw [sendTrue, Computation.satisfiesAt_update]
  rfl

-- The exchange at step one must precede the increment at step two.
example : phased.cellValue initial 3 false = 2 := rfl

private def inconsistent : L.Theory := {⊥}

-- Theory-relative truth cannot be witnessed in an inconsistent theory.
example : ¬Formula.SatisfiableIn.{0,0,0,0} inconsistent (.top : F) := by
  rintro ⟨M, _, _, _⟩
  have hb : (⊥ : L.Sentence) ∈ inconsistent := Set.mem_singleton _
  exact (_root_.FirstOrder.Language.Sentence.not_realize_bot M)
    (_root_.FirstOrder.Language.Theory.realize_sentence_of_mem inconsistent hb)

-- With no axioms, the exchange computation gives a concrete initial model of the next test.
example : Formula.SatisfiableIn.{0,0,0,0} (∅ : L.Theory) (.next isOne) := by
  let M := _root_.FirstOrder.Language.Theory.ModelType.of (∅ : L.Theory) ℕ
  refine ⟨M, exchange, initial, ?_⟩
  change exchange.SatisfiesAt initial 1 isOne
  exact (Computation.satisfiesAt_check ..).mpr rfl

end Cslib.Logic.TSL.Tests
