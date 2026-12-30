/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.MultiversionHistory
import Mathlib.Logic.Equiv.Fin.Basic

namespace MultiversionHistoryTest

open Cslib.Databases Cslib.Databases.MultiversionHistory Sum
open MetaMathlibExt.Complexity.NPComplete.MultiversionSerializability

private abbrev Event := Fin 4 ⊕ Fin 3

-- Transaction 0 initializes item 7. Transaction 1 writes it and reads it twice.
-- Transaction 2 has only an abort event.
private def op (e : Fin 4) : Op 3 ℕ :=
  ⟨if e = 0 then 0 else 1, e.val, if e < 2 then .write else .read, 7⟩

-- Only the second read must follow the local write in program order.
private abbrev program (a b : Event) : Prop :=
  a = b ∨ b = inr (Sum.elim (fun e ↦ (op e).txn) id a) ∨ a = inl 1 ∧ b = inl 3

private abbrev internal : PartialOrder Event where
  le := program
  lt a b := program a b ∧ ¬program b a
  le_refl := fun _ ↦ Or.inl rfl
  le_trans := by decide
  le_antisymm := by decide

private instance instDecidableInternalLt (a b : Event) : Decidable (internal.lt a b) :=
  inferInstanceAs (Decidable (program a b ∧ ¬program b a))

private abbrev family : Transactions 3 ℕ (Fin 4) where
  op := ⟨op, fun _ _ h ↦ Fin.ext (congrArg Op.step h)⟩
  commit i := decide (i ≠ 2)
  internal := internal
  same := by decide
  last := by decide
  once := by decide

private def index : Event ≃ Fin 7 := finSumFinEquiv

-- In history order the local write precedes both reads. The first reads the initial
-- version and the second reads the writer's own version.
private def complete : Complete family where
  order := PartialOrder.lift index index.injective
  preserves := by decide
  source e := if e < 2 then e else if e = 2 then 0 else 1
  writes := by decide
  item := by decide
  self := by decide
  earlier := by decide
  own := by decide
  commits := by decide

private def firstSix : History complete :=
  @LowerSet.mk _ complete.order.toLE {e | (index e).val < 6} (by
    intro a b h ha
    exact lt_of_le_of_lt (show (index b).val ≤ (index a).val from h) ha)

example : firstSix.Committed 1 ∧ ¬ firstSix.Aborted 2 :=
  ⟨⟨show 5 < 6 by decide, rfl⟩, fun h ↦ (Nat.lt_irrefl 6) h.1⟩

example :
    let allEvents : History complete :=
      @LowerSet.mk _ complete.order.toLE Set.univ (fun _ _ _ _ ↦ trivial)
    allEvents.Aborted 2 := ⟨trivial, rfl⟩

example : firstSix.Committed 0 :=
  firstSix.committed_source 2 rfl ⟨show 5 < 6 by decide, rfl⟩

example : complete.translate (inl 2) ≠ complete.translate (inl 3) :=
  complete.translate_injective.ne (by decide)

example : complete.assignment (.refl _) 2 = some 0 ∧
    complete.assignment (.refl _) 3 = some 1 := ⟨rfl, rfl⟩

example : IsInterpretation (family.schedule (.refl _)) (complete.assignment (.refl _)) :=
  complete.isInterpretation_of_order _ (by
    change ∀ e f : Fin 4, index (inl e) < index (inl f) → e < f
    decide)

-- Moving the first read before its producer invalidates the assignment.
example :
    let p := Equiv.swap (0 : Fin 4) 2
    ¬ IsInterpretation (family.schedule p) (complete.assignment p) := by
  intro p h
  have bad := (complete.isInterpretation_iff p).mp h 2 rfl
  exact absurd bad (show ¬ (2 : Fin 4) < 0 by decide)

end MultiversionHistoryTest
