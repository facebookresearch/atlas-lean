/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.FunctionalDependenceLogic

namespace LFDTest

open FirstOrder LFD

private inductive Symbol : ℕ → Type
  | unary : Symbol 1

private def language : Language.{0, 0} where
  Functions _ := PEmpty
  Relations := Symbol

private def interp : ∀ {n : ℕ}, language.Relations n → (Fin n → Bool) → Prop
  | _, .unary, xs => xs 0 = true

@[instance_reducible]
private def structureOnBool : language.Structure Bool where
  funMap f _ := nomatch f
  RelMap := interp

private def diagonal : Model Bool language Bool where
  nonempty := ⟨false⟩
  toStructure := structureOnBool
  admissible := {s | s false = s true}

private def full : Model Bool language Bool where
  nonempty := ⟨false⟩
  toStructure := structureOnBool
  admissible := Set.univ

private def start : diagonal.admissible := ⟨fun _ ↦ false, rfl⟩
private def fullStart : full.admissible := ⟨fun _ ↦ false, Set.mem_univ _⟩

private theorem falseAtTrue (t : diagonal.admissible)
    (h : Set.EqOn start.val t.val (↑({false} : Finset Bool) : Set Bool)) :
    false = t.val true :=
  (h (show false ∈ (↑({false} : Finset Bool) : Set Bool) by simp)).trans t.property

private def dependence : Formula Bool language false := .depend {false} true

example : full.IsFull := rfl

-- Agreement on a set forces agreement on each of its members in every model.
example : Formula.Valid.{0, 0, 0, 0} (.depend {false} false : Formula Bool language false) := by
  intro O M s t ht
  exact ht (by simp)

-- A full Boolean model contains assignments that disagree on `true`.
example : ¬ Formula.Valid.{0, 0, 0, 0} (.depend ∅ true : Formula Bool language false) := by
  intro h
  have hlocal := h Bool full fullStart
  let t : full.admissible := ⟨id, Set.mem_univ _⟩
  exact Bool.noConfusion (hlocal t (by simp [Set.EqOn]))

example : Formula.Realize diagonal start dependence := by
  intro t ht
  exact falseAtTrue t ht

example : ¬ Formula.Realize full fullStart dependence := by
  intro h
  let t : full.admissible := ⟨id, Set.mem_univ _⟩
  have ht : Set.EqOn fullStart.val t.val (↑({false} : Finset Bool) : Set Bool) := by
    intro x hx
    have hx0 : x = false := by simpa using hx
    subst x
    rfl
  exact Bool.noConfusion (h t ht)

private def negUnary : Formula Bool language false := .neg (.atom Symbol.unary (fun _ ↦ true))

example : Formula.Realize diagonal start (.modal {false} negUnary) := by
  intro t ht htTrue
  exact Bool.noConfusion ((falseAtTrue t ht).trans htTrue)

example : ¬ Formula.Realize diagonal start (.modal ∅ negUnary) := by
  intro h
  let t : diagonal.admissible := ⟨fun _ ↦ true, rfl⟩
  exact ((Formula.realize_modal_empty diagonal start negUnary).1 h t) rfl

-- On the diagonal, fixing `false` loses the attainable value `true` of the other variable.
example : ¬ Formula.Realize diagonal start (.independent {false} true) := by
  intro h
  let Y : Set Bool := {true}
  change diagonal.information start ↑({false} : Finset Bool) Y =
    diagonal.information start ∅ Y at h
  let witness : Y → Bool := fun _ ↦ true
  have hit : witness ∈ diagonal.information start ∅ Y :=
    ⟨fun _ ↦ true, ⟨rfl, by simp [Set.EqOn]⟩, rfl⟩
  rw [← h] at hit
  obtain ⟨t, ⟨ht, hagree⟩, hY⟩ := hit
  have hvalue : t true = true := congrFun hY ⟨true, by simp [Y]⟩
  exact Bool.noConfusion ((falseAtTrue ⟨t, ht⟩ hagree).trans hvalue)

-- In the full model, fixing `false` leaves every value of `true` attainable.
example : Formula.Realize full fullStart (.independent {false} true) := by
  change full.information fullStart ↑({false} : Finset Bool) {true} =
    full.information fullStart ∅ {true}
  ext r
  constructor
  · rintro ⟨t, ⟨ht, -⟩, rfl⟩
    exact ⟨t, ⟨ht, by simp [Set.EqOn]⟩, rfl⟩
  · rintro ⟨t, -, rfl⟩
    refine ⟨fun x ↦ if x then t true else false, ⟨Set.mem_univ _, ?_⟩, ?_⟩
    · intro x hx
      have hx0 : x = false := by simpa using hx
      subst hx0
      rfl
    · funext y
      obtain ⟨y, hy⟩ := y
      have hy0 : y = true := by simpa using hy
      subst hy0
      rfl

end LFDTest
