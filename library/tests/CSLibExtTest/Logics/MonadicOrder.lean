/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.MonadicOrder

/-! # Tests for the monadic second-order theories of linear orders -/

namespace Cslib.Logic.MonadicOrder.Tests

private def coversOrder : Sentence Empty := .exSet (.all (.mem 0 0))

-- Full set quantification can select the entire infinite order.
example : coversOrder ∈ theoryOf (Model.pure ℕ) .full := by
  change coversOrder.holds (Model.pure ℕ) .full
  unfold coversOrder Formula.holds
  apply (Formula.realize_exSet ..).2
  exact ⟨Set.univ, trivial, fun x => Set.mem_univ x⟩

-- Under the weak quantifier no finite set can cover that same order.
example : coversOrder ∉ theoryOf (Model.pure ℕ) .weak := by
  change ¬ coversOrder.holds (Model.pure ℕ) .weak
  unfold coversOrder Formula.holds
  intro h
  obtain ⟨s, hs, cover⟩ := (Formula.realize_exSet ..).1 h
  have hall : s = Set.univ := Set.eq_univ_iff_forall.mpr cover
  exact Set.infinite_univ (hall ▸ hs)

-- The weak quantifier can select the whole order when it is finite.
example : coversOrder ∈ theoryOf (Model.pure (Fin 3)) .weak := by
  change coversOrder.holds (Model.pure (Fin 3)) .weak
  unfold coversOrder Formula.holds
  apply (Formula.realize_exSet ..).2
  exact ⟨Set.univ, Set.finite_univ, fun x => Set.mem_univ x⟩

private abbrev labelModel : Model Bool where
  Carrier := ℕ
  order := inferInstance
  inhabited := inferInstance
  predicate b := {x | if b then x = 1 else x = 2}

example : (Formula.pred true (0 : Fin 1) : Formula Bool 1 0).realize labelModel .full
    (fun _ => 1) Fin.elim0 := by
  change 1 = 1
  rfl

example : ¬ (Formula.pred false (0 : Fin 1) : Formula Bool 1 0).realize labelModel .full
    (fun _ => 1) Fin.elim0 := by
  change ¬ 1 = 2
  decide

private def atLeastTwo : Sentence Empty := .ex (.ex (.lt 1 0))

-- The bound element numbered 1 is the outer point, and 0 the innermost point.
example : (Formula.lt (1 : Fin 2) 0 : Formula Empty 2 0).realize (Model.pure ℕ) .full
    (Fin.cons 2 (Fin.cons 1 Fin.elim0)) Fin.elim0 := by
  change 1 < 2
  decide

example : ¬ (Formula.lt (0 : Fin 2) 1 : Formula Empty 2 0).realize (Model.pure ℕ) .full
    (Fin.cons 2 (Fin.cons 1 Fin.elim0)) Fin.elim0 := by
  change ¬ 2 < 1
  decide

-- Binding a set preserves the outer set and the element assignment.
example : (Formula.allSet (.mem (0 : Fin 1) 1) : Formula Empty 1 1).realize
    (Model.pure ℕ) .full (fun _ => 1) (fun _ => {1}) := by
  change ∀ _s : Set ℕ, True → 1 ∈ ({1} : Set ℕ)
  exact fun _ _ => Set.mem_singleton 1

example : ¬ (Formula.allSet (.mem (0 : Fin 1) 0) : Formula Empty 1 1).realize
    (Model.pure ℕ) .full (fun _ => 1) (fun _ => {1}) := by
  change ¬ ∀ s : Set ℕ, True → 1 ∈ s
  exact fun h => h ∅ trivial

-- Binding an element preserves the outer element and the current set assignment.
example : (Formula.all (.mem (1 : Fin 2) 0) : Formula Empty 1 1).realize
    (Model.pure ℕ) .full (fun _ => 1) (fun _ => {1}) := by
  change ∀ _n : ℕ, 1 ∈ ({1} : Set ℕ)
  exact fun _ => Set.mem_singleton 1

example : ¬ (Formula.all (.mem (0 : Fin 2) 0) : Formula Empty 1 1).realize
    (Model.pure ℕ) .full (fun _ => 1) (fun _ => {1}) := by
  change ¬ ∀ n : ℕ, n ∈ ({1} : Set ℕ)
  exact fun h => Nat.noConfusion (Set.mem_singleton_iff.mp (h 0))

example : (Formula.exSet (Formula.all (Formula.mem (0 : Fin 1) 0)) : Sentence Empty).toWS1S =
    WS1S.WS1SFormula.exSet (.all (.mem (.var 0) 0)) := rfl

example : atLeastTwo.toWS1S = WS1S.WS1SFormula.ex (.ex (.lt (.var 1) (.var 0))) := rfl

private theorem two_nat : atLeastTwo.holds (Model.pure ℕ) .full := by
  unfold atLeastTwo Formula.holds
  apply (Formula.realize_ex ..).2
  refine ⟨1, (Formula.realize_ex ..).2 ?_⟩
  refine ⟨2, ?_⟩
  change 1 < 2
  decide

private theorem not_two_one : ¬ atLeastTwo.holds (Model.pure (Fin 1)) .full := by
  unfold atLeastTwo Formula.holds
  intro h
  obtain ⟨a, ha⟩ := (Formula.realize_ex ..).1 h
  obtain ⟨b, hab⟩ := (Formula.realize_ex ..).1 ha
  change a < b at hab
  have same : a = b := Subsingleton.elim a b
  exact (lt_irrefl a) (same ▸ hab)

example : atLeastTwo ∈ theoryOfClass ({Model.pure ℕ} : Set (Model.{0, 0} Empty)) .full := by
  intro M hM
  have same : M = Model.pure ℕ := Set.mem_singleton_iff.mp hM
  exact same.symm ▸ two_nat

example : atLeastTwo ∉ theoryOfClass
    ({Model.pure ℕ, Model.pure (Fin 1)} : Set (Model.{0, 0} Empty)) .full := by
  intro all
  exact not_two_one (all (Model.pure (Fin 1)) (Or.inr (Set.mem_singleton _)))

example : (Formula.eq (0 : Fin 2) 1 : Formula Empty 2 0).realize (Model.pure ℕ) .full
    (fun _ => 4) Fin.elim0 := rfl

example : ¬ (Formula.eq (0 : Fin 2) 1 : Formula Empty 2 0).realize (Model.pure ℕ) .full
    (fun i => i.val) Fin.elim0 := by
  change ¬ (0 : ℕ) = 1
  decide

example : atLeastTwo ∉ theoryOfOrder.{0} .full := by
  intro every
  exact not_two_one (every (Model.pure (Fin 1)) (Set.mem_univ _))

private def noMax : Sentence Empty := .all (.ex (.lt 1 0))

example : noMax ∈ theoryOfRealOrder .full := by
  change noMax.holds (Model.pure ℝ) .full
  unfold noMax Formula.holds
  intro x
  apply (Formula.realize_ex ..).2
  refine ⟨x + 1, ?_⟩
  change x < x + 1
  exact lt_add_of_pos_right _ zero_lt_one

private def somePoint : Sentence Empty := .ex (.eq 0 0)

private def dense : Sentence Empty :=
  .all (.all (.imp (.lt 1 0) (.ex (Formula.imp (.lt 2 0) (Formula.lt 0 1).neg).neg)))

private def emptyExists : Sentence Empty := .exSet (.all (Formula.mem 0 0).neg)

-- The common theory contains a sentence true in every nonempty linear order.
example : somePoint ∈ theoryOfOrder.{0} .weak := by
  intro M _
  unfold somePoint Formula.holds
  apply (Formula.realize_ex ..).2
  obtain ⟨a⟩ := M.inhabited
  exact ⟨a, rfl⟩

-- The class of all orders includes more than one-point orders.
example : atLeastTwo.neg ∉ theoryOfOrder.{0} .full := by
  intro every
  have h : atLeastTwo.holds (Model.pure ℕ) .full → False := every (Model.pure ℕ) (Set.mem_univ _)
  exact h two_nat

-- Unlike the natural order, the real order is dense.
example : dense ∈ theoryOfRealOrder .full := by
  change dense.holds (Model.pure ℝ) .full
  unfold dense Formula.holds
  intro x y hxy
  change x < y at hxy
  obtain ⟨z, hxz, hzy⟩ := exists_between hxy
  apply (Formula.realize_ex ..).2
  refine ⟨z, ?_⟩
  intro h
  exact h hxz hzy

-- No finite set covers the real order, though an arbitrary set can.
example : coversOrder ∉ theoryOfRealOrder .weak := by
  change ¬ coversOrder.holds (Model.pure ℝ) .weak
  unfold coversOrder Formula.holds
  intro h
  obtain ⟨s, hs, cover⟩ := (Formula.realize_exSet ..).1 h
  have hall : s = Set.univ := Set.eq_univ_iff_forall.mpr cover
  have hfin : (Set.univ : Set ℝ).Finite := hall ▸ hs
  exact (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
    (Set.subset_univ _) hfin

-- The encoding is only syntax and is shared with the fixed WS1S numbering.
example : codeSentence somePoint = WS1S.codeWS1S somePoint.toWS1S := rfl

example : codeSentence (.bot : Sentence Empty) ∉ SentenceCodes {somePoint} := by
  rw [codeSentence_mem_codes_iff]
  intro h
  have heq : (.bot : Sentence Empty) = somePoint := Set.mem_singleton_iff.mp h
  change Formula.bot = Formula.imp _ _ at heq
  cases heq

example : codeSentence somePoint ∈ SentenceCodes (theoryOfOrder.{0} .weak) := by
  rw [codeSentence_mem_codes_iff]
  intro M _
  apply (Formula.realize_ex ..).2
  obtain ⟨a⟩ := M.inhabited
  exact ⟨a, rfl⟩

-- Codes using WS1S's primitive zero, not an order variable, are not codes of pure sentences.
example : WS1S.codeWS1S (.eq .zero .zero) ∉ SentenceCodes (Set.univ : Set (Sentence Empty)) := by
  rintro ⟨φ, _, h⟩
  have ht := WS1S.codeWS1S_injective h
  cases φ with
  | eq x _ | lt x _ | mem x _ => exact x.elim0
  | pred symbol _ => exact symbol.elim
  | bot | imp _ _ | all _ | allSet _ => cases ht

example : emptyExists ∈ theoryOf (Model.pure ℕ) .weak := by
  change emptyExists.holds (Model.pure ℕ) .weak
  unfold emptyExists Formula.holds
  apply (Formula.realize_exSet ..).2
  exact ⟨∅, Set.finite_empty, fun _ hx => hx⟩

example : emptyExists ∈ theoryOf (Model.pure ℕ) .full := by
  change emptyExists.holds (Model.pure ℕ) .full
  unfold emptyExists Formula.holds
  apply (Formula.realize_exSet ..).2
  exact ⟨∅, trivial, fun _ hx => hx⟩

end Cslib.Logic.MonadicOrder.Tests
