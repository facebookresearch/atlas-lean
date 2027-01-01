/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LogicProgramming.AlgebraicConstraints.Syntax
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Subsemiring.Order
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.RelClasses
import Mathlib.Tactic.FinCases

/-!
# Tests for the syntax of answer set programs with algebraic constraints

Two semirings share the domain of integers: the nonnegative integers and all integers. The rules
below check the sorts and scopes of variables, and that additive inverses are available in the
second semiring only.
-/

namespace Cslib.LogicProgramming.AlgebraicConstraints

noncomputable section

private abbrev carrierOf : Fin 2 → Subsemiring ℤ := ![Subsemiring.nonneg ℤ, ⊤]

private inductive TestVar where
  | x | y | z | w

/-- The variables `x` and `y` stand for nonnegative integers, `w` for a common value of the two
semirings and `z` for any element of the domain. -/
private def testSort : TestVar → Set (Fin 2)
  | .x | .y => {0}
  | .z => ∅
  | .w => {0, 1}

private abbrev sig : Signature where
  Domain := ℤ
  numSemirings := 2
  carrier i := carrierOf i
  semiring i := inferInstanceAs (Semiring (carrierOf i))
  lt _ a b := (a : ℤ) < b
  isStrictTotalOrder _ :=
    InvImage.isStrictTotalOrder (r := ((· < ·) : ℤ → ℤ → Prop)) Subtype.val_injective
  Pred _ := String
  Var := TestVar
  sort := testSort

example : sig.range .z = Set.univ := by
  simp [Signature.range, sig, testSort]

example : sig.range .w = {a : ℤ | 0 ≤ a} := by
  ext a
  simp [Signature.range, sig, testSort, carrierOf]

/-- `total(x)`. -/
private def total : Atom sig := ⟨1, "total", fun _ ↦ .inr .x⟩

/-- `size(z, y)`. -/
private def size : Atom sig := ⟨2, "size", ![.inr .z, .inr .y]⟩

/-- `item(z)`. -/
private def item : Atom sig := ⟨1, "item", fun _ ↦ .inr .z⟩

/-- The rule `total(x) ← item(z), x = size(z, y) ⊗ y`. -/
private def sumShape : RuleShape sig where
  head := some (.atom total)
  pos := [.atom item, .constraint
    { index := (0 : Fin 2)
      term := .var .x rfl
      comparison := .basic .eq
      weight := .mul (.formula (.atom size)) (.value (.var .y rfl)) }]
  neg := []

private theorem total_vars : total.vars = {.x} := by
  ext a
  simp [Atom.vars, total, eq_comm]

private theorem item_vars : item.vars = {.z} := by
  ext a
  simp [Atom.vars, item, eq_comm]

private theorem size_vars : size.vars = {.z, .y} := by
  ext a
  simp [Atom.vars, size, eq_comm]

private theorem sumShape_outerVars : sumShape.outerVars = {.x, .z} := by
  ext a
  simp [RuleShape.outerVars, RuleShape.conditions, sumShape, Condition.outerVars, ValueTerm.vars,
    total_vars, item_vars, or_and_right, exists_or]
  tauto

private theorem sumShape_vars : sumShape.vars = {.x, .y, .z} := by
  rw [RuleShape.vars, sumShape_outerVars]
  ext a
  simp [RuleShape.conditions, sumShape, Condition.weightVars, WeightedFormula.vars, formulaVars,
    ValueTerm.vars, size_vars, or_and_right, exists_or]
  tauto

example : sumShape.globalVars = {.x, .z} := by
  rw [RuleShape.globalVars_eq_outerVars, sumShape_outerVars]

example : sumShape.localVars = {.y} := by
  ext a
  rw [RuleShape.localVars, sumShape_vars, sumShape_outerVars]
  cases a <;> simp

/-- The sorts of `x`, `y` and `z` are the ones their occurrences in `sumShape` ask for: `z` occurs
in the weight only as an argument of a predicate. -/
private def sumRule : Rule sig where
  toRuleShape := sumShape
  sort_eq a ha := by
    rw [sumShape_vars] at ha
    ext i
    cases a <;> fin_cases i <;>
      simp_all [RuleShape.valueSort, RuleShape.conditions, sumShape, Condition.valueSort,
        WeightedFormula.valueVars, ValueTerm.vars, or_and_right, exists_or, testSort]

example : ¬ Program.IsGround {sumRule} := by
  simpa [Program.isGround_iff, sumRule, sumShape_vars] using (Set.insert_nonempty _ _).ne_empty

/-- The shape `total(x) ←`, in which `x` does not stand for a semiring value. -/
private def headShape : RuleShape sig := ⟨some (.atom total), [], []⟩

example : ¬ ∃ r : Rule sig, r.toRuleShape = headShape := by
  rintro ⟨r, hr⟩
  have hx := r.sort_eq .x
  rw [hr] at hx
  have h : (0 : Fin 2) ∈ headShape.valueSort .x := by
    rw [← hx (by simp [RuleShape.vars, RuleShape.outerVars, RuleShape.conditions, headShape,
      Condition.outerVars, total_vars])]
    rfl
  simp [RuleShape.valueSort, RuleShape.conditions, headShape, Condition.valueSort] at h

example : ¬ ∀ a : sig.carrier (0 : Fin 2), IsAddUnit a := by
  intro h
  obtain ⟨b, hb⟩ := (h ⟨1, by simp [carrierOf]⟩).exists_neg
  have hb' : (1 : ℤ) + b.1 = 0 := congrArg Subtype.val hb
  have := b.2
  simp only [carrierOf, Matrix.cons_val_zero, SetLike.mem_coe, Subsemiring.mem_nonneg] at this
  lia

private theorem isAddUnit_int (a : sig.carrier (1 : Fin 2)) : IsAddUnit a :=
  .of_add_eq_zero ⟨-a.1, by simp [carrierOf]⟩ (Subtype.ext (add_neg_cancel a.1))

/-- The denial `⊥ ← w ≤ 5, ¬ (w < -1)`, whose first constraint is over the nonnegative integers and
whose second one is over all integers. -/
private def denial : Rule sig where
  head := none
  pos := [.constraint
    { index := (0 : Fin 2)
      term := .var .w (Or.inl rfl)
      comparison := .basic .le
      weight := .value (.const ⟨5, by simp [carrierOf]⟩) }]
  neg := [.constraint
    { index := (1 : Fin 2)
      term := .var .w (Or.inr rfl)
      comparison := .basic .lt
      weight := .neg isAddUnit_int (.value (.const ⟨1, by simp [carrierOf]⟩)) }]
  sort_eq a ha := by
    ext i
    cases a <;> fin_cases i <;>
      simp_all [RuleShape.vars, RuleShape.outerVars, RuleShape.valueSort, RuleShape.conditions,
        Condition.outerVars, Condition.weightVars, Condition.valueSort, WeightedFormula.vars,
        WeightedFormula.valueVars, ValueTerm.vars, testSort]

/-- The fact `total(3)`. -/
private def fact : Rule sig where
  head := some (.atom ⟨1, "total", fun _ ↦ .inl 3⟩)
  pos := []
  neg := []
  sort_eq a ha := by
    simp [RuleShape.vars, RuleShape.outerVars, RuleShape.conditions, Condition.outerVars,
      Condition.weightVars, Atom.vars] at ha

example : Program.IsGround {fact} := by
  simp [Program.isGround_iff, fact, RuleShape.vars, RuleShape.outerVars, RuleShape.conditions,
    Condition.outerVars, Condition.weightVars, Atom.vars]

example : Program.IsGround (∅ : Program sig) := by
  simp [Program.IsGround]

example (a b : ℤ) : (Comparison.basic .le).Rel (· < ·) a b ↔ a ≤ b := by
  simp [Comparison.Rel, BasicComparison.Rel, le_iff_lt_or_eq]

example (a b : ℤ) : (Comparison.basic .ge).Rel (· < ·) a b ↔ a ≥ b := by
  simp [Comparison.Rel, BasicComparison.Rel, le_iff_lt_or_eq, eq_comm]

example (a b : ℤ) : (Comparison.compl .lt).Rel (· < ·) a b ↔ a ≥ b := by
  simp [Comparison.Rel, BasicComparison.Rel]

end

end Cslib.LogicProgramming.AlgebraicConstraints
