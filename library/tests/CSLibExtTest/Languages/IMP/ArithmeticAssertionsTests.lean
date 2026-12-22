/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.IMP.ArithmeticAssertionBridge

namespace Cslib.IMP.ArithmeticAssertionsTests

open FirstOrder FirstOrder.Language
open ArithmeticLanguage

-- With x = -3, (x + 1) * (x + 1) + 0 is 4.
example :
    (((Term.var 0 + 1) * (Term.var 0 + 1) + 0) : ArithmeticLanguage.Term Nat).realize
      (fun _ => (-3 : Int)) = 4 := by
  simp only [realize_add, realize_mul, realize_one, realize_zero, Term.realize_var]
  decide

-- The comparison is strict: equality gives a false guard.
example : ¬ ((default : ArithmeticLanguage.Relations 2).boundedFormula₂
    (1 : ArithmeticLanguage.Term (Nat ⊕ Fin 0)) 1).Realize (fun _ => (0 : Int)) Fin.elim0 := by
  rw [realize_lt, realize_one]
  exact lt_irrefl _

-- The formula ∃ z, z < 0 has a negative integer witness, despite having no free inputs.
example : ((default : ArithmeticLanguage.Relations 2).boundedFormula₂
    (Term.var (Sum.inr (Fin.last 0))) 0).ex.Realize (fun _ : Nat => (0 : Int)) Fin.elim0 := by
  rw [BoundedFormula.realize_ex]
  refine ⟨-1, ?_⟩
  simp only [realize_lt, realize_zero, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  decide

private def between : ArithmeticLanguage.Formula Nat :=
  let z : ArithmeticLanguage.Term (Nat ⊕ Fin 1) := .var (.inr (Fin.last 0))
  let x : ArithmeticLanguage.Term (Nat ⊕ Fin 1) := .var (.inl 0)
  let y : ArithmeticLanguage.Term (Nat ⊕ Fin 1) := .var (.inl 1)
  (((x + 1).bdEqual z) ⊓ ((default : ArithmeticLanguage.Relations 2).boundedFormula₂ z y)).ex

private def swap : Nat → ArithmeticLanguage.Term Nat :=
  fun i => .var (if i = 0 then 1 else if i = 1 then 0 else i)

-- With x = 3 and y = -2, ∃ z, x + 1 = z ∧ z < y is false. Swapping the
-- free variables makes it true with z = -1; the bound variable is not substituted.
example : ¬ BoundedFormula.Realize between (fun i => if i = 0 then (3 : Int) else -2) Fin.elim0 := by
  rw [between, BoundedFormula.realize_ex]
  rintro ⟨z, hz⟩
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_lt,
    Term.realize_var, realize_add, realize_one, Sum.elim_inl, Sum.elim_inr,
    Fin.snoc_last, ↓reduceIte, Nat.one_ne_zero] at hz
  omega

example : (between.subst swap).Realize (fun i => if i = 0 then (3 : Int) else -2) Fin.elim0 := by
  rw [BoundedFormula.realize_subst, between, BoundedFormula.realize_ex]
  refine ⟨-1, ?_⟩
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_lt,
    Term.realize_var, realize_add, realize_one, Sum.elim_inl, Sum.elim_inr,
    Fin.snoc_last, swap, ↓reduceIte, Nat.one_ne_zero]
  decide

-- In terms as well, the swap acts in one pass: x + y*y becomes y + x*x.
example : (((Term.var 0 + Term.var 1 * Term.var 1) : ArithmeticLanguage.Term Nat).subst swap).realize
    (fun i => if i = 0 then (3 : Int) else -2) = 7 := by
  simp only [Term.realize_subst, realize_add, realize_mul, Term.realize_var, swap,
    ↓reduceIte, Nat.one_ne_zero]
  decide

-- Independently verify a concrete IMP guard and the matching quantifier-free formula.
example (s) : (BExp.not (.le (.const 1) (.const 0))).eval s = true ↔
    ((default : ArithmeticLanguage.Relations 2).boundedFormula₂
      (0 : ArithmeticLanguage.Term (Nat ⊕ Fin 0)) 1).Realize (fun _ => (0 : Int)) Fin.elim0 := by
  rw [BExp.eval_not_eq_true, Bool.eq_false_iff, ne_eq, BExp.eval_le_eq_true, AExp.eval_const,
    AExp.eval_const, realize_lt, realize_zero, realize_one]
  decide

-- Strict negativity of the free variable is true at an integer store with x = -1,
-- and false at x = 0. No quantified variable supplies the negative value.
private def negativeFreeVariable : ArithmeticLanguage.Formula Nat :=
  (default : ArithmeticLanguage.Relations 2).boundedFormula₂ (Term.var (.inl 0)) 0

example : Holds negativeFreeVariable (fun i => if i = 0 then -1 else 0) := by
  rw [holds_iff_realize, Formula.Realize, negativeFreeVariable, realize_lt,
    realize_zero, Term.realize_var, Sum.elim_inl, ite_eq_left rfl]
  decide

example : ¬ Holds negativeFreeVariable (fun _ => 0) := by
  rw [holds_iff_realize, Formula.Realize, negativeFreeVariable, realize_lt,
    realize_zero, Term.realize_var, Sum.elim_inl]
  exact lt_irrefl _

-- With x = 0, no negative y has x + y = 0. Changing just x to 1 makes y = -1 a witness.
private def hasNegativeComplement : ArithmeticLanguage.Formula Nat :=
  let x : ArithmeticLanguage.Term (Nat ⊕ Fin 1) := .var (.inl 0)
  let y : ArithmeticLanguage.Term (Nat ⊕ Fin 1) := .var (.inr (Fin.last 0))
  (((default : ArithmeticLanguage.Relations 2).boundedFormula₂ y 0) ⊓ (x + y).bdEqual 0).ex

example : ¬ instCoeAssertion.coe hasNegativeComplement (fun _ => 0) := by
  rw [coe_eq_toAssertion, toAssertion_iff_holds, holds_iff_realize, Formula.Realize,
    hasNegativeComplement, BoundedFormula.realize_ex]
  rintro ⟨y, hy⟩
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_lt,
    realize_add, realize_zero, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last,
    Int.natCast_zero, zero_add] at hy
  omega

example : instCoeAssertion.coe hasNegativeComplement (Function.update (fun _ => 0) 0 1) := by
  rw [coe_eq_toAssertion, toAssertion_iff_holds, holds_iff_realize, Formula.Realize,
    hasNegativeComplement, BoundedFormula.realize_ex]
  refine ⟨-1, ?_⟩
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_lt,
    realize_add, realize_zero, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last,
    Function.update_self, Int.natCast_one]
  decide

-- A client uses the public coercion as an ordinary Hoare assertion.
example (φ : ArithmeticLanguage.Formula Nat) :
    Valid (instCoeAssertion.coe φ) .skip (instCoeAssertion.coe φ) :=
  Valid.skip (instCoeAssertion.coe φ)

end Cslib.IMP.ArithmeticAssertionsTests
