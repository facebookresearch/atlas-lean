/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.IMP.ArithmeticAssertions
import CSLibExt.Languages.IMP.SyntacticVCG
import CSLibExt.Languages.IMP.TotalSyntacticVCG

/-!
# Tests for total-correctness verification conditions

* On a command without loops, the conditions are the partial-correctness conditions
  `Cslib.IMP.SyntacticVCG.conditions` of the same command, with the variants forgotten.
* For the loop `while 0 < x do {x ≥ 0 ∧ d + 1 = 0}[x] x := x + d`, where `x` and `d` are the
  variables `0` and `1`, the auxiliary variable is `2`, and the four conditions are listed.
* Every condition of that loop holds in every integer store.
-/

namespace Cslib.IMP.SyntacticVCG

open FirstOrder FirstOrder.Language

private abbrev x : ArithmeticLanguage.Term ℕ := Term.var 0

private abbrev d : ArithmeticLanguage.Term ℕ := Term.var 1

private abbrev lt (t u : ArithmeticLanguage.Term ℕ) : ArithmeticLanguage.Formula ℕ :=
  Relations.formula₂ default t u

-- Forgetting the variants gives a properly annotated command.
private def forgetVariants : {b : Bool} → VariantCmd b → AnnotatedCmd ArithmeticLanguage ℕ b
  | _, .assign V E => .assign V E
  | _, .ite S C₁ C₂ => .ite S (forgetVariants C₁) (forgetVariants C₂)
  | _, .whileLoop S R _ C => .whileLoop S R (forgetVariants C)
  | _, .seqAssign C V E => .seqAssign (forgetVariants C) V E
  | _, .seq C₁ R C₂ => .seq (forgetVariants C₁) R (forgetVariants C₂)

-- Commands without while loops.
private def LoopFree : {b : Bool} → VariantCmd b → Prop
  | _, .assign _ _ => True
  | _, .ite _ C₁ C₂ => LoopFree C₁ ∧ LoopFree C₂
  | _, .whileLoop _ _ _ _ => False
  | _, .seqAssign C _ _ => LoopFree C
  | _, .seq C₁ _ C₂ => LoopFree C₁ ∧ LoopFree C₂

-- Without loops, the rules are those for partial correctness.
private theorem totalConditions_eq_conditions {b : Bool} (C : VariantCmd b) (hC : LoopFree C)
    (P Q : ArithmeticLanguage.Formula ℕ) :
    totalConditions P C Q = conditions P (forgetVariants C) Q := by
  induction C generalizing P Q with
  | assign V E => rw [totalConditions, forgetVariants, conditions_assign]
  | ite S C₁ C₂ ih₁ ih₂ =>
    rw [totalConditions, forgetVariants, conditions_ite, ih₁ hC.1, ih₂ hC.2]
  | whileLoop S R E C _ => exact hC.elim
  | seqAssign C V E ih => rw [totalConditions, forgetVariants, conditions_seq_assign, ih hC]
  | seq C₁ R C₂ ih₁ ih₂ => rw [totalConditions, forgetVariants, conditions_seq, ih₁ hC.1, ih₂ hC.2]

-- The same on an example.
example (P Q S : ArithmeticLanguage.Formula ℕ) (t u : ArithmeticLanguage.Term ℕ) :
    totalConditions P (.seq (.assign 0 t) S (.ite S (.assign 1 u) (.seqAssign (.assign 0 u) 1 t)))
        Q =
      conditions P (.seq (.assign 0 t) S (.ite S (.assign 1 u) (.seqAssign (.assign 0 u) 1 t)))
        Q := by
  simp only [totalConditions, conditions_seq, conditions_ite, conditions_assign,
    conditions_seq_assign]

-- The invariant `x ≥ 0 ∧ d + 1 = 0` and the loop `while 0 < x do {inv}[x] x := x + d`.
private abbrev inv : ArithmeticLanguage.Formula ℕ := (lt x 0).not ⊓ (d + 1).equal 0

private abbrev loop : VariantCmd false := .whileLoop (lt 0 x) inv x (.assign 0 (x + d))

-- The variables `0` and `1` occur, so the auxiliary variable is `2`.
private theorem loop_conditions :
    totalConditions inv loop (x.equal 0) =
      [inv.imp inv, (inv ⊓ (lt 0 x).not).imp (x.equal 0), (inv ⊓ lt 0 x).imp (lt x 0).not,
        (inv ⊓ lt 0 x ⊓ x.equal (Term.var 2)).imp
          ((inv ⊓ lt x (Term.var 2)).subst (Function.update Term.var 0 (x + d)))] := by
  rfl

-- The relation symbol is strict comparison of integers.
private theorem relMap_lt (a b : ℤ) :
    Structure.RelMap (L := ArithmeticLanguage) default ![a, b] ↔ a < b := by
  have h := ArithmeticLanguage.realize_lt (n := 0) (fun i : ℕ => if i = 0 then a else b) default
    default (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1))
  rw [BoundedFormula.realize_rel₂] at h
  simpa using h

private theorem realize_lt (t u : ArithmeticLanguage.Term ℕ) (s : ℕ → ℤ) :
    (lt t u).Realize s ↔ t.realize s < u.realize s := by
  rw [lt, Formula.realize_rel₂, relMap_lt]

private theorem realize_subst (φ : ArithmeticLanguage.Formula ℕ)
    (tf : ℕ → ArithmeticLanguage.Term ℕ) (s : ℕ → ℤ) :
    Formula.Realize (φ.subst tf) s ↔ φ.Realize fun a => (tf a).realize s :=
  BoundedFormula.realize_subst

-- Every condition of the loop holds in every integer store.
example : ∀ φ ∈ totalConditions inv loop (x.equal 0), ∀ s : ℕ → ℤ,
    ArithmeticLanguage.Holds φ s := by
  rw [loop_conditions]
  intro φ hφ s
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl <;>
    simp only [ArithmeticLanguage.holds_iff_realize, Formula.realize_imp, Formula.realize_inf,
      Formula.realize_not, Formula.realize_equal, realize_lt, realize_subst,
      ArithmeticLanguage.realize_add, ArithmeticLanguage.realize_one,
      ArithmeticLanguage.realize_zero, Term.realize_var, Function.update_apply] <;>
    simp <;> omega

end Cslib.IMP.SyntacticVCG
