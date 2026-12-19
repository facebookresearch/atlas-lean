/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Propositional.SecondOrderIntuitionistic

/-! # Regression tests for second-order intuitionistic natural deduction -/

open Cslib.Logic.QuantifiedPL
open scoped Cslib.Logic

-- Each disjunct gives the same conclusion, using different introductions in the two branches.
example (A B : Formula 1) : Derives {A ∨ B} (B ∨ A) := by
  exact .orE (.ax (Finset.mem_singleton_self _))
    (.orIR (.ax (Finset.mem_insert_self _ _)))
    (.orIL (.ax (Finset.mem_insert_self _ _)))

-- The assumption of falsum yields an arbitrary atom and hence the displayed conjunction.
example : Derives ∅ ((⊥ : Formula 1) → (Formula.var 0 ∧ ⊥)) := by
  apply Derives.impI
  have h : Derives (insert (⊥ : Formula 1) ∅) ⊥ := .ax (Finset.mem_insert_self _ _)
  exact .andI (.falsumE h) h

-- Replacing `p` by free `x` in `∀q. ∃r. ((p → r) ∧ (x ∨ q)) ∨ ⊥` must not capture `x`.
-- Under both binders, `r` and `q` still have indices zero and one, and `x` has index two.
example :
    let x : Fin 1 := 0
    let q : Fin 4 := (0 : Fin 3).succ
    let p : Fin 4 := (0 : Fin 2).succ.succ
    let old : Fin 4 := x.succ.succ.succ
    let body : Formula 2 := .all (.ex
      (((Formula.var p → Formula.var 0) ∧ (Formula.var old ∨ Formula.var q)) ∨ ⊥))
    body.instantiate (.var x) = .all (.ex
      (((Formula.var x.succ.succ → Formula.var 0) ∧
        (Formula.var x.succ.succ ∨ Formula.var (0 : Fin 2).succ)) ∨ ⊥)) := by
  simp only [Formula.instantiate_eq_subst, Formula.subst_all, Formula.subst_ex,
    Formula.subst_and, Formula.subst_or, Formula.subst_imp, Formula.subst_falsum,
    Formula.subst_var, Formula.liftSub_zero, Formula.liftSub_succ, Fin.cases_zero,
    Fin.cases_succ, Formula.rename_var]

private abbrev x : Formula 2 := .var 0
private abbrev y : Formula 2 := .var 1
private abbrev xUp : Formula 3 := .var (0 : Fin 2).succ
private abbrev yUp : Formula 3 := .var (1 : Fin 2).succ

private theorem rename_xy : (x → y).rename Fin.succ = (xUp → yUp) := by
  simp only [Formula.rename_imp, Formula.rename_var]

-- Universal introduction retains a compound hypothesis and shifts both its free variables.
example : Derives {x → y} (.all (xUp → yUp)) := by
  apply Derives.allI
  apply Derives.ax
  rw [← rename_xy]
  exact Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)

private abbrev idBody : Formula 1 := Formula.var 0 → Formula.var 0
private abbrev polyId : Formula 0 := .all idBody

-- In `∀q. p → q`, replace `p` by the closed quantified identity, leaving `q` bound.
example :
    (Formula.all (Formula.var (0 : Fin 1).succ → Formula.var 0)).instantiate polyId =
      .all (.all (Formula.var 0 → Formula.var 0) → Formula.var 0) := by
  simp only [Formula.instantiate_eq_subst, Formula.subst_all, Formula.subst_imp,
    Formula.subst_var, Formula.liftSub_zero, Formula.liftSub_succ, Fin.cases_zero,
    Formula.rename_all, Formula.rename_imp, Formula.rename_var,
    Cslib.Languages.LambdaCalculus.SystemF.liftRen_zero]

private theorem derives_poly_id : Derives ∅ polyId := by
  apply Derives.allI
  rw [Finset.image_empty]
  exact .impI (.ax (Finset.mem_insert_self _ _))

-- The quantified proposition can instantiate itself; the result is the implication `I → I`.
example : Derives ∅ (polyId → polyId) := by
  simpa only [Formula.instantiate_eq_subst, Formula.subst_imp, Formula.subst_var, Fin.cases_zero]
    using Derives.allE polyId derives_poly_id

-- The same quantified formula can be a witness; its instance is proved directly by assumption.
example : Derives ∅ (.ex idBody) := by
  apply Derives.exI polyId
  simp only [Formula.instantiate_eq_subst, Formula.subst_imp, Formula.subst_var, Fin.cases_zero]
  exact .impI (.ax (Finset.mem_insert_self _ _))

private abbrev packageBody : Formula 3 := (Formula.var 0 → xUp) ∧ Formula.var 0

-- Client: opening `∃p. (p → x) ∧ p` gives `x`; only the inherited `x → y` gives `y`.
example : Derives {.ex packageBody, x → y} y := by
  apply Derives.exE (.ax (Finset.mem_insert_self _ _))
  rw [Formula.rename_var]
  apply Derives.impE (A := xUp)
  · apply Derives.ax
    rw [← rename_xy]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  · apply Derives.impE (A := Formula.var 0)
    · exact Derives.andEL (B := Formula.var 0) (.ax (Finset.mem_insert_self _ _))
    · exact Derives.andER (A := Formula.var 0 → xUp) (.ax (Finset.mem_insert_self _ _))
