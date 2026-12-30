/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.IMP.SyntacticVCG
public import Mathlib.ModelTheory.Complexity

/-!
# Executions of while programs over a first-order structure

The unannotated commands of `SyntacticVCG` act on stores in any structure. Only finite
derivations give final stores. The while fragment omits Cook's blocks and procedures.
Guards may be arbitrary formulas, with a separate predicate for quantifier-free programs.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.IMP.SyntacticVCG

open FirstOrder FirstOrder.Language

variable {L : Language} {Var M : Type*} [DecidableEq Var] [L.Structure M]

/-- **Executions of while programs over a first-order structure.** For an `L`-structure
`M`, a store assigns an element of `M` to each variable. The execution relation is the
least relation with the following rules. Assignment updates the target with the term's
value in the initial store. Sequence passes the first command's result to the second.
A conditional executes the branch selected by the guard's truth in the initial store.
A false loop guard returns the current store. A true guard runs the body and then the
same loop from the resulting store. Variable equality for updates may be chosen classically.

This is the while fragment, with arbitrary first-order guards and terminating computations
expressed as a relation between stores.

Source: [S. A. Cook, *Soundness and completeness of an axiom system for program
verification* (Section 2 (numerical expressions are terms, Boolean expressions are
quantifier-free formulas), Section 3 (states, and the clauses of the computation function
for assignments, compound, conditional and while statements, with the last state of a
finite computation as its output) and Section 4 (the free set of a
statement))][cook1978soundness] (not read; unverified) -/
inductive BigStep : Cmd L Var → (Var → M) → (Var → M) → Prop where
  | assign (s : Var → M) (x : Var) (e : L.Term Var) :
      BigStep (.assign x e) s (Function.update s x (e.realize s))
  | seq {a b s u t} (first : BigStep a s u) (second : BigStep b u t) :
      BigStep (.seq a b) s t
  | iteTrue {g a b s t} (guard : Formula.Realize g s) (branch : BigStep a s t) :
      BigStep (.ite g a b) s t
  | iteFalse {g a b s t} (guard : ¬ Formula.Realize g s) (branch : BigStep b s t) :
      BigStep (.ite g a b) s t
  | whileFalse {g b s} (guard : ¬ Formula.Realize g s) :
      BigStep (.whileLoop g b) s s
  | whileTrue {g b s u t} (guard : Formula.Realize g s) (body : BigStep b s u)
      (loop : BigStep (.whileLoop g b) u t) : BigStep (.whileLoop g b) s t

/-- A command diverges from a store if it has no terminating execution from that store.

Source: [S. A. Cook, *Soundness and completeness of an axiom system for program
verification* (Section 2 (numerical expressions are terms, Boolean expressions are
quantifier-free formulas), Section 3 (states, and the clauses of the computation function
for assignments, compound, conditional and while statements, with the last state of a
finite computation as its output) and Section 4 (the free set of a
statement))][cook1978soundness] (not read; unverified) -/
def Cmd.Diverges (c : Cmd L Var) (s : Var → M) : Prop :=
  ¬ ∃ t, BigStep c s t

/-- The variables occurring in a command are the assignment targets, the variables of
assigned terms, and the free variables of guards, including those in either branch.

Source: [S. A. Cook, *Soundness and completeness of an axiom system for program
verification* (Section 2 (numerical expressions are terms, Boolean expressions are
quantifier-free formulas), Section 3 (states, and the clauses of the computation function
for assignments, compound, conditional and while statements, with the last state of a
finite computation as its output) and Section 4 (the free set of a
statement))][cook1978soundness] (not read; unverified) -/
def Cmd.vars : Cmd L Var → Finset Var
  | .assign x e => insert x e.varFinset
  | .seq a b => a.vars ∪ b.vars
  | .ite g a b => g.freeVarFinset ∪ (a.vars ∪ b.vars)
  | .whileLoop g b => g.freeVarFinset ∪ b.vars

/-- A command is quantifier-free if all its guards are quantifier-free formulas.

Source: [S. A. Cook, *Soundness and completeness of an axiom system for program
verification* (Section 2 (numerical expressions are terms, Boolean expressions are
quantifier-free formulas), Section 3 (states, and the clauses of the computation function
for assignments, compound, conditional and while statements, with the last state of a
finite computation as its output) and Section 4 (the free set of a
statement))][cook1978soundness] (not read; unverified) -/
def Cmd.IsQF : Cmd L Var → Prop
  | .assign .. => True
  | .seq a b => a.IsQF ∧ b.IsQF
  | .ite g a b => g.IsQF ∧ a.IsQF ∧ b.IsQF
  | .whileLoop g b => g.IsQF ∧ b.IsQF

/-- An assignment has exactly the final store given by updating its target with the
term's realization in the initial store. -/
theorem BigStep.assign_iff {x : Var} {e : L.Term Var} {s t : Var → M} :
    BigStep (.assign x e) s t ↔ t = Function.update s x (e.realize s) := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .assign s x e

/-- A terminating execution preserves the value of any variable absent from the command. -/
theorem BigStep.eq_of_notMem_vars {c : Cmd L Var} {s t : Var → M} (h : BigStep c s t)
    {x : Var} (hx : x ∉ c.vars) : t x = s x := by
  induction h with
  | assign =>
    simp only [Cmd.vars, Finset.mem_insert, not_or] at hx
    exact Function.update_of_ne hx.1 _ _
  | seq _ _ ih₁ ih₂ =>
    simp only [Cmd.vars, Finset.mem_union, not_or] at hx
    exact (ih₂ hx.2).trans (ih₁ hx.1)
  | iteTrue _ _ ih =>
    simp only [Cmd.vars, Finset.mem_union, not_or] at hx
    exact ih hx.2.1
  | iteFalse _ _ ih =>
    simp only [Cmd.vars, Finset.mem_union, not_or] at hx
    exact ih hx.2.2
  | whileFalse => rfl
  | whileTrue _ _ _ body loop =>
    exact (loop hx).trans (body fun h ↦ hx (Finset.mem_union_right _ h))

end Cslib.IMP.SyntacticVCG
