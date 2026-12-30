/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LogicProgramming.LeastHerbrandModel
public import CSLibExt.Languages.LogicProgramming.NormalProgram.SetSemantics
public import CSLibExt.Logics.Propositional.NaturalDeduction.Semantics

/-!
# Propositional Horn form of a ground definite program

The list in `DefiniteClause` determines the written formula. The projection to
`GroundRule` forgets the order and multiplicity of the premises but preserves
satisfaction.
-/

@[expose] public section

namespace Cslib.LogicProgramming

open Logic.LegacyPL (Proposition)

variable {α : Type*}

/-- The Horn formula of a ground definite clause. A fact gives the head atom.
For a nonempty body, start with its first letter, conjoin the remaining letters
on the right in order, and take the implication to the head.

Source: V. Lifschitz, "Twelve Definitions of a Stable Model", Proceedings of ICLP 2008, LNCS
5366, pp. 37–51, Section 1, equation (1), and Section 4, equation (8), restricted to rules
without negative body literals.
<https://www.cs.utexas.edu/~vl/papers/12defs.pdf> (not read; unverified) -/
def DefiniteClause.hornFormula (r : DefiniteClause α) : Proposition α :=
  match r.body with
  | [] => .atom r.head
  | b :: bs => .imp (bs.foldl (fun p a => .and p (.atom a)) (.atom b)) (.atom r.head)

private theorem eval_foldl_and (v : α → Bool) (bs : List α) (p : Proposition α) :
    (bs.foldl (fun q a => .and q (.atom a)) p).evalBool v = true ↔
      p.evalBool v = true ∧ ∀ a ∈ bs, v a = true := by
  induction bs generalizing p with
  | nil => simp
  | cons b bs ih => simp [ih, Proposition.evalBool, and_assoc]

/-- The Horn formula is true under a valuation exactly when truth of all
listed body atoms implies truth of the head. -/
theorem DefiniteClause.evalBool_hornFormula_iff (r : DefiniteClause α) (v : α → Bool) :
    r.hornFormula.evalBool v = true ↔ ((∀ a ∈ r.body, v a = true) → v r.head = true) := by
  rcases r with ⟨h, _ | ⟨b, bs⟩⟩
  · simp [hornFormula]
  · have impl (p q : Bool) : (!p || q) = true ↔ (p = true → q = true) := by
      cases p <;> simp
    simp only [hornFormula, Proposition.evalBool, impl, eval_foldl_and, List.forall_mem_cons]

/-- Forget the order and repetitions in the positive body, with no negative atoms. -/
def DefiniteClause.toGroundRule [DecidableEq α] (r : DefiniteClause α) : GroundRule α :=
  .ofLists r.head r.body []

/-- The corresponding ground rule is satisfied exactly when membership of
every listed body atom in the interpretation implies membership of the head. -/
theorem DefiniteClause.satisfies_toGroundRule_iff [DecidableEq α] (r : DefiniteClause α)
    (I : Set α) : r.toGroundRule.Satisfies I ↔ ((∀ a ∈ r.body, a ∈ I) → r.head ∈ I) := by
  simp [GroundRule.Satisfies, GroundRule.BodyHolds, toGroundRule, GroundRule.ofLists]

/-- A finite set of ground definite clauses over a finite alphabet of atoms.
Each body is an ordered list of positive atoms, possibly empty and with
repetitions allowed. The finite set of rules makes sense for any alphabet.
We retain the finiteness assumption on the alphabet because the page requires it.

Source: V. Lifschitz, "Twelve Definitions of a Stable Model", Proceedings of ICLP 2008, LNCS
5366, pp. 37–51, Section 1, equation (1), and Section 4, equation (8), restricted to rules
without negative body literals.
<https://www.cs.utexas.edu/~vl/papers/12defs.pdf> (not read; unverified) -/
abbrev GroundDefiniteProgram (α : Type*) [_atoms : Finite α] := Finset (DefiniteClause α)

namespace GroundDefiniteProgram

variable [Finite α]

/-- The propositional Horn form is the set of the clauses' Horn formulas,
formed directly from their ordered bodies. Each atom of the finite alphabet
serves as its own propositional letter.

Source: V. Lifschitz, "Twelve Definitions of a Stable Model", Proceedings of ICLP 2008, LNCS
5366, pp. 37–51, Section 1, equation (1), and Section 4, equation (8), restricted to rules
without negative body literals.
<https://www.cs.utexas.edu/~vl/papers/12defs.pdf> (not read; unverified) -/
def hornForm (P : GroundDefiniteProgram α) : Set (Proposition α) :=
  DefiniteClause.hornFormula '' (P : Set (DefiniteClause α))

/-- A valuation makes every formula in the Horn form true exactly when the
set of atoms it makes true is a Herbrand model of the given clauses. -/
theorem forall_hornForm_iff_isModel (P : GroundDefiniteProgram α) (v : α → Bool) :
    (∀ φ ∈ P.hornForm, φ.evalBool v = true) ↔
      IsModel (P : Set (DefiniteClause α)) {a | v a = true} := by
  simp only [hornForm, Set.forall_mem_image, DefiniteClause.evalBool_hornFormula_iff,
    IsModel, Set.mem_ofPred_eq]

variable [DecidableEq α]

/-- The underlying finite normal program obtained by forgetting body order
and multiplicity in each rule. -/
def toNormalProgram (P : GroundDefiniteProgram α) : NormalProgram α :=
  P.image DefiniteClause.toGroundRule

/-- The underlying normal program has no negated body atoms, by
`GroundRule.isDefinite_ofLists_iff` applied to each clause. -/
theorem isDefinite_toNormalProgram (P : GroundDefiniteProgram α) :
    P.toNormalProgram.IsDefinite := by
  simp [NormalProgram.IsDefinite, toNormalProgram, DefiniteClause.toGroundRule,
    GroundRule.isDefinite_ofLists_iff]

/-- Forgetting order and repetition preserves and reflects modelhood for
every interpretation of the atoms. -/
theorem isModel_toNormalProgram_iff (P : GroundDefiniteProgram α) (I : Set α) :
    P.toNormalProgram.IsModel I ↔ IsModel (P : Set (DefiniteClause α)) I := by
  simp only [NormalProgram.IsModel, toNormalProgram, Finset.forall_mem_image,
    DefiniteClause.satisfies_toGroundRule_iff, IsModel, Finset.mem_coe]

end GroundDefiniteProgram

end Cslib.LogicProgramming
