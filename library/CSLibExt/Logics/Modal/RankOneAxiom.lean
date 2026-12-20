/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Notation

/-!
# Rank-one modal axioms

A modal signature is a set of modal operators, each with a nonnegative integer arity. Over a set
`S` of atoms, `Prop(S)` is the set of finite propositional formulas built from the atoms by
falsity, negation and conjunction, and `Λ(S)` is the set of formal expressions `L(s₁, …, sₙ)` for
an operator `L` of arity `n` and arguments `sᵢ` in `S`. A rank-one axiom over a set `P` of
propositional variables is an element of `Prop(Λ(Prop(P)))`: every modal argument is a
propositional formula over the variables, and the variables occur only inside modal arguments.

## Main definitions

* `Cslib.Modal.Coalgebraic.ModalSignature`: modal operators with their arities.
* `Cslib.Modal.Coalgebraic.PropFormula S`: the propositional formulas `Prop(S)` over the atoms
  `S`, with truth as an abbreviation.
* `Cslib.Modal.Coalgebraic.ModalAtom Λ S`: the formal expressions `Λ(S)`.
* `Cslib.Modal.Coalgebraic.RankOneAxiom Λ P`: the rank-one axioms `Prop(Λ(Prop(P)))`.

## Conventions

* `Prop(S)` is `PropFormula S`, with falsity, negation and conjunction as its primitives.
* `Λ(S)` is `ModalAtom Λ S`, the arguments of an operator of arity `n` indexed by `Fin n`.
* The propositional variables `P` form an arbitrary type.
-/

@[expose] public section

namespace Cslib.Modal.Coalgebraic

universe u v

-- A modal signature: a type of modal operators, each with a nonnegative integer arity.
@[nolint docBlame]
structure ModalSignature where
  /-- The modal operators. -/
  Op : Type u
  /-- The arity of each modal operator. -/
  arity : Op → ℕ

-- The finite propositional formulas over the type `S` of atoms, built by falsity, negation and
-- conjunction: the set `Prop(S)`.
@[nolint docBlame]
inductive PropFormula (S : Type v) : Type v where
  /-- The atom `s`. -/
  | atom (s : S) : PropFormula S
  /-- Falsity `⊥`. -/
  | bot : PropFormula S
  /-- The negation `¬φ`. -/
  | neg (φ : PropFormula S) : PropFormula S
  /-- The conjunction `φ ∧ ψ`. -/
  | and (φ ψ : PropFormula S) : PropFormula S

-- Truth `⊤`, an abbreviation of `¬⊥`.
@[nolint docBlame]
def PropFormula.top {S : Type v} : PropFormula S := .neg .bot

-- The formal expression `L(s₁, …, sₙ)` for a modal operator `L` of arity `n` and arguments `sᵢ`
-- in `S`; these expressions form the set `Λ(S)`.
@[nolint docBlame]
structure ModalAtom (Λ : ModalSignature.{u}) (S : Type v) where
  /-- The modal operator `L`. -/
  op : Λ.Op
  /-- The arguments `s₁, …, sₙ`, indexed by the `n = Λ.arity op` argument positions. -/
  args : Fin (Λ.arity op) → S

/-- **Rank-one modal axiom.** Let $P$ be a set of propositional variables and let $\Lambda$ be a
modal signature, a set of symbols each assigned a nonnegative integer arity. For a set $S$, let
$\operatorname{Prop}(S)$ be the set of finite formulas built from atoms in $S$ by $\bot$,
negation and conjunction, with $\top$ abbreviating $\neg\bot$, and let $\Lambda(S)$ be the set of
formal expressions $L(s_1, \ldots, s_n)$ with $L \in \Lambda$ of arity $n$ and
$s_1, \ldots, s_n \in S$. A rank-one axiom is an element of
$\operatorname{Prop}(\Lambda(\operatorname{Prop}(P)))$. So every modal argument is a
propositional formula, and propositional variables occur only inside modal arguments.

The Lean form, with an arbitrary type of propositional variables where the page fixes a countable
set $P$, is introduced here.

Source: as defined on the repository page [Rank-one modal axiom](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/Logic/modal-logic/bisimulation/coalgebraic-semantics/rank-one-modal-axiom.md),
which credits L. Schröder and D. Pattinson, *Strong completeness of coalgebraic modal logics*
(Section 1, notation preceding Definition 1.2 and Definition 1.2, p. 675) (not read; unverified). -/
def RankOneAxiom (Λ : ModalSignature.{u}) (P : Type v) : Type (max u v) :=
  PropFormula (ModalAtom Λ (PropFormula P))

end Cslib.Modal.Coalgebraic
