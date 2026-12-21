/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.ZFAxioms
import CSLibExt.Logics.FirstOrder.Completeness

/-!
# Von Neumann ordinals in the first-order language of set theory

In the language of `ZFTheory` (Mathlib's `Language.graph`, with `adj` read as membership),
`isVonNeumannOrdinal` is the formula with one free variable `x` saying that `x` is a transitive
set well-ordered by `∈`: every member of `x` is a subset of `x`; membership is irreflexive,
transitive and connected on the members of `x`; and every nonempty subset of `x` has an
`∈`-least member. It is the first-order counterpart of Mathlib's `ZFSet.IsOrdinal`, which is a
predicate on the members of Mathlib's model `ZFSet` of ZF rather than a formula. Likewise,
`FirstOrder.Language.SetMembership.MembershipStructure.IsInternalOrdinal` is a predicate on the
elements of a membership structure (a transitive set of transitive sets), not a formula.

ZF proves that no von Neumann ordinal is a member of itself. The proof goes through the
completeness theorem `provable_iff_models`: in every model, irreflexivity of membership on the
members of an ordinal `x` rules out `x ∈ x`. No axiom of ZF is used.

## Main definitions

* `Cslib.Logic.FOL.isVonNeumannOrdinal`: the formula saying that its free variable is a
  transitive set well-ordered by membership.

## Main results

* `Cslib.Logic.FOL.zfTheory_provable_ordinal_not_mem_self`: ZF proves that no von Neumann
  ordinal is a member of itself.

## References

* T. Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition,
  Definition 10.13, p. 139, and §10.6, Corollary 10.18, p. 142 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

local notation "#ₛ" i => Term.var (Sum.inr i)
local notation "xₛ" => Term.var (Sum.inl (0 : Fin 1))
local notation:50 i:51 " ∈ₒ " j:51 => Language.adj.boundedFormula₂ (#ₛ i) (#ₛ j)
local notation:50 i:51 " ∈ₓ" => Language.adj.boundedFormula₂ (#ₛ i) xₛ
local notation:50 i:51 " =ₒ " j:51 => Term.bdEqual (#ₛ i) (#ₛ j)
local notation:50 x:51 " ∈ₛ " y:51 => Structure.RelMap Language.adj ![x, y]

-- Bound variables are levels: the innermost binder consumes the highest index.
/-- **Von Neumann ordinal, as a formula of set theory.** In the first-order language of set
theory with equality and membership, `isVonNeumannOrdinal` is the formula with one free variable
`x` saying that `x` is a von Neumann ordinal, a transitive set well-ordered by `∈`:

* every member of `x` is a subset of `x`;
* no member `y` of `x` satisfies `y ∈ y`;
* for members `y`, `z`, `w` of `x`, if `y ∈ z` and `z ∈ w` then `y ∈ w`;
* for members `y`, `z` of `x`, `y ∈ z`, `y = z` or `z ∈ y`;
* every set `s` whose members all lie in `x` and which has a member has an `∈`-least member:
  some `m ∈ s` satisfies `m ∈ t` or `m = t` for every `t ∈ s`.

Source: T. Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition,
Definition 10.13, p. 139 (not read; unverified). -/
def isVonNeumannOrdinal : Language.graph.Formula (Fin 1) :=
  let transitiveSet : Language.graph.BoundedFormula (Fin 1) 0 :=
    ((0 ∈ₓ).imp (((1 ∈ₒ 0).imp (1 ∈ₓ) : Language.graph.BoundedFormula (Fin 1) 2).all)).all
  let irreflexive : Language.graph.BoundedFormula (Fin 1) 0 :=
    ((0 ∈ₓ).imp (0 ∈ₒ 0).not : Language.graph.BoundedFormula (Fin 1) 1).all
  let transitiveMem : Language.graph.BoundedFormula (Fin 1) 0 :=
    ((0 ∈ₓ).imp ((1 ∈ₓ).imp ((2 ∈ₓ).imp ((0 ∈ₒ 1).imp ((1 ∈ₒ 2).imp (0 ∈ₒ 2))))) :
      Language.graph.BoundedFormula (Fin 1) 3).all.all.all
  let connected : Language.graph.BoundedFormula (Fin 1) 0 :=
    ((0 ∈ₓ).imp ((1 ∈ₓ).imp ((0 ∈ₒ 1) ⊔ ((0 =ₒ 1) ⊔ (1 ∈ₒ 0)))) :
      Language.graph.BoundedFormula (Fin 1) 2).all.all
  let leastMembers : Language.graph.BoundedFormula (Fin 1) 0 :=
    ((((1 ∈ₒ 0).imp (1 ∈ₓ) : Language.graph.BoundedFormula (Fin 1) 2).all).imp
      (((1 ∈ₒ 0) : Language.graph.BoundedFormula (Fin 1) 2).ex.imp
        ((1 ∈ₒ 0) ⊓ ((2 ∈ₒ 0).imp ((1 ∈ₒ 2) ⊔ (1 =ₒ 2)) :
          Language.graph.BoundedFormula (Fin 1) 3).all).ex)).all
  transitiveSet ⊓ (irreflexive ⊓ (transitiveMem ⊓ (connected ⊓ leastMembers)))

variable {M : Type*} [Language.graph.Structure M]

-- The meaning of `isVonNeumannOrdinal` in a structure whose relation is read as membership.
theorem realize_isVonNeumannOrdinal (v : Fin 1 → M) :
    isVonNeumannOrdinal.Realize v ↔
      (∀ y : M, y ∈ₛ v 0 → ∀ z : M, z ∈ₛ y → z ∈ₛ v 0) ∧
      (∀ y : M, y ∈ₛ v 0 → ¬ y ∈ₛ y) ∧
      (∀ y z w : M, y ∈ₛ v 0 → z ∈ₛ v 0 → w ∈ₛ v 0 → y ∈ₛ z → z ∈ₛ w → y ∈ₛ w) ∧
      (∀ y z : M, y ∈ₛ v 0 → z ∈ₛ v 0 → y ∈ₛ z ∨ y = z ∨ z ∈ₛ y) ∧
      (∀ s : M, (∀ t : M, t ∈ₛ s → t ∈ₛ v 0) → (∃ t : M, t ∈ₛ s) →
        ∃ m : M, m ∈ₛ s ∧ ∀ t : M, t ∈ₛ s → m ∈ₛ t ∨ m = t) := by
  simp only [isVonNeumannOrdinal, Formula.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, BoundedFormula.realize_sup, BoundedFormula.realize_rel₂,
    BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  simp only [Subsingleton.elim (default : Fin 0 → M) ![], Matrix.Fin.snoc_vecEmpty,
    Matrix.Fin.snoc_vecCons, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

/-- **In ZF, no von Neumann ordinal is a member of itself.** In the first-order language of set
theory with equality and membership, Zermelo–Fraenkel set theory proves the sentence: for every
von Neumann ordinal `α`, `α ∉ α`. The sentence is the universal closure of the formula
`isVonNeumannOrdinal → ¬ x ∈ x` in the free variable `x`, and provability is natural deduction
from the sentences of `ZFTheory`. The statement is about derivability in ZF, not about the
members of a model such as `ZFSet`.

Source: T. Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition,
§10.6, Corollary 10.18, p. 142 (not read; unverified). -/
theorem zfTheory_provable_ordinal_not_mem_self :
    Provable (α := ℕ) (Formula.relabel Empty.elim '' ZFTheory)
      (Formula.relabel Empty.elim
        (BoundedFormula.relabel (Sum.inr : Fin 1 → Empty ⊕ Fin 1)
          (isVonNeumannOrdinal.imp
            (Language.adj.formula₂ (Term.var 0) (Term.var 0)).not)).alls) := by
  refine provable_iff_models.mpr fun N v xs ↦ ?_
  rw [Subsingleton.elim xs default]
  change Formula.Realize _ v
  rw [Formula.realize_relabel, Subsingleton.elim (v ∘ Empty.elim) default]
  simp only [Formula.Realize]
  intro w
  rw [Formula.realize_relabel_sumInr, Formula.realize_imp, Formula.realize_not,
    Formula.realize_rel₂]
  intro hw hww
  exact ((realize_isVonNeumannOrdinal _).mp hw).2.1 _ hww hww

end Cslib.Logic.FOL

end
