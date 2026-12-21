/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LogicProgramming.NormalProgram.Basic

/-!
# Splitting sets of finite ground normal programs

A set `U` of atoms splits a finite ground normal program when every rule whose head lies in `U`
has all its positive and negated body atoms in `U`.
-/

@[expose] public section

namespace Cslib.LogicProgramming.NormalProgram

/-- A splitting-set predicate together with its defining equivalence: a set `U` of atoms splits a
finite ground normal program `P` exactly when every rule `r ∈ P` with `r.head ∈ U` has all its
positive body atoms `r.pos` and all its negated body atoms `r.neg` in `U`. -/
structure SplittingSetSpec (α : Type*) where
  /-- Whether a set of atoms splits a finite ground normal program. -/
  isSplittingSet : NormalProgram α → Set α → Prop
  /-- `isSplittingSet P U` holds exactly when every rule `r ∈ P` with `r.head ∈ U` has every atom of
  `r.pos` and every atom of `r.neg` in `U`. -/
  isSplittingSet_iff : ∀ (P : NormalProgram α) (U : Set α),
    isSplittingSet P U ↔
      ∀ (r : GroundRule α), r ∈ P → r.head ∈ U →
        (∀ a ∈ r.pos, a ∈ U) ∧ (∀ a ∈ r.neg, a ∈ U)

/-- **Splitting sets of a finite ground normal program.** For a program `P` over atoms `α`,
a set `U : Set α` splits `P` exactly when every rule of `P` whose head belongs to `U` has
all its positive and negated body atoms in `U`. Finiteness of the program is supplied by
`NormalProgram α`; the set `U` is arbitrary. The predicate and this equivalence are
recorded together in `SplittingSetSpec`.

Sources: V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.),
*Principles of Knowledge Representation*, CSLI Publications, 1996, pp. 69–127, §3.4,
https://www.cs.utexas.edu/~vl/papers/flp.ps; V. Lifschitz and H. Turner,
"Splitting a logic program", *Proceedings of ICLP 1994*, MIT Press, 1994, §3,
https://www.cs.utexas.edu/~ai-lab/pubs/splitting.pdf. -/
def splittingSet (α : Type*) : SplittingSetSpec α where
  isSplittingSet P U :=
    ∀ (r : GroundRule α), r ∈ P → r.head ∈ U →
      (∀ a ∈ r.pos, a ∈ U) ∧ (∀ a ∈ r.neg, a ∈ U)
  isSplittingSet_iff _ _ := Iff.rfl

variable {α : Type*}

open scoped Classical in
/-- **Residual top program.** For a splitting set `U` of a finite ground normal program `P`
and a bottom interpretation `X ⊆ U`, keep exactly the rules with head outside `U` whose
positive body atoms in `U` belong to `X` and whose negated body atoms in `U` do not. Erase
both kinds of body atoms in `U` from each retained rule, leaving its head unchanged.
The construction itself works for arbitrary sets `U` and `X`.

Source: [V. Lifschitz, *Foundations of logic programming*
(§3.4) (not read; unverified)][lifschitz1996foundations];
[V. Lifschitz and H. Turner, *Splitting a logic program*
(§3) (not read; unverified)][lifschitz1994splitting]. -/
noncomputable def residualTop (P : NormalProgram α) (U X : Set α) : NormalProgram α :=
  (P.filter fun r => r.head ∉ U ∧ (∀ a ∈ r.pos, a ∈ U → a ∈ X) ∧
    (∀ a ∈ r.neg, a ∈ U → a ∉ X)).image fun r =>
      { r with pos := r.pos.filter (· ∉ U), neg := r.neg.filter (· ∉ U) }

variable {P : NormalProgram α} {U X : Set α}

open scoped Classical in
/-- A residual rule comes from exactly the following construction: take a rule of `P` with
head outside `U` whose body tests in `U` pass at `X`, and remove the atoms in `U` from
both bodies. Several rules may yield the same residual rule. -/
theorem mem_residualTop {s : GroundRule α} :
    s ∈ P.residualTop U X ↔ ∃ r ∈ P, r.head ∉ U ∧
      (∀ a ∈ r.pos, a ∈ U → a ∈ X) ∧ (∀ a ∈ r.neg, a ∈ U → a ∉ X) ∧
      { r with pos := r.pos.filter (· ∉ U), neg := r.neg.filter (· ∉ U) } = s := by
  simp only [residualTop, Finset.mem_image, Finset.mem_filter, and_assoc]

/-- For a splitting set `U` of `P` and a bottom interpretation `X ⊆ U`, no rule of the
residual top has its head or any positive or negated body atom in `U`. This follows directly
from `mem_residualTop` for arbitrary `U` and `X`: the splitting and subset hypotheses specify
the intended setting but are not needed for this syntactic property. -/
theorem residualTop_avoids (_hU : (splittingSet α).isSplittingSet P U) (_hX : X ⊆ U) :
    ∀ r ∈ P.residualTop U X, r.head ∉ U ∧ (∀ a ∈ r.pos, a ∉ U) ∧ (∀ a ∈ r.neg, a ∉ U) := by
  classical
  intro r hr
  obtain ⟨s, _, hhead, _, _, rfl⟩ := mem_residualTop.mp hr
  exact ⟨hhead, fun _ ha => (Finset.mem_filter.mp ha).2, fun _ ha => (Finset.mem_filter.mp ha).2⟩

end Cslib.LogicProgramming.NormalProgram
