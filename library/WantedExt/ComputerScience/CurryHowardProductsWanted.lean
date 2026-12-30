/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LambdaCalculus.DeBruijn.StlcExtended.CurryHoward
public import Cslib.Foundations.Relation.Defs

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.StlcExtended.CurryHoward

open Cslib.Logic.PL.NaturalDeduction

universe u

variable {Base : Type u}

open Classical in
/-- **Curry–Howard for conjunction and implication.** Girard, Lafont and Taylor state the
following correspondence. For arbitrary atoms, let $A$ and every type in a finite context
$\Gamma$ be built using only products and arrows. Read these as conjunctions and implications.
Represent distinct integer parcel labels by context positions, with repeated types allowed
and bound names taken up to renaming. Assumptions become variables, conjunction introduction
and eliminations become pairing and projections, and implication introduction and elimination
become abstraction and application. A binder discharges every use of its fresh parcel, possibly
none. This gives a bijection from labelled deductions of $A$ to terms of type $A$ in the
fragment under $\Gamma$, with the used open parcels exactly the free variables.

Contracting an introduction followed by elimination at any depth corresponds in both directions
to a single $\beta$ or projection contraction, with capture-avoiding substitution and no value
restriction. Normality and existence of a finite reduction to normal form correspond.

The last two clauses are observations stated here, not attributed to the cited sections.
With labels forgotten, provability by the same rules still corresponds to inhabitation, but the
two distinct closed terms $\lambda x^A.\lambda y^A.x$ and $\lambda x^A.\lambda y^A.y$ give the
same unlabelled deduction.

Source: [J.-Y. Girard, Y. Lafont and P. Taylor, *Proofs and Types*
(Chapter 3, §§3.5–3.6)][girard1989proofs] (not read; unverified). -/
public theorem_wanted correspondence (Γ : List (Ty Base)) (A : Ty Base)
    (hΓ : ∀ C ∈ Γ, Simple C) (hA : Simple A) :
    Function.Injective (Deduction.term (Γ := Γ) (A := A)) ∧
    (∀ t : Tm Γ A, InFragment t ↔ ∃ d : Deduction Γ A, d.term = t) ∧
    (∀ d : Deduction Γ A, d.uses = free d.term ∧
      (∀ t : Tm Γ A, Contract d.term t ↔ ∃ e, Detour d e ∧ e.term = t) ∧
      (Relation.Normal Detour d ↔ Relation.Normal Contract d.term) ∧
      (Relation.Normalizable Detour d ↔ Relation.Normalizable Contract d.term)) ∧
    ((∃ d : Derivation ∅ (hypotheses Γ) (formula A), Plain d) ↔
      ∃ t : Tm Γ A, InFragment t) ∧
    (let first : Deduction [] (.arr A (.arr A A)) := .impI hA (.impI hA (.hyp (.succ .zero)))
     let second : Deduction [] (.arr A (.arr A A)) := .impI hA (.impI hA (.hyp .zero))
     first.term ≠ second.term ∧ first.erase = second.erase)

end Cslib.Languages.LambdaCalculus.StlcExtended.CurryHoward
