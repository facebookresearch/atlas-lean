/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card

@[expose] public section

namespace MathlibExt.Complexity.BooleanFormula

open Finset
open scoped BigOperators

private def input (w s : ℕ) (p : Fin s → Fin w) (i : Fin s × Fin w) := decide (i.2 ≠ p i.1)

/-- **Clause complexity of tribes.** Split the Boolean variables into $s$ blocks of $w$
variables and accept when at least one block consists entirely of ones. Exactly $w^s$ clauses
are necessary and sufficient in conjunctive normal form, allowing either literal polarity.
Here a clause is specified by a set of signed positions and holds when any one of them holds.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 4.14, p. 109, asks for the lower bound $w^s$ on CNF size for the
tribes function of §4.2, p. 96. The lower-bound proof and a matching construction establishing
exact size are given here. -/
theorem tribes_minimum_clause_count (w s : ℕ) :
    let computes := fun (C : Finset (Finset ((Fin s × Fin w) × Bool))) =>
      ∀ x : (Fin s × Fin w) → Bool, (∀ c ∈ C, ∃ l ∈ c, x l.1 = l.2) ↔ ∃ j, ∀ i, x (j,i) = true
    let bound := w^s
    (∀ C, computes C → bound ≤ C.card) ∧ ∃ C, computes C ∧ C.card = bound := by
  classical
  intro computes bound
  have lower C (h : computes C) : bound ≤ C.card := by
    have fail (p : Fin s → Fin w) : ∃ c : C, ∀ l ∈ c.val, input w s p l.1 ≠ l.2 := by
      by_contra! no
      have acc := (h (input w s p)).1 (fun c hc => no ⟨c,hc⟩)
      obtain ⟨j,hj⟩ := acc; simpa [input] using hj (p j)
    choose cls hc using fail
    have inj : Function.Injective cls := by
      intro p q same; funext j; by_contra notsame
      let x (i : Fin s × Fin w) := if i.1 = j then true else input w s p i
      have acc := (h x).2 ⟨j, fun _ => by simp [x]⟩
      obtain ⟨⟨⟨b,i⟩,v⟩,hl,hx⟩ := acc _ (cls p).2
      have left := hc p ((b,i),v) hl
      have right := hc q ((b,i),v) (same ▸ hl)
      by_cases bj : b = j
      · subst b; have val : v = true := by simpa [x] using hx.symm
        subst v
        have lhs : i = p j := by simpa [input] using left
        have rhs : i = q j := by simpa [input] using right
        exact notsame (lhs.symm.trans rhs)
      · exact left (by simpa [x,bj] using hx)
    simpa [bound,Fintype.card_fun] using Fintype.card_le_of_injective cls inj
  refine ⟨lower,?_⟩
  let clause (p : Fin s → Fin w) := univ.image fun j => ((j,p j),true)
  let C := univ.image clause
  have hit (x : (Fin s × Fin w) → Bool) (p : Fin s → Fin w) :
      (∃ l ∈ clause p, x l.1 = l.2) ↔ ∃ j, x (j,p j) = true := by simp [clause]
  have ok : computes C := by
    intro x; constructor
    · intro all; by_contra! bad; choose q hq using bad
      obtain ⟨j,hj⟩ := (hit x q).mp (all _ (mem_image_of_mem _ (mem_univ q)))
      simp_all
    · rintro ⟨j,hj⟩ c hc; obtain ⟨p,_,rfl⟩ := mem_image.mp hc; exact (hit x p).mpr ⟨j,hj _⟩
  exact ⟨C,ok,le_antisymm (by
    simpa [C,bound,Fintype.card_fun] using card_image_le (f := clause) (s := univ))
    (lower C ok)⟩

end MathlibExt.Complexity.BooleanFormula
