/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Budgeted rerouting of bipartite ports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, bipartite vertex expansion and numbered neighbors, pp. 81–82. Vadhan measures expansion by
the size of a neighborhood. The port-edit budget criterion and pooled-budget counterexample are
proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PortEditExpansionBudgets
open Finset

/-- **Ports which must be changed to fit a given right-vertex set.** Multiple
ports of one vertex may point to the same neighbor; each occurrence outside the proposed
target set costs one edit, independent of how many other ports reach that destination.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, bipartite vertex expansion and numbered neighbors, pp. 81–82. Vadhan numbers outgoing
neighbors, allowing parallel edges. The port repair charge is defined here. -/
def escape {D R : Type*} [Fintype D] [DecidableEq R] (p : D → R) (T : Finset R) :=
  (univ.filter (fun a ↦ p a ∉ T)).card

/-- **For each fixed nonempty target, a single repair realizes all row minima and the pooled
minimum at once.**
On a fixed finite set of left vertices with finitely many ports each, prescribe row budgets,
a pooled edit budget and a cap on the size of a nonempty right target. Some rerouting into
such a target meets all budgets iff the outside-port counts of some eligible target meet
them before the edit. This concerns labeled port changes, not changes to distinct edges.
The two-row example can meet the pooled bound although no target satisfies the row budgets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, bipartite vertex expansion and numbered neighbors, pp. 81–82. Vadhan tests expansion of
left sets by neighborhood size. The joint port-budget criterion and local obstruction are proved
here. -/
theorem compress {L D R : Type*} [Fintype D] [DecidableEq R] (S : Finset L) (p : L → D → R)
    (budget : L → ℕ) (b k : ℕ) :
    let cost := fun (q : L → D → R) i ↦ (univ.filter (fun a ↦ p i a≠q i a)).card
    ((∃ (T : Finset R) (q : L → D → R),T.Nonempty ∧ T.card ≤ k ∧
      (∀ i ∈ S,∀ a,q i a∈T) ∧ (∀ i ∈ S,cost q i ≤ budget i) ∧ (∑ i ∈ S,cost q i) ≤ b) ↔
      ∃ T : Finset R,T.Nonempty ∧ T.card ≤ k ∧ (∀ i ∈ S,escape (p i) T ≤ budget i) ∧
        (∑ i ∈ S,escape (p i) T) ≤ b) ∧
      (let f := fun (i : Bool) (_ : Unit) ↦ i
       (∃ T : Finset Bool,T.Nonempty ∧ T.card ≤ 1 ∧ (∑ i,escape (f i) T) ≤ 1) ∧
       ¬∃ T : Finset Bool,T.Nonempty ∧ T.card ≤ 1 ∧ (∀ i,escape (f i) T ≤ 0)) := by
  classical
  intro cost; constructor
  · constructor
    · rintro ⟨T,q,non,cap,inside,localCap,total⟩
      have lower i (hi : i∈S) : escape (p i) T ≤ cost q i := by
        apply card_le_card; intro a ha; simp only [mem_filter,mem_univ,true_and] at ha ⊢
        intro eq; exact ha (eq ▸ inside i hi a)
      exact ⟨T,non,cap,fun i hi ↦ (lower i hi).trans (localCap i hi),
        (sum_le_sum lower).trans total⟩
    · rintro ⟨T,⟨t,ht⟩,cap,row,total⟩
      let q := fun i a ↦ if i∈S ∧ p i a∉T then t else p i a
      have count i (hi : i∈S) : cost q i=escape (p i) T := by
        apply congrArg card; ext a; by_cases hit : p i a∈T
        · simp [q,hi,hit]
        · have ne : p i a≠t := fun eq ↦ hit (eq ▸ ht); simp [q,hi,hit,ne]
      refine ⟨T,q,⟨t,ht⟩,cap,?_,fun i hi ↦ (count i hi).le.trans (row i hi),?_⟩
      · intro i hi a; by_cases h : p i a∈T <;> simp [q,hi,h,ht]
      · rwa [sum_congr rfl count]
  · decide

end MathlibExt.Combinatorics.PortEditExpansionBudgets
