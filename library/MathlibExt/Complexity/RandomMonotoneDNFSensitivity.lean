/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

private def offSet (n w s : ℕ) (A : Finset (Fin n)) :=
  Fintype.piFinset (fun _ : Fin s => (Fintype.piFinset (fun _ : Fin w => A))ᶜ)
private lemma count_off (n w s : ℕ) (A : Finset (Fin n)) :
    (offSet n w s A).card = (n^w-A.card^w)^s := by simp [offSet,card_compl]
private lemma off_anti (n w s : ℕ) {A B : Finset (Fin n)} (h : A ⊆ B) :
    offSet n w s B ⊆ offSet n w s A := by
  intro x hx; apply Fintype.mem_piFinset.mpr; intro j
  have out := mem_compl.mp (Fintype.mem_piFinset.mp hx j)
  exact mem_compl.mpr (fun yes => out (Fintype.mem_piFinset.mpr
    fun i => h (Fintype.mem_piFinset.mp yes i)))

/-- **Sensitivity of random monotone DNFs at a fixed input.**
Form $s$ monotone terms by choosing $w$ indices per term independently with replacement
from $n$ variables, then take their disjunction. Write $A$ for the true input positions,
$a=|A|$, and $H(b)=(n^w-b^w)^s$. There are $H(a)$ ordered formula draws returning false.
Over all draws, the sum of the numbers of pivotal coordinates is
$(n-a)(H(a)-H(a+1))+a(H(a-1)-H(a))$. A coordinate is pivotal if toggling it changes the
output. Each natural subtraction means $\max\{u-v,0\}$ for its operands $u,v$; a missing
neighboring layer contributes zero. The formula also counts empty terms and empty DNFs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 4.18(a–d), pp. 109–110, defines random monotone terms sampled with
replacement and asks questions in a specified asymptotic width and size regime. The
fixed-input counts and first-moment identities for the parameters stated here are proved here. -/
theorem random_monotone_dnf_sensitivity (n w s : ℕ) (A : Finset (Fin n)) :
    let eval := fun (x : Fin s → Fin w → Fin n) (U : Finset (Fin n)) =>
      decide (∃ j, ∀ i, x j i ∈ U)
    let H := fun b : ℕ => (n^w-b^w)^s
    let flip := fun j => if j ∈ A then A.erase j else insert j A
    (univ.filter fun x => eval x A = false).card = H A.card ∧
      (∑ x, (univ.filter fun j => eval x (flip j) ≠ eval x A).card) =
        (n-A.card)*(H A.card-H (A.card+1)) + A.card*(H (A.card-1)-H A.card) := by
  classical
  intro eval H flip
  have off U x : x ∈ offSet n w s U ↔ eval x U=false := by
    simp [offSet,Fintype.mem_piFinset,eval]
  have eq U : (univ.filter fun x => eval x U=false) = offSet n w s U := by ext; simp [off]
  refine ⟨by rw [eq,count_off],?_⟩
  have changes {U V : Finset (Fin n)} (sub : U ⊆ V) :
      (univ.filter fun x => eval x U ≠ eval x V).card = H U.card - H V.card := by
    have incl := off_anti n w s sub
    have diff : (univ.filter fun x => eval x U ≠ eval x V) = offSet n w s U \ offSet n w s V := by
      ext x; simp only [mem_filter,mem_univ,true_and,mem_sdiff,off]
      have mono : eval x V=false → eval x U=false :=
        (off U x).mp ∘ (fun hx => incl hx) ∘ (off V x).mpr
      cases a : eval x U <;> cases b : eval x V <;> simp_all
    rw [diff,card_sdiff_of_subset incl,count_off,count_off]
  have one j : (univ.filter fun x => eval x (flip j) ≠ eval x A).card =
      if j ∈ A then H (A.card-1)-H A.card else H A.card-H (A.card+1) := by
    by_cases yes : j ∈ A
    · simp [flip,yes,changes (erase_subset j A),card_erase_of_mem yes]
    · simp only [flip,ite_eq_right yes]; simp_rw [ne_comm (a := eval _ (insert j A))]
      rw [changes (subset_insert j A),card_insert_of_notMem yes]
  have exchange (f : (Fin s → Fin w → Fin n) → Fin n → Prop) [∀ x j, Decidable (f x j)] :
      (∑ x, (univ.filter (f x)).card) = ∑ j, (univ.filter (fun x => f x j)).card := by
    calc _ = ∑ x, ∑ j, if f x j then 1 else (0:ℕ) := by simp [sum_boole]
         _ = ∑ j, ∑ x, if f x j then 1 else (0:ℕ) := sum_comm
         _ = _ := by simp [sum_boole]
  rw [exchange (fun x j => eval x (flip j) ≠ eval x A)]; simp_rw [one]
  have comp : (univ.filter fun j => j ∉ A) = Aᶜ := by ext; simp
  rw [sum_ite]; simp [comp,card_compl,add_comm]

end MathlibExt.Complexity
