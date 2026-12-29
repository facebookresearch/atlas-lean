/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Choosing a billing phase before a surge date is known -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SurgeBillingPhase
open Finset

/-- **Overage bill for a given pairing of service dates.** Each two-date block has
one free visit in total and additional visits cost one apiece. There are $n$ blocks;
$a$ and $b$ give integral bookings on the two classes of dates and $s$ pairs the
second dates with the first. The unchanged calendar uses the identity pairing.
A cyclic shift gives the other subscription phase around a circular calendar.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, describes independent
randomization. The dated credit and the placement of the surge are specified here. -/
def bill {n : ℕ} (a b : Fin n → ℕ) (s : Equiv.Perm (Fin n)) := ∑ i, (a (s i) + b i - 1)

/-- **An uncertain extra visit makes phase hedging useful only across a tied baseline.**
Fix any permutation $s$ of the first dates, and allow one extra visit on any second
date. Compare a lottery choosing the original pairing with probability $p$ to
choosing the cheaper pairing after learning the date. If base bills differ, the
cheaper phase incurs zero worst regret. At equal bills a pure phase still suffices
unless an empty second date can change from empty to occupied partner and another
can change in reverse. When both witnesses exist the unique minimax lottery is fair
and its worst regret is half a fee. Partner occupancy means a positive booking;
counts above one still contribute to the original bill.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, supplies the mixed-choice
convention. The phase criterion follows from the two actual subscription bills. -/
theorem phase {n : ℕ} (a b : Fin n → ℕ) (s : Equiv.Perm (Fin n)) :
    let idp := Equiv.refl (Fin n); let A := bill a b idp; let B := bill a b s
    let more := fun j i => if i=j then b i + 1 else b i
    let loss := fun (p : ℝ) j =>
      let x : ℝ := bill a (more j) idp; let y : ℝ := bill a (more j) s
      p * x + (1 - p) * y - min x y
    let up := ∃ j, b j=0 ∧ 0<a j ∧ a (s j)=0
    let down := ∃ j, b j=0 ∧ a j=0 ∧ 0<a (s j)
    (A<B → ∀ j, loss 1 j=0) ∧ (B<A → ∀ j, loss 0 j=0) ∧
      (A=B → ((∀ j, loss 1 j=0) ↔ ¬up) ∧ ((∀ j, loss 0 j=0) ↔ ¬down) ∧
        (up → down → ∀ p ∈ Set.Icc (0 : ℝ) 1,∀ t : ℝ,
          ((∀ j, loss p j≤t) ↔ max p (1 - p)≤t) ∧ ((∀ j, loss p j≤1 / 2) ↔ p=1 / 2))) := by
  classical
  intro idp A B more loss up down
  let inc := fun (k : ℕ) => if k=0 then (0 : ℕ) else 1
  have localBill (u : Equiv.Perm (Fin n)) (j : Fin n) :
      bill a (more j) u=bill a b u + inc (a (u j) + b j) := by
    dsimp [bill]; rw [← sum_add_sum_compl {j} (fun i => a (u i) + more j i - 1)]
    conv_rhs => rw [← sum_add_sum_compl {j} (fun i => a (u i) + b i - 1)]
    simp only [sum_singleton]; have same : ∀ i ∈ ({j} : Finset (Fin n))ᶜ,
        a (u i) + more j i - 1=a (u i) + b i - 1 := by
      intro i h; simp only [mem_compl, mem_singleton] at h; simp [more, h]
    rw [sum_congr rfl same]; dsimp [more, inc]; split_ifs <;> omega
  have vals j : (bill a (more j) idp=A + inc (a j + b j)) ∧
      bill a (more j) s=B + inc (a (s j) + b j) := ⟨localBill idp j, localBill s j⟩
  have go j : inc (a j + b j)≤1 ∧ inc (a (s j) + b j)≤1 := by dsimp [inc]; split_ifs <;> omega
  have classify (tie : A=B) j (p : ℝ) : loss p j=
      if b j=0 ∧ 0<a j ∧ a (s j)=0 then p else
        if b j=0 ∧ a j=0 ∧ 0<a (s j) then 1 - p else 0 := by
    dsimp only [loss]; rw [(vals j).1, (vals j).2, tie]; dsimp [inc]
    split_ifs <;> try omega
    all_goals push_cast; simp only [min_def]; split_ifs <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · intro lt j; have g := go j; have v := vals j
    have cmp : bill a (more j) idp≤bill a (more j) s := by omega
    dsimp [loss]; rw [min_eq_left (by exact_mod_cast cmp)]; ring
  · intro lt j; have g := go j; have v := vals j
    have cmp : bill a (more j) s≤bill a (more j) idp := by omega
    dsimp [loss]; rw [min_eq_right (by exact_mod_cast cmp)]; ring
  · intro tie; simp_rw [classify tie]; refine ⟨?_, ?_, ?_⟩
    · dsimp [up]; constructor
      · intro h ⟨j, k⟩; simpa [k] using h j
      · intro h j; split_ifs with k _ <;> first | exact (h ⟨j, k⟩).elim | norm_num
    · dsimp [down]; constructor
      · intro h ⟨j, k⟩; have notUp : ¬(b j=0 ∧ 0<a j ∧ a (s j)=0) := by omega
        simpa [notUp, k] using h j
      · intro h j; split_ifs with _ l <;> first | exact (h ⟨j, l⟩).elim | norm_num
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ p hp t
      have no : ¬(b j=0 ∧ 0<a j ∧ a (s j)=0) := by omega
      have test (c : ℝ) : (∀ k, (if b k=0 ∧ 0<a k ∧ a (s k)=0 then p else
          if b k=0 ∧ a k=0 ∧ 0<a (s k) then 1 - p else 0)≤c) ↔ max p (1 - p)≤c := by
        constructor
        · intro h; exact max_le (by simpa [hi] using h i) (by simpa [no, hj] using h j)
        · intro h k; obtain ⟨l, r⟩ := max_le_iff.mp h; split_ifs <;> linarith [hp.1]
      refine ⟨test t, (test _).trans ?_⟩; rw [max_le_iff]; constructor
      · rintro ⟨l, r⟩; linarith
      · rintro rfl; norm_num

end MathlibExt.GameTheory.SurgeBillingPhase
