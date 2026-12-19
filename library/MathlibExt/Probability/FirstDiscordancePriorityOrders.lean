/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-!
# First-discordance outcomes under priority ordering

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent trials, pp. 24–25; §3.5.4, repetition, pp. 68–69. Vadhan samples independent
trials and analyzes repetition. The asymmetric pair scan and its order optimization are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.FirstDiscordancePriorityOrders

/-- **Mass of a positive output when trial pairs are scanned in order.** Each pair
has its own chance of a discordance and its own conditional chance that this discordance is
positive. A nondiscordance continues to the next independent pair; an empty list returns none.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent trials, pp. 24–25; §3.5.4, repetition, pp. 68–69. Vadhan analyzes independent
repetitions. The ordered first-discordance measurement is defined here. -/
def positive {I : Type*} (d r : I → ℝ) : List I → ℝ
  | [] => 0
  | i::xs => d i*r i+(1-d i)*positive d r xs

/-- **Higher conditional positive rates go first to maximize first-discordance bias.**
Allow any independent sequence of trials with discordance probabilities between zero and
one, preserving each pair's internal orientation. Every descending-rate order maximizes
positive output over all reorderings and leaves the no-output chance fixed. Mixing the two
orders of oppositely biased, equally discordant coin pairs can give a fair retained bit
although neither deterministic order does.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent trials, pp. 24–25; §3.5.4, repetition, pp. 68–69. Vadhan studies repeated
independent trials. The adjacent-exchange formula, ordering optimum and fair order mixture are
proved here. -/
theorem optimize {I : Type*} (d r : I → ℝ) (bound : ∀ i, 0 ≤ d i ∧ d i ≤ 1) :
    let P := positive d r
    let miss := fun L : List I ↦ (L.map (fun i ↦ 1-d i)).prod
    (∀ i j L,P (i::j::L)-P (j::i::L)=d i*d j*(r i-r j)) ∧
      (∀ X Y : List I,X.Pairwise (fun i j ↦ r j ≤ r i) → X.Perm Y → P Y ≤ P X ∧ miss Y=miss X) ∧
      (let q := fun _ : Bool ↦ (1/2:ℝ); let v := fun b : Bool ↦ if b then (3/4:ℝ) else 1/4
       let a := positive q v [true,false]; let b := positive q v [false,true]
       a≠3/8 ∧ b≠3/8 ∧ (a+b)/2=3/8) := by
  classical
  intro P miss
  have swap i j L : P (i::j::L)-P (j::i::L)=d i*d j*(r i-r j) := by dsimp [P,positive]; ring
  have front i (A B : List I) (best : ∀ j ∈ A,r j ≤ r i) : P (A++i::B) ≤ P (i::(A++B)) := by
    induction A with
    | nil => exact le_rfl
    | cons j A ih =>
      have h := ih (fun k hk ↦ best k (List.mem_cons_of_mem _ hk))
      calc P ((j::A)++i::B) ≤ P (j::i::(A++B)) := by
             change d j*r j+(1-d j)*_ ≤ d j*r j+(1-d j)*_
             exact add_le_add_right (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (bound j).2)) _
           _ ≤ P (i::((j::A)++B)) := by
             have e := swap i j (A++B); have v := best j (List.mem_cons_self ..)
             have n := mul_nonneg (mul_nonneg (bound i).1 (bound j).1) (sub_nonneg.mpr v)
             change P (j::i::(A++B)) ≤ P (i::j::(A++B))
             exact sub_nonneg.mp (e.symm ▸ n)
  refine ⟨swap,?_,by norm_num [positive]⟩
  intro X; induction X with
  | nil => intro Y _ h; obtain rfl : Y=[] := (List.Perm.nil_eq h).symm; exact ⟨le_rfl,rfl⟩
  | cons i X ih =>
    intro Y sorted perm; obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    obtain ⟨A,B,hy⟩ := List.append_of_mem (perm.mem_iff.mp (List.mem_cons_self ..)); subst Y
    have tail := (perm.trans List.perm_middle).cons_inv
    have best (j) (hj : j∈A) := first j (tail.mem_iff.mpr (List.mem_append_left _ hj))
    have h := (ih _ rest tail).1
    refine ⟨(front i A B best).trans ?_,(perm.map _).prod_eq.symm⟩
    change d i*r i+(1-d i)*_ ≤ d i*r i+(1-d i)*_
    exact add_le_add_right (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (bound i).2)) _

end MathlibExt.Probability.FirstDiscordancePriorityOrders
