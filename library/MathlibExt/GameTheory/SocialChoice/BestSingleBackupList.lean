/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # The best single name on a ranked backup list -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BestSingleBackupList

/-- **Expected payoff from the first available name.** Each list entry contains
an availability probability followed by a nonnegative payoff. Availability is
independent across entries. Read the list from the front, obtaining the payoff
of the first available name; exhaustion gives zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, specifies independent
randomization. The backup order and exhaustion convention are defined here. -/
def payoff : List (ℝ × ℝ) → ℝ
  | [] => 0
  | (p, u)::L => p * u + (1 - p) * payoff L

/-- **Independence preserves a strictly best singleton in every optimal ranked backup list.**
Let a missing name have probability $p$ strictly between zero and one, nonnegative
value $v$, and strictly higher stand-alone expected payoff than every listed name.
Take any nonempty list ordered by decreasing value, with interior
availability probabilities and nonnegative values. Replacing
one entry by the missing name can strictly improve the payoff without changing the
length or violating value order. With dependent availabilities this can fail:
three names of values $7/2,2,1$ are available respectively in the first, the first
two, and the last three of four equiprobable states. The middle name alone is
best, but the best two-name list leaves it out.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, supplies independent
play. The replacement and its dependent-availability comparison are derived here. -/
theorem inclusion (p v : ℝ) (prob : p ∈ Set.Ioo 0 1)
    (L : List (ℝ × ℝ)) (ne : L ≠ []) (sorted : L.Pairwise fun x y => y.2 ≤ x.2)
    (legal : ∀ e ∈ L, e.1 ∈ Set.Ioo 0 1 ∧ 0 ≤ e.2 ∧ e.1 * e.2 < p * v) :
    (∃ P t Q, L=P++t::Q ∧ (P++(p, v)::Q).Pairwise (fun a b => b.2≤a.2) ∧
      payoff L<payoff (P++(p, v)::Q)) ∧
    (let read := fun (s : ℕ) (xs : List ℕ) => payoff (xs.map (fun i =>
        if i=0 then ((if s=0 then 1 else 0), 7 / 2) else if i=1 then ((if s≤1 then 1 else 0), 2)
        else ((if s=0 then 0 else 1), 1)))
     let E := fun xs => (read 0 xs + read 1 xs + read 2 xs + read 3 xs) / 4
     E [0]<E [1] ∧ E [2]<E [1] ∧ E [0, 1]<E [0, 2] ∧ E [1, 2]<E [0, 2]) := by
  constructor
  · have box T u (un : 0≤u) (le : ∀ e ∈ T, e.1 ∈ Set.Icc 0 1 ∧ e.2 ∈ Set.Icc 0 u) :
        payoff T ∈ Set.Icc 0 u := by
      induction T with
      | nil => simpa [payoff] using un
      | cons e T ih =>
        obtain ⟨⟨pn, pu⟩,⟨vn, vu⟩⟩ := le e (by simp)
        obtain ⟨tn, tu⟩ := ih (fun j hj => le j (List.mem_cons_of_mem _ hj))
        obtain ⟨r, y⟩ := e; dsimp at *; dsimp [payoff]
        exact ⟨add_nonneg (mul_nonneg pn vn) (mul_nonneg (sub_nonneg.mpr pu) tn), by
          nlinarith only [mul_nonneg pn (sub_nonneg.mpr vu),
            mul_nonneg (sub_nonneg.mpr pu) (sub_nonneg.mpr tu)]⟩
    induction L with
    | nil => exact False.elim (ne rfl)
    | cons e T ih =>
      obtain ⟨r, u⟩ := e; obtain ⟨rank, st⟩ := List.pairwise_cons.mp sorted
      obtain ⟨rp, un, better⟩ := legal (r, u) (by simp)
      have ok := fun e he => legal e (List.mem_cons_of_mem _ he)
      by_cases lower : u<v
      · have cont := box T u un (fun e he => ⟨⟨(ok e he).1.1.le, (ok e he).1.2.le⟩,
          (ok e he).2.1, rank e he⟩)
        refine ⟨[], (r, u), T, rfl,
          List.pairwise_cons.mpr ⟨fun e he => (rank e he).trans lower.le, st⟩, ?_⟩
        dsimp [payoff]; rcases le_total p r with cheap|cost
        · nlinarith only [better, mul_nonneg (sub_nonneg.mpr cheap) cont.1]
        · nlinarith only [mul_pos prob.1 (sub_pos.mpr lower),
            mul_nonneg (sub_nonneg.mpr cost) (sub_nonneg.mpr cont.2)]
      · by_cases empty : T=[]
        · subst T; exact ⟨[], (r, u),[], rfl, by simp, by simpa [payoff] using better⟩
        · obtain ⟨P, t, Q, parts, ordered, win⟩ := ih empty st ok
          refine ⟨(r, u)::P, t, Q, by simp [parts], List.pairwise_cons.mpr ⟨?_, ordered⟩, ?_⟩
          · intro i hi; rcases List.mem_append.mp hi with l|r'
            · exact rank i (parts ▸ List.mem_append_left _ l)
            · rcases List.mem_cons.mp r' with id|rest
              · rw [id]; exact le_of_not_gt lower
              · exact rank i (parts ▸ List.mem_append_right _ (List.mem_cons_of_mem _ rest))
          · dsimp [payoff]; nlinarith only [mul_pos (sub_pos.mpr rp.2) (sub_pos.mpr win)]
  · norm_num [payoff]

end MathlibExt.GameTheory.BestSingleBackupList
