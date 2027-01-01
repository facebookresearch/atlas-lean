/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Priority orders implementing a target in a sequential house draft -/

@[expose] public section
namespace MathlibExt.GameTheory.DraftOwnerPrecedence

open Finset

/-- **Implementing orders of a given length.** Relabel houses by their owners in the
proposed assignment. Write $R(i,j)$ when agent $i$ strictly prefers owner $j$'s house to
its own. The draft has strict individual rankings; each agent picks its favorite remaining
house. For remaining agents $S$ and $k$ remaining turns, list all orders producing the
target by allowing an agent to move next if no other remaining owner's house is preferred.
The empty order completes exactly the empty set. The recursion itself uses only $R$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §10.4, p. 186, models one-sided allocation
with ranked offices. The target-order recurrence for a priority draft is defined here. -/
def orders {I : Type*} [DecidableEq I] (R : I → I → Prop) [DecidableRel R]
    (S : Finset I) : ℕ → Finset (List I)
  | 0 => if S=∅ then {[]} else ∅
  | k + 1 => S.biUnion fun i => if ∀ j ∈ S.erase i, ¬ R i j then
      (orders R (S.erase i) k).image (List.cons i) else ∅

/-- **Owner precedence and the priority count.** With $S$ the remaining owners, a list is
an implementing priority order exactly when it lists each member of $S$ once, has the
specified length, and no earlier agent prefers a later owner's house to its own. Equivalently
each preferred owner must come first. For a positive order length, the number is the sum
over eligible first agents of the counts after deleting that agent and one turn. Thus
uniform random priority gives the count at length $|S|$ divided by $|S|!$ as the probability
of the target. Preference cycles may make the count zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §10.4, p. 186, describes one-sided preferences.
The implementing-order test and the exact counting recurrence are proved here. -/
theorem characterization {I : Type*} [DecidableEq I] (R : I → I → Prop) [DecidableRel R]
    (S : Finset I) (k : ℕ) :
    (∀ l, l ∈ orders R S k ↔ l.length=k ∧ l.Nodup ∧ l.toFinset=S ∧
      l.Pairwise (fun i j => ¬ R i j)) ∧
      (orders R S (k + 1)).card=∑ i ∈ S, if ∀ j ∈ S.erase i, ¬ R i j then
        (orders R (S.erase i) k).card else 0 := by
  classical
  constructor
  · induction k generalizing S with
    | zero => intro l; by_cases e : S=∅ <;> simp [orders, e] <;> aesop
    | succ k ih =>
      intro l; cases l with
      | nil =>
        simp only [List.length_nil, Nat.right_eq_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          List.nodup_nil, List.toFinset_nil, List.Pairwise.nil, and_true,
          true_and, false_and, iff_false]
        intro mem; obtain ⟨i, _, h⟩ := mem_biUnion.mp mem
        split_ifs at h <;> simp at h
      | cons i l =>
        constructor
        · intro h; obtain ⟨x, xS, mem⟩ := mem_biUnion.mp h
          split_ifs at mem with can
          · obtain ⟨v, ok, e⟩ := mem_image.mp mem
            obtain ⟨rfl, rfl⟩ := List.cons.inj e
            obtain ⟨len, nd, set, pair⟩ := (ih _ _).1 ok
            have ni : x ∉ v := by
              intro hx; have hh := List.mem_toFinset.mpr hx; rw [set] at hh; simp at hh
            refine ⟨by simp [len], List.nodup_cons.mpr ⟨ni, nd⟩, ?_,
              List.pairwise_cons.mpr ⟨?_, pair⟩⟩
            · simp [set, xS]
            · intro j hj; apply can j; rw [← set]; simpa using hj
          · simp at mem
        · rintro ⟨len, nd, eq, pair⟩; obtain ⟨ni, nd⟩ := List.nodup_cons.mp nd
          obtain ⟨prior, pair⟩ := List.pairwise_cons.mp pair
          have iS : i ∈ S := by rw [← eq]; simp
          have rest : S.erase i=l.toFinset := by
            rw [← eq, List.toFinset_cons, erase_insert]; simpa using ni
          refine mem_biUnion.mpr ⟨i, iS, ?_⟩
          have e : ∀ j ∈ S.erase i, ¬ R i j := by simpa [rest] using prior
          rw [ite_eq_left e]
          exact mem_image.mpr ⟨l, (ih _ _).2 ⟨by simpa using len, nd, rest.symm, pair⟩, rfl⟩
  · let T := fun i => if ∀ j ∈ S.erase i, ¬ R i j then
        (orders R (S.erase i) k).image (List.cons i) else ∅
    have tag (i l) (h : l ∈ T i) : l.head?=some i := by
      dsimp [T] at h; split_ifs at h
      · obtain ⟨v, _, rfl⟩ := mem_image.mp h; rfl
      · simp at h
    have dis : (S:Set I).PairwiseDisjoint T := by
      intro i _ j _ ne; rw [Function.onFun, disjoint_left]; intro l li lj
      exact ne (Option.some.inj ((tag i l li).symm.trans (tag j l lj)))
    change (S.biUnion T).card=_; rw [card_biUnion dis]; apply sum_congr rfl
    intro i _; dsimp [T]; split_ifs
    · exact card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
    · rfl

end MathlibExt.GameTheory.DraftOwnerPrecedence
