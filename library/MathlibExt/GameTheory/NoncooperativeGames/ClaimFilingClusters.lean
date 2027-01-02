/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! # Adjacent filings and overlapping experience-rating periods -/

@[expose] public section
namespace MathlibExt.GameTheory.ClaimFilingClusters
open Finset

/-- **Net receipts from reporting a set of dated losses.** Each reported loss earns
reimbursement $R$. A fixed additional premium $P$ applies on its reporting date and
the next date. Multiple reports triggering the same premium date are billed only once.
Unreported losses generate neither payment. The objective is relative to not filing.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares available
actions by payoff. Overlapping premium periods and claim dates are defined here. -/
def net (R P : ℤ) (S : Finset ℕ) := R * S.card - P * (S ∪ S.image Nat.succ).card

/-- **The smallest profitable filing bundle can be a whole uninterrupted run of any size.**
For a prescribed $k≥2$ choose one pair of positive reimbursement and premium rates.
Every nonempty smaller filing set loses money. At size $k$ a set is profitable precisely
when it has no gap: every date before a later date in the set has its successor there.
A gap makes the net strictly negative, not merely zero. Consequently, deleting one
loss from a profitable size-$k$ run leaves no profitable collection among its subsets.
The choice of rates is fixed across all sets of filing dates.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns payoff
comparisons. The critical bundle and the exact calendar condition are derived here. -/
theorem critical (k : ℕ) (many : 2 ≤ k) : ∃ R P : ℤ, 0<P ∧ P<R ∧
    (∀ S : Finset ℕ, S.Nonempty → S.card<k → net R P S<0) ∧
    (∀ S : Finset ℕ, S.card=k → let run := ∀ i ∈ S,∀ j ∈ S, i<j → i + 1 ∈ S
      (run → net R P S=1) ∧ (¬run → net R P S<0)) ∧
    ∀ a : ℕ, net R P (Ico a (a + k))=1 := by
  let P : ℤ := 2 * k - 1; let R := P + 2; have pp : 0<P := by dsimp [P]; omega
  let U := fun S : Finset ℕ => S ∪ S.image Nat.succ
  have surplus S (h : S.Nonempty) :
      let last := S.max' h
      insert (last + 1) S ⊆ U S ∧ last + 1 ∉ S := by
    intro last; have top := S.max'_mem h
    refine ⟨?_, fun x => ?_⟩
    · exact insert_subset (mem_union_right _ (mem_image_of_mem _ top)) subset_union_left
    · have b := le_max' S _ x; change last + 1≤last at b; omega
  have score S : net R P S=2 * (S.card:ℤ) - P * ((U S).card - S.card) := by dsimp [net, U, R]; ring
  have test S (cnt : S.card=k) :
      let run := ∀ i ∈ S,∀ j ∈ S, i<j → i + 1 ∈ S
      (run → net R P S=1) ∧ (¬run → net R P S<0) := by
    intro run; have h : S.Nonempty := card_pos.mp (by omega)
    let last := S.max' h; have top := S.max'_mem h; have v := surplus S h
    have id : (insert (last + 1) S).card=S.card + 1 := card_insert_of_notMem v.2
    constructor
    · intro good; have inc : U S ⊆ insert (last + 1) S := by
        intro x hx; rcases mem_union.mp hx with old|new
        · exact mem_insert_of_mem old
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp new
          rcases lt_or_eq_of_le (S.le_max' i hi) with l|e
          · exact mem_insert_of_mem (good i hi _ top l)
          · exact mem_insert.mpr (Or.inl (congrArg Nat.succ e))
      have eq := Subset.antisymm inc v.1; rw [score, eq, id, cnt]; dsimp [P]; ring
    · intro bad; change ¬∀ i ∈ S,∀ j ∈ S, i<j → i + 1 ∈ S at bad; push Not at bad
      obtain ⟨i, hi, j, hj, lt, missing⟩ := bad
      have absent : i + 1 ∉ insert (last + 1) S := by
        have lj : j≤last := S.le_max' _ hj
        intro mem; rcases mem_insert.mp mem with eq|old
        · omega
        · exact missing old
      have sub : insert (i + 1) (insert (last + 1) S) ⊆ U S := by
        exact insert_subset (mem_union_right _ (mem_image_of_mem _ hi)) v.1
      have bound := card_le_card sub; rw [card_insert_of_notMem absent, id] at bound
      have e : (2:ℤ)≤((U S).card:ℤ) - S.card := by omega
      rw [score]; have le := mul_le_mul_of_nonneg_left e pp.le; dsimp [P] at le ⊢; omega
  refine ⟨R, P, pp, by dsimp [R]; omega, ?_, test, ?_⟩
  · intro S h small; have v := surplus S h; have bound := card_le_card v.1
    rw [card_insert_of_notMem v.2] at bound; rw [score]
    have e : (1:ℤ)≤((U S).card:ℤ) - S.card := by omega
    have le := mul_le_mul_of_nonneg_left e pp.le; dsimp [P] at le ⊢; omega
  · intro a; apply (test _ (by simp)).1; intro i hi j hj lt
    simp only [mem_Ico] at hi hj ⊢; omega

end MathlibExt.GameTheory.ClaimFilingClusters
