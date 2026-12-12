/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Reversal gains for words with substitution noise

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, common reports and substitution errors, pp. 132–134. Vadhan measures coordinate
disagreements and uses common received words. The one-sided block reversal and its signed
two-endpoint recurrence are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ReversalSubstitutionAgreementGains
open Finset
variable {A : Type*} [DecidableEq A]

/-- **One-symbol mismatch.** Use an integer cost so that changes in agreement can be signed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, common reports and substitution errors, pp. 132–134. Vadhan counts differing symbols in a
word. This is a single mismatch cost; a position contributes its old cost minus its reversed cost
to a reversal gain. -/
def bit (x y : A) : ℤ := if x=y then 0 else 1

/-- **Signed gain from reversing a block.** Compare the unchanged and swapped
matches at its first and last positions, then continue inside. A singleton contributes
zero. A negative value means reversal makes the word further from the reference.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, common reports and substitution errors, pp. 132–134. Vadhan counts disagreements between
words. This score records the distance saved by reversing an interval first. -/
def gain (x y : ℕ → A) (l : ℕ) : ℕ → ℤ
  | 0 | 1 => 0
  | k+2 => bit (x l) (y l)+bit (x (l+k+1)) (y (l+k+1))-
      bit (x (l+k+1)) (y l)-bit (x l) (y (l+k+1))+gain x y (l+1) k

/-- **Common-report criterion with one reversal and separate edit budgets.**
On a finite prefix the first candidate may reverse an arbitrary contained interval,
including the empty interval, before paying its substitution budget. The second pays
only for substitutions. Some report fits both exactly when an interval gain covers
the original mismatch count minus the combined budgets. Gains use signed arithmetic
so even a harmful reversal is evaluated without truncation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, common reports and substitution errors, pp. 132–134. Vadhan treats common reports within
substitution budgets. The interval gain recurrence and its use with two budgets are proved here.
-/
theorem confusion (x y : ℕ → A) (n e f : ℕ) :
    let D := fun (u v : ℕ → A) ↦ (range n).filter (fun i ↦ u i≠v i)
    let rev := fun (l k i : ℕ) ↦ if l ≤ i ∧ i < l+k then x (l+k-1-(i-l)) else x i
    (∀ l k,l+k≤n → ((D x y).card:ℤ)-((D (rev l k) y).card:ℤ)=gain x y l k) ∧
      ((∃ l k,l+k≤n ∧ ∃ z,(D (rev l k) z).card≤e ∧ (D y z).card≤f) ↔
        ∃ l k,l+k≤n ∧ ((D x y).card:ℤ)-(e+f:ℕ)≤gain x y l k) := by
  classical
  intro D rev
  have count (u v : ℕ → A) : ((D u v).card:ℤ)=∑ i ∈ range n,bit (u i) (v i) := by
    dsimp only [D,bit]; rw [show (∑ i ∈ range n,if u i=v i then (0:ℤ) else 1)=
        ∑ i ∈ range n,if u i≠v i then 1 else 0 by
      apply sum_congr rfl; intro i _; split_ifs <;> simp_all]
    rw [← sum_filter]; simp
  let diff := fun l k i ↦ bit (x (l+i)) (y (l+i))-bit (x (l+(k-1-i))) (y (l+i))
  have formula l k : (∑ i ∈ range k,diff l k i)=gain x y l k := by
    induction k using Nat.twoStepInduction generalizing l with
    | zero => simp [gain]
    | one => simp [gain,diff]
    | more k a b =>
      rw [sum_range_succ',sum_range_succ]
      have inner i (hi : i ∈ range k) : diff l (k+2) (i+1)=diff (l+1) k i := by
        have lt := mem_range.mp hi; dsimp only [diff]
        rw [show l+(i+1)=l+1+i by omega,show l+(k+2-1-(i+1))=l+1+(k-1-i) by omega]
      rw [sum_congr rfl inner,a]; simp only [diff,gain,Nat.add_zero,Nat.sub_zero]
      rw [show k+2-1=k+1 by omega,show k+1-(k+1)=0 by omega,Nat.add_zero,
        show l+(k+1)=l+k+1 by omega]; ring
  have delta l k (hk : l+k≤n) : ((D x y).card:ℤ)-((D (rev l k) y).card:ℤ)=gain x y l k := by
    rw [count,count,← sum_sub_distrib,← formula]
    let v := fun i ↦ bit (x i) (y i)-bit (rev l k i) (y i)
    have block : ∑ i ∈ range n,v i=∑ i ∈ Ico l (l+k),v i := by
      symm; apply sum_subset (by intro i hi; exact mem_range.mpr ((mem_Ico.mp hi).2.trans_le hk))
      intro i _ h; simp [v,rev,show ¬(l ≤ i ∧ i<l+k) by simpa using h]
    rw [block,sum_Ico_eq_sum_range]; simp only [Nat.add_sub_cancel_left]
    apply sum_congr rfl; intro i hi
    have lt := mem_range.mp hi; dsimp only [v,rev,diff]
    simp only [ite_eq_left (show l≤l+i ∧ l+i<l+k by omega)]
    rw [show l+k-1-(l+i-l)=l+(k-1-i) by omega]
  have balls (u : ℕ → A) : (∃ z,(D u z).card≤e ∧ (D y z).card≤f) ↔ (D u y).card≤e+f := by
    let S := D u y; constructor
    · rintro ⟨z,a,b⟩; have sub : S ⊆ D u z ∪ D y z := by intro i hi; simp [S,D] at *; grind
      have h := (card_le_card sub).trans (card_union_le ..); change S.card≤e+f; omega
    · intro h; obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (min_le_left S.card e)
      let z := fun i ↦ if i ∈ T then y i else u i
      have a : D u z ⊆ T := by intro i hi; by_contra nt; exact (mem_filter.mp hi).2 (by simp [z,nt])
      have b : D y z ⊆ S \ T := by
        intro i hi; by_cases t : i ∈ T; · exact False.elim ((mem_filter.mp hi).2 (by simp [z,t]))
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hi).1,
          fun eq ↦ (mem_filter.mp hi).2 (by simp [z,t,eq])⟩,t⟩
      refine ⟨z,(card_le_card a).trans (sz.trans_le (min_le_right ..)),(card_le_card b).trans ?_⟩
      rw [card_sdiff_of_subset sub,sz]; change S.card≤e+f at h; omega
  refine ⟨delta,?_⟩; constructor <;> rintro ⟨l,k,hk,h⟩ <;> refine ⟨l,k,hk,?_⟩
  · have a := (balls _).mp h; have eq := delta l k hk; omega
  · apply (balls _).mpr; have eq := delta l k hk; omega

end MathlibExt.InformationTheory.ReversalSubstitutionAgreementGains
