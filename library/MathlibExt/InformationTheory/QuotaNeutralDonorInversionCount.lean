/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Ring.Int.Defs
public import MathlibExt.InformationTheory.WeightNeutralIntervalErrors
import Mathlib.Tactic

/-!
# Quota-neutral donor inversions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, p. 163. Vadhan permits either secret to supply a reply. The neutral interval
correction and its complete switch-cut census are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.QuotaNeutralDonorInversionCount
open Finset

/- **Signed donor quota before an informative cut.** Each question has two different
possible answers; record true if the first secret supplied its answer, false otherwise.
Height counts first-donor answers minus second-donor answers, so on a fixed number
of questions the quota is preserved exactly when signed height is preserved.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, p. 163. Vadhan allows a question to be answered by either secret. The signed
prefix coordinate is `WeightNeutralIntervalErrors.height`. -/
open MathlibExt.InformationTheory.WeightNeutralIntervalErrors (height)

/-- **Count exactly the internal interval flips that preserve quota and save two switches.**
Cuts $l<r$ are strictly interior. Invert the donor signs at positions $l$ through
$r-1$, leaving all others alone. An unordered pair of distinct cut indices specifies
one interval. The qualifying pairs are precisely the two-element subsets of the
original switch cuts at each single prefix height. Thus each height with $c$ cuts
contributes exactly $\binom c2$ possible repairs, with no duplicate endpoints or
ordering factor. End-touching inversions are not included.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, p. 163. Vadhan gives the two-secret query model. The switch-cut height
criterion and its full neutral repair count are derived here. -/
theorem census (s : ℕ → Bool) (n : ℕ) :
    let cuts := Ico 1 n; let edge := fun (b : ℕ → Bool) i ↦ b (i-1) ≠ b i
    let marked := cuts.filter (edge s); let levels := marked.image (height s)
    let atH := fun z ↦ marked.filter (fun i ↦ height s i=z)
    let flip := fun (l r i : ℕ) ↦ if i∈Ico l r then !(s i) else s i
    ∃ W : Finset (Finset ℕ),(∀ l∈cuts,∀ r∈cuts,l<r → ({l,r}∈W ↔
      height (flip l r) n=height s n ∧ (cuts.filter (edge (flip l r))).card+2=marked.card)) ∧
      (∀ T∈W,∃ l∈cuts,∃ r∈cuts,l<r ∧ T={l,r}) ∧ W.card=∑ z∈levels,(atH z).card.choose 2 := by
  classical
  intro cuts edge marked levels atH flip
  let W := levels.biUnion (fun z ↦ (atH z).powersetCard 2)
  have key l r (il : l∈cuts) (ir : r∈cuts) (lr : l<r) : {l,r}∈W ↔
      edge s l ∧ edge s r ∧ height s l=height s r := by
    have ne := Nat.ne_of_lt lr
    simp only [W,mem_biUnion,mem_powersetCard,insert_subset_iff,singleton_subset_iff,
      atH,marked,mem_filter,il,ir,true_and,levels,mem_image]
    constructor
    · rintro ⟨z,_,⟨⟨a,b⟩,c,d⟩,_⟩; exact ⟨a,c,b.trans d.symm⟩
    · rintro ⟨a,c,d⟩; exact ⟨_,⟨l,⟨il,a⟩,rfl⟩,⟨⟨a,rfl⟩,c,d.symm⟩,by simp [ne]⟩
  refine ⟨W,?_,?_,?_⟩
  · intro l il r ir lr; rw [key l r il ir lr]; obtain ⟨pl,hl⟩ := mem_Ico.mp il
    obtain ⟨pr,hr⟩ := mem_Ico.mp ir
    let b := flip l r; let val := fun t : Bool ↦ if t then (1:ℤ) else -1
    have delta i : val (b i)-val (s i)=if i∈Ico l r then -2*val (s i) else 0 := by
      dsimp [b,flip,val]; by_cases h : i∈Ico l r <;> cases s i <;> simp [h]
    have area : height b n-height s n= -2*(height s r-height s l) := by
      change (∑ i∈range n,val (b i))-(∑ i∈range n,val (s i))=_
      rw [←sum_sub_distrib]; simp_rw [delta]; rw [sum_ite_mem,inter_eq_right.mpr (by
        intro x hx; exact mem_range.mpr (lt_trans (mem_Ico.mp hx).2 hr)),
        ←mul_sum,sum_Ico_eq_sub _ lr.le]; rfl
    let tick := fun (v : ℕ → Bool) i ↦ if edge v i then (1:ℤ) else 0
    have bill i (hi : i∈cuts) : tick b i-tick s i=
        (if i=l then 1-2*tick s l else 0)+(if i=r then 1-2*tick s r else 0) := by
      obtain ⟨hi,_⟩ := mem_Ico.mp hi
      dsimp [tick,edge,b,flip]; simp only [mem_Ico]
      split_ifs <;> simp_all <;> omega
    have switches : ((cuts.filter (edge b)).card:ℤ)-marked.card=2-2*(tick s l+tick s r) := by
      dsimp only [marked]
      simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      change (∑ i∈cuts,tick b i)-(∑ i∈cuts,tick s i)=_
      rw [←sum_sub_distrib,sum_congr rfl bill,sum_add_distrib]; simp [il,ir]; ring
    change _ ↔ height b n=height s n ∧ (cuts.filter (edge b)).card+2=marked.card
    have quota : height b n=height s n ↔ height s l=height s r := by omega
    rw [quota]; have cutsEq : (cuts.filter (edge b)).card+2=marked.card ↔ edge s l ∧ edge s r := by
      dsimp only [tick] at switches
      by_cases a : edge s l <;> by_cases v : edge s r <;> simp [a,v] at switches ⊢ <;> omega
    rw [cutsEq]; tauto
  · intro T ht; obtain ⟨z,_,h⟩ := mem_biUnion.mp ht; obtain ⟨sub,card⟩ := mem_powersetCard.mp h
    obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp card
    have inside k (hk : k∈({i,j}:Finset ℕ)) := (mem_filter.mp (mem_filter.mp (sub hk)).1).1
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨i,inside i (by simp),j,inside j (by simp),h,rfl⟩
    · exact ⟨j,inside j (by simp),i,inside i (by simp),h,by rw [pair_comm]⟩
  · dsimp only [W]; rw [card_biUnion]; swap
    · intro z _ t _ ne; apply disjoint_left.mpr; intro T hz ht
      obtain ⟨s,c⟩ := mem_powersetCard.mp hz; obtain ⟨t',_⟩ := mem_powersetCard.mp ht
      obtain ⟨i,hi⟩ := card_pos.mp (show 0<T.card by omega)
      exact ne ((mem_filter.mp (s hi)).2.symm.trans (mem_filter.mp (t' hi)).2)
    · simp only [card_powersetCard]

end MathlibExt.InformationTheory.QuotaNeutralDonorInversionCount
