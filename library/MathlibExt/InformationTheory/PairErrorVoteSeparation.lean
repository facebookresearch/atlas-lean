/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-!
# One-round two-error parity-check correction

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.5(3), pp. 161–162. Vadhan asks for decoding from parity-check expansion and
suggests simultaneous threshold flips. The exact two-site overlap criterion is proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PairErrorVoteSeparation
open Finset
variable {I C : Type*} [Fintype I] [DecidableEq I] [DecidableEq C]

/-- **Parallel flip set for two erroneous sites.** A failed check is incident to
exactly one of the two errors. Flip all sites with at least the threshold number of
incident failed checks, using a single common threshold and the original syndrome.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.5(3), pp. 161–162. Vadhan suggests parallel flips based on unsatisfied checks.
Here each column uses a set of checks and the input has two errors. -/
def flips (H : I → Finset C) (a b : I) (t : ℕ) :=
  univ.filter fun i ↦ t ≤ (H i ∩ ((H a \ H b) ∪ (H b \ H a))).card

private theorem sub_arith (a b t : ℕ) (l : t ≤ a) (r : t ≤ b) :
    a - t + (b - t) = a + b - 2*t := by omega

/-- **All one-round thresholds for two-site parity errors.** For any finite binary
check incidence system with at least two sites, find all positive integer thresholds
that correct every distinct two-site error in one parallel round. The upper endpoint is
the smallest true-site vote over ordered error pairs. The lower endpoint is strictly
above the largest innocent-site vote (zero if there are no innocent sites). The latter
vote is the sum of its two pair overlaps minus twice the common triple overlap. Degrees
need not be constant, and a separating threshold need not exist.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.5(3), pp. 161–162. Vadhan asks for a decoder from expansion and suggests a vote
threshold. The overlap endpoints and exact feasibility test are proved here. -/
theorem separates [Nontrivial I] (H : I → Finset C) :
    let pairs := (univ : Finset (I × I)).filter (fun p ↦ p.1 ≠ p.2)
    let top := fun (p : I × I) ↦ (H p.1).card-(H p.1 ∩ H p.2).card
    let falseVote := fun i a b ↦ (H i ∩ H a).card+(H i ∩ H b).card-2*(H i ∩ H a ∩ H b).card
    let low := pairs.sup (fun p ↦ (univ.filter (fun i ↦ i≠p.1 ∧ i≠p.2)).sup
      (fun i ↦ falseVote i p.1 p.2))
    ∃ high : ℕ,(∃ p ∈ pairs,top p=high) ∧ (∀ p ∈ pairs,high ≤ top p) ∧
      (∀ t,0<t → ((∀ a b,a≠b → flips H a b t={a,b}) ↔ low<t ∧ t≤high)) ∧
      ((∃ t,0<t ∧ ∀ a b,a≠b → flips H a b t={a,b}) ↔ low<high) := by
  classical
  intro pairs top falseVote low
  have vote i a b : (H i ∩ ((H a \ H b) ∪ (H b \ H a))).card=falseVote i a b := by
    let A := H i ∩ H a; let B := H i ∩ H b; let T := A ∩ B
    have eq : H i ∩ ((H a \ H b) ∪ (H b \ H a))=(A \ T) ∪ (B \ T) := by ext; simp [A,B,T]; tauto
    have d : Disjoint (A \ T) (B \ T) := by apply disjoint_left.mpr; intro j hj hh; simp_all [T]
    have tri : T=H i ∩ H a ∩ H b := by ext; simp [T,A,B]; tauto
    rw [eq,card_union_of_disjoint d,card_sdiff_of_subset inter_subset_left,
      card_sdiff_of_subset inter_subset_right]
    have l := card_le_card (inter_subset_left : T ⊆ A)
    have r := card_le_card (inter_subset_right : T ⊆ B)
    change A.card - T.card + (B.card - T.card) = A.card + B.card - 2*(H i ∩ H a ∩ H b).card
    rw [← tri]; exact sub_arith _ _ _ l r
  have first a b : (H a ∩ ((H a \ H b) ∪ (H b \ H a))).card=top (a,b) := by
    have eq : H a ∩ ((H a \ H b) ∪ (H b \ H a))=H a \ (H a ∩ H b) := by ext; simp; tauto
    rw [eq,card_sdiff_of_subset inter_subset_left]
  have mem a b : (a,b) ∈ pairs ↔ a ≠ b := by simp [pairs]
  obtain ⟨u,v,ne⟩ := exists_pair_ne I
  obtain ⟨p,hp,least⟩ := exists_min_image pairs top ⟨(u,v),(mem u v).mpr ne⟩
  have bounds t (pos : 0<t) : (∀ a b,a≠b → flips H a b t={a,b}) ↔ low<t ∧ t≤top p := by
    constructor
    · intro all; constructor
      · apply (Finset.sup_lt_iff pos).mpr; intro ab hab
        apply (Finset.sup_lt_iff pos).mpr; intro i hi; obtain ⟨na,nb⟩ := (mem_filter.mp hi).2
        have notin : i ∉ flips H ab.1 ab.2 t := by rw [all _ _ ((mem ..).mp hab)]; simp [na,nb]
        simpa [flips,vote] using notin
      · have yes : p.1 ∈ flips H p.1 p.2 t := by rw [all _ _ ((mem ..).mp hp)]; simp
        simpa [flips,first] using yes
    · rintro ⟨lo,up⟩ a b ne; ext i; by_cases ha : i=a
      · subst i; simp [flips,first,up.trans (least _ ((mem ..).mpr ne))]
      · by_cases hb : i=b
        · subst i; have same : flips H a b t=flips H b a t := by
            unfold flips; rw [union_comm (H a \ H b)]
          rw [same]; simp [flips,first,up.trans (least _ ((mem ..).mpr ne.symm))]
        · let f := fun ab : I × I ↦ (univ.filter (fun x ↦ x≠ab.1 ∧ x≠ab.2)).sup
              (fun x ↦ falseVote x ab.1 ab.2)
          change pairs.sup f < t at lo
          have pairBound : f (a,b)<t := (Finset.sup_lt_iff pos).mp lo (a,b) ((mem a b).mpr ne)
          have bound : falseVote i a b<t := (Finset.sup_lt_iff pos).mp pairBound i
            (mem_filter.mpr ⟨mem_univ _,ha,hb⟩)
          simp [flips,vote,ha,hb,not_le.mpr bound]
  refine ⟨top p,⟨p,hp,rfl⟩,least,bounds,⟨?_,?_⟩⟩
  · rintro ⟨t,pt,ok⟩; have h := (bounds t pt).mp ok; omega
  · intro h; exact ⟨top p,by omega,(bounds _ (by omega)).mpr ⟨h,le_rfl⟩⟩

end MathlibExt.InformationTheory.PairErrorVoteSeparation
