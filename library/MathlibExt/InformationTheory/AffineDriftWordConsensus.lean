/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Finite audit of decoding ambiguity under affine drift

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Hamming substitution ambiguity, pp. 132–134; Construction 5.14, pp. 139–140. Vadhan
describes substitution decoding and polynomial evaluations. The affine-drift ambiguity criterion
and two-site witnesses are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.AffineDriftWordConsensus
open Finset
variable {I F : Type*} [Field F] [DecidableEq F]

/-- **Agreement sites for an affine drift.** The word difference is compared with
one affine function of the coordinate tags, counting only coordinates retained by the
receiver. Erased sites have no effect.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Hamming substitution ambiguity, pp. 132–134; Construction 5.14, pp. 139–140. Vadhan
evaluates polynomials at field sites. Here affine evaluations represent an unknown drift rather
than the message itself. -/
def agreementSites (S : Finset I) (t z : I → F) (a b : F) := S.filter (fun i ↦ z i=a*t i+b)

/-- **Pair-witness test for affine confusion.** Let the surviving coordinates have distinct field
tags. Two words each permit an arbitrary additive affine drift, followed by substitutions on at most
their separate budgets of surviving sites. They have a common report precisely when at least
$|S|-e-f$ coordinate differences lie on one affine graph. If the required count is at least two and
a common report exists, two agreeing sites determine a witnessing slope and intercept. If it is at
most one, the two words can always be confused, including when there are no surviving coordinates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Hamming substitution ambiguity, pp. 132–134; Construction 5.14, pp. 139–140. Vadhan defines
Hamming-ball decoding and gives polynomial evaluation codes. The unknown affine-drift model and
finite interpolation audit are proved here. -/
theorem audit (S : Finset I) (t x y : I → F) (tags : Set.InjOn t (S : Set I)) (e f : ℕ) :
    let z := fun i ↦ y i-x i
    let drift := fun (v : I → F) a b i ↦ v i+(a*t i+b)
    let err := fun (v r : I → F) ↦ (S.filter (fun i ↦ v i≠r i)).card
    let shared := ∃ (a b c d : F) (r : I → F),err (drift x a b) r≤e ∧ err (drift y c d) r≤f
    let need := S.card-(e+f); let k := fun i j ↦ (z j-z i)/(t j-t i)
    (shared ↔ ∃ a b : F,need≤(agreementSites S t z a b).card) ∧
      (shared ↔ need≤1 ∨ ∃ i ∈ S,∃ j ∈ S,i≠j ∧
        need≤(agreementSites S t z (k i j) (z i-k i j*t i)).card) := by
  classical
  intro z drift err shared need k
  have balls (u v : I → F) : (∃ r,err u r≤e ∧ err v r≤f) ↔ err u v≤e+f := by
    let D := S.filter (fun i ↦ u i≠v i); constructor
    · rintro ⟨r,l,h⟩
      have sub : D ⊆ (S.filter (fun i ↦ u i≠r i)) ∪ (S.filter (fun i ↦ v i≠r i)) := by
        intro i hi; obtain ⟨m,ne⟩ := mem_filter.mp hi; by_cases q : u i=r i
        · exact mem_union_right _ (mem_filter.mpr ⟨m,fun s ↦ ne (q.trans s.symm)⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨m,q⟩)
      have count := (card_le_card sub).trans (card_union_le ..); dsimp only [err,D] at *; omega
    · intro small; obtain ⟨A,sub,sz⟩ := exists_subset_card_eq (s := D) (min_le_left D.card e)
      let r := fun i ↦ if i ∈ A then v i else u i
      have left : S.filter (fun i ↦ u i≠r i) ⊆ A := by
        intro i hi; by_contra bad; exact (mem_filter.mp hi).2 (by simp [r,bad])
      have right : S.filter (fun i ↦ v i≠r i) ⊆ D \ A := by
        intro i hi; obtain ⟨m,h⟩ := mem_filter.mp hi; have na : i ∉ A := fun a ↦ h (by simp [r,a])
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨m,fun eq ↦ h (by simp [r,na,eq])⟩,na⟩
      refine ⟨r,(card_le_card left).trans (sz.trans_le (min_le_right ..)),
        (card_le_card right).trans ?_⟩
      rw [card_sdiff_of_subset sub,sz]; change D.card≤e+f at small; omega
  have dist a b c d : err (drift x a b) (drift y c d)=
      S.card-(agreementSites S t z (a-c) (b-d)).card := by
    have eq : S.filter (fun i ↦ drift x a b i≠drift y c d i)=
        S \ agreementSites S t z (a-c) (b-d) := by
      ext i; simp only [agreementSites,mem_sdiff,mem_filter]; dsimp [drift,z]; constructor
      · rintro ⟨m,ne⟩; refine ⟨m,fun h ↦ ne ?_⟩; linear_combination -h.2
      · rintro ⟨m,h⟩; refine ⟨m,fun same ↦ h ⟨m,?_⟩⟩; linear_combination -same
    dsimp only [err]; rw [eq]
    exact card_sdiff_of_subset (show agreementSites S t z (a-c) (b-d) ⊆ S from filter_subset ..)
  have criterion : shared ↔ ∃ a b : F,need≤(agreementSites S t z a b).card := by
    constructor
    · rintro ⟨a,b,c,d,r,l,h⟩; have small := (balls _ _).mp ⟨r,l,h⟩; rw [dist] at small
      exact ⟨a-c,b-d,by dsimp [need]; omega⟩
    · rintro ⟨a,b,big⟩; refine ⟨a,b,0,0,(balls _ _).mpr ?_⟩
      rw [dist,sub_zero,sub_zero]; dsimp [need] at big; omega
  refine ⟨criterion,?_⟩; constructor
  · intro h; obtain ⟨a,b,big⟩ := criterion.mp h; by_cases sm : need≤1; · exact Or.inl sm
    obtain ⟨i,mi,j,mj,ne⟩ := one_lt_card.mp (show 1<(agreementSites S t z a b).card by omega)
    obtain ⟨si,vi⟩ := mem_filter.mp mi; obtain ⟨sj,vj⟩ := mem_filter.mp mj
    have diff : t j-t i≠0 := sub_ne_zero.mpr (fun eq ↦ ne (tags si sj eq.symm))
    have ka : k i j=a := by dsimp [k]; rw [div_eq_iff diff,vi,vj]; ring
    exact Or.inr ⟨i,si,j,sj,ne,by rwa [ka,vi,add_sub_cancel_left]⟩
  · intro h; apply criterion.mpr; rcases h with sm|⟨i,_,j,_,_,v⟩
    · rcases S.eq_empty_or_nonempty with empty|⟨i,hi⟩
      · exact ⟨0,0,by dsimp [need]; simp [empty]⟩
      · exact ⟨0,z i,sm.trans (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,by simp⟩⟩)⟩
    · exact ⟨_,_,v⟩

end MathlibExt.InformationTheory.AffineDriftWordConsensus
