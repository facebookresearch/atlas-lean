/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Dist
public import MathlibExt.Combinatorics.IntervalLabelSpectrum
import Mathlib.Tactic

/-! # Binary words from distances to the nearest opposite symbol -/

@[expose] public section
namespace OppositeGap
open Finset

/-- **A position detects an opposite bit within the chosen radius.**
The word occupies positions zero through $n$. A constant word never returns a
positive reading, at any radius.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
indexed binary words. The threshold distance readout is local. Defined here. -/
def near (x : Nat → Bool) (n i r : Nat) := ∃ j ≤ n,Nat.dist i j ≤ r ∧ x j≠x i

/-- **A changing edge is named by its left endpoint.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word positions. The mask uses `MathlibExt.Combinatorics.IntervalLabelSpectrum.changes`
on the restriction of the word to its first $n+1$ positions. -/
abbrev mask (n : Nat) (x : Nat → Bool) :=
  MathlibExt.Combinatorics.IntervalLabelSpectrum.changes (n := n) (fun i => x i.val)

private theorem mask_eq (n : Nat) (x : Nat → Bool) :
    mask n x = (range n).filter (fun i => x i≠x (i+1)) := by
  ext i
  simp only [mask, MathlibExt.Combinatorics.IntervalLabelSpectrum.changes, mem_filter, mem_range]
  by_cases hi : i < n
  · rw [min_eq_left hi.le, min_eq_left (Nat.succ_le_iff.mpr hi)]
  · simp [hi]

/-- **The boundary sites are both ends of every changing edge.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
adjacent positions. The boundary-site set is local. Defined here. -/
def sites (E : Finset Nat) := E ∪ E.image (·+1)

private theorem member {E : Finset Nat} {k : Nat} : k ∈ sites E ↔ k ∈ E ∨ ∃ j ∈ E,j+1=k := by
  simp [sites]

private theorem cross (x : Nat → Bool) a b (le : a ≤ b) (ne : x a ≠ x b) :
    ∃ j,a≤j ∧ j < b ∧ x j≠x (j+1) := by
  induction b,le using Nat.le_induction with
  | base => contradiction
  | succ b le ih => by_cases h : x b=x (b+1)
                    · obtain ⟨j,l,r,e⟩ := ih (fun z => ne (z.trans h)); exact ⟨j,l,by omega,e⟩
                    · exact ⟨b,le,by omega,h⟩

private theorem threshold x n i r (le : i ≤ n) : near x n i (r+1) ↔
    ∃ j ∈ sites (mask n x),Nat.dist i j ≤ r := by
  rw [mask_eq]
  constructor
  · rintro ⟨z,zn,d,ne⟩; dsimp [Nat.dist] at d; by_cases h : i≤z
    · obtain ⟨j,jl,jz,e⟩ := cross x i z h ne.symm
      exact ⟨j,member.mpr (Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),e⟩)),by
        dsimp [Nat.dist]; omega⟩
    · obtain ⟨j,jl,ji,e⟩ := cross x z i (by omega) ne
      exact ⟨j+1,member.mpr (Or.inr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),e⟩,rfl⟩),by
        dsimp [Nat.dist]; omega⟩
  · rintro ⟨j,jm,d⟩; dsimp [Nat.dist] at d; rcases member.mp jm with m|⟨a,m,rfl⟩
    · obtain ⟨jl,e⟩ := mem_filter.mp m; have b := mem_range.mp jl; by_cases h : x j=x i
      · exact ⟨j+1,by omega,by dsimp [Nat.dist]; omega,fun z => e (h.trans z.symm)⟩
      · exact ⟨j,by omega,by dsimp [Nat.dist]; omega,h⟩
    · obtain ⟨al,e⟩ := mem_filter.mp m; have b := mem_range.mp al; by_cases h : x (a+1)=x i
      · exact ⟨a,by omega,by dsimp [Nat.dist]; omega,fun z => e (z.trans h.symm)⟩
      · exact ⟨a+1,by omega,by dsimp [Nat.dist]; omega,h⟩

private def word (E : Finset Nat) : Nat → Bool
  | 0 => false | i+1 => if i ∈ E then !(word E i) else word E i

private theorem realize n E (sub : E ⊆ range n) : mask n (word E)=E := by
  ext i; simp only [mask_eq,mem_filter]; by_cases h : i ∈ E
  · simp [h,sub h,word]
  · simp [h,word]

/-- **Four consecutive boundary sites are exactly the obstruction to reconstruction.**
The radius-one sites determine all nearest-opposite distances. With the initial
bit fixed, possible words correspond to changing-edge masks covering exactly those
sites. There is only one such mask precisely when the boundary sites never include
four consecutive positions. Without an initial anchor, complementation is invisible.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
finite words. The distance-fiber and uniqueness tests are local. Proved here. -/
theorem fiber (n : Nat) (x : Nat → Bool) :
    let B := sites (mask n x)
    let same := fun y => ∀ i ≤ n,∀ r,near x n i r ↔ near y n i r
    (∀ y,same y ↔ sites (mask n y)=B) ∧
      ((∀ y,same y → mask n y=mask n x) ↔ ¬∃ j,j ∈ B ∧ j+1 ∈ B ∧ j+2 ∈ B ∧ j+3 ∈ B) := by
  classical
  intro B same
  have bound y k (m : k ∈ sites (mask n y)) : k≤n := by
    rcases member.mp m with e|⟨j,e,rfl⟩ <;> have h := mem_range.mp (mem_filter.mp e).1 <;> omega
  have one y i (hi : i ≤ n) : near y n i 1 ↔ i ∈ sites (mask n y) := by
    rw [threshold y n i 0 hi]; constructor
    · rintro ⟨j,m,d⟩; dsimp [Nat.dist] at d; have eq : j=i := by omega
      exact eq ▸ m
    · intro m; exact ⟨i,m,by simp⟩
  have eq' y : same y ↔ sites (mask n y)=B := by
    constructor
    · intro h; ext i; by_cases le : i ≤ n
      · exact ((one y i le).symm.trans ((h i le 1).symm.trans (one x i le)))
      · exact ⟨fun m => (le (bound y i m)).elim,fun m => (le (bound x i m)).elim⟩
    · intro e i le r; cases r with
      | zero => have zero (v : Nat → Bool) : ¬near v n i 0 := by
                   rintro ⟨j,_,d,ne⟩; dsimp [Nat.dist] at d
                   exact ne (congrArg v (show j=i by omega))
                exact iff_of_false (zero _) (zero _)
      | succ r => rw [threshold x n i r le,threshold y n i r le,e]
  let U := (range n).filter (fun j => j ∈ B ∧ j+1 ∈ B)
  have endpoints F j (m : j ∈ F) : j ∈ sites F ∧ j+1 ∈ sites F :=
    ⟨member.mpr (Or.inl m),member.mpr (Or.inr ⟨_,m,rfl⟩)⟩
  have sub F (s : F ⊆ range n) (e : sites F=B) : F ⊆ U := by
    intro j m; have a := endpoints F j m; rw [e] at a; exact mem_filter.mpr ⟨s m,a⟩
  have su : sites U=B := by
    ext j; constructor
    · intro m; rcases member.mp m with h|⟨a,h,rfl⟩
      · exact (mem_filter.mp h).2.1
      · exact (mem_filter.mp h).2.2
    · intro m; have sm := sub (mask n x) (filter_subset ..) rfl
      rcases member.mp m with h|⟨a,h,rfl⟩
      · exact (endpoints _ _ (sm h)).1
      · exact (endpoints _ _ (sm h)).2
  refine ⟨eq',?_⟩; constructor
  · rintro unique ⟨j,a,b,c,d⟩; have large := bound x (j+3) d
    have inside k (lt : k < n) (m : k ∈ B ∧ k+1 ∈ B) : k ∈ U := mem_filter.mpr ⟨mem_range.mpr lt,m⟩
    have le := inside j (by omega) ⟨a,b⟩; have mid := inside (j+1) (by omega) ⟨b,c⟩
    have ri := inside (j+2) (by omega) ⟨c,d⟩
    have alt : sites (U.erase (j+1))=sites U := by
      ext k; simp only [member,mem_erase]; constructor
      · grind
      · rintro (h|⟨i,m,rfl⟩)
        · by_cases e : k=j+1; · exact Or.inr ⟨j,⟨by omega,le⟩,e.symm⟩
          exact Or.inl ⟨e,h⟩
        · by_cases e : i=j+1; · subst i; exact Or.inl ⟨by omega,ri⟩
          exact Or.inr ⟨i,⟨e,m⟩,rfl⟩
    have force F (s : F ⊆ range n) (e : sites F=B) : F=mask n x := by
      have v := unique (word F) ((eq' _).2 (by rw [realize _ _ s,e])); rwa [realize _ _ s] at v
    have h := (force _ ((erase_subset ..).trans (filter_subset ..)) (alt.trans su)).trans
      (force _ (filter_subset ..) su).symm
    exact notMem_erase (j+1) U (h ▸ mid)
  · intro no y eq
    have all' F (s : F ⊆ range n) (e : sites F=B) : F=U := by
      apply Subset.antisymm (sub F s e); intro j m; by_contra missing
      obtain ⟨a,b⟩ := (mem_filter.mp m).2; rw [←e] at a b
      obtain ⟨i,im,rfl⟩ := (member.mp a).resolve_left missing
      have right : i+2 ∈ F := (member.mp b).resolve_right (by
        rintro ⟨k,km,h⟩; exact missing (by convert km using 1; omega))
      apply no; refine ⟨i,?_,?_,?_,?_⟩ <;> rw [←e]
      exacts [(endpoints _ _ im).1,(endpoints _ _ im).2,
        (endpoints _ _ right).1,(endpoints _ _ right).2]
    exact (all' _ (filter_subset ..) ((eq' _).1 eq)).trans (all' _ (filter_subset ..) rfl).symm

end OppositeGap
