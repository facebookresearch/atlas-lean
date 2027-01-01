/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Closed tape patrols for monotone coverage quotas -/

@[expose] public section
namespace TapePatrol
open Finset

/-- **A position is the start plus the signed displacement of the chosen prefix of unit moves.**
True means right and false means left. A clock beyond the end uses the whole word.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3, and doubly-infinite tapes, p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the unit movements of the tape head. Defined here. -/
def pos (h : Int) (s : List Bool) (i : Nat) :=
  h+((s.take i).count true : Int)-((s.take i).count false : Int)

/-- **The visited set includes the positions at time zero and at the end of the walk.**
A cell visited repeatedly still contributes only one distinct address.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3, and doubly-infinite tapes, p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes a head visiting tape cells. Defined here. -/
def seen (h : Int) (s : List Bool) := (range (s.length+1)).image (pos h s)

/-- **A closed patrol is feasible exactly when an affordable interval meets the requirement.**
Let `P` be preserved by adding visited cells, for instance simultaneous quotas in overlapping
sets. There must be endpoints `l ≤ h ≤ r` with `2 * (r - l) ≤ B` and `P` true of the entire
integer interval `[l,r]`. Each such interval is realized from `h` at exactly that cost, with
no visits outside it.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3, and doubly-infinite tapes, p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
unit moves and the two-sided tape. Proved here. -/
theorem patrol (h : Int) (P : Finset Int → Prop) (up : ∀ A B, A ⊆ B → P A → P B) (B : Nat) :
    ((∃ s : List Bool,s.length≤B ∧ pos h s s.length=h ∧ P (seen h s)) ↔
      ∃ l r : Int,l≤h ∧ h≤r ∧ 2*(r-l)≤B ∧ P (Icc l r)) ∧
    ∀ l r : Int,l≤h → h≤r → ∃ s : List Bool,(s.length : Int)=2*(r-l) ∧
      pos h s s.length=h ∧ seen h s=Icc l r := by
  have initial (s) : h ∈ seen h s := mem_image.mpr ⟨0,by simp,by simp [pos]⟩
  have halves (v : List Bool) : v.count true+v.count false=v.length := by
    induction v with | nil => rfl | cons a v ih => cases a <;> simp <;> omega
  have span (s : List Bool) (closed : pos h s s.length=h) (a b : Int) (am : a ∈ seen h s)
      (bm : b ∈ seen h s) : 2*(b-a)≤s.length := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp am; obtain ⟨j,_,rfl⟩ := mem_image.mp bm
    have half := halves s; simp only [pos,List.take_length] at closed
    have mon (u v) (le : u≤v) (c : Bool) : (s.take u).count c≤(s.take v).count c := by
      have sub := List.take_sublist (l:=s.take v) u
      rw [List.take_take,min_eq_left le] at sub; exact sub.count_le _
    have li := (List.take_sublist (l:=s) i).count_le false
    have rj := (List.take_sublist (l:=s) j).count_le true
    unfold pos; rcases le_total i j with le|le
    · have := mon i j le false; omega
    · have := mon j i le true; omega
  have realize (l r : Int) (lh : l≤h) (hr : h≤r) : ∃ s : List Bool,(s.length : Int)=2*(r-l) ∧
      pos h s s.length=h ∧ seen h s=Icc l r := by
    let L := (h-l).toNat; let R := (r-h).toNat
    have LL : (L : Int)=h-l := Int.toNat_of_nonneg (by omega)
    have RR : (R : Int)=r-h := Int.toNat_of_nonneg (by omega)
    let s := List.replicate L false++List.replicate (L+R) true++List.replicate R false
    have len : s.length=L+(L+R)+R := by simp [s,Nat.add_assoc]
    have atClock (i : Nat) : pos h s i=
        h-(min i L : Nat)+(min (i-L) (L+R) : Nat)-(min (i-(L+(L+R))) R : Nat) := by
      simp [s,pos,List.take_append,List.count_append,List.count_replicate]; omega
    refine ⟨s,by rw [len]; omega,by rw [atClock,len]; omega,?_⟩; ext a; rw [seen,mem_image,mem_Icc]
    constructor
    · rintro ⟨i,_,rfl⟩; rw [atClock]; omega
    · rintro ⟨la,ar⟩; let n := (a-l).toNat
      have NN : (n : Int)=a-l := Int.toNat_of_nonneg (by omega)
      exact ⟨L+n,mem_range.mpr (by omega),by rw [atClock]; omega⟩
  refine ⟨⟨?_,?_⟩,realize⟩
  · rintro ⟨s,bs,cl,ok⟩; let V := seen h s; have ne : V.Nonempty := ⟨h,initial s⟩
    have m := min'_mem V ne; have M := max'_mem V ne; have cap := span s cl _ _ m M
    exact ⟨V.min' ne,V.max' ne,min'_le _ _ (initial s),le_max' _ _ (initial s),by omega,
      up V _ (fun a am => mem_Icc.mpr ⟨min'_le _ _ am,le_max' _ _ am⟩) ok⟩
  · rintro ⟨l,r,lh,hr,cap,ok⟩; obtain ⟨s,len,cl,S⟩ := realize l r lh hr
    exact ⟨s,by omega,cl,S ▸ ok⟩

end TapePatrol
