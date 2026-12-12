/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Minimum interval-toggle scripts writing a target on an initially blank binary tape -/

@[expose] public section
namespace ToggleTape
open Finset
open scoped symmDiff

/-- **Tape boundaries are the addresses where a bit differs from the preceding one.**
The tape starts at zero, with a virtual blank predecessor. Beyond the finite set of one
bits all cells are blank, so a last run also has a right boundary.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
addressed tape cells. Defined here. -/
def boundary (S : Finset Nat) := S ∆ S.image Nat.succ

/-- **On an initially blank tape, a script toggles cells between two endpoints, upper excluded.**
All cells start blank, and the value is the set of one bits after the whole script.
Endpoint pairs are unordered here; equal endpoints have no effect. Flipping an interval
is charged as one macro, not as a single elementary tape move.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape locations and writes. Defined here. -/
def paint : List (Nat × Nat) → Finset Nat
  | [] => ∅ | (a,b)::s => Ico (min a b) (max a b) ∆ paint s

/-- **The endpoint stream preserves multiplicity before cancellations.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
the tape model. Defined here. -/
def ends : List (Nat × Nat) → List Nat
  | [] => [] | (a,b)::s => a::b::ends s

/-- **An optimum script from the blank tape pairs the target boundaries without repetition.**
All cells start blank, and the script has to leave exactly the target set of one bits.
Every such pairing works, even with crossing or nested intervals. Conversely every
shortest script uses exactly the required boundary positions once each. Its length is
half the number of boundaries, and a blank target needs no macros.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes tape writes. Proved here. -/
theorem optimal (S : Finset Nat) :
    (∃ s,paint s=S ∧ 2*s.length=(boundary S).card) ∧
    (∀ s,paint s=S → (boundary S).card≤2*s.length) ∧
    ∀ s,paint s=S ∧ 2*s.length=(boundary S).card ↔
      (ends s).Nodup ∧ (ends s).toFinset=boundary S := by
  classical
  have edge (T : Finset Nat) (i : Nat) : i ∈ boundary T ↔
      (i ∈ T ∧ ¬∃ j,j+1=i ∧ j ∈ T) ∨ (i ∉ T ∧ ∃ j,j+1=i ∧ j ∈ T) := by
    simp [boundary,mem_symmDiff]; grind
  have recover {P Q : Finset Nat} (h : boundary P=boundary Q) : P=Q := by
    ext i; induction i with
    | zero => have eq := Finset.ext_iff.mp h 0; simpa [edge] using eq
    | succ i ih => have eq := Finset.ext_iff.mp h (i+1); simp only [edge] at eq; grind
  have zero (T : Finset Nat) : 0 ∈ boundary T ↔ 0 ∈ T := by simp [edge]
  have next (T : Finset Nat) (i : Nat) : i+1 ∈ boundary T ↔
      (i+1 ∈ T ∧ i ∉ T) ∨ (i+1 ∉ T ∧ i ∈ T) := by simp [edge]
  have lin (U V : Finset Nat) : boundary (U ∆ V)=boundary U ∆ boundary V := by
    ext i; cases i with
    | zero => simp only [zero,mem_symmDiff]
    | succ i => simp only [next,mem_symmDiff]; tauto
  have toggles (a b i : Nat) : i ∈ boundary (Ico (min a b) (max a b)) ↔
      (a=i ∧ b≠i) ∨ (a≠i ∧ b=i) := by
    cases i with
    | zero => rw [zero,mem_Ico]; omega
    | succ i => simp only [next,mem_Ico]; omega
  have parity (s : List (Nat × Nat)) (i : Nat) : i ∈ boundary (paint s) ↔ (ends s).count i%2=1 := by
    induction s with
    | nil => simp [paint,ends,boundary]
    | cons z s ih => obtain ⟨a,b⟩ := z
                     simp only [paint,lin,mem_symmDiff,toggles,ih,ends,List.count_cons,beq_iff_eq]
                     by_cases ai : a=i <;> by_cases bi : b=i <;> simp [ai,bi] <;> omega
  have len (s : List (Nat × Nat)) : (ends s).length=2*s.length := by
    induction s with | nil => rfl | cons p s ih => cases p; simp [ends,ih]; omega
  have sub (s : List (Nat × Nat)) : boundary (paint s) ⊆ (ends s).toFinset := by
    intro i m; have p := (parity s i).1 m; by_contra no; simp only [List.mem_toFinset] at no
    rw [List.count_eq_zero.mpr no] at p; contradiction
  have clean (s : List (Nat × Nat)) (nd : (ends s).Nodup) :
      boundary (paint s)=(ends s).toFinset := by
    ext i; rw [parity,List.mem_toFinset]; have le := List.nodup_iff_count_le_one.mp nd i
    rw [←List.count_pos_iff]; omega
  let rec pair (u : List Nat) (even : u.length%2=0) : ∃ s,ends s=u := by
    match u with
    | [] => exact ⟨[],rfl⟩
    | [_] => simp at even
    | a::b::v => obtain ⟨s,e⟩ := pair v (by simp at even; omega); exact ⟨(a,b)::s,by simp [ends,e]⟩
  have even : (boundary S).card%2=0 := by
    let R := S.image Nat.succ
    have sz : R.card=S.card := card_image_of_injective _ Nat.succ_injective
    have e : boundary S=(S \ R) ∪ (R \ S) := rfl
    have d : Disjoint (S \ R) (R \ S) := by apply disjoint_left.mpr; simp; tauto
    rw [e,card_union_of_disjoint d,card_sdiff,card_sdiff,inter_comm R S,sz]; omega
  obtain ⟨s,e⟩ := pair (boundary S).toList (by simpa using even)
  have nd : (ends s).Nodup := e ▸ (boundary S).nodup_toList
  have eq : paint s=S := recover (by rw [clean s nd,e,toList_toFinset])
  refine ⟨⟨s,eq,by rw [←len,e,length_toList]⟩,?_,?_⟩
  · intro v h; rw [←h,←len]; exact (card_le_card (sub v)).trans (List.toFinset_card_le ..)
  · intro v; constructor
    · rintro ⟨h,m⟩; have z := (card_le_card (sub v)); rw [h] at z
      have l := (ends v).toFinset_card_le; rw [len] at l
      have n : (ends v).Nodup :=
        (Multiset.toFinset_card_eq_card_iff_nodup (m:=(ends v : Multiset Nat))).1
        (show (ends v).toFinset.card=(ends v).length by rw [len]; omega)
      exact ⟨n,by rw [←clean v n,h]⟩
    · rintro ⟨n,h⟩; refine ⟨recover ((clean v n).trans h),?_⟩
      rw [←h,List.toFinset_card_of_nodup n,len]

end ToggleTape
