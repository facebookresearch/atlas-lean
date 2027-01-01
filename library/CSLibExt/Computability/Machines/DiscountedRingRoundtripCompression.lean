/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Compressing round trips on an asymmetric toll ring -/

@[expose] public section
namespace RingFare
open Finset

/-- **A round trip chooses the cheaper direction independently on its outward and return leg.**
The set of crossed links in clockwise order is the arc between its endpoints.
Its complement gives the other side of the ring. The two toll lists may differ.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
addressed tape moves. The ring readout is local. Defined here. -/
def fare {I : Type*} [Fintype I] [DecidableEq I] (a b : I → Nat) (X : Finset I) :=
  min (∑ i ∈ X,a i) (∑ i ∈ Xᶜ,b i)+min (∑ i ∈ X,b i) (∑ i ∈ Xᶜ,a i)

/-- **Neighbor round trips and the measured diameter determine every monitored ring round trip.**
For any monitored family containing each singleton arc, save one bill per link and
the supremum of the bills, taken as zero for the empty family. To recover any monitored bill,
sum the neighbor readings separately on its two sides and take the smaller of those sums and
the saved supremum. Consequently equivalence of two directed toll systems on that family
can be checked on this compressed record even when a neighboring round trip itself
uses a cheaper route around the rest of the ring. Nonnegative tolls may vanish.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape addresses. The asymmetric round-trip compression is local. Proved here. -/
theorem compress {I : Type*} [Fintype I] [DecidableEq I] (E : Finset (Finset I))
    (adj : ∀ i : I, {i} ∈ E) (a b : I → Nat) :
    let d := fun i => fare a b {i}
    let D := E.sup (fare a b)
    (∀ X ∈ E,fare a b X=min D (min (∑ i ∈ X,d i) (∑ i ∈ Xᶜ,d i))) ∧
      ∀ A B : I → Nat,(∀ X ∈ E,fare A B X=fare a b X) ↔
        (∀ i,fare A B {i}=d i) ∧ E.sup (fare A B)=D := by
  intro d D
  have law (A B : I → Nat) : ∀ X ∈ E,fare A B X=min (E.sup (fare A B))
      (min (∑ i ∈ X,fare A B {i}) (∑ i ∈ Xᶜ,fare A B {i})) := by
    let s:=fun i => A i+B i; let L:=min (∑ i,A i) (∑ i,B i)
    have raw X : fare A B X=min L (min (∑ i ∈ X,s i) (∑ i ∈ Xᶜ,s i)) := by
      have l:=sum_compl_add_sum X A; have r:=sum_compl_add_sum X B
      dsimp [fare,s,L]; rw [sum_add_distrib,sum_add_distrib]; omega
    have one i : fare A B {i}=min L (min (s i) (∑ k ∈ ({i}:Finset I)ᶜ,s k)) := by simp [raw]
    have side (X : Finset I) : fare A B X≤∑ i ∈ X,fare A B {i} := by
      by_cases all : ∀ i ∈ X,fare A B {i}=s i
      · rw [sum_congr rfl all,raw]; exact (min_le_right ..).trans (min_le_left ..)
      · push Not at all; obtain ⟨i,im,ne⟩:=all
        have sub : Xᶜ⊆({i}:Finset I)ᶜ := by intro j m; simp at *; grind
        have le := sum_le_sum_of_subset_of_nonneg (f:=s) sub (fun _ _ _ => Nat.zero_le _)
        have own := single_le_sum (f:=fun j => fare A B {j}) (fun _ _ => Nat.zero_le _) im
        have h:=one i; rw [raw X]; omega
    intro X xm; have l:=side X; have r:=side Xᶜ
    have eq : fare A B Xᶜ=fare A B X := by rw [raw,raw,compl_compl,min_comm (∑ i ∈ Xᶜ,s i)]
    rw [eq] at r; have mx : E.sup (fare A B)≤L := Finset.sup_le (fun Y _ => by rw [raw]; omega)
    have small (Y : Finset I) : (∑ j ∈ Y,fare A B {j})≤∑ j ∈ Y,s j := by
      apply sum_le_sum; intro j _; rw [one]; omega
    have ux:=small X; have uy:=small Xᶜ; have lo:=le_sup (f:=fare A B) xm
    rw [raw X] at *; omega
  refine ⟨law a b,?_⟩; intro A B; constructor
  · intro eq; refine ⟨fun i => eq _ (adj i),?_⟩
    apply le_antisymm <;> apply Finset.sup_le <;> intro X m
    · rw [eq _ m]; exact le_sup m
    · rw [←eq _ m]; exact le_sup m
  · rintro ⟨eq,cap⟩ X m; rw [law A B X m,law a b X m,cap]; simp only [eq,d,D]

/-- **Which neighbor bills and measured diameter can occur with nonnegative integer tolls?**
For a nonempty monitored family containing each singleton arc, each neighboring bill
must fit under the diameter and the other neighboring bills combined. At least one
monitored arc must have both its side totals at least the diameter. These conditions
suffice: the combined toll at each link can be taken equal to its measured bill, and
the entire clockwise budget equal to the reported diameter. No unobserved integral
splitting test is needed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape addresses. The realization criterion is local. Proved here. -/
theorem realize {I : Type*} [Fintype I] [DecidableEq I] (E : Finset (Finset I))
    (family : E.Nonempty) (adj : ∀ i : I, {i} ∈ E) (d : I → Nat) (D : Nat) :
    (∃ a b : I → Nat, (∀ i, fare a b {i} = d i) ∧ E.sup (fare a b) = D) ↔
      (∀ i, d i ≤ D ∧ d i ≤ ∑ j ∈ ({i} : Finset I)ᶜ, d j) ∧
        ∃ X ∈ E, D ≤ ∑ i ∈ X, d i ∧ D ≤ ∑ i ∈ Xᶜ, d i := by
  classical
  constructor
  · rintro ⟨a,b,edges,rfl⟩; have law:= (compress E adj a b).1
    obtain ⟨X,xm,high⟩:=exists_max_image E (fare a b) family
    have eq : E.sup (fare a b)=fare a b X := le_antisymm (Finset.sup_le high) (le_sup xm)
    constructor
    · intro i; have h:=law {i} (adj i); simp only [edges,sum_singleton] at h
      exact ⟨by omega,by omega⟩
    · refine ⟨X,xm,?_⟩; have h:=law X xm; simp only [edges,eq] at h; rw [eq]; omega
  · rintro ⟨bounds,X,xm,l,r⟩
    have room:=sum_compl_add_sum X d
    have split (F : Finset I) n (le : n≤∑ i ∈ F,d i) :
        ∃ a : I → Nat,(∀ i,a i≤d i) ∧ (∑ i ∈ F,a i)=n := by
      induction F using Finset.induction_on generalizing n with
      | empty => refine ⟨fun _ => 0,fun _ => Nat.zero_le _,?_⟩; simp_all
      | @insert c F out ih =>
        rw [sum_insert out] at le; let x:=min n (d c)
        obtain ⟨a,under,bill⟩:=ih (n-x) (by dsimp [x]; omega)
        let g:=fun i => if i=c then x else a i; refine ⟨g,?_,?_⟩
        · intro i; by_cases h : i=c <;> simp [g,h,x,under]
        · have s : (∑ i ∈ F,g i)=∑ i ∈ F,a i := sum_congr rfl (fun i im => by
              simp [g,show i≠c from fun e => out (e ▸ im)])
          rw [sum_insert out,s,bill]; simp [g,x]
    obtain ⟨a,le,total⟩:=split univ D (by simpa using (show D≤∑ i,d i by omega))
    let b:=fun i => d i-a i
    have each i : a i+b i=d i := by dsimp [b]; have :=le i; omega
    have combine (Y : Finset I) : (∑ i ∈ Y,a i)+(∑ i ∈ Y,b i)=∑ i ∈ Y,d i := by
      rw [←sum_add_distrib]; exact sum_congr rfl (fun i _ => each i)
    have cb:=combine univ
    have bill Y : fare a b Y=min D (min (∑ i ∈ Y,d i) (∑ i ∈ Yᶜ,d i)) := by
      have u:=sum_compl_add_sum Y a; have v:=sum_compl_add_sum Y b
      have m:=combine Y; have n:=combine Yᶜ; dsimp [fare]; omega
    refine ⟨a,b,?_,le_antisymm (Finset.sup_le fun Y _ => by rw [bill]; omega) ?_⟩
    · intro i; rw [bill,sum_singleton]; have :=bounds i; omega
    · apply le_trans _ (le_sup (f:=fare a b) xm); rw [bill]; omega

end RingFare
