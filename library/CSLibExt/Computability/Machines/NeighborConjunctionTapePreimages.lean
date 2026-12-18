/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Snapshots consistent with conjunction probes of tape cells -/

@[expose] public section
namespace NeighborBits
open Finset

/-- **A marked-cell snapshot fits if it reproduces each reported pair conjunction.**
Two indices may report on the same pair; a self-pair is a direct cell observation.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, indexed tape cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
addressed tape cells. The paired observations are local. Defined here. -/
def Fits {I J : Type*} (a b : J → I) (y : J → Bool) (S : Finset I) :=
  ∀ j,y j=true ↔ a j ∈ S ∧ b j ∈ S

open scoped Classical in
/-- **Positive pairs force their endpoints; the remaining choices form independent sets.**
First reserve every endpoint of a true report. A false report with both endpoints
reserved forbids any preimage. Otherwise discard all neighbors of a reserved cell on
false reports. The remaining free cells may be marked in precisely those subsets
containing no entire false pair. This describes all tapes bijectively, including
isolated sites, and not only the least consistent tape.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, indexed tape cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
tape symbols and addresses. The inverse description is local. Proved here. -/
theorem classify {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (a b : J → I) (y : J → Bool) :
    let pos := (univ : Finset J).filter (fun j => y j=true)
    let must := pos.image a ∪ pos.image b
    let neg := (univ : Finset J).filter (fun j => y j=false)
    let free := (univ \ must).filter (fun i => ∀ j ∈ neg,
      (a j=i → b j ∉ must) ∧ (b j=i → a j ∉ must))
    let choices := free.powerset.filter (fun T => ∀ j ∈ neg,¬(a j ∈ T ∧ b j ∈ T))
    let tapes := (univ : Finset (Finset I)).filter (Fits a b y)
    let ok := ∀ j ∈ neg,¬(a j ∈ must ∧ b j ∈ must)
    (tapes.Nonempty ↔ ok) ∧ (ok → tapes=choices.image (must ∪ ·) ∧ tapes.card=choices.card) := by
  classical
  intro pos must neg free choices tapes ok
  have forced {S : Finset I} (h : Fits a b y S) : must ⊆ S := by
    intro i im; rcases mem_union.mp im with l|r
    · obtain ⟨j,jm,rfl⟩ := mem_image.mp l; exact ((h j).1 (mem_filter.mp jm).2).1
    · obtain ⟨j,jm,rfl⟩ := mem_image.mp r; exact ((h j).1 (mem_filter.mp jm).2).2
  have off {S : Finset I} (h : Fits a b y S) (j) (jm : j ∈ neg) : ¬(a j ∈ S ∧ b j ∈ S) := by
    intro m; have yes := (h j).2 m; have no := (mem_filter.mp jm).2; simp_all
  have extract {S : Finset I} (h : Fits a b y S) : S \ must ∈ choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩
    · intro i im; obtain ⟨sm,no⟩ := mem_sdiff.mp im
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,no⟩,?_⟩; intro j jm; constructor
      · rintro rfl m; exact off h j jm ⟨sm,forced h m⟩
      · rintro rfl m; exact off h j jm ⟨forced h m,sm⟩
    · intro j jm both; exact off h j jm ⟨(mem_sdiff.mp both.1).1,(mem_sdiff.mp both.2).1⟩
  have extend (o : ok) {T} (tm : T ∈ choices) : Fits a b y (must ∪ T) := by
    have set := mem_powerset.mp (mem_filter.mp tm).1; have edge := (mem_filter.mp tm).2
    intro j; cases e : y j with
    | true => simp only [true_iff]; have jm : j ∈ pos := by simp [pos,e]
              exact ⟨mem_union_left _ (mem_union_left _ (mem_image_of_mem _ jm)),
                mem_union_left _ (mem_union_right _ (mem_image_of_mem _ jm))⟩
    | false => simp only [Bool.false_eq_true,false_iff]; rintro ⟨a',b'⟩
               have jm : j ∈ neg := by simp [neg,e]
               rcases mem_union.mp a' with am|am <;> rcases mem_union.mp b' with bm|bm
               · exact o j jm ⟨am,bm⟩
               · exact ((mem_filter.mp (set bm)).2 j jm).2 rfl am
               · exact ((mem_filter.mp (set am)).2 j jm).1 rfl bm
               · exact edge j jm ⟨am,bm⟩
  have spec (o : ok) : tapes=choices.image (must ∪ ·) := by
    ext S; constructor
    · intro m; have h : Fits a b y S := (mem_filter.mp m).2
      exact mem_image.mpr ⟨_,extract h,by ext i; simp; grind [forced h]⟩
    · intro m; obtain ⟨T,tm,rfl⟩ := mem_image.mp m; exact mem_filter.mpr ⟨mem_univ _,extend o tm⟩
  constructor
  · constructor
    · rintro ⟨S,m⟩ j jm ⟨u,v⟩; have h : Fits a b y S := (mem_filter.mp m).2
      exact off h j jm ⟨forced h u,forced h v⟩
    · intro o; rw [spec o]; exact ⟨_,mem_image_of_mem _ (show ∅ ∈ choices by simp [choices])⟩
  · intro o; refine ⟨spec o,?_⟩; rw [spec o,card_image_of_injOn]; intro S sm T tm e
    have ls := mem_powerset.mp (mem_filter.mp sm).1; have rs := mem_powerset.mp (mem_filter.mp tm).1
    ext i; by_cases im : i ∈ must
    · have l : i ∉ S := fun h => (mem_sdiff.mp (mem_filter.mp (ls h)).1).2 im
      have r : i ∉ T := fun h => (mem_sdiff.mp (mem_filter.mp (rs h)).1).2 im; simp [l,r]
    · change must ∪ S=must ∪ T at e
      have z : i ∈ must ∪ S ↔ i ∈ must ∪ T := by rw [e]
      simpa [im] using z

/-- **Two boundary counts suffice to enumerate the inverse images along an ordinary tape segment.**
The initial bit is prescribed. A report compares that bit and the next input bit,
then moves the observation window one cell to the right. Each complete list of later
bits is counted once.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, indexed tape cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
neighboring cells. The count is local. Defined here. -/
def ways : List Bool → Bool → Nat
  | [],_ => 1 | b::s,x => (if (x && false)=b then ways s false else 0)+
      (if (x && true)=b then ways s true else 0)

/-- **The boundary recurrence counts exactly the tapes having the requested successive readouts.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, indexed tape cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
tape cells. Proved here. -/
theorem line (s : List Bool) (x : Bool) : ∃ W : Finset (List Bool),
    (∀ w,w ∈ W ↔ List.zipWith (· && ·) (x::w) w=s ∧ w.length=s.length) ∧ W.card=ways s x := by
  induction s generalizing x with
  | nil => exact ⟨{[]},fun w => by cases w <;> simp,by simp [ways]⟩
  | cons b s ih =>
    let S (c) := (ih c).choose
    let B (c) := if (x && c)=b then (S c).image (c::·) else ∅
    refine ⟨B false ∪ B true,?_,?_⟩
    · intro w; cases w with
      | nil => cases b <;> cases x <;> simp [B]
      | cons c w => cases c <;> cases b <;> cases x <;> simp [B,S,(ih _).choose_spec.1]
    · have dis : Disjoint (B false) (B true) := by
        apply disjoint_left.mpr; intro w wm wn; dsimp [B] at wm wn
        split_ifs at * <;> simp_all; grind
      rw [card_union_of_disjoint dis,ways]; dsimp only [B]; split_ifs <;>
        simp [S,card_image_of_injective _ List.cons_injective,(ih _).choose_spec.2]

end NeighborBits
