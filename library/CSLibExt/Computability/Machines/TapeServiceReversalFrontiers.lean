/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-! # Interval service by a tape head with a reversal budget -/

@[expose] public section
namespace TurnFront
open Finset

/-- **A leg serves its requested interval without reversing its assigned direction.**
Requests are recorded latest first. The allowance is an upper bound: an unchanged
direction does not consume it, and a change costs one even if that leg has length zero.
The initial point and initial direction are supplied separately.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, unit tape motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
unit tape travel. The service schedule is local. Defined here. -/
inductive Serves (s : Int) (initial : Bool) : List (Int × Int) → Bool → Nat → Int → Prop where
  | start (k) : Serves s initial [] initial k s
  | leg {rs prev k x} (box : Int × Int) (dir : Bool) (z : Int) (budget : Nat) :
      Serves s initial rs prev k x → k+(if dir=prev then 0 else 1) ≤ budget →
      box.1 ≤ z → z ≤ box.2 → (if dir then x ≤ z else z ≤ x) →
      Serves s initial (box::rs) dir budget z

/-- **A frontier is a closed interval of terminal addresses, or empty if no schedule fits.**
For a right-going leg only the smallest eligible predecessor endpoint matters. For a
left-going leg only the largest matters. Eligible predecessor directions are the same
direction and, when one turn can be spent, its opposite. Empty request intervals are
permitted and correctly kill the frontier.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, unit tape motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies a
head position. This reversal frontier is local. Defined here. -/
def frontier (s : Int) (initial : Bool) : List (Int × Int) → Bool → Nat → Finset Int
  | [],d,_ => if d=initial then {s} else ∅
  | box::rs,d,k =>
    let past := frontier s initial rs d k ∪ (if k=0 then ∅ else frontier s initial rs (!d) (k-1))
    if h : past.Nonempty then
      if d then Icc (max box.1 (past.min' h)) box.2 else Icc box.1 (min box.2 (past.max' h))
    else ∅

/-- **The two frontiers realize every endpoint between their sharp bounds.**
For a prescribed terminal address and final direction, membership is equivalent to
existence of an actual sequence of monotone service legs with the stated budget.
Whenever such a sequence exists, the least budget can already be found among zero
through the number of requests, including a charged change from the initial direction.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, unit tape motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives unit
tape motion. The resource characterization is local. Proved here. -/
theorem endpoint (s : Int) (i : Bool) (rs : List (Int × Int)) :
    (∀ d k z,z ∈ frontier s i rs d k ↔ Serves s i rs d k z) ∧
    ∀ d z,(∃ k,Serves s i rs d k z) → ∃ k ≤ rs.length,z ∈ frontier s i rs d k ∧
      ∀ b,z ∈ frontier s i rs d b ↔ k ≤ b := by
  have raise {qs d k z} (ok : Serves s i qs d k z) {b} (le : k ≤ b) : Serves s i qs d b z := by
    cases ok with
    | start => exact .start _
    | leg box dir x _ src bound lo hi move => exact .leg box _ _ b src (bound.trans le) lo hi move
  have cap {qs d k z} (ok : Serves s i qs d k z) : Serves s i qs d qs.length z := by
    induction ok with
    | start => exact .start _
    | leg box dir x _ _ _ lo hi move ih =>
      exact .leg box dir x _ ih (by split_ifs <;> simp) lo hi move
  have test (qs) (d k z) : z ∈ frontier s i qs d k ↔ Serves s i qs d k z := by
    induction qs generalizing d k z with
    | nil => constructor
             · intro m; dsimp [frontier] at m; split_ifs at m with e
               · subst d; obtain rfl := mem_singleton.mp m; exact .start _
               · simp at m
             · intro h; cases h; simp [frontier]
    | cons box qs ih =>
      let P := frontier s i qs d k ∪ (if k=0 then ∅ else frontier s i qs (!d) (k-1))
      have ends : z ∈ frontier s i (box::qs) d k ↔ box.1 ≤ z ∧ z ≤ box.2 ∧
          ∃ x ∈ P,if d then x ≤ z else z ≤ x := by
        rw [frontier]; change (z ∈ (if h : P.Nonempty then _ else _)) ↔ _
        by_cases non : P.Nonempty
        · rw [dite_eq_left non]; cases d <;>
            simp only [Bool.false_eq_true,ite_true,ite_false,mem_Icc] <;> constructor
          · rintro ⟨lo,hi⟩
            exact ⟨lo,le_trans hi (min_le_left ..),_,max'_mem _ non,hi.trans (min_le_right ..)⟩
          · rintro ⟨lo,hi,x,xm,le⟩; exact ⟨lo,le_min hi (le.trans (le_max' _ _ xm))⟩
          · rintro ⟨lo,hi⟩
            exact ⟨(le_max_left ..).trans lo,hi,_,min'_mem _ non,(le_max_right ..).trans lo⟩
          · rintro ⟨lo,hi,x,xm,le⟩; exact ⟨max_le lo ((min'_le _ _ xm).trans le),hi⟩
        · rw [dite_eq_right non,not_nonempty_iff_eq_empty.mp non]; simp
      rw [ends]; constructor
      · rintro ⟨lo,hi,x,xm,move⟩; rcases mem_union.mp xm with same|other
        · exact .leg box d z k ((ih ..).1 same) (by simp) lo hi move
        · by_cases zero : k=0
          · simp [zero] at other
          · rw [ite_eq_right zero] at other
            exact .leg box d z k ((ih ..).1 other) (by cases d <;> simp <;> omega) lo hi move
      · intro h; cases h with | @leg _ prev cost x _ _ _ _ src bound lo hi move =>
          refine ⟨lo,hi,x,?_,move⟩; by_cases e : d=prev
          · subst prev; apply mem_union_left; apply (ih ..).2 (raise src (by simpa using bound))
          · have p : prev=(!d) := by cases prev <;> cases d <;> simp_all
            have room : cost+1 ≤ k := by simpa [e] using bound
            apply mem_union_right; rw [ite_eq_right (by omega : k≠0),←p]
            exact (ih ..).2 (raise src (by omega))
  refine ⟨test rs,?_⟩; intro d z ⟨_,fit⟩
  let K := (range (rs.length+1)).filter (fun k => z ∈ frontier s i rs d k)
  have m : rs.length ∈ K := mem_filter.mpr ⟨by simp,(test ..).2 (cap fit)⟩
  let k := K.min' ⟨_,m⟩; have km : k ∈ K := min'_mem ..
  obtain ⟨range',fm⟩ := mem_filter.mp km; have bound := mem_range.mp range'
  refine ⟨k,by omega,fm,?_⟩; intro b; constructor
  · intro bm; by_cases small : b ≤ rs.length
    · exact min'_le _ _ (mem_filter.mpr ⟨mem_range.mpr (by omega),bm⟩)
    · omega
  · intro le; exact (test ..).2 (raise ((test ..).1 fm) le)

/-- **Every symbolic service leg expands to unit head moves with no reversal inside the leg.**
An empty move list realizes a zero-length leg in either direction. For a nonempty
leg its length is exactly the distance between the two service addresses.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, unit tape motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
single-cell changes of position. The leg expansion is local. Proved here. -/
theorem unitLeg (x y : Int) (dir : Bool) : (if dir then x ≤ y else y ≤ x) ↔
    ∃ steps : List Bool,(∀ b ∈ steps,b=dir) ∧ steps.length=(y-x).natAbs ∧
      x+(steps.map (fun b => if b then (1:Int) else -1)).sum=y := by
  have constant (steps : List Bool) (h : ∀ b ∈ steps,b=dir) :
      steps=List.replicate steps.length dir :=
    List.eq_replicate_iff.mpr ⟨rfl,h⟩
  constructor
  · intro move; refine ⟨List.replicate (y-x).natAbs dir,by simp,by simp,?_⟩
    clear constant; cases dir
    · change y ≤ x at move
      simp [List.sum_replicate,abs_of_nonpos (sub_nonpos.mpr move)]
    · change x ≤ y at move
      simp [List.sum_replicate,abs_of_nonneg (sub_nonneg.mpr move)]
  · rintro ⟨steps,h,sz,e⟩; have z := constant steps h; rw [sz] at z; rw [z] at e
    cases dir <;> simp [List.sum_replicate] at e ⊢ <;>
      linarith [abs_nonneg (y-x)]

end TurnFront
