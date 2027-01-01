/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

/-! # Minimum head travel ending at home for an ordered frontier discovery log -/

@[expose] public section
namespace TapeRecord

/-- **A unit walk reports its new extreme addresses in chronological order and its last position.**
True means a right discovery, false a left discovery. Initially $l\le z\le r$ and every address
between $l$ and $r$ is already explored; a visit within that interval produces no record.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3, and doubly-infinite tapes, p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
the two-sided tape and unit head steps. Defined here. -/
def log (l r z : Int) : List Bool → List Bool × Int
  | [] => ([],z)
  | b::s =>
    let q := if b then z+1 else z-1
    if q<l then let t := log q r q s; (false::t.1,t.2)
    else if r<q then let t := log l q q s; (true::t.1,t.2)
    else log l r q s

/-- **The discovery bill charges travel to each specified new extreme and then back home.**
After each record exactly the recorded side moves one unit. The previous position need not
be an extreme when the requested list starts.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3, and doubly-infinite tapes, p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the unit-motion cost. Defined here. -/
def bill (home : Int) : List Bool → Int → Int → Int → Int
  | [],_,_,z => |z-home|
  | b::s,l,r,z => if b then |r+1-z|+bill home s l (r+1) (r+1) else
      |l-1-z|+bill home s (l-1) r (l-1)

/-- **The minimum length of a walk ending at home depends on the order of its discoveries.**
The walk is closed if it also starts at home.
For an initially explored integer interval containing the start and home, every proposed
left/right log is realizable. The bill is attained and lower-bounds every walk producing
exactly that log and finishing at home, including walks with unreported internal steps.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3, and doubly-infinite tapes, p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
two-sided tape motion. Proved here. -/
theorem minimum (home l r z : Int) (lz : l ≤ z) (zr : z ≤ r)
    (lh : l ≤ home) (hr : home ≤ r)
    (events : List Bool) :
    IsLeast {n : Int | ∃ w : List Bool,n=w.length ∧ log l r z w=(events,home)}
      (bill home events l r z) := by
  have lower (w : List Bool) (a b p : Int) (ap : a≤p) (pb : p≤b) :
      bill (log a b p w).2 (log a b p w).1 a b p≤w.length := by
    induction w generalizing a b p with
    | nil => simp [log,bill]
    | cons step w ih =>
      let q := if step then p+1 else p-1
      have motion : |q-p|=1 := by cases step <;> simp [q]
      have lip (e : List Bool) (endp) : bill endp e a b p≤1+bill endp e a b q := by
        cases e with
        | nil => have t := abs_add_le (p-q) (q-endp); rw [show p-q+(q-endp)=p-endp by ring] at t
                 simp only [bill]; rw [abs_sub_comm] at motion; omega
        | cons v e => cases v <;> simp only [bill,Bool.false_eq_true,ite_false,ite_true]
                      all_goals first
                        | have t := abs_add_le (a-1-q) (q-p)
                          rw [show a-1-q+(q-p)=a-1-p by ring] at t; omega
                        | have t := abs_add_le (b+1-q) (q-p)
                          rw [show b+1-q+(q-p)=b+1-p by ring] at t; omega
      by_cases left : q<a
      · have e : q=a-1 := by cases step <;> simp [q] at left ⊢ <;> omega
        have i := ih q b q le_rfl (by omega); change _≤((step::w).length : Int)
        simp only [log,show (if step then p+1 else p-1)=q from rfl,ite_eq_left left,bill,
          Bool.false_eq_true,ite_false,List.length_cons,Int.natCast_add,Int.cast_ofNat_Int]
        rw [←e]; omega
      · by_cases right : b<q
        · have e : q=b+1 := by cases step <;> simp [q] at right ⊢ <;> omega
          have i := ih a q q (by omega) le_rfl
          simp only [log,show (if step then p+1 else p-1)=q from rfl,ite_eq_right left,
            ite_eq_left right,bill,ite_true,List.length_cons,Int.natCast_add,Int.cast_ofNat_Int]
          rw [←e]; omega
        · have i := ih a b q (by omega) (by omega); have t := lip (log a b q w).1 (log a b q w).2
          simp only [log,show (if step then p+1 else p-1)=q from rfl,ite_eq_right left,
            ite_eq_right right,List.length_cons,Int.natCast_add,Int.cast_ofNat_Int]; omega
  have inside (a b p q : Int) (ap : a≤p) (pb : p≤b) (aq : a≤q) (qb : q≤b) :
      ∃ u : List Bool,(u.length : Int)=|p-q| ∧ ∀ w,log a b p (u++w)=log a b q w := by
    generalize h : (p-q).natAbs=n; induction n generalizing p with
    | zero => have := Int.natAbs_eq_zero.mp h; have e : p=q := by omega
              subst p; exact ⟨[],by simp,by simp⟩
    | succ n ih =>
      by_cases lt : p<q
      · obtain ⟨u,len,ok⟩ := ih (p+1) (by omega) (by omega) (by omega)
        refine ⟨true::u,?_,fun w => by simp [log,show ¬p+1<a by omega,show ¬b<p+1 by omega,ok]⟩
        simp [len,abs_of_nonpos (by omega : p+1-q≤0),abs_of_nonpos (by omega : p-q≤0)]
        omega
      · obtain ⟨u,len,ok⟩ := ih (p-1) (by omega) (by omega) (by omega)
        refine ⟨false::u,?_,fun w => by simp [log,show ¬p-1<a by omega,show ¬b<p-1 by omega,ok]⟩
        simp [len,abs_of_nonneg (by omega : 0≤p-1-q),abs_of_nonneg (by omega : 0≤p-q)]
        omega
  have attain (e : List Bool) (a b p : Int) (ap : a≤p) (pb : p≤b) (ah : a≤home) (hb : home≤b) :
      ∃ w : List Bool,(w.length : Int)=bill home e a b p ∧ log a b p w=(e,home) := by
    induction e generalizing a b p with
    | nil => obtain ⟨u,len,ok⟩ := inside a b p home ap pb ah hb
             exact ⟨u,len,by simpa [log] using ok []⟩
    | cons side e ih => cases side with
      | false => obtain ⟨u,len,ok⟩ := inside a b p a ap pb le_rfl (by omega)
                 obtain ⟨w,cost,report⟩ := ih (a-1) b (a-1) le_rfl (by omega) (by omega) hb
                 exact ⟨u++false::w,by simp [len,cost,bill,abs_of_nonneg (by omega : 0≤p-a),
                   abs_of_nonpos (by omega : a-1-p≤0)]; omega,by simp [ok,log,report]⟩
      | true => obtain ⟨u,len,ok⟩ := inside a b p b ap pb (by omega) le_rfl
                obtain ⟨w,cost,report⟩ := ih a (b+1) (b+1) (by omega) le_rfl ah (by omega)
                exact ⟨u++true::w,by simp [len,cost,bill,abs_of_nonpos (by omega : p-b≤0),
                  abs_of_nonneg (by omega : 0≤b+1-p)]; omega,
                  by simp [ok,log,report,show ¬b+1<a by omega]⟩
  obtain ⟨w,eq,ok⟩ := attain events l r z lz zr lh hr
  refine ⟨⟨w,eq.symm,ok⟩,?_⟩; rintro n ⟨u,en,hu⟩
  rw [en]; simpa [hu] using lower u l r z lz zr

end TapeRecord
