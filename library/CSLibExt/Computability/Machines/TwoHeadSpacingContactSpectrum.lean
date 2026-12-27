/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Initial spacings that produce contact between two synchronous unit heads -/

@[expose] public section
namespace HeadContact

/-- **A direction contributes a signed unit displacement on the two-sided tape.**
True moves right and false moves left. Both heads move at every tick.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, head moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
specifies unit head motion. Defined here. -/
def move (b : Bool) : Int := if b then 1 else -1

/-- **The two inventories list initial spacings giving a meeting or a simultaneous edge swap.**
The running value is the first head's displacement minus the second head's displacement.
Add the initial right-head spacing to the second displacement when comparing addresses.
The first list includes time zero. The second lists the midpoint of a relative jump of
two units, precisely the spacing making the two distinct head positions exchange places.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, head moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the individual head moves. Defined here. -/
def contacts : Int → List (Bool × Bool) → List Int × List Int
  | z,[] => ([z],[])
  | z,(a,b)::s =>
    let t := contacts (z+move a-move b) s
    (z::t.1,if a=b then t.2 else (z+move a)::t.2)

/-- **The extremes record the minimum and maximum half-displacement difference.**
An empty log has both extremes equal to the supplied starting half-difference. Each opposing
direction pair moves the half-difference by one; equal moves leave it unchanged.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, head moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
signed unit motion. Defined here. -/
def bounds : Int → List (Bool × Bool) → Int × Int
  | z,[] => (z,z)
  | z,(a,b)::s =>
    let t := bounds (z+(move a-move b)/2) s
    (min z t.1,max z t.2)

/-- **Meeting spacings fill the even lattice interval and swap spacings fill its odd interior.**
For a fixed schedule with no individual stay moves, the position lists need not be
monotone. Nevertheless every even spacing between twice the two extrema gives a meeting,
and every odd spacing strictly between them gives an actual swap. A single tick is a
swap only if both heads finish at the other's original address.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, head moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes the unit tape moves. Proved here. -/
theorem spectrum (s : List (Bool × Bool)) :
    let lo := (bounds 0 s).1
    let hi := (bounds 0 s).2
    (∀ d,d ∈ (contacts 0 s).1 ↔ d%2=0 ∧ 2*lo≤d ∧ d≤2*hi) ∧
    (∀ d,d ∈ (contacts 0 s).2 ↔ d%2=1 ∧ 2*lo<d ∧ d<2*hi) ∧
    (∀ (a b : Bool) (x y d : Int),
      (x≠y+d ∧ x+move a=y+d ∧ y+d+move b=x) ↔ a≠b ∧ d=x-y+move a) := by
  have span (z : Int) (w : List (Bool × Bool)) :
      (bounds z w).1≤z ∧ z≤(bounds z w).2 := by cases w <;> simp [bounds]
  have inv (w : List (Bool × Bool)) (z d : Int) :
      (d ∈ (contacts (2*z) w).1 ↔ d%2=0 ∧ 2*(bounds z w).1≤d ∧ d≤2*(bounds z w).2) ∧
      (d ∈ (contacts (2*z) w).2 ↔ d%2=1 ∧ 2*(bounds z w).1<d ∧ d<2*(bounds z w).2) := by
    induction w generalizing z with
    | nil => simp [contacts,bounds]; omega
    | cons p w ih =>
      obtain ⟨a,b⟩ := p; let n := z+(move a-move b)/2
      have eq : 2*z+move a-move b=2*n := by cases a <;> cases b <;> simp [move,n] <;> omega
      have step : -1≤n-z ∧ n-z≤1 := by cases a <;> cases b <;> simp [move,n]
      have inside := span n w; obtain ⟨v,e⟩ := ih n
      simp only [contacts,bounds,eq,List.mem_cons,v,←show n=z+(move a-move b)/2 from rfl]
      by_cases same : a=b
      · subst b; have en : n=z := by simp [n]
        simp only [ite_true,eq_self,e]; omega
      · have mid : z+n=2*z+move a := by cases a <;> cases b <;> simp_all [move,n] <;> omega
        have diff : n≠z := by cases a <;> cases b <;> simp_all [move,n]
        simp only [ite_eq_right same,List.mem_cons,e]; omega
  refine ⟨fun d => (inv s 0 d).1,fun d => (inv s 0 d).2,?_⟩
  intro a b x y d; cases a <;> cases b <;> simp [move] <;> omega

end HeadContact
