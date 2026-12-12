/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! # Outgroup observations on a parse with prescribed leaf order -/

@[expose] public section
namespace OutgroupCut

/-- **A permitted cut keeps the designated pair together while all three leaves are still present.**
The current leaf interval runs from the lower endpoint up to but excluding the upper
endpoint. At a fork the boundary is the index of the first right leaf. Once the
outgroup leaves the interval, that report imposes no further restriction.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
ordered binary parses. The qualitative leaf tests are local. Defined here. -/
def Safe (r : Nat → Nat → Nat → Prop) (l u c : Nat) :=
  ∀ i j k, r i j k → l ≤ i → i < u → l ≤ j → j < u → l ≤ k → k < u → (i < c ↔ j < c)

/-- **A realizing parse splits at permitted boundaries until only single leaves remain.**
The empty interval is admitted as the empty input. For triples of distinct named
leaves, the condition means that the pair shares a subtree excluding its outgroup.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
binary tree shapes. The constrained interval parse is local. Defined here. -/
inductive Parses (r : Nat → Nat → Nat → Prop) : Nat → Nat → Prop
  | leaf {l u} : u≤l+1 → Parses r l u
  | fork {l c u} : l<c → c<u → Safe r l u c → Parses r l c → Parses r c u → Parses r l u

/-- **A blocked subinterval is the only obstruction to a parse obeying the outgroup observations.**
It is not sufficient to check just the whole interval. Conversely, once every
nonsingleton subinterval passes, every permitted cut can serve as the first cut,
with no backtracking required on either child.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
binary parses. The local obstruction and choice theorem are local. Proved here. -/
theorem obstruction (r : Nat → Nat → Nat → Prop) (l u : Nat) :
    let test := fun a b => ∃ c,a<c ∧ c<b ∧ Safe r a b c
    let every := fun l u => ∀ a b,l≤a → b≤u → a+1<b → test a b
    (Parses r l u ↔ every l u) ∧ (every l u → ∀ c,l<c → c<u → Safe r l u c →
        Parses r l c ∧ Parses r c u) := by
  intro test every
  have need {x y} (p : Parses r x y) : every x y := by
    induction p with
    | leaf h => intro a b xa by' big; omega
    | @fork x c y _ _ safe _ _ left right =>
      intro a b xa by' big; by_cases h : b≤c
      · exact left a b xa h big
      · by_cases t : c≤a
        · exact right a b t by' big
        · refine ⟨c,by omega,by omega,?_⟩
          intro i j k req ai ib aj jb ak kb
          exact safe i j k req (xa.trans ai) (ib.trans_le by') (xa.trans aj) (jb.trans_le by')
            (xa.trans ak) (kb.trans_le by')
  have build (d x y : Nat) (eq : y-x=d) (ok : every x y) : Parses r x y := by
    induction d using Nat.strong_induction_on generalizing x y with
    | ind d ih =>
      by_cases small : y≤x+1; · exact .leaf small
      obtain ⟨c,xc,cy,safe⟩ := ok x y le_rfl le_rfl (by omega)
      exact .fork xc cy safe (ih (c-x) (by omega) x c rfl
        (fun a b v w big => ok a b v (w.trans cy.le) big))
        (ih (y-c) (by omega) c y rfl (fun a b v w big => ok a b (xc.le.trans v) w big))
  exact ⟨⟨need,build _ _ _ rfl⟩,fun ok c xc cy _ =>
    ⟨build _ _ _ rfl (fun a b v w big => ok a b v (w.trans cy.le) big),
     build _ _ _ rfl (fun a b v w big => ok a b (xc.le.trans v) w big)⟩⟩

end OutgroupCut
