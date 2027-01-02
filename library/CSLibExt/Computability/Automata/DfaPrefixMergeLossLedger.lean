/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # First collisions of starting states along a deterministic input -/

@[expose] public section
namespace MergeClock
open Finset

/-- **The endpoint fiber records which allowed starts currently share a given state.**
The map may describe a prefix of the run. Each start is counted once, independently
of the number of times its trajectory visits a state.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
deterministic runs. Defined here. -/
def fiber {Q : Type*} [DecidableEq Q] (S : Finset Q) (p : Q → Q) (u : Q) :=
  S.filter (fun x => p x=u)

/-- **The fresh pairs agree after one more application of a map, but not before it.** Pairs are
ordered. The diagonal does not contribute and pairs already merged at an earlier time do not
reappear.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
deterministic transitions. Defined here. -/
def fresh {Q : Type*} [DecidableEq Q] (S : Finset Q) (p d : Q → Q) :=
  (S ×ˢ S).filter (fun z => p z.1≠p z.2 ∧ d (p z.1)=d (p z.2))

/-- **The clock lists the number of newly merged ordered pairs at each letter.**
Its initial map can represent an already processed prefix or simply the identity map.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives the
evaluation of a word. Defined here. -/
def clock {A Q : Type*} [DecidableEq Q] (M : DFA A Q) (S : Finset Q) :
    List A → (Q → Q) → List Nat
  | [],_ => []
  | a::s,p =>
    let d := fun q => M.step q a
    (fresh S p d).card::clock M S s (d ∘ p)

/-- **Each clock tick is a sum of cross-fiber products and the clock accounts for every loss.** For
an arbitrary prefix map, the next tick combines precisely the distinct predecessor fibers with a
common successor. Starting with distinct states, the sum of the ticks plus the number of starts
equals the number of ordered pairs of starts that end in the same state. This applies to a fixed
word and does not assert existence of a synchronizing word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
specifies deterministic word actions. Proved here. -/
theorem account {A Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA A Q) (S : Finset Q)
    (w : List A) :
    (∀ p d,(fresh S p d).card=∑ z : Q × Q,if z.1≠z.2 ∧ d z.1=d z.2 then
      (fiber S p z.1).card*(fiber S p z.2).card else 0) ∧
    (clock M S w id).sum+S.card=
      ((S ×ˢ S).filter (fun z => M.evalFrom z.1 w=M.evalFrom z.2 w)).card := by
  classical
  let pairs (p : Q → Q) := (S ×ˢ S).filter (fun z => p z.1=p z.2)
  constructor
  · intro p d; let proj (z : Q × Q) := (p z.1,p z.2)
    rw [card_eq_sum_card_fiberwise (f:=proj) (t:=univ) (fun _ _ => mem_univ _)]
    apply sum_congr rfl; rintro ⟨u,v⟩ _; by_cases h : u≠v ∧ d u=d v
    · rw [ite_eq_left h,←card_product]; congr 1; ext ⟨x,y⟩
      simp [fresh,fiber,proj]; grind
    · rw [ite_eq_right h,card_eq_zero]; ext ⟨x,y⟩; simp [fresh,proj]; grind
  · have tick (p d : Q → Q) : (fresh S p d).card+(pairs p).card=(pairs (d ∘ p)).card := by
      have dis : Disjoint (fresh S p d) (pairs p) := by
        apply disjoint_left.mpr; simp [fresh,pairs]; grind
      rw [←card_union_of_disjoint dis]; congr 1; ext ⟨x,y⟩; simp [fresh,pairs]; grind
    have total (s : List A) (p : Q → Q) : (clock M S s p).sum+(pairs p).card=
        (pairs (fun x => M.evalFrom (p x) s)).card := by
      induction s generalizing p with
      | nil => simp [clock]
      | cons a s ih => let d := fun q => M.step q a
                       have l := tick p d; have r := ih (d ∘ p)
                       change ( (fresh S p d).card::clock M S s (d ∘ p)).sum+_=_
                       change _=(pairs (fun x => M.evalFrom ((d ∘ p) x) s)).card
                       simp only [List.sum_cons]; rw [←r]; omega
    have diag : pairs id=S.image (fun x => (x,x)) := by ext ⟨x,y⟩; simp [pairs]; grind
    have size : (pairs id).card=S.card := by
      rw [diag,card_image_of_injective]; intro x y eq; exact congrArg Prod.fst eq
    change _=(pairs (fun x => M.evalFrom (id x) w)).card
    simpa only [size] using total w id

end MergeClock
