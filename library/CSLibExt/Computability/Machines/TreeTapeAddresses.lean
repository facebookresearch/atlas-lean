/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Finite address records for a binary-tree tape -/

@[expose] public section
namespace TreeTape

/-- **Serialize an initial input along the tree's left spine.**
Store the first letter at the root and each subsequent letter one left child deeper.
Addresses list the most recent branch first; false denotes descent to the left.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 11, pp. 19–20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This realizes the
input placement in the exercise. -/
def spine {A : Type*} (w : List A) : List (List Bool × A) :=
  w.zipIdx.map fun (a,n) => (List.replicate n false,a)

/-- **Look up a tree cell in a newest-first sequence of address records.**
The first matching address determines the current symbol. Return the specified blank if no
write or initial input record exists at that address. Root and deeper all-left addresses
are different lists, so leading left turns are never dropped.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 11, pp. 19–20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The finite record
representation is supplied here. -/
def cell {A : Type*} (blank : A) (p : List Bool) : List (List Bool × A) → A
  | [] => blank
  | (q,a)::rs => if q = p then a else cell blank p rs

private theorem read_spine {A} (b : A) (p : List Bool) (w : List A) (n : Nat) :
    cell b p ((w.zipIdx n).map fun (a,k) => (List.replicate k false,a)) =
      if p = List.replicate p.length false ∧ n ≤ p.length then w[p.length-n]?.getD b else b := by
  induction w generalizing n with
  | nil => simp [cell]
  | cons a w ih =>
    simp only [List.zipIdx_cons,List.map_cons,cell,ih]
    by_cases eq : List.replicate n false = p
    · subst p; simp
    · have ne : p = List.replicate p.length false → n ≠ p.length := by
        intro hp hn; apply eq; rw [hn,←hp]
      rw [ite_eq_right eq]
      by_cases form : p = List.replicate p.length false
      · have diff := ne form
        simp only [show (p = List.replicate p.length false) ↔ True from iff_true_intro form,
          true_and]
        by_cases less : n < p.length
        · rw [ite_eq_left (by omega),ite_eq_left (by omega)]
          rw [show p.length-n = (p.length-(n+1))+1 by omega]; rfl
        · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      · simp only [form,false_and,ite_false]

private def move (p : List Bool) : Option Bool → List Bool
  | none => p.tail
  | some d => d::p

/-- **One finite-store transition on the tree tape.**
Read the current record, consult the state's table, and prepend the new value at the old
address before moving. A child move pushes its direction; a parent move pops it. Asking for
the root's parent leaves the head there. A missing instruction has no successor.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 11, pp. 19–20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The movement and
update implement the tree operations in the exercise. -/
@[no_expose] def step {Q A : Type*} (blank : A) (δ : Q → A → Option (Q × A × Option Bool))
    (x : Q × List Bool × List (List Bool × A)) : Option (Q × List Bool × List (List Bool × A)) := do
  let (q,a,d) ← δ x.1 (cell blank x.2.1 x.2.2)
  return (q,move x.2.1 d,(x.2.1,a)::x.2.2)

/-- **One transition on the reference tree of all binary paths.**
The tape is a function on paths ordered root first, with child selection appending one
branch and parent selection dropping the last branch. Write only the currently scanned
cell. The same partial instruction table supplies the new control, value and direction.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 11, pp. 19–20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This gives the
abstract tree semantics for comparison. -/
def reference {Q A : Type*} (δ : Q → A → Option (Q × A × Option Bool))
    (x : Q × List Bool × (List Bool → A)) : Option (Q × List Bool × (List Bool → A)) := do
  let (q,a,d) ← δ x.1 (x.2.2 x.2.1)
  return (q,match d with | none => x.2.1.dropLast | some bit => x.2.1++[bit],
    Function.update x.2.2 x.2.1 a)

/-- **Finite address records agree with the tree on every finite computation.**
For a list of instructions clocked by $n$ steps, a missing transition halts both runs.
Otherwise the control, root-first head path and value at every address agree. Initially a
left-spine path of depth $j$ reads input letter $j$ or blank past its end; all paths with
a right branch start blank. No bound on primitive tape motions is asserted.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 11, pp. 19–20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This verifies a
finite symbolic interpreter for the exercise's tree; it is not a transition-by-transition cost
analysis on a linear tape. -/
theorem simulate {Q A : Type*} (blank : A) (δ : Q → A → Option (Q × A × Option Bool))
    (q : Q) (w : List A) (n : Nat) :
    let decode := fun x : Q × List Bool × List (List Bool × A) =>
      (x.1,x.2.1.reverse,fun p => cell blank p.reverse x.2.2)
    let init := fun p : List Bool =>
      if p = List.replicate p.length false then w[p.length]?.getD blank else blank
    ((List.range n).foldlM (fun x _ => step blank δ x) (q,[],spine w)).map decode =
      (List.range n).foldlM (fun x _ => reference δ x) (q,[],init) := by
  intro decode init
  have one (x) : (step blank δ x).map decode = reference δ (decode x) := by
    obtain ⟨s,p,l⟩ := x; simp only [step,reference,decode,List.reverse_reverse]
    cases h : δ s (cell blank p l) with
    | none => rfl
    | some z =>
      obtain ⟨s',a,d⟩ := z; cases d <;>
        simp only [Option.pure_def,Option.bind_eq_bind,Option.bind_some,Option.map_some,
          Option.some.injEq,Prod.mk.injEq,List.dropLast_reverse,List.reverse_cons,true_and,
          move]
      all_goals
        funext u
        have iff : p = u.reverse ↔ u = p.reverse := by
          constructor <;> rintro rfl <;> simp
        by_cases h : u = p.reverse <;> simp [cell,Function.update,iff,h]
  have run (z : List Nat) (x) :
      (z.foldlM (fun s _ => step blank δ s) x).map decode =
        z.foldlM (fun s _ => reference δ s) (decode x) := by
    induction z generalizing x with
    | nil => rfl
    | cons k z ih => simp only [List.foldlM_cons,←one]; cases h : step blank δ x with
      | none => rfl
      | some y => exact ih y
  rw [run]; congr 1
  change (q,([] : List Bool),fun p => cell blank p.reverse (spine w)) = (q,[],init)
  congr 2; funext p
  simp [spine,read_spine,init,List.reverse_eq_iff]

end TreeTape
