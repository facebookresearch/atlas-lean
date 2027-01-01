/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! # Recovering labelled unit-speed heads from unordered snapshots -/

@[expose] public section
namespace HeadMovie
open Finset

/-- **A simultaneous move changes both integer addresses by exactly one.**
The ordered pair distinguishes the heads and they may share a cell.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, unit head movements, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes unit head movements. Defined here. -/
abbrev Adj (x y : Int × Int) := (x.1+1=y.1 ∨ x.1-1=y.1) ∧ (x.2+1=y.2 ∨ x.2-1=y.2)

/-- **Every next snapshot has at most two distinct labelled versions.**
Only versions reachable from the current labelled positions are kept.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, unit head movements, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the individual head operations. Defined here. -/
def choices (x y : Int × Int) : Finset (Int × Int) :=
  (if Adj x y then {y} else ∅) ∪ (if Adj x y.swap then {y.swap} else ∅)

/-- **A lift lists the successive ordered pairs after the given initial labelled pair.**
Different lifts must disagree on at least one observed tick after the start. Changing
the order in which an anonymous snapshot is supplied does not change the set of
reachable labellings.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, unit head movements, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the tape motion model. Defined here. -/
def lifts (x : Int × Int) : List (Int × Int) → Finset (List (Int × Int))
  | [] => {[]} | y::s => (choices x y).biUnion fun z => (lifts z s).image (List.cons z)

/-- **Ambiguity doubles exactly when a feasible pair leaves a shared cell for distinct cells.**
If any adjacent anonymous frames cannot be joined by two legal moves there is no lift.
Otherwise the number of histories doubles at every such departure and nowhere else,
starting from one empty history. A swap of adjacent distinct heads in a single tick
need not cause any ambiguity. All intermediate ticks are observed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, unit head movements, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies unit left and right steps. Proved here. -/
theorem inventory (x : Int × Int) (frames : List (Int × Int)) :
    let factor := fun (a b : Int × Int) => if (choices a b).Nonempty then
      (if a.1=a.2 ∧ b.1≠b.2 then 2 else 1 : Nat) else 0
    let count := fun a s => ((a::s).zipWith factor s).prod
    (lifts x frames).card=count x frames ∧ ∀ a b : Int × Int,
      (choices a b).card=factor a b ∧ factor a.swap b=factor a b ∧ factor a b.swap=factor a b := by
  classical
  intro factor count
  have sym (a b : Int × Int) : Adj a.swap b ↔ Adj a b.swap := by simp [Adj,and_comm]
  have local' (a b : Int × Int) : (choices a b).card=factor a b := by
    obtain ⟨u,v⟩ := a; obtain ⟨w,z⟩ := b
    by_cases same : w=z
    · subst z; by_cases e : Adj (u,v) (w,w)
      · simp [factor,choices,Prod.swap,ite_eq_left e]
      · simp [factor,choices,Prod.swap,ite_eq_right e]
    · have ne : (w,z)≠(z,w) := by simp [same]
      have both (e : Adj (u,v) (w,z)) (f : Adj (u,v) (z,w)) : u=v := by unfold Adj at e f; omega
      have mirror (eq : u=v) : Adj (u,v) (w,z) ↔ Adj (u,v) (z,w) := by subst v; simp [Adj,and_comm]
      by_cases e : Adj (u,v) (w,z) <;> by_cases f : Adj (u,v) (z,w)
      · have uv := both e f; subst v
        simp [factor,choices,Prod.swap,ite_eq_left e,ite_eq_left f,same]
      · have uv : u≠v := fun g => f ((mirror g).1 e)
        simp [factor,choices,Prod.swap,ite_eq_left e,ite_eq_right f,uv]
      · have uv : u≠v := fun g => e ((mirror g).2 f)
        simp [factor,choices,Prod.swap,ite_eq_right e,ite_eq_left f,uv]
      · simp [factor,choices,Prod.swap,ite_eq_right e,ite_eq_right f]
  have mirror (a b : Int × Int) : factor a.swap b=factor a b ∧ factor a b.swap=factor a b := by
    have ex (u v : Int × Int) : (choices u v).Nonempty ↔ Adj u v ∨ Adj u v.swap := by
      by_cases l : Adj u v <;> by_cases r : Adj u v.swap
      · have yes : Adj u v ∨ Adj u v.swap := Or.inl l
        simp [choices,ite_eq_left l,ite_eq_left r,yes]
      · have yes : Adj u v ∨ Adj u v.swap := Or.inl l
        simp [choices,ite_eq_left l,ite_eq_right r,yes]
      · have yes : Adj u v ∨ Adj u v.swap := Or.inr r
        simp [choices,ite_eq_right l,ite_eq_left r,yes]
      · simp [choices,l,r]
    simp only [factor,ex,sym,Prod.swap_swap,Prod.fst_swap,Prod.snd_swap]
    constructor <;> grind
  have num (s : List (Int × Int)) (a : Int × Int) : (lifts a s).card=count a s := by
    induction s generalizing a with
    | nil => simp [lifts,count]
    | cons y s ih =>
      rw [lifts,card_biUnion]; swap
      · intro i _ j _ ne; apply disjoint_left.mpr; intro w h g
        obtain ⟨u,_,rfl⟩ := mem_image.mp h; obtain ⟨v,_,e⟩ := mem_image.mp g
        exact ne (List.cons.inj e.symm).1
      · have eq (z) (zm : z ∈ choices a y) : count z s=count y s := by
          have m : z=y ∨ z=y.swap := by
            unfold choices at zm; split_ifs at zm <;> simp_all
          rcases m with rfl|rfl; · rfl
          cases s with | nil => rfl | cons w ws => simp [count,(mirror y w).1]
        simp only [card_image_of_injective _ List.cons_injective,ih]; rw [sum_congr rfl eq]
        simp [count,local']
  exact ⟨num frames x,fun a b => ⟨local' a b,mirror a b⟩⟩

end HeadMovie
