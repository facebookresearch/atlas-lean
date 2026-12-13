/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import CSLibExt.Computability.Languages.ParseFrontierCutIncidence
import Mathlib.Tactic

/-! # Distinct parse shapes after one leaf contraction -/

@[expose] public section
namespace PruneShape
open Finset

/- **A full ordered parse has a leaf or an ordered pair of subparses.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
binary parses. We use `TreeFrontier.Shape`. -/
open TreeFrontier (Shape)

/-- **Pruning one leaf removes its parent and promotes its sibling into that place.**
A tree with no fork cannot be pruned. Equal reports from different choices count
only once, including a cherry losing either of its leaves.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
parse shapes. The contraction reports are local. Defined here. -/
def reports : Shape → Finset Shape
  | .leaf => ∅
  | .fork a b => (if a=.leaf then {b} else (reports a).image (Shape.fork · b)) ∪
      (if b=.leaf then {a} else (reports b).image (Shape.fork a))

/-- **A local shape recurrence counts distinct contraction reports without enumerating leaves.**
Two non-leaf children contribute independently. When one child is a leaf, removing
it gives one extra report unless the sibling has an exposed leaf on the same side.
A cherry itself has one report. Thus coincidences can propagate through consecutive
forks with an exposed leaf, and counting one report per cherry alone does not suffice.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
binary forks. The distinct-report recurrence is local. Defined here. -/
def count : Shape → Nat
  | .leaf => 0 | .fork .leaf .leaf => 1
  | .fork .leaf (.fork b c) => count (.fork b c)+(if b=.leaf then 0 else 1)
  | .fork (.fork a b) .leaf => count (.fork a b)+(if b=.leaf then 0 else 1)
  | .fork (.fork a b) (.fork c d) => count (.fork a b)+count (.fork c d)

private def nodes : Shape → Nat
  | .leaf => 0 | .fork a b => nodes a+nodes b+1

/-- **The recurrence equals the cardinality of the actual one-leaf report set.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered parses. The contraction census is local. Proved here. -/
theorem census (t : Shape) : (reports t).card=count t := by
  have drop t u (h : u ∈ reports t) : nodes u+1=nodes t := by
    induction t generalizing u with
    | leaf => simp [reports] at h
    | fork a b ia ib =>
      rw [reports,mem_union] at h; rcases h with h|h
      · split_ifs at h with e
        · subst a; obtain rfl := mem_singleton.mp h; simp [nodes]
        · obtain ⟨s,sm,rfl⟩ := mem_image.mp h; have := ia _ sm; dsimp [nodes]; omega
      · split_ifs at h with e
        · subst b; obtain rfl := mem_singleton.mp h; simp [nodes]
        · obtain ⟨s,sm,rfl⟩ := mem_image.mp h; have := ib _ sm; dsimp [nodes]; omega
  have nf a b : Shape.fork a b≠Shape.leaf := by intro h; cases h
  have li a : Function.Injective (Shape.fork a) := fun _ _ h => (Shape.fork.inj h).2
  have ri b : Function.Injective (Shape.fork · b) := fun _ _ h => (Shape.fork.inj h).1
  induction t with
  | leaf => rfl
  | fork a b ia ib => cases a with
    | leaf => cases b with
      | leaf => simp [reports,count]
      | fork x y =>
        have mem : Shape.fork x y ∈ (reports (.fork x y)).image (Shape.fork .leaf) ↔ x=.leaf := by
          constructor
          · intro m; obtain ⟨_,_,e⟩ := mem_image.mp m; exact (Shape.fork.inj e).1.symm
          · rintro rfl; apply mem_image.mpr; exact ⟨y,by simp [reports],rfl⟩
        rw [count,reports]; simp only [ite_true,nf,ite_false,singleton_union]
        by_cases e : x=.leaf
        · rw [insert_eq_of_mem (mem.mpr e),card_image_of_injective _ (li _),ib]; simp [e]
        · rw [card_insert_of_notMem (fun m => e (mem.mp m)),
            card_image_of_injective _ (li _),ib]; simp [e]
    | fork x y => cases b with
      | leaf =>
        have mem : Shape.fork x y ∈ (reports (.fork x y)).image (Shape.fork · .leaf) ↔ y=.leaf := by
          constructor
          · intro m; obtain ⟨_,_,e⟩ := mem_image.mp m; exact (Shape.fork.inj e).2.symm
          · rintro rfl; exact mem_image.mpr ⟨x,by simp [reports],rfl⟩
        rw [count,reports]; simp only [ite_true,nf,ite_false,union_singleton]
        by_cases e : y=.leaf
        · rw [insert_eq_of_mem (mem.mpr e),card_image_of_injective _ (ri _),ia]; simp [e]
        · rw [card_insert_of_notMem (fun m => e (mem.mp m)),
            card_image_of_injective _ (ri _),ia]; simp [e]
      | fork c d =>
        let a := Shape.fork x y; let b := Shape.fork c d
        have dis : Disjoint ((reports a).image (Shape.fork · b))
            ((reports b).image (Shape.fork a)) := by
          apply disjoint_left.mpr; intro w h k
          obtain ⟨s,sm,rfl⟩ := mem_image.mp h; obtain ⟨z,_,e⟩ := mem_image.mp k
          have eq := (Shape.fork.inj e).1; have less := drop _ _ sm; rw [←eq] at less; omega
        rw [count,reports]; simp only [nf,ite_false]
        rw [card_union_of_disjoint dis,card_image_of_injective _ (ri _),
          card_image_of_injective _ (li _)]
        exact congrArg₂ (·+·) ia ib

end PruneShape
