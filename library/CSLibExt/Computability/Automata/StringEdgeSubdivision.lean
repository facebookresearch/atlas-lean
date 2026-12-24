/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Infix
import Mathlib.Tactic

/-! # Reading word-labeled edges one letter at a time -/

@[expose] public section
namespace StringEdge

/-- **A whole-edge path reads the concatenation of its labels.**
An edge table is a finite list of source, label and target triples. Paths may use any
number of edges, including zero, and labels may be empty. Duplicate edges are harmless.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§4.8, p. 11, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This
relation gives the path semantics of the lecture's string automata. -/
inductive Path {Q A : Type*} (E : List (Q × List A × Q)) : Q → List A → Q → Prop
  | stay (q) : Path E q [] q
  | edge {p q z l w} : (p,l,q) ∈ E → Path E q w z → Path E p (l++w) z

/-- **A split-edge run silently chooses an edge and reads its pending suffix.**
An original state is a left injection. A right injection stores the unread suffix and
the fixed destination. Only the first pending letter can be consumed, and returning to
the original graph is allowed only after the suffix is exhausted. All runs are finite.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§4.8, p. 11, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This
variant of edge subdivision uses silent entry and exit steps. -/
inductive Run {Q A : Type*} (E : List (Q × List A × Q)) : Q ⊕ (List A × Q) → List A → Q → Prop
  | stay (q) : Run E (.inl q) [] q
  | choose {p q z l w} : (p,l,q) ∈ E → Run E (.inr (l,q)) w z → Run E (.inl p) w z
  | read {a l q w z} : Run E (.inr (l,q)) w z → Run E (.inr (a::l,q)) (a::w) z
  | finish {q w z} : Run E (.inl q) w z → Run E (.inr ([],q)) w z

/-- **List the suffix-and-destination pairs of every edge.**
For each edge, the inventory lists every suffix of its label, from the full label to the
empty suffix, paired with the edge's destination. A pair shared by several edges appears
once per edge.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§4.8, p. 11, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
lecture has no such list. -/
def inventory {Q A : Type*} (E : List (Q × List A × Q)) : List (List A × Q) :=
  E.flatMap (fun e => e.2.1.tails.map (fun l => (l,e.2.2)))

/-- **Subdivision preserves exactly the words read between original vertices.**
For any finite edge table, an original-to-original run of the one-letter simulation
exists exactly when there is a whole-edge path on the same word. The inventory has one
entry per suffix of each label, so its length is the sum of the label lengths plus the number
of edges, and it contains every suffix of an edge's label paired with that edge's destination.
Empty labels consume no input, and no prefix from another edge can be spliced
onto an unfinished edge.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§4.8, p. 11, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
text sketches splitting word edges. The pending-suffix invariant and the silent entry and exit
convention are proved here, with the length and membership facts about the inventory. -/
theorem subdivision {Q A : Type*} (E : List (Q × List A × Q)) :
    (∀ p w q, Run E (.inl p) w q ↔ Path E p w q) ∧
    (inventory E).length=(E.map (fun e => e.2.1.length+1)).sum ∧
    ∀ p u l q, (p,u++l,q) ∈ E → (l,q) ∈ inventory E := by
  let Meaning := fun (s : Q ⊕ (List A × Q)) (w : List A) (q : Q) => match s with
    | .inl p => Path E p w q
    | .inr (l,z) => ∃ t, w=l++t ∧ Path E z t q
  have sound {s w q} (h : Run E s w q) : Meaning s w q := by
    induction h with
    | stay => exact .stay _
    | choose m _ ih => obtain ⟨t,rfl,h⟩ := ih; exact .edge m h
    | read _ ih => obtain ⟨t,rfl,h⟩ := ih; exact ⟨t,rfl,h⟩
    | finish _ ih => exact ⟨_,rfl,ih⟩
  have consume (q z : Q) (w l : List A) (h : Run E (.inl q) w z) :
      Run E (.inr (l,q)) (l++w) z := by
    induction l with | nil => exact .finish h | cons a l ih => exact .read ih
  constructor
  · intro p w q; refine ⟨fun h => sound h,?_⟩; intro path; induction path with
    | stay => exact .stay _
    | edge m _ ih => exact .choose m (consume _ _ _ _ ih)
  constructor
  · induction E with | nil => rfl | cons e es ih => simp_all [inventory]
  · intro p u l q h; apply List.mem_flatMap.mpr; refine ⟨_,h,?_⟩
    apply List.mem_map.mpr; refine ⟨l,?_,rfl⟩
    change l ∈ (u++l).tails
    clear h; induction u with
    | nil => cases l <;> simp [List.tails]
    | cons a u _ => simp [List.tails]

end StringEdge
