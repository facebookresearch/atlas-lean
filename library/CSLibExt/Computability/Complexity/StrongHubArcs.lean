/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # Two hub arc families for strong connectivity -/

@[expose] public section
namespace StrongHub
open Relation

/-- **Add arcs into a specified source and out of a specified target.**
Keep all original directed arcs on the same vertices. From $u$ to $v$ the augmented arc
predicate needs only one old adjacency bit and the tests $v=s$ and $u=t$. Loops created
by this convention have no effect on reflexive reachability.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 4 exercises, Exercise 4, p. 89, and Theorem 4.16, p. 85,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This construction supplies the
reachability reduction for the exercise. -/
def augment {V : Type*} (E : V → V → Prop) (s t : V) (u v : V) := E u v ∨ v=s ∨ u=t

private theorem liftPath {V} {E : V → V → Prop} {s t u v : V} (h : ReflTransGen E u v) :
    ReflTransGen (augment E s t) u v := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (.inl step)

/-- **A locally checked closed cut obstructs the augmented target path.**
If a predicate holds at the source, fails at the target, and survives each old forward arc,
it survives every augmented arc whose tail belongs to the cut. In particular there can be
no augmented path from the source to the target. This checks both families of added arcs.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 4 exercises, Exercise 4, p. 89, and Theorem 4.16, p. 85,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The invariant is the soundness argument
supplied here for this transformation. -/
theorem cut {V : Type*} (E : V → V → Prop) (s t : V) (P : V → Prop) (hs : P s) (ht : ¬P t)
    (closed : ∀ u v, P u → E u v → P v) :
    (∀ u v, P u → augment E s t u v → P v) ∧ ¬ReflTransGen (augment E s t) s t := by
  have invariant (u v) (hu : P u) (e : augment E s t u v) : P v := by
    rcases e with h|rfl|rfl
    · exact closed u v hu h
    · exact hs
    · exact (ht hu).elim
  have preserved (v : V) (p : ReflTransGen (augment E s t) s v) : P v := by
    induction p with
    | refl => exact hs
    | tail _ e ih => exact invariant _ _ ih e
  exact ⟨invariant,fun p => ht (preserved t p)⟩

/-- **The augmented graph is strongly connected exactly when the old target is reachable.**
Given any old source-to-target path, every ordered pair can use it between the two added
hub arcs. Conversely, if the original target is unreachable, the old reachable set is a
closed cut that continues to separate it. The result includes equal endpoints and does not
require an enumeration of the vertices.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 4 exercises, Exercise 4, p. 89, and Theorem 4.16, p. 85,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise asks about
NL-completeness. This proves the local graph reduction, not the machine-level upper bound for
strong connectivity. -/
theorem reduction {V : Type*} (E : V → V → Prop) (s t : V) :
    (∀ u v, ReflTransGen (augment E s t) u v) ↔ ReflTransGen E s t := by
  constructor
  · intro all; by_contra no
    exact (cut E s t (ReflTransGen E s) .refl no (fun _ _ p e => p.tail e)).2 (all s t)
  · intro p u v; have first : augment E s t u s := .inr (.inl rfl)
    have last : augment E s t t v := .inr (.inr rfl)
    exact ((ReflTransGen.single first).trans (liftPath p)).tail last

end StrongHub
