/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.PortDrawing

/-!
# A subcubic graph of signed occurrences

Give each variable a 24-cycle in alternating pairs, with one pair reserved for each
occurrence. Each clause has one to three active positions, joined in a clique. Connect a
position to the value that falsifies its literal. An unconnected active position stands
for true and positions after the last active one are isolated.
-/

open Sum

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour

/-- A family of clauses on `X` indexed by `C`. The active positions of `c` are `0` through
`last c`. A pin records a variable, an occurrence index and the value making the literal false.
An absent pin at an active position is a true literal. -/
public structure Board (X C : Type) where
  last : C → Fin 3
  pin : C → Fin 3 → Option ((X × Fin 12) × Bool)

namespace Board

variable {X C : Type} (B : Board X C)

/-- The active clause position `j` of `c` has a wire to occurrence `i` of variable `x`,
at the endpoint for value `b`. -/
@[expose] public def Uses (c : C) (j : Fin 3) (x : X) (i : Fin 12) (b : Bool) :=
  j ≤ B.last c ∧ B.pin c j = some ((x, i), b)

/-- At most one active clause position uses any given variable pair. -/
@[expose] public def Unique : Prop :=
  ∀ ⦃c d j k x i b t⦄, B.Uses c j x i b → B.Uses d k x i t → c = d ∧ j = k

/-- Every clause has an active position whose pin, if present, is not falsified by `a`. -/
@[expose] public def Sat (a : X → Bool) : Prop :=
  ∀ c, ∃ j, j ≤ B.last c ∧ ∀ x i b, B.pin c j = some ((x, i), b) → a x ≠ b

/-- All cycle vertices and clause positions, including the inactive positions. -/
public abbrev Node (X C : Type) := ((X × Fin 12) × Bool) ⊕ (C × Fin 3)

/-- Successor on a variable cycle, or on the ambient three-cycle of a clause. -/
@[expose] public def next : Node X C → Node X C
  | inl ((x, i), b) => inl ((x, if b then i + 1 else i), !b)
  | inr (c, j) => inr (c, j + 1)

/-- Variable vertices and the active part of each clause. -/
@[expose] public def Active : Node X C → Prop
  | inl _ => True
  | inr (c, j) => j ≤ B.last c

/-- The oriented edges are active successor steps or wires from clause to variable. -/
@[expose] public def Edge (u v : Node X C) : Prop :=
  (B.Active u ∧ B.Active v ∧ next u = v) ∨
    match u, v with
    | inr (c, j), inl ((x, i), b) => B.Uses c j x i b
    | _, _ => False

/-- Give a successor edge ports 0 and 1, and a wire port 2 at each end. -/
@[expose] public def ports (u v : Node X C) : Fin 3 × Fin 3 :=
  match u, v with
  | inr _, inl _ => (2, 2)
  | _, _ => (0, 1)

/-- The wiring of the oriented edges of a board, each indexed by its ordered pair. -/
@[expose] public def wiring : Fan.Wiring (Node X C) {e : Node X C × Node X C // B.Edge e.1 e.2} :=
  fun e => ((e.val.1, (ports e.val.1 e.val.2).1), (e.val.2, (ports e.val.1 e.val.2).2))

private theorem next_inj : Function.Injective (next : Node X C → Node X C) := by
  rintro (⟨⟨x, i⟩, b⟩ | ⟨c, j⟩) (⟨⟨y, k⟩, t⟩ | ⟨d, l⟩) h
  · cases b <;> cases t
    · simpa [next] using h
    · simp [next] at h
    · simp [next] at h
    · simpa [next] using h
  · contradiction
  · contradiction
  · simpa [next] using h

private theorem next_two (u : Node X C) : next (next u) ≠ u := by
  rcases u with ⟨⟨x, i⟩, b⟩ | ⟨c, j⟩
  · cases b <;> simp [next]
  · have h : ∀ k : Fin 3, k + 1 + 1 ≠ k := by decide
    simp [next, h]

/-- A board edge cannot occur with the opposite orientation. -/
public theorem asymmetric {u v : Node X C} (h : B.Edge u v) : ¬B.Edge v u := by
  intro k
  rcases h with ⟨_, _, rfl⟩ | h <;> rcases k with ⟨_, _, he⟩ | k
  · exact next_two u he
  · cases u <;> exact k
  · subst u
    cases v <;> exact h
  · cases u <;> cases v <;> first | exact h | exact k

/-- The board wiring joins distinct disks. -/
public theorem different (e) : (B.wiring e).1.1 ≠ (B.wiring e).2.1 := by
  rcases e with ⟨⟨u, v⟩, h⟩
  change u ≠ v
  rintro rfl
  exact B.asymmetric h h

/-- The board wiring has no parallel edges. -/
public theorem simple : Fan.Simple B.wiring := by
  rintro ⟨⟨a, b⟩, h⟩ ⟨⟨c, d⟩, k⟩ he
  change (a = c ∧ b = d) ∨ (a = d ∧ b = c) at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (B.asymmetric h k).elim

/-- If occurrence indices are unique then each port is used by at most one edge. -/
public theorem exclusive (hu : B.Unique) : Fan.Exclusive B.wiring := by
  rintro p ⟨⟨a, b⟩, h⟩ ⟨⟨c, d⟩, k⟩ ha hc
  have splitEdge {u v : Node X C} (he : B.Edge u v)
      (hp : p = (u, (ports u v).1) ∨ p = (v, (ports u v).2)) :
      (v = next u ∧ (p = (u, 0) ∨ p = (v, 1))) ∨
      ∃ z j x i b, B.Uses z j x i b ∧ u = inr (z, j) ∧ v = inl ((x, i), b) ∧
        (p = (u, 2) ∨ p = (v, 2)) := by
    rcases he with ⟨_, _, rfl⟩ | he
    · exact .inl ⟨rfl, by cases u <;> exact hp⟩
    · rcases u with s | ⟨z, j⟩ <;> rcases v with ⟨⟨x, i⟩, b⟩ | t <;> try exact False.elim he
      exact .inr ⟨z, j, x, i, b, he, rfl, rfl, hp⟩
  have hm := splitEdge (u := a) (v := b) h ha
  have hn := splitEdge (u := c) (v := d) k hc
  apply Subtype.ext
  change (a, b) = (c, d)
  rcases hm with ⟨rfl, hp⟩ | ⟨z, j, x, i, b, hz, rfl, rfl, hp⟩ <;>
    rcases hn with ⟨rfl, hq⟩ | ⟨z', j', x', i', b', hz', rfl, rfl, hq⟩ <;>
    rcases hp with rfl | rfl <;>
    simp only [Prod.mk.injEq, inr.injEq, inl.injEq, next_inj.eq_iff, reduceCtorEq,
      and_false, and_true, or_false, false_or, Fin.isValue,
      show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide] at hq ⊢
  · simp [hq]
  · simp [hq]
  · obtain ⟨rfl, rfl⟩ := hq
    simpa using Option.some.inj (hz.2.symm.trans hz'.2)
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hq
    simpa using hu hz hz'

/-- A finite board with unique occurrence indices and a clear straight-line drawing gives
a planar graph after replacing its vertices by subdivided fans. -/
public theorem planar [Finite X] [Finite C] (hu : B.Unique) {p : Node X C → ℂ}
    (hp : Clear B.Edge p) : (Fan.graph B.wiring).IsPlanar :=
  Fan.planar hp (B.exclusive hu) B.simple B.different (fun e => .inr (.inl e.property))

end Board

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour
