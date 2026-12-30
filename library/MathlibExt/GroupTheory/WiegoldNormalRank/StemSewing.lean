/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Identifications along the stems of a cut-open polygon

A single outer edge is followed by one outward stem, a nonempty rim, and the reversed stem for
each hole. A stem has at least one edge: even an empty group word can be padded by an identity
edge. The two copies of every stem vertex other than the base are identified; the `k + 1`
occurrences of the common base are identified successively. Rim interiors are never identified.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.StemSewing

/-- Non-base stem vertices, counted from the base to the tip. A stem with `s i` internal
vertices has `s i + 1` edges. -/
public abbrev Stem {k : ℕ} (s : Fin k → ℕ) := Σ i, Fin (s i + 1)

/-- Interior vertices on a rim, not counting the tip where the rim starts and ends. -/
public abbrev RimInterior {k : ℕ} (r : Fin k → ℕ) := Σ i, Fin (r i)

/-- Vertices occurring on the cut-open polygon. The Boolean distinguishes the two copies. -/
public abbrev RawVertex {k : ℕ} (s r : Fin k → ℕ) :=
  Fin (k + 1) ⊕ ((Bool × Stem s) ⊕ RimInterior r)

/-- Vertices of the sewn polygon: one common base, the stems, and the rim interiors. -/
public abbrev Vertex {k : ℕ} (s r : Fin k → ℕ) := Unit ⊕ (Stem s ⊕ RimInterior r)

/-- The generating vertex identifications of the sewing, before taking equivalence closure. -/
public inductive VertexSeam {k : ℕ} {s r : Fin k → ℕ} : RawVertex s r → RawVertex s r → Prop
  | base (i : Fin k) : VertexSeam (.inl i.castSucc) (.inl i.succ)
  | stem (v : Stem s) : VertexSeam (.inr (.inl (false, v))) (.inr (.inl (true, v)))

private def vertexOf {k : ℕ} {s r : Fin k → ℕ} : RawVertex s r → Vertex s r
  | .inl _ => .inl ()
  | .inr (.inl (_, v)) => .inr (.inl v)
  | .inr (.inr v) => .inr (.inr v)

private def vertexRep {k : ℕ} {s r : Fin k → ℕ} : Vertex s r → RawVertex s r
  | .inl _ => .inl 0
  | .inr (.inl v) => .inr (.inl (false, v))
  | .inr (.inr v) => .inr (.inr v)

/-- The literal quotient by all stem-vertex identifications has exactly the stated vertices. -/
public def vertexEquiv {k : ℕ} (s r : Fin k → ℕ) :
    Quot (VertexSeam (s := s) (r := r)) ≃ Vertex s r where
  toFun := Quot.lift vertexOf fun _ _ h ↦ by cases h <;> rfl
  invFun v := Quot.mk _ (vertexRep v)
  right_inv := by rintro (⟨⟩ | (v | v)) <;> rfl
  left_inv := by
    refine Quot.ind ?_
    rintro (i | (⟨b, v⟩ | v))
    · change Quot.mk VertexSeam (Sum.inl 0 : RawVertex s r) = Quot.mk _ (.inl i)
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih => exact ih.trans (Quot.sound (.base i))
    · cases b with
      | false => rfl
      | true => exact Quot.sound (.stem v)
    · rfl

/-- Edges on the cut perimeter: the outer edge, both traversals of every stem, and the rims. -/
public abbrev RawEdge {k : ℕ} (s r : Fin k → ℕ) := Unit ⊕ ((Bool × Stem s) ⊕ Stem r)

/-- Edges after sewing, with one copy of each stem. -/
public abbrev Edge {k : ℕ} (s r : Fin k → ℕ) := Unit ⊕ (Stem s ⊕ Stem r)

private def reverseStem {k : ℕ} {s : Fin k → ℕ} (v : Stem s) : Stem s := ⟨v.1, v.2.rev⟩

private theorem reverseStem_reverse {k : ℕ} {s : Fin k → ℕ} (v : Stem s) :
    reverseStem (reverseStem v) = v := by cases v; simp [reverseStem]

/-- The edge in position `j` on the outward traversal is identified with position `rev j` on
the returning traversal, not with position `j`. -/
public inductive EdgeSeam {k : ℕ} {s r : Fin k → ℕ} : RawEdge s r → RawEdge s r → Prop
  | stem (i : Fin k) (j : Fin (s i + 1)) :
      EdgeSeam (.inr (.inl (false, ⟨i, j⟩))) (.inr (.inl (true, ⟨i, j.rev⟩)))

private def edgeOf {k : ℕ} {s r : Fin k → ℕ} : RawEdge s r → Edge s r
  | .inl u => .inl u
  | .inr (.inl (false, v)) => .inr (.inl v)
  | .inr (.inl (true, v)) => .inr (.inl (reverseStem v))
  | .inr (.inr v) => .inr (.inr v)

private def edgeRep {k : ℕ} {s r : Fin k → ℕ} : Edge s r → RawEdge s r
  | .inl u => .inl u
  | .inr (.inl v) => .inr (.inl (false, v))
  | .inr (.inr v) => .inr (.inr v)

/-- The quotient identifies reversed stem traversals and leaves every other edge alone. -/
public def edgeEquiv {k : ℕ} (s r : Fin k → ℕ) : Quot (EdgeSeam (s := s) (r := r)) ≃ Edge s r where
  toFun := Quot.lift edgeOf fun _ _ h ↦ by cases h; simp [edgeOf, reverseStem]
  invFun v := Quot.mk _ (edgeRep v)
  right_inv := by rintro (⟨⟩ | (v | v)) <;> rfl
  left_inv := by
    refine Quot.ind ?_
    rintro (⟨⟩ | (⟨b, ⟨i, j⟩⟩ | v))
    · rfl
    · cases b with
      | false => rfl
      | true =>
        simpa [edgeOf, edgeRep, reverseStem] using
          Quot.sound (EdgeSeam.stem (s := s) (r := r) i j.rev)
    · rfl

/-- The exact Euler count for the one-face polygon after all `k` stem identifications. Both
cell counts are taken on the quotients, so a vertex shared by successive stems is counted once. -/
public theorem euler_sewn {k : ℕ} (s r : Fin k → ℕ) :
    (Nat.card (Quot (VertexSeam (s := s) (r := r))) : ℤ) -
      Nat.card (Quot (EdgeSeam (s := s) (r := r))) + 1 = 1 - k := by
  rw [Nat.card_congr (vertexEquiv s r), Nat.card_congr (edgeEquiv s r)]
  simp [Vertex, Edge, Stem, RimInterior, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.sum_add_distrib]
  omega

end MathlibExt.GroupTheory.WiegoldNormalRank.StemSewing
