/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Group.Opposite
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Digraph.DirectedCayley

@[expose] public section

/-!
# Left-right Cayley complexes

A square has corners `g`, `a * g`, `g * b` and `a * g * b`. Its four rooted
representatives retain the left and right edge colors, with the corresponding label inverted on
crossing an edge. Total no-conjugacy makes the four corners distinct and prevents a left edge and
a right edge from sharing their other endpoint. The link at a vertex is consequently the complete
bipartite graph on the two sets of edge directions.

The local statements do not need the group itself to be finite.

## References

* I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Locally testable codes with constant rate,
  distance, and locality*, STOC (2022). See [arXiv:2111.04808v2](https://arxiv.org/abs/2111.04808v2),
  Definitions 3.1 and 3.6 and Claim 3.7.
-/

namespace MathlibExt

/-- **Left-right Cayley complex.** The generating sets $A$ and $B$ are symmetric, omit the
    identity, have a common size $\Delta$, and satisfy total no-conjugacy: $ag \ne gb$ for every
    vertex $g$ and labels $a \in A$, $b \in B$. The colored edges, squares and links are defined
    from this data below. -/
structure LeftRightCayleyComplex (G : Type*) [Group G] where
  /-- Labels for left multiplication. -/
  A : Finset G
  /-- Labels for right multiplication. -/
  B : Finset G
  symmetricA : ∀ a ∈ A, a⁻¹ ∈ A
  symmetricB : ∀ b ∈ B, b⁻¹ ∈ B
  one_notMem_A : 1 ∉ A
  one_notMem_B : 1 ∉ B
  generatesA : Subgroup.closure (A : Set G) = ⊤
  generatesB : Subgroup.closure (B : Set G) = ⊤
  card_eq : A.card = B.card
  no_conjugacy : ∀ g a b, a ∈ A → b ∈ B → a * g ≠ g * b

namespace LeftRightCayleyComplex

variable {G : Type*} [Group G] (C : LeftRightCayleyComplex G)

/-- The `A`-edge Cayley graph, acting by multiplication on the left. -/
def leftGraph : SimpleGraph G := SimpleGraph.fromRel fun g h =>
  (MetaMathlibExt.directedCayleyGraph
    ((MulOpposite.unop : Gᵐᵒᵖ → G) ⁻¹' (C.A : Set G))).Adj (MulOpposite.op g) (MulOpposite.op h)

/-- The `B`-edge Cayley graph, acting by multiplication on the right. -/
def rightGraph : SimpleGraph G := SimpleGraph.mulCayley (C.B : Set G)

/-- Left edges from `g` have endpoints `a * g`, with `a` in the left generating set. -/
theorem leftGraph_adj_iff {g h : G} : C.leftGraph.Adj g h ↔ ∃ a ∈ C.A, a * g = h := by
  have toLeft (u v : G) :
      (∃ a : Gᵐᵒᵖ, a.unop ∈ C.A ∧ MulOpposite.op u * a = MulOpposite.op v) ↔
        ∃ a ∈ C.A, a * u = v := by
    constructor
    · rintro ⟨a, ha, e⟩
      exact ⟨a.unop, ha, congrArg MulOpposite.unop e⟩
    · rintro ⟨a, ha, e⟩
      exact ⟨MulOpposite.op a, ha, congrArg MulOpposite.op e⟩
  rw [leftGraph, SimpleGraph.fromRel_adj]
  change (g ≠ h ∧ ((∃ a : Gᵐᵒᵖ, a.unop ∈ C.A ∧ MulOpposite.op g * a = MulOpposite.op h) ∨
    (∃ a : Gᵐᵒᵖ, a.unop ∈ C.A ∧ MulOpposite.op h * a = MulOpposite.op g))) ↔ _
  rw [toLeft, toLeft]
  constructor
  · rintro ⟨_, he | ⟨a, ha, he⟩⟩
    · exact he
    · exact ⟨a⁻¹, C.symmetricA a ha, by rw [← he, ← mul_assoc, inv_mul_cancel, one_mul]⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨?_, Or.inl ⟨a, ha, rfl⟩⟩
    intro he
    have he' : (1 : G) * g = a * g := by simpa only [one_mul] using he
    apply C.one_notMem_A
    rwa [mul_right_cancel he']

/-- Right edges from `g` have endpoints `g * b`, with `b` in the right generating set. -/
theorem rightGraph_adj_iff {g h : G} : C.rightGraph.Adj g h ↔ ∃ b ∈ C.B, g * b = h := by
  rw [rightGraph, SimpleGraph.mulCayley, SimpleGraph.fromRel_adj]
  change (g ≠ h ∧ ((∃ b ∈ C.B, g * b = h) ∨ (∃ b ∈ C.B, h * b = g))) ↔ _
  constructor
  · rintro ⟨_, he | ⟨b, hb, he⟩⟩
    · exact he
    · exact ⟨b⁻¹, C.symmetricB b hb, by rw [← he, mul_assoc, mul_inv_cancel, mul_one]⟩
  · rintro ⟨b, hb, rfl⟩
    refine ⟨?_, Or.inl ⟨b, hb, rfl⟩⟩
    intro he
    have he' : g * (1 : G) = g * b := by simpa only [mul_one] using he
    apply C.one_notMem_B
    rwa [mul_left_cancel he']

/-- A square with a specified base corner and its two outgoing edge labels. -/
structure RootedSquare where
  /-- The base vertex of the rooted square. -/
  vertex : G
  /-- The left label out of the base vertex. -/
  leftLabel : ↥C.A
  /-- The right label out of the base vertex. -/
  rightLabel : ↥C.B

variable {C}

namespace RootedSquare

/-- Re-root at the left neighbor, reversing the left label. -/
def flipLeft (s : C.RootedSquare) : C.RootedSquare :=
  ⟨(s.leftLabel : G) * s.vertex,
    ⟨(s.leftLabel : G)⁻¹, C.symmetricA _ s.leftLabel.property⟩, s.rightLabel⟩

/-- Re-root at the right neighbor, reversing the right label. -/
def flipRight (s : C.RootedSquare) : C.RootedSquare :=
  ⟨s.vertex * (s.rightLabel : G), s.leftLabel,
    ⟨(s.rightLabel : G)⁻¹, C.symmetricB _ s.rightLabel.property⟩⟩

@[simp] private theorem flipLeft_flipLeft (s : C.RootedSquare) : s.flipLeft.flipLeft = s := by
  cases s
  simp [flipLeft, ← mul_assoc]

@[simp] private theorem flipRight_flipRight (s : C.RootedSquare) : s.flipRight.flipRight = s := by
  cases s
  simp [flipRight, mul_assoc]

private theorem flipRight_flipLeft (s : C.RootedSquare) :
    s.flipRight.flipLeft = s.flipLeft.flipRight := by
  cases s
  simp [flipRight, flipLeft, mul_assoc]

/-- The vertex at a corner, indexed by whether its left and right edges were crossed. -/
def cornerVertex (s : C.RootedSquare) : Bool × Bool → G
  | (false, false) => s.vertex
  | (true, false) => s.flipLeft.vertex
  | (false, true) => s.flipRight.vertex
  | (true, true) => s.flipLeft.flipRight.vertex

/-- Opposite edges of a square belong to the same Cayley graph. -/
theorem boundary_adj (s : C.RootedSquare) :
    C.leftGraph.Adj (s.cornerVertex (false, false)) (s.cornerVertex (true, false)) ∧
    C.leftGraph.Adj (s.cornerVertex (false, true)) (s.cornerVertex (true, true)) ∧
    C.rightGraph.Adj (s.cornerVertex (false, false)) (s.cornerVertex (false, true)) ∧
    C.rightGraph.Adj (s.cornerVertex (true, false)) (s.cornerVertex (true, true)) := by
  simp only [C.leftGraph_adj_iff, C.rightGraph_adj_iff]
  exact ⟨⟨s.leftLabel, s.leftLabel.property, rfl⟩,
    ⟨s.leftLabel, s.leftLabel.property, by simp [cornerVertex, flipLeft, flipRight, mul_assoc]⟩,
    ⟨s.rightLabel, s.rightLabel.property, rfl⟩, ⟨s.rightLabel, s.rightLabel.property, rfl⟩⟩

/-- The four corners of a square are distinct. -/
theorem cornerVertex_injective (s : C.RootedSquare) : Function.Injective s.cornerVertex := by
  have hl (t : C.RootedSquare) : t.vertex ≠ t.flipLeft.vertex := by
    intro h
    apply C.one_notMem_A
    have h' : (1 : G) * t.vertex = (t.leftLabel : G) * t.vertex := by
      simpa only [one_mul, flipLeft] using h
    rw [mul_right_cancel h']
    exact t.leftLabel.property
  have hr (t : C.RootedSquare) : t.vertex ≠ t.flipRight.vertex := by
    intro h
    apply C.one_notMem_B
    have h' : t.vertex * (1 : G) = t.vertex * (t.rightLabel : G) := by
      simpa only [mul_one, flipRight] using h
    rw [mul_left_cancel h']
    exact t.rightLabel.property
  have hmix (t : C.RootedSquare) : t.flipLeft.vertex ≠ t.flipRight.vertex :=
    C.no_conjugacy _ _ _ t.leftLabel.property t.rightLabel.property
  have hdiag : s.vertex ≠ s.flipLeft.flipRight.vertex := by
    simpa only [flipLeft_flipLeft] using hmix s.flipLeft
  have hfar : s.flipRight.vertex ≠ s.flipLeft.flipRight.vertex := by
    rw [← flipRight_flipLeft]
    exact hl s.flipRight
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  cases i <;> cases j <;> cases i' <;> cases j' <;>
    first
    | rfl
    | exact (hl s h).elim
    | exact (hr s h).elim
    | exact (hmix s h).elim
    | exact (hdiag h).elim
    | exact (hfar h).elim
    | exact (hr s.flipLeft h).elim
    | exact (hl s h.symm).elim
    | exact (hr s h.symm).elim
    | exact (hmix s h.symm).elim
    | exact (hdiag h.symm).elim
    | exact (hfar h.symm).elim
    | exact (hr s.flipLeft h.symm).elim

/-- The four re-rootings that describe the same square, with edge colors retained. -/
def cellSetoid (C : LeftRightCayleyComplex G) : Setoid C.RootedSquare where
  r s t := t = s ∨ t = s.flipLeft ∨ t = s.flipRight ∨ t = s.flipLeft.flipRight
  iseqv := ⟨fun _ => Or.inl rfl, by
    intro s t h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [flipRight_flipLeft, flipLeft_flipLeft, flipRight_flipRight, true_or, or_true], by
    intro s t u h₁ h₂
    rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl <;>
      simp only [flipRight_flipLeft, flipLeft_flipLeft, flipRight_flipRight, true_or, or_true]⟩

end RootedSquare

/-- A square cell: the four rooted descriptions identify the same square, retaining edge colors. -/
def Square (C : LeftRightCayleyComplex G) := Quotient (RootedSquare.cellSetoid C)

/-- The unrooted cell underlying a rooted square. -/
def RootedSquare.cell (s : C.RootedSquare) : C.Square :=
  Quotient.mk (RootedSquare.cellSetoid C) s

/-- Crossing the left edge does not change the square cell. -/
@[simp] theorem RootedSquare.cell_flipLeft (s : C.RootedSquare) : s.flipLeft.cell = s.cell :=
  (@Quotient.sound _ (RootedSquare.cellSetoid C) s s.flipLeft (Or.inr (Or.inl rfl))).symm

/-- Crossing the right edge does not change the square cell. -/
@[simp] theorem RootedSquare.cell_flipRight (s : C.RootedSquare) : s.flipRight.cell = s.cell :=
  (@Quotient.sound _ (RootedSquare.cellSetoid C) s s.flipRight (Or.inr (Or.inr (Or.inl rfl)))).symm

/-- A square cell has at most one rooted representative with any specified base vertex. -/
theorem RootedSquare.eq_of_cell_eq_of_vertex_eq {s t : C.RootedSquare}
    (hc : s.cell = t.cell) (hv : s.vertex = t.vertex) : s = t := by
  have h := @Quotient.exact _ (RootedSquare.cellSetoid C) s t hc
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · have h' : (false, false) = (true, false) := s.cornerVertex_injective hv
    cases h'
  · have h' : (false, false) = (false, true) := s.cornerVertex_injective hv
    cases h'
  · have h' : (false, false) = (true, true) := s.cornerVertex_injective hv
    cases h'

/-- A vertex is incident to a square cell if the cell can be rooted there. -/
def Square.Contains (q : C.Square) (g : G) : Prop :=
  ∃ s : C.RootedSquare, s.vertex = g ∧ s.cell = q

/-- The vertices incident to a square cell are exactly its four corners. -/
theorem RootedSquare.contains_cell_iff (s : C.RootedSquare) (g : G) :
    s.cell.Contains g ↔ g ∈ Set.range s.cornerVertex := by
  constructor
  · rintro ⟨t, rfl, hc⟩
    have h := @Quotient.exact _ (RootedSquare.cellSetoid C) s t hc.symm
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨(false, false), rfl⟩
    · exact ⟨(true, false), rfl⟩
    · exact ⟨(false, true), rfl⟩
    · exact ⟨(true, true), rfl⟩
  · rintro ⟨⟨i, j⟩, rfl⟩
    cases i <;> cases j
    · exact ⟨s, rfl, rfl⟩
    · exact ⟨s.flipRight, rfl, s.cell_flipRight⟩
    · exact ⟨s.flipLeft, rfl, s.cell_flipLeft⟩
    · exact ⟨s.flipLeft.flipRight, rfl, by simp⟩

/-- At a fixed vertex, incident squares correspond bijectively to a left and a right label. -/
noncomputable def incidentSquaresEquiv (C : LeftRightCayleyComplex G) (g : G) :
    (↥C.A × ↥C.B) ≃ {q : C.Square // q.Contains g} := by
  let rooted (a : ↥C.A × ↥C.B) : C.RootedSquare := ⟨g, a.1, a.2⟩
  refine Equiv.ofBijective (fun a => ⟨(rooted a).cell, rooted a, rfl, rfl⟩) ⟨?_, ?_⟩
  · intro a b h
    have e := RootedSquare.eq_of_cell_eq_of_vertex_eq (congrArg Subtype.val h)
      (show (rooted a).vertex = (rooted b).vertex from rfl)
    exact Prod.ext (congrArg RootedSquare.leftLabel e) (congrArg RootedSquare.rightLabel e)
  · rintro ⟨q, s, hs, hq⟩
    subst g
    subst q
    exact ⟨(s.leftLabel, s.rightLabel), by cases s; rfl⟩

/-- There are exactly `Δ²` square cells incident to each vertex, for `Δ = |A| = |B|`. -/
theorem card_incidentSquares (C : LeftRightCayleyComplex G) (g : G) :
    Nat.card {q : C.Square // q.Contains g} = C.A.card ^ 2 := by
  rw [← Nat.card_congr (C.incidentSquaresEquiv g), Nat.card_prod]
  simp [Nat.card_eq_fintype_card, ← C.card_eq, pow_two]

/-- The other endpoint of an edge germ at `g`, with the color specified by the summand. -/
def neighbor (C : LeftRightCayleyComplex G) (g : G) : ↥C.A ⊕ ↥C.B → G
  | .inl a => (a : G) * g
  | .inr b => g * (b : G)

/-- Distinct colored edge germs have different endpoints, by cancellation and no-conjugacy. -/
theorem neighbor_injective (C : LeftRightCayleyComplex G) (g : G) :
    Function.Injective (C.neighbor g) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (Subtype.ext (mul_right_cancel h))
    | inr b => exact (C.no_conjugacy g a b a.property b.property h).elim
  | inr a =>
    cases b with
    | inl b => exact (C.no_conjugacy g b a b.property a.property h.symm).elim
    | inr b => exact congrArg Sum.inr (Subtype.ext (mul_left_cancel h))

/-- The edge germs enumerate exactly the neighbors in the two colored Cayley graphs. -/
theorem mem_range_neighbor_iff (C : LeftRightCayleyComplex G) {g h : G} :
    h ∈ Set.range (C.neighbor g) ↔ C.leftGraph.Adj g h ∨ C.rightGraph.Adj g h := by
  rw [C.leftGraph_adj_iff, C.rightGraph_adj_iff]
  constructor
  · rintro ⟨a, ha⟩
    cases a with
    | inl a => exact Or.inl ⟨a, a.property, ha⟩
    | inr a => exact Or.inr ⟨a, a.property, ha⟩
  · rintro (⟨a, ha, e⟩ | ⟨b, hb, e⟩)
    · exact ⟨.inl ⟨a, ha⟩, e⟩
    · exact ⟨.inr ⟨b, hb⟩, e⟩

/-- The link at `g`. Its vertices are the colored edge germs and its adjacency comes from the two
    edges of a square incident to `g`. -/
def link (C : LeftRightCayleyComplex G) (g : G) : SimpleGraph (↥C.A ⊕ ↥C.B) where
  Adj u v := ∃ s : C.RootedSquare, s.vertex = g ∧
    ((u = .inl s.leftLabel ∧ v = .inr s.rightLabel) ∨
      (v = .inl s.leftLabel ∧ u = .inr s.rightLabel))
  symm := ⟨by
    rintro u v ⟨s, hs, h | h⟩
    · exact ⟨s, hs, Or.inr h⟩
    · exact ⟨s, hs, Or.inl h⟩⟩
  loopless := ⟨by
    rintro u ⟨s, _, h | h⟩ <;>
      have h' : (Sum.inl s.leftLabel : ↥C.A ⊕ ↥C.B) = .inr s.rightLabel := h.1.symm.trans h.2
      -- The two colors lie in different summands.
      <;> cases h'⟩

/-- The link is the complete bipartite graph on the two generating sets, of size `Δ` on each
    side. -/
theorem link_eq_completeBipartiteGraph (C : LeftRightCayleyComplex G) (g : G) :
    C.link g = completeBipartiteGraph ↥C.A ↥C.B := by
  ext u v
  cases u with
  | inl a =>
    cases v with
    | inl b => simp [link, completeBipartiteGraph]
    | inr b =>
      refine ⟨fun _ => by simp [completeBipartiteGraph], fun _ => ?_⟩
      exact ⟨⟨g, a, b⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩
  | inr b =>
    cases v with
    | inl a =>
      refine ⟨fun _ => by simp [completeBipartiteGraph], fun _ => ?_⟩
      exact ⟨⟨g, a, b⟩, rfl, Or.inr ⟨rfl, rfl⟩⟩
    | inr a => simp [link, completeBipartiteGraph]

end LeftRightCayleyComplex
end MathlibExt

end
