/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityB0CPG

open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

/-!
# SAT reduces to 3-colorability of B₀-CPG graphs

`satDec_polyManyOneRed_threeColorabilityB0CPG` composes the reduction to ordinary
3-colorability with a grid construction. A row and a column carry the color of each vertex.
Diagonal gadgets identify the two copies, and edge gadgets force their colors to differ.
Joining the segments at neighboring ports gives a grid representation. A polynomial-time
scan of the edge list determines which gadget to emit at each position.
-/

/-- A grid point `p ∈ ℤ × ℤ` as a point of the plane `ℝ × ℝ`. -/
def gridPoint (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

/-- The path of vertex `v`: the closed straight segment from `A v` to `B v`. -/
def gridPath {n : ℕ} (A B : Fin n → ℤ × ℤ) (v : Fin n) : Set (ℝ × ℝ) :=
  segment ℝ (gridPoint (A v)) (gridPoint (B v))

/-- The interior of the path of vertex `v`: its points other than its two endpoints. -/
def pathInterior {n : ℕ} (A B : Fin n → ℤ × ℤ) (v : Fin n) : Set (ℝ × ℝ) :=
  gridPath A B v \ {gridPoint (A v), gridPoint (B v)}

/-- `A`, `B` give a `B_0`-CPG representation of `G`: every path is a straight horizontal or
vertical grid segment between two distinct grid points (no bend), distinct paths have disjoint
interiors, and two distinct vertices are adjacent exactly when their paths touch, i.e. share a
grid point that is an endpoint of at least one of the two paths. -/
def IsB0CPGRepresentation {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Fin n → ℤ × ℤ) : Prop :=
  (∀ v, A v ≠ B v ∧ ((A v).1 = (B v).1 ∨ (A v).2 = (B v).2)) ∧
    (∀ u v, u ≠ v → Disjoint (pathInterior A B u) (pathInterior A B v)) ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ ∃ p : ℤ × ℤ, gridPoint p ∈ gridPath A B u ∧
      gridPoint p ∈ gridPath A B v ∧ (p = A u ∨ p = B u ∨ p = A v ∨ p = B v))

/-- `G` is a `B_0`-CPG graph: it has a `B_0`-CPG representation. -/
def IsB0CPG {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ A B : Fin n → ℤ × ℤ, IsB0CPGRepresentation G A B

/-- Well-formedness of an instance: a well-formed GRAPH K-COLORABILITY instance with `K = 3`
whose graph is a `B_0`-CPG graph. -/
def WellFormed (i : GraphColoringInstance) : Prop :=
  GraphColoring.WellFormed i ∧ i.2.2 = 3 ∧ IsB0CPG (Graph i)

open Classical in
/-- 3-COLORABILITY OF B0-CPG GRAPHS as a decision problem over bitstrings. -/
noncomputable def threeColorabilityB0CPGDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := GraphColoringInstance) x with
  | some i => decide (WellFormed i ∧ GraphColoring.GraphColoringFeasible i)
  | none => false

/-! ### Coloring a single tile -/

private structure Stroke where
  lo : ℤ × ℤ
  hi : ℤ × ℤ

-- In each tile, pins 0 and 1 connect horizontally, and pins 2 and 3 connect vertically.
-- Kind 0 passes both colors independently. Kinds 1 and 2 test equality and inequality.
-- The short segments at height 9 pad the smaller tiles to the common size of 27 pins.
private def tiles (k : Fin 3) : Fin 27 → Stroke :=
  match k.val with
  | 0 => ![⟨(-1, 2), (2, 2)⟩, ⟨(3, 2), (39, 2)⟩, ⟨(2, -1), (2, 1)⟩, ⟨(2, 4), (2, 39)⟩,
    ⟨(2, 1), (2, 4)⟩, ⟨(2, 2), (3, 2)⟩, ⟨(3, 1), (3, 4)⟩, ⟨(1, 4), (3, 4)⟩,
    ⟨(1, 1), (4, 1)⟩, ⟨(1, 0), (1, 2)⟩, ⟨(0, 1), (1, 1)⟩, ⟨(0, 0), (2, 0)⟩,
    ⟨(2, 3), (3, 3)⟩, ⟨(0, 3), (2, 3)⟩, ⟨(1, 2), (1, 3)⟩, ⟨(1, 3), (1, 4)⟩,
    ⟨(3, 3), (4, 3)⟩, ⟨(0, 1), (0, 2)⟩, ⟨(0, 2), (0, 3)⟩, ⟨(0, 0), (0, 1)⟩,
    ⟨(0, 4), (1, 4)⟩, ⟨(0, 3), (0, 4)⟩, ⟨(2, 0), (4, 0)⟩, ⟨(3, 0), (3, 1)⟩,
    ⟨(3, 4), (4, 4)⟩, ⟨(4, 2), (4, 3)⟩, ⟨(4, 3), (4, 4)⟩ ]
  | 1 => ![⟨(-1, 2), (2, 2)⟩, ⟨(4, 2), (39, 2)⟩, ⟨(2, -1), (2, 1)⟩, ⟨(2, 4), (2, 39)⟩,
    ⟨(2, 1), (2, 4)⟩, ⟨(1, 1), (3, 1)⟩, ⟨(1, 4), (3, 4)⟩, ⟨(3, 0), (3, 4)⟩,
    ⟨(2, 2), (3, 2)⟩, ⟨(3, 2), (4, 2)⟩, ⟨(4, 1), (4, 3)⟩, ⟨(3, 1), (4, 1)⟩,
    ⟨(2, 0), (3, 0)⟩, ⟨(2, 3), (3, 3)⟩, ⟨(3, 3), (4, 3)⟩, ⟨(0, 3), (2, 3)⟩,
    ⟨(1, 0), (1, 2)⟩, ⟨(1, 2), (1, 3)⟩, ⟨(0, 0), (2, 0)⟩, ⟨(1, 3), (1, 4)⟩,
    ⟨(3, 0), (4, 0)⟩, ⟨(4, 0), (4, 1)⟩, ⟨(3, 4), (4, 4)⟩, ⟨(4, 3), (4, 4)⟩,
    ⟨(18, 9), (19, 9)⟩, ⟨(20, 9), (21, 9)⟩, ⟨(22, 9), (23, 9)⟩ ]
  | _ => ![⟨(-1, 2), (0, 2)⟩, ⟨(4, 2), (39, 2)⟩, ⟨(2, -1), (2, 0)⟩, ⟨(2, 2), (2, 39)⟩,
    ⟨(2, 0), (2, 2)⟩, ⟨(1, 2), (3, 2)⟩, ⟨(0, 0), (4, 0)⟩, ⟨(3, 0), (3, 4)⟩,
    ⟨(3, 2), (4, 2)⟩, ⟨(0, 0), (0, 3)⟩, ⟨(0, 2), (1, 2)⟩, ⟨(0, 1), (2, 1)⟩,
    ⟨(1, 1), (1, 3)⟩, ⟨(0, 3), (2, 3)⟩, ⟨(2, 1), (3, 1)⟩, ⟨(2, 3), (3, 3)⟩,
    ⟨(1, 0), (1, 1)⟩, ⟨(3, 1), (4, 1)⟩, ⟨(4, 1), (4, 3)⟩, ⟨(8, 9), (9, 9)⟩,
    ⟨(10, 9), (11, 9)⟩, ⟨(12, 9), (13, 9)⟩, ⟨(14, 9), (15, 9)⟩, ⟨(16, 9), (17, 9)⟩,
    ⟨(18, 9), (19, 9)⟩, ⟨(20, 9), (21, 9)⟩, ⟨(22, 9), (23, 9)⟩ ]

private def lower (s t : Stroke) : ℤ × ℤ := (max s.lo.1 t.lo.1, max s.lo.2 t.lo.2)
private def upper (s t : Stroke) : ℤ × ℤ := (min s.hi.1 t.hi.1, min s.hi.2 t.hi.2)

private def Meets (s t : Stroke) : Prop :=
  (lower s t).1 ≤ (upper s t).1 ∧ (lower s t).2 ≤ (upper s t).2

private instance instDecidableMeets (s t : Stroke) : Decidable (Meets s t) := by
  unfold Meets
  infer_instance

private def LocalColoring (k : Fin 3) (c : Fin 27 → Fin 3) : Prop :=
  ∀ p q, p ≠ q → Meets (tiles k p) (tiles k q) → c p ≠ c q

private instance instDecidableLocalColoring (k : Fin 3) (c : Fin 27 → Fin 3) :
    Decidable (LocalColoring k c) := by
  unfold LocalColoring
  infer_instance

private def Ports (k : Fin 3) (a b : Fin 3) : Prop :=
  (k = 1 → a = b) ∧ (k = 2 → a ≠ b)

private theorem meets_comm (s t : Stroke) : Meets s t ↔ Meets t s := by
  simp only [Meets, lower, upper, max_comm, min_comm]

private def decideColor (P : Fin 3 → Prop) (d : ∀ c, Decidable (P c)) :
    Decidable (∀ c, P c) := by
  letI := d
  infer_instance

private def decideImp (P Q : Prop) [Decidable P] (d : Decidable Q) : Decidable (P → Q) := by
  letI := d
  infer_instance

-- Check the pins in order. Each implication prunes colorings that violate a contact
-- with an earlier pin. Split the decision procedure after pin 12 to keep typeclass
-- synthesis small. Only the four port colors are quantified without constraints.
private def finish0 (c0 c1 c2 c3 c4 _c5 c6 c7 c8 c9 c10 c11 c12 : Fin 3) : Prop :=
  ∀ c13 : Fin 3, (c4 ≠ c13 ∧ c12 ≠ c13) → ∀ c14 : Fin 3, (c0 ≠ c14 ∧ c9 ≠ c14 ∧ c13 ≠ c14) →
  ∀ c15 : Fin 3, (c7 ≠ c15 ∧ c13 ≠ c15 ∧ c14 ≠ c15) → ∀ c16 : Fin 3, (c6 ≠ c16 ∧ c12 ≠ c16) →
  ∀ c17 : Fin 3, (c0 ≠ c17 ∧ c10 ≠ c17) → ∀ c18 : Fin 3, (c0 ≠ c18 ∧ c13 ≠ c18 ∧ c17 ≠ c18) →
  ∀ c19 : Fin 3, (c10 ≠ c19 ∧ c11 ≠ c19 ∧ c17 ≠ c19) → ∀ c20 : Fin 3, (c7 ≠ c20 ∧ c15 ≠ c20) →
  ∀ c21 : Fin 3, (c13 ≠ c21 ∧ c18 ≠ c21 ∧ c20 ≠ c21) → ∀ c22 : Fin 3, (c2 ≠ c22 ∧ c11 ≠ c22) →
  ∀ c23 : Fin 3, (c6 ≠ c23 ∧ c8 ≠ c23 ∧ c22 ≠ c23) → ∀ c24 : Fin 3, (c6 ≠ c24 ∧ c7 ≠ c24) →
  ∀ c25 : Fin 3, (c1 ≠ c25 ∧ c16 ≠ c25) → ∀ c26 : Fin 3, (c16 ≠ c26 ∧ c24 ≠ c26 ∧ c25 ≠ c26) →
  c0 = c1 ∧ c2 = c3

private instance instDecidableFinish0 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : Fin 3) :
    Decidable (finish0 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12) := by
  unfold finish0
  iterate 14
    apply decideColor
    intro
    apply decideImp
  infer_instance

private def crossing (c0 c1 c2 c3 : Fin 3) : Prop :=
  ∀ c4 : Fin 3, (c0 ≠ c4 ∧ c2 ≠ c4 ∧ c3 ≠ c4) → ∀ c5 : Fin 3, (c0 ≠ c5 ∧ c1 ≠ c5 ∧ c4 ≠ c5) →
  ∀ c6 : Fin 3, (c1 ≠ c6 ∧ c5 ≠ c6) → ∀ c7 : Fin 3, (c3 ≠ c7 ∧ c4 ≠ c7 ∧ c6 ≠ c7) →
  ∀ c8 : Fin 3, (c2 ≠ c8 ∧ c4 ≠ c8 ∧ c6 ≠ c8) → ∀ c9 : Fin 3, (c0 ≠ c9 ∧ c8 ≠ c9) →
  ∀ c10 : Fin 3, (c8 ≠ c10 ∧ c9 ≠ c10) → ∀ c11 : Fin 3, (c2 ≠ c11 ∧ c9 ≠ c11) →
  ∀ c12 : Fin 3, (c4 ≠ c12 ∧ c6 ≠ c12) →
  finish0 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12

private instance instDecidableCrossing (a b c d : Fin 3) :
    Decidable (crossing a b c d) := by
  unfold crossing
  iterate 9
    apply decideColor
    intro
    apply decideImp
  infer_instance

private theorem force0 : ∀ a b c d, crossing a b c d := by decide +kernel

private def finish1 (c0 c1 c2 c3 c4 c5 c6 c7 _c8 _c9 c10 c11 c12 : Fin 3) : Prop :=
  ∀ c13 : Fin 3, (c4 ≠ c13 ∧ c7 ≠ c13) → ∀ c14 : Fin 3, (c7 ≠ c14 ∧ c10 ≠ c14 ∧ c13 ≠ c14) →
  ∀ c15 : Fin 3, (c4 ≠ c15 ∧ c13 ≠ c15) → ∀ c16 : Fin 3, (c0 ≠ c16 ∧ c5 ≠ c16) →
  ∀ c17 : Fin 3, (c0 ≠ c17 ∧ c15 ≠ c17 ∧ c16 ≠ c17) →
  ∀ c18 : Fin 3, (c2 ≠ c18 ∧ c12 ≠ c18 ∧ c16 ≠ c18) →
  ∀ c19 : Fin 3, (c6 ≠ c19 ∧ c15 ≠ c19 ∧ c17 ≠ c19) → ∀ c20 : Fin 3, (c7 ≠ c20 ∧ c12 ≠ c20) →
  ∀ c21 : Fin 3, (c10 ≠ c21 ∧ c11 ≠ c21 ∧ c20 ≠ c21) → ∀ c22 : Fin 3, (c6 ≠ c22 ∧ c7 ≠ c22) →
  ∀ c23 : Fin 3, (c10 ≠ c23 ∧ c14 ≠ c23 ∧ c22 ≠ c23) →
  c0 = c1 ∧ c2 = c3 ∧ c0 = c2

private instance instDecidableFinish1 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : Fin 3) :
    Decidable (finish1 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12) := by
  unfold finish1
  iterate 11
    apply decideColor
    intro
    apply decideImp
  infer_instance

private def equalityTile (c0 c1 c2 c3 : Fin 3) : Prop :=
  ∀ c4 : Fin 3, (c0 ≠ c4 ∧ c2 ≠ c4 ∧ c3 ≠ c4) → ∀ c5 : Fin 3, (c2 ≠ c5 ∧ c4 ≠ c5) →
  ∀ c6 : Fin 3, (c3 ≠ c6 ∧ c4 ≠ c6) → ∀ c7 : Fin 3, (c5 ≠ c7 ∧ c6 ≠ c7) →
  ∀ c8 : Fin 3, (c0 ≠ c8 ∧ c4 ≠ c8 ∧ c7 ≠ c8) → ∀ c9 : Fin 3, (c1 ≠ c9 ∧ c7 ≠ c9 ∧ c8 ≠ c9) →
  ∀ c10 : Fin 3, (c1 ≠ c10 ∧ c9 ≠ c10) → ∀ c11 : Fin 3, (c5 ≠ c11 ∧ c7 ≠ c11 ∧ c10 ≠ c11) →
  ∀ c12 : Fin 3, (c2 ≠ c12 ∧ c7 ≠ c12) →
  finish1 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12

private instance instDecidableEqualityTile (a b c d : Fin 3) :
    Decidable (equalityTile a b c d) := by
  unfold equalityTile
  iterate 9
    apply decideColor
    intro
    apply decideImp
  infer_instance

private theorem force1 : ∀ a b c d, equalityTile a b c d := by decide +kernel

private def finish2 (c0 c1 c2 c3 c4 _c5 c6 c7 c8 c9 _c10 c11 c12 : Fin 3) : Prop :=
  ∀ c13 : Fin 3, (c3 ≠ c13 ∧ c9 ≠ c13 ∧ c12 ≠ c13) →
  ∀ c14 : Fin 3, (c4 ≠ c14 ∧ c7 ≠ c14 ∧ c11 ≠ c14) →
  ∀ c15 : Fin 3, (c3 ≠ c15 ∧ c7 ≠ c15 ∧ c13 ≠ c15) →
  ∀ c16 : Fin 3, (c6 ≠ c16 ∧ c11 ≠ c16 ∧ c12 ≠ c16) → ∀ c17 : Fin 3, (c7 ≠ c17 ∧ c14 ≠ c17) →
  ∀ c18 : Fin 3, (c1 ≠ c18 ∧ c8 ≠ c18 ∧ c17 ≠ c18) →
  c0 = c1 ∧ c2 = c3 ∧ c0 ≠ c2

private instance instDecidableFinish2 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : Fin 3) :
    Decidable (finish2 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12) := by
  unfold finish2
  iterate 6
    apply decideColor
    intro
    apply decideImp
  infer_instance

private def inequalityTile (c0 c1 c2 c3 : Fin 3) : Prop :=
  ∀ c4 : Fin 3, (c2 ≠ c4 ∧ c3 ≠ c4) →
  ∀ c5 : Fin 3, (c3 ≠ c5 ∧ c4 ≠ c5) → ∀ c6 : Fin 3, (c2 ≠ c6 ∧ c4 ≠ c6) →
  ∀ c7 : Fin 3, (c5 ≠ c7 ∧ c6 ≠ c7) → ∀ c8 : Fin 3, (c1 ≠ c8 ∧ c5 ≠ c8 ∧ c7 ≠ c8) →
  ∀ c9 : Fin 3, (c0 ≠ c9 ∧ c6 ≠ c9) → ∀ c10 : Fin 3, (c0 ≠ c10 ∧ c5 ≠ c10 ∧ c9 ≠ c10) →
  ∀ c11 : Fin 3, (c4 ≠ c11 ∧ c9 ≠ c11) → ∀ c12 : Fin 3, (c5 ≠ c12 ∧ c10 ≠ c12 ∧ c11 ≠ c12) →
  finish2 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12

private instance instDecidableInequalityTile (a b c d : Fin 3) :
    Decidable (inequalityTile a b c d) := by
  unfold inequalityTile
  iterate 9
    apply decideColor
    intro
    apply decideImp
  infer_instance

private theorem force2 : ∀ a b c d, inequalityTile a b c d := by decide +kernel

-- The three color certificates use a separate kernel check for each local contact.
private theorem local_sound {k : Fin 3} {c : Fin 27 → Fin 3} (h : LocalColoring k c) :
    c 0 = c 1 ∧ c 2 = c 3 ∧ Ports k (c 0) (c 2) := by
  unfold LocalColoring at h
  fin_cases k
  · have hc : c 0 = c 1 ∧ c 2 = c 3 := by
      refine force0 (c 0) (c 1) (c 2) (c 3)
        (c 4) ?_ (c 5) ?_ (c 6) ?_ (c 7) ?_ (c 8) ?_ (c 9) ?_ (c 10) ?_ (c 11) ?_
        (c 12) ?_ (c 13) ?_ (c 14) ?_ (c 15) ?_ (c 16) ?_ (c 17) ?_ (c 18) ?_ (c 19) ?_
        (c 20) ?_ (c 21) ?_ (c 22) ?_ (c 23) ?_ (c 24) ?_ (c 25) ?_ (c 26) ?_
      all_goals repeat' apply And.intro
      all_goals apply h <;> decide +kernel
    exact ⟨hc.1, hc.2, by simp [Ports]⟩
  · have hc : c 0 = c 1 ∧ c 2 = c 3 ∧ c 0 = c 2 := by
      refine force1 (c 0) (c 1) (c 2) (c 3)
        (c 4) ?_ (c 5) ?_ (c 6) ?_ (c 7) ?_ (c 8) ?_ (c 9) ?_ (c 10) ?_ (c 11) ?_
        (c 12) ?_ (c 13) ?_ (c 14) ?_ (c 15) ?_ (c 16) ?_ (c 17) ?_ (c 18) ?_ (c 19) ?_
        (c 20) ?_ (c 21) ?_ (c 22) ?_ (c 23) ?_
      all_goals repeat' apply And.intro
      all_goals apply h <;> decide +kernel
    exact ⟨hc.1, hc.2.1, by simpa [Ports] using hc.2.2⟩
  · have hc : c 0 = c 1 ∧ c 2 = c 3 ∧ c 0 ≠ c 2 := by
      refine force2 (c 0) (c 1) (c 2) (c 3)
        (c 4) ?_ (c 5) ?_ (c 6) ?_ (c 7) ?_ (c 8) ?_ (c 9) ?_ (c 10) ?_ (c 11) ?_
        (c 12) ?_ (c 13) ?_ (c 14) ?_ (c 15) ?_ (c 16) ?_ (c 17) ?_ (c 18) ?_
      all_goals repeat' apply And.intro
      all_goals apply h <;> decide +kernel
    exact ⟨hc.1, hc.2.1, by simpa [Ports] using hc.2.2⟩

private def equalSample (k : Fin 3) : Fin 27 → Fin 3 :=
  match k.val with
  | 0 => ![0, 0, 0, 0, 1, 2, 1, 2, 2, 1, 0, 2, 2, 0, 2, 1, 0, 2, 1, 1, 0, 2, 1, 0, 0, 1, 2]
  | 1 => ![0, 0, 0, 0, 1, 2, 2, 0, 2, 1, 2, 1, 1, 2, 1, 0, 1, 2, 2, 1, 2, 0, 1, 0, 0, 0, 0]
  | _ => fun _ => 0

private def distinctSample (k : Fin 3) : Fin 27 → Fin 3 :=
  match k.val with
  | 0 => ![0, 0, 1, 1, 2, 1, 2, 0, 0, 1, 2, 2, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 1, 1, 1, 2]
  | _ => ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 2, 0, 1, 2, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem samples (k : Fin 3) :
    (k ≠ 2 → LocalColoring k (equalSample k) ∧
      equalSample k 0 = 0 ∧ equalSample k 1 = 0 ∧
      equalSample k 2 = 0 ∧ equalSample k 3 = 0) ∧
    (k ≠ 1 → LocalColoring k (distinctSample k) ∧
      distinctSample k 0 = 0 ∧ distinctSample k 1 = 0 ∧
      distinctSample k 2 = 1 ∧ distinctSample k 3 = 1) := by
  revert k
  decide +kernel

private def recolor (a b : Fin 3) (x : Fin 3) : Fin 3 :=
  if x = 0 then a else if x = 1 then b else 3 - a - b

private theorem recolor_injective :
    ∀ a b : Fin 3, a ≠ b → Function.Injective (recolor a b) := by
  unfold Function.Injective
  decide +kernel

private theorem local_complete {k : Fin 3} {a b : Fin 3} (h : Ports k a b) :
    ∃ c, LocalColoring k c ∧ c 0 = a ∧ c 1 = a ∧ c 2 = b ∧ c 3 = b := by
  by_cases hab : a = b
  · subst b
    have hs := (samples k).1 (fun hk => h.2 hk rfl)
    refine ⟨fun i => equalSample k i + a, ?_, ?_, ?_, ?_, ?_⟩
    · intro p q hpq hm he
      exact hs.1 p q hpq hm (add_right_cancel he)
    all_goals simp [hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]
  · have hs := (samples k).2 (fun hk => hab (h.1 hk))
    refine ⟨fun i => recolor a b (distinctSample k i), ?_, ?_, ?_, ?_, ?_⟩
    · intro p q hpq hm he
      exact hs.1 p q hpq hm (recolor_injective a b hab he)
    all_goals simp [recolor, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]

/-! ### The array of crossings -/

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

-- A wire is a triple of column, row and pin. A shared port belongs to the
-- tile on the right or above, so each segment has one name in the whole grid.
private def wire (i j : ℕ) (p : Fin 27) : ℕ × ℕ × Fin 27 :=
  (i + (if p = 1 then 1 else 0), j + (if p = 3 then 1 else 0),
    if p = 1 then 0 else if p = 3 then 2 else p)

private theorem wire_eq {i j u v : ℕ} {p q : Fin 27} (h : wire i j p = wire u v q) :
    (i = u ∧ j = v ∧ p = q) ∨
      (j = v ∧ ((i + 1 = u ∧ p = 1 ∧ q = 0) ∨ (u + 1 = i ∧ p = 0 ∧ q = 1))) ∨
      (i = u ∧ ((j + 1 = v ∧ p = 3 ∧ q = 2) ∨ (v + 1 = j ∧ p = 2 ∧ q = 3))) := by
  simp only [wire, Prod.mk.injEq] at h
  split_ifs at h <;> grind

private theorem wire_injective (i j : ℕ) : Function.Injective (wire i j) := by
  intro p q h
  rcases wire_eq h with h | ⟨_, h | h⟩ | ⟨_, h | h⟩
  · exact h.2.2
  all_goals omega

private def kind (A : ℕ → ℕ → Bool) (i j : ℕ) : Fin 3 :=
  if i = j then 1 else if A i j then 2 else 0

private def localEdges (k : Fin 3) : List (Fin 27 × Fin 27) :=
  ((List.finRange 27) ×ˢ (List.finRange 27)).filter fun (p, q) =>
    decide (p < q ∧ Meets (tiles k p) (tiles k q))

private theorem localEdges_spec {k : Fin 3} {p q : Fin 27} :
    (p, q) ∈ localEdges k ↔ p < q ∧ Meets (tiles k p) (tiles k q) := by
  simp [localEdges]

private def arcList (A : ℕ → ℕ → Bool) (n : ℕ) : List ((ℕ × ℕ × Fin 27) × (ℕ × ℕ × Fin 27)) :=
  ((List.range n) ×ˢ (List.range n)).flatMap fun (i, j) =>
    (localEdges (kind A i j)).map (Prod.map (wire i j) (wire i j))

private def Arc (A : ℕ → ℕ → Bool) (n : ℕ) (x y : ℕ × ℕ × Fin 27) : Prop :=
  ∃ i < n, ∃ j < n, ∃ p q, p < q ∧ Meets (tiles (kind A i j) p) (tiles (kind A i j) q) ∧
    wire i j p = x ∧ wire i j q = y

private theorem arcList_spec {A : ℕ → ℕ → Bool} {n : ℕ} {x y : ℕ × ℕ × Fin 27} :
    (x, y) ∈ arcList A n ↔ Arc A n x y := by
  simp only [arcList, Arc, List.mem_flatMap, Prod.exists, List.mem_product, List.mem_range,
    List.mem_map, localEdges_spec, Prod.map_apply, Prod.mk.injEq]
  grind

private theorem common_tile {i j u v : ℕ} {p q r s : Fin 27}
    (hpq : p ≠ q) (hp : wire i j p = wire u v r) (hq : wire i j q = wire u v s) :
    i = u ∧ j = v := by
  have h₁ := wire_eq hp
  have h₂ := wire_eq hq
  grind

private theorem arc_asymm {A : ℕ → ℕ → Bool} {n : ℕ} {x y : ℕ × ℕ × Fin 27} (h : Arc A n x y) :
    ¬ Arc A n y x := by
  rintro ⟨u, -, v, -, r, s, hrs, -, hry, hsx⟩
  obtain ⟨i, -, j, -, p, q, hpq, -, hpx, hqy⟩ := h
  obtain ⟨rfl, rfl⟩ := common_tile hpq.ne (hpx.trans hsx.symm) (hqy.trans hry.symm)
  have hps := wire_injective _ _ (hpx.trans hsx.symm)
  have hqr := wire_injective _ _ (hqy.trans hry.symm)
  subst s
  subst r
  exact (lt_asymm hpq hrs)

private theorem arcList_nodup (A : ℕ → ℕ → Bool) (n : ℕ) : (arcList A n).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_, ?_⟩
  · rintro ⟨i, j⟩ _
    exact (((List.nodup_finRange 27).product (List.nodup_finRange 27)).filter _).map
      (Prod.map_injective.mpr ⟨wire_injective i j, wire_injective i j⟩)
  · apply (List.nodup_range.product List.nodup_range).pairwise_of_forall_ne
    rintro ⟨i, j⟩ _ ⟨u, v⟩ _ h ⟨x, y⟩ hx hy
    obtain ⟨⟨p, q⟩, he, hp⟩ := List.mem_map.mp hx
    obtain ⟨⟨r, s⟩, -, hr⟩ := List.mem_map.mp hy
    simp only [Prod.map_apply, Prod.mk.injEq] at hp hr
    exact h (Prod.ext_iff.mpr (common_tile (localEdges_spec.mp he).1.ne
      (hp.1.trans hr.1.symm) (hp.2.trans hr.2.symm)))

-- Store the two coordinates in self-delimiting frames. Bracket the pin with two
-- true bits so the final bit stays nonzero in the binary encoding of the vertex.
private def label (w : ℕ × ℕ × Fin 27) : List Bool :=
  delimit (List.replicate w.1 false) ++
    (delimit (List.replicate w.2.1 false) ++ (true :: List.replicate w.2.2.val false ++ [true]))

private def number (w : ℕ × ℕ × Fin 27) : ℕ := TM2Recursive.bitsVal (label w)

private theorem encode_number (w : ℕ × ℕ × Fin 27) : bitEncode (number w) = label w := by
  apply EmitSS.encodeNat_bitsVal
  simp [label, List.getLast?_cons]

private theorem number_injective : Function.Injective number := by
  let unpack (n : ℕ) :=
    let bs := bitEncode n
    let rest := afterFrame bs
    ((firstFrame bs).length, (firstFrame rest).length, (afterFrame rest).length - 2)
  have read (w : ℕ × ℕ × Fin 27) : unpack (number w) = (w.1, w.2.1, w.2.2.val) := by
    simp only [unpack, encode_number, label, firstFrame_delimit, afterFrame_delimit,
      List.length_replicate, List.length_cons, List.length_append, List.length_nil]
    congr 2
  intro u v h
  have e := congrArg unpack h
  rw [read, read, Prod.mk.injEq, Prod.mk.injEq] at e
  exact Prod.ext e.1 (Prod.ext e.2.1 (Fin.ext e.2.2))

-- Two frames of length at most 2n + 1 and a suffix of at most 28 bits suffice.
-- The vertex count itself therefore has a binary encoding of length 4n + 31.
private def bound (n : ℕ) : ℕ := 2 ^ (4 * n + 30)

private theorem number_lt {n : ℕ} {w : ℕ × ℕ × Fin 27} (hi : w.1 ≤ n) (hj : w.2.1 ≤ n) :
    number w < bound n := by
  rw [bound, ← Nat.size_le, ← BinaryNatEncoding.length_bitEncode, encode_number]
  simp only [label, List.length_append, length_delimit, List.length_replicate, List.length_cons,
    List.length_nil]
  have := w.2.2.isLt
  omega

private theorem wire_bound {n i j : ℕ} (hi : i < n) (hj : j < n) (p : Fin 27) :
    number (wire i j p) < bound n := by
  apply number_lt <;> simp only [wire] <;> split_ifs <;> omega

private def instanceOf (A : ℕ → ℕ → Bool) (n : ℕ) : GraphColoringInstance :=
  (bound n, (arcList A n).map (Prod.map number number), 3)

private theorem encodedArc {A : ℕ → ℕ → Bool} {n x y : ℕ} :
    (x, y) ∈ (instanceOf A n).2.1 ↔
      ∃ a b, Arc A n a b ∧ number a = x ∧ number b = y := by
  simp only [instanceOf, List.mem_map, Prod.exists, Prod.map_apply, Prod.mk.injEq, arcList_spec]

private theorem proper_instance (A : ℕ → ℕ → Bool) (n : ℕ) :
    GraphColoring.WellFormed (instanceOf A n) := by
  refine ⟨(arcList_nodup _ _).map (Prod.map_injective.mpr
    ⟨number_injective, number_injective⟩), ?_⟩
  rintro ⟨x, y⟩ h
  obtain ⟨a, b, hab, rfl, rfl⟩ := encodedArc.mp h
  have hab₀ := hab
  obtain ⟨i, hi, j, hj, p, q, hpq, -, rfl, rfl⟩ := hab
  refine ⟨wire_bound hi hj _, wire_bound hi hj _, ?_, ?_⟩
  · exact fun he => hpq.ne (wire_injective _ _ (number_injective he))
  · rintro hm
    obtain ⟨x, y, hxy, hx, hy⟩ := encodedArc.mp hm
    rw [number_injective hx, number_injective hy] at hxy
    exact arc_asymm hab₀ hxy

private def wireFin {n i j : ℕ} (hi : i < n) (hj : j < n) (p : Fin 27) : Fin (bound n) :=
  ⟨number (wire i j p), wire_bound hi hj p⟩

private theorem adj_wire {A : ℕ → ℕ → Bool} {n i j : ℕ} (hi : i < n) (hj : j < n)
    {p q : Fin 27} (hpq : p ≠ q) (h : Meets (tiles (kind A i j) p) (tiles (kind A i j) q)) :
    (Graph (instanceOf A n)).Adj (wireFin hi hj p) (wireFin hi hj q) := by
  change wireFin hi hj p ≠ wireFin hi hj q ∧
    ((number (wire i j p), number (wire i j q)) ∈ (instanceOf A n).2.1 ∨
    (number (wire i j q), number (wire i j p)) ∈ (instanceOf A n).2.1)
  refine ⟨fun he => hpq (wire_injective _ _ (number_injective (congrArg Fin.val he))), ?_⟩
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact Or.inl (encodedArc.mpr ⟨_, _, ⟨i, hi, j, hj, p, q, hlt, h, rfl, rfl⟩, rfl, rfl⟩)
  · exact Or.inr (encodedArc.mpr ⟨_, _, ⟨i, hi, j, hj, q, p, hgt, (meets_comm ..).mp h,
      rfl, rfl⟩, rfl, rfl⟩)

private theorem coloring_iff (A : ℕ → ℕ → Bool) (n : ℕ) :
    (Graph (instanceOf A n)).Colorable 3 ↔
      ∃ c : Fin n → Fin 3, ∀ i j : Fin n, A i j → i ≠ j → c i ≠ c j := by
  classical
  constructor
  · rintro ⟨f⟩
    by_cases hn : n = 0
    · subst n
      exact ⟨fun i => i.elim0, fun i => i.elim0⟩
    have h0 : 0 < n := Nat.pos_of_ne_zero hn
    have hloc (i j : Fin n) : LocalColoring (kind A i j)
        (fun p => f (wireFin i.isLt j.isLt p)) :=
      fun _ _ hpq hm => f.valid (adj_wire i.isLt j.isLt hpq hm)
    let row (j : Fin n) := f (wireFin h0 j.isLt 0)
    let col (i : Fin n) := f (wireFin i.isLt h0 2)
    have row_at (j : Fin n) (i : ℕ) (hi : i < n) : f (wireFin hi j.isLt 0) = row j := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have hb : i < n := by omega
        have he : wireFin hi j.isLt 0 = wireFin hb j.isLt 1 := by
          apply Fin.ext
          simp [wireFin, wire]
        rw [he, ← (local_sound (hloc ⟨i, hb⟩ j)).1]
        exact ih hb
    have col_at (i : Fin n) (j : ℕ) (hj : j < n) : f (wireFin i.isLt hj 2) = col i := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have hb : j < n := by omega
        have he : wireFin i.isLt hj 2 = wireFin i.isLt hb 3 := by
          apply Fin.ext
          simp [wireFin, wire]
        rw [he, ← (local_sound (hloc i ⟨j, hb⟩)).2.1]
        exact ih hb
    have condition (i j : Fin n) : Ports (kind A i j) (row j) (col i) := by
      simpa only [row_at j i i.isLt, col_at i j j.isLt] using (local_sound (hloc i j)).2.2
    have diag (i : Fin n) : row i = col i := (condition i i).1 (by simp [kind])
    refine ⟨row, fun i j hij hne he => ?_⟩
    have hval : (i : ℕ) ≠ j := fun hh => hne (Fin.ext hh)
    exact (condition i j).2 (by simp [kind, hval, hij]) (he.symm.trans (diag i))
  · rintro ⟨c, hc⟩
    have port (i j : Fin n) : Ports (kind A i j) (c j) (c i) := by
      by_cases he : i = j
      · subst j
        simp [kind, Ports]
      · have hne : (i : ℕ) ≠ j := fun h => he (Fin.ext h)
        by_cases hA : A i j
        · simp [kind, Ports, hne, hA, (hc i j hA he).symm]
        · simp [kind, Ports, hne, hA]
    choose paint hp using fun i j => local_complete (port i j)
    have agrees {i j u v : Fin n} {p q : Fin 27}
        (he : wire i j p = wire u v q) : paint i j p = paint u v q := by
      rcases wire_eq he with ⟨hi, hj, rfl⟩ | ⟨hj, h | h⟩ | ⟨hi, h | h⟩
      · rw [Fin.ext hi, Fin.ext hj]
      · obtain ⟨-, rfl, rfl⟩ := h
        rw [(hp i j).2.2.1, (hp u v).2.1, Fin.ext hj]
      · obtain ⟨-, rfl, rfl⟩ := h
        rw [(hp i j).2.1, (hp u v).2.2.1, Fin.ext hj]
      · obtain ⟨-, rfl, rfl⟩ := h
        rw [(hp i j).2.2.2.2, (hp u v).2.2.2.1, Fin.ext hi]
      · obtain ⟨-, rfl, rfl⟩ := h
        rw [(hp i j).2.2.2.1, (hp u v).2.2.2.2, Fin.ext hi]
    let candidate (x : Fin (bound n)) (a : Fin n × Fin n × Fin 27) :=
      wireFin a.1.isLt a.2.1.isLt a.2.2 = x
    let f (x : Fin (bound n)) : Fin 3 :=
      if h : ∃ a, candidate x a then paint h.choose.1 h.choose.2.1 h.choose.2.2 else 0
    have value (i j : Fin n) (p : Fin 27) : f (wireFin i.isLt j.isLt p) = paint i j p := by
      have h : ∃ a, candidate (wireFin i.isLt j.isLt p) a := ⟨(i, j, p), rfl⟩
      simp only [f, dite_eq_left h]
      exact agrees (number_injective (congrArg Fin.val h.choose_spec))
    refine ⟨⟨f, ?_⟩⟩
    intro x y hxy
    have h : (x.val, y.val) ∈ (instanceOf A n).2.1 ∨
        (y.val, x.val) ∈ (instanceOf A n).2.1 := hxy.2
    have proper {x y : Fin (bound n)} (h : (x.val, y.val) ∈ (instanceOf A n).2.1) :
        f x ≠ f y := by
      obtain ⟨a, b, ⟨i, hi, j, hj, p, q, hlt, hm, rfl, rfl⟩, hx, hy⟩ := encodedArc.mp h
      have ex : wireFin hi hj p = x := Fin.ext hx
      have ey : wireFin hi hj q = y := Fin.ext hy
      rw [← ex, ← ey, value ⟨i, hi⟩ ⟨j, hj⟩ p, value ⟨i, hi⟩ ⟨j, hj⟩ q]
      exact (hp ⟨i, hi⟩ ⟨j, hj⟩).1 p q hlt.ne hm
    exact h.elim proper (fun h => (proper h).symm)

/-! ### Geometry of the array -/

private def InBox (s : Stroke) (z : ℝ × ℝ) : Prop :=
  ((s.lo.1 : ℝ) ≤ z.1 ∧ z.1 ≤ (s.hi.1 : ℝ)) ∧
  ((s.lo.2 : ℝ) ≤ z.2 ∧ z.2 ≤ (s.hi.2 : ℝ))

private def Straight (s : Stroke) : Prop :=
  (s.lo.1 ≤ s.hi.1 ∧ s.lo.2 ≤ s.hi.2) ∧
  s.lo ≠ s.hi ∧ (s.lo.1 = s.hi.1 ∨ s.lo.2 = s.hi.2)

private instance instDecidableStraight (s : Stroke) : Decidable (Straight s) := by
  unfold Straight
  infer_instance

private theorem mem_segment_iff_box {s : Stroke} (h : Straight s) (z : ℝ × ℝ) :
    z ∈ segment ℝ (gridPoint s.lo) (gridPoint s.hi) ↔ InBox s z := by
  let S := segment ℝ (gridPoint s.lo) (gridPoint s.hi)
  let X := (LinearMap.fst ℝ ℝ ℝ).toAffineMap
  let Y := (LinearMap.snd ℝ ℝ ℝ).toAffineMap
  have hx : X '' S = Set.Icc (s.lo.1 : ℝ) (s.hi.1 : ℝ) := by
    change X '' segment ℝ (gridPoint s.lo) (gridPoint s.hi) = _
    rw [image_segment]
    change segment ℝ (s.lo.1 : ℝ) (s.hi.1 : ℝ) = _
    exact segment_eq_Icc (by exact_mod_cast h.1.1)
  have hy : Y '' S = Set.Icc (s.lo.2 : ℝ) (s.hi.2 : ℝ) := by
    change Y '' segment ℝ (gridPoint s.lo) (gridPoint s.hi) = _
    rw [image_segment]
    change segment ℝ (s.lo.2 : ℝ) (s.hi.2 : ℝ) = _
    exact segment_eq_Icc (by exact_mod_cast h.1.2)
  have coordX (w : ℝ × ℝ) (hw : w ∈ S) : w.1 ∈ Set.Icc (s.lo.1 : ℝ) (s.hi.1 : ℝ) := by
    rw [← hx]
    exact Set.mem_image_of_mem X hw
  have coordY (w : ℝ × ℝ) (hw : w ∈ S) : w.2 ∈ Set.Icc (s.lo.2 : ℝ) (s.hi.2 : ℝ) := by
    rw [← hy]
    exact Set.mem_image_of_mem Y hw
  change z ∈ S ↔ InBox s z
  refine ⟨fun hz => ⟨coordX z hz, coordY z hz⟩, fun hz => ?_⟩
  rcases h.2.2 with h₁ | h₂
  · have hzy : z.2 ∈ Y '' S := hy.symm ▸ (show z.2 ∈ Set.Icc (s.lo.2 : ℝ) (s.hi.2 : ℝ) from hz.2)
    obtain ⟨w, hw, he⟩ := hzy
    have hw' := coordX w hw
    have hz' : z.1 ∈ Set.Icc (s.lo.1 : ℝ) (s.hi.1 : ℝ) := hz.1
    rw [h₁, Set.Icc_self, Set.mem_singleton_iff] at hw' hz'
    exact Prod.ext (hw'.trans hz'.symm) he ▸ hw
  · have hzx : z.1 ∈ X '' S := hx.symm ▸ (show z.1 ∈ Set.Icc (s.lo.1 : ℝ) (s.hi.1 : ℝ) from hz.1)
    obtain ⟨w, hw, he⟩ := hzx
    have hw' := coordY w hw
    have hz' : z.2 ∈ Set.Icc (s.lo.2 : ℝ) (s.hi.2 : ℝ) := hz.2
    rw [h₂, Set.Icc_self, Set.mem_singleton_iff] at hw' hz'
    exact Prod.ext he (hw'.trans hz'.symm) ▸ hw

private def inner (p : ℤ × ℤ) : Prop := 0 ≤ p.1 ∧ p.1 ≤ 38 ∧ 0 ≤ p.2 ∧ p.2 ≤ 38

private instance instDecidableInner (p : ℤ × ℤ) : Decidable (inner p) := by
  unfold inner
  infer_instance

private def EndsInTile (p : Fin 27) (s : Stroke) : Prop :=
  if p = 0 then s.lo = (-1, 2) ∧ s.hi.2 = 2 ∧ inner s.hi
  else if p = 1 then s.hi = (39, 2) ∧ s.lo.2 = 2 ∧ inner s.lo
  else if p = 2 then s.lo = (2, -1) ∧ s.hi.1 = 2 ∧ inner s.hi
  else if p = 3 then s.hi = (2, 39) ∧ s.lo.1 = 2 ∧ inner s.lo
  else inner s.lo ∧ inner s.hi

private instance instDecidableEndsInTile (p : Fin 27) (s : Stroke) :
    Decidable (EndsInTile p s) := by
  unfold EndsInTile
  infer_instance

private theorem tiles_shape : ∀ k p, Straight (tiles k p) ∧ EndsInTile p (tiles k p) := by
  decide +kernel

private def HitCertificate (s t : Stroke) : Prop :=
  lower s t = upper s t ∧ inner (lower s t) ∧
    (lower s t = s.lo ∨ lower s t = s.hi ∨ lower s t = t.lo ∨ lower s t = t.hi)

private instance instDecidableHitCertificate (s t : Stroke) :
    Decidable (HitCertificate s t) := by
  unfold HitCertificate
  infer_instance

-- Check every pair of pieces in each of the three contact gadgets.
private theorem tiles_hit :
    ∀ k p q, p ≠ q → Meets (tiles k p) (tiles k q) →
      HitCertificate (tiles k p) (tiles k q) := by
  decide +kernel

private theorem box_intersection {s t : Stroke} {z : ℝ × ℝ} (hs : InBox s z) :
    InBox t z ↔
      ((lower s t).1 : ℝ) ≤ z.1 ∧ z.1 ≤ ((upper s t).1 : ℝ) ∧
      ((lower s t).2 : ℝ) ≤ z.2 ∧ z.2 ≤ ((upper s t).2 : ℝ) := by
  simp only [lower, upper, Int.cast_max, Int.cast_min, max_le_iff, le_min_iff, InBox] at *
  tauto

private theorem local_intersection {k : Fin 3} {p q : Fin 27} (hn : p ≠ q) {z : ℝ × ℝ}
    (hp : InBox (tiles k p) z) (hq : InBox (tiles k q) z) :
    Meets (tiles k p) (tiles k q) ∧ z = gridPoint (lower (tiles k p) (tiles k q)) := by
  have hi := (box_intersection hp).mp hq
  have hm : Meets (tiles k p) (tiles k q) :=
    ⟨by exact_mod_cast hi.1.trans hi.2.1, by exact_mod_cast hi.2.2.1.trans hi.2.2.2⟩
  have hu := (tiles_hit k p q hn hm).1
  rw [← hu] at hi
  exact ⟨hm, Prod.ext (le_antisymm hi.2.1 hi.1) (le_antisymm hi.2.2.2 hi.2.2.1)⟩

private theorem hit_mem {s t : Stroke} (h : Meets s t) :
    InBox s (gridPoint (lower s t)) ∧ InBox t (gridPoint (lower s t)) := by
  change (lower s t).1 ≤ (upper s t).1 ∧ (lower s t).2 ≤ (upper s t).2 at h
  simp only [InBox, gridPoint, lower, upper, Int.cast_le, max_le_iff, le_min_iff] at h ⊢
  rcases h with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  exact ⟨⟨⟨le_max_left _ _, a⟩, ⟨le_max_left _ _, c⟩⟩,
    ⟨⟨le_max_right _ _, b⟩, ⟨le_max_right _ _, d⟩⟩⟩

private def offset (i j : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (40 * (i : ℤ) + p.1, 40 * (j : ℤ) + p.2)

private def unoffset (i j : ℕ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 - 40 * (i : ℝ), z.2 - 40 * (j : ℝ))

private def shift (i j : ℕ) (s : Stroke) : Stroke :=
  ⟨offset i j s.lo, offset i j s.hi⟩

private theorem box_shift {i j : ℕ} {s : Stroke} {z : ℝ × ℝ} :
    InBox (shift i j s) z ↔ InBox s (unoffset i j z) := by
  simp only [InBox, shift, offset, unoffset, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast, le_sub_iff_add_le, sub_le_iff_le_add]
  rw [add_comm (s.lo.1 : ℝ), add_comm (s.lo.2 : ℝ), add_comm (s.hi.1 : ℝ),
    add_comm (s.hi.2 : ℝ)]

private theorem straight_shift {i j : ℕ} {s : Stroke} (h : Straight s) :
    Straight (shift i j s) := by
  simpa [Straight, shift, offset, Prod.ext_iff] using h

private def patch (A : ℕ → ℕ → Bool) (i j : ℕ) (p : Fin 27) : Stroke :=
  shift i j (tiles (kind A i j) p)

private def WallBounds (p : Fin 27) (s : Stroke) : Prop :=
  (-1 ≤ s.lo.1 ∧ s.hi.1 ≤ 39) ∧ (-1 ≤ s.lo.2 ∧ s.hi.2 ≤ 39) ∧
    (s.lo.1 = -1 → p = 0 ∧ s.lo.2 = 2 ∧ s.hi.2 = 2) ∧
    (s.hi.1 = 39 → p = 1 ∧ s.lo.2 = 2 ∧ s.hi.2 = 2) ∧
    (s.lo.2 = -1 → p = 2 ∧ s.lo.1 = 2 ∧ s.hi.1 = 2) ∧
    (s.hi.2 = 39 → p = 3 ∧ s.lo.1 = 2 ∧ s.hi.1 = 2)

private instance instDecidableWallBounds (p : Fin 27) (s : Stroke) :
    Decidable (WallBounds p s) := by
  unfold WallBounds
  infer_instance

private theorem wall_bounds : ∀ k p, WallBounds p (tiles k p) := by
  decide +kernel

private theorem patch_box {A : ℕ → ℕ → Bool} {i j : ℕ} {p : Fin 27} {z : ℝ × ℝ}
    (h : InBox (patch A i j p) z) :
    (-1 ≤ (unoffset i j z).1 ∧ (unoffset i j z).1 ≤ 39) ∧
    (-1 ≤ (unoffset i j z).2 ∧ (unoffset i j z).2 ≤ 39) ∧
    ((unoffset i j z).1 = -1 → p = 0 ∧ (unoffset i j z).2 = 2) ∧
    ((unoffset i j z).1 = 39 → p = 1 ∧ (unoffset i j z).2 = 2) ∧
    ((unoffset i j z).2 = -1 → p = 2 ∧ (unoffset i j z).1 = 2) ∧
    ((unoffset i j z).2 = 39 → p = 3 ∧ (unoffset i j z).1 = 2) := by
  let s := tiles (kind A i j) p
  let w := unoffset i j z
  have hm : InBox s w := box_shift.mp h
  obtain ⟨⟨ha, hb⟩, ⟨hc, hd⟩, e, f, g, k⟩ := wall_bounds (kind A i j) p
  change -1 ≤ s.lo.1 at ha
  change s.hi.1 ≤ 39 at hb
  change -1 ≤ s.lo.2 at hc
  change s.hi.2 ≤ 39 at hd
  have la : (-1 : ℝ) ≤ (s.lo.1 : ℝ) := by exact_mod_cast ha
  have ub : (s.hi.1 : ℝ) ≤ 39 := by exact_mod_cast hb
  have lc : (-1 : ℝ) ≤ (s.lo.2 : ℝ) := by exact_mod_cast hc
  have ud : (s.hi.2 : ℝ) ≤ 39 := by exact_mod_cast hd
  have atLow {a : ℤ} {r : ℝ} (ha : (-1 : ℝ) ≤ (a : ℝ)) (hr : (a : ℝ) ≤ r)
      (he : r = -1) : a = -1 := by
    have hh : (a : ℝ) = -1 := le_antisymm (he ▸ hr) ha
    exact_mod_cast hh
  have atHigh {a : ℤ} {r : ℝ} (ha : (a : ℝ) ≤ 39) (hr : r ≤ (a : ℝ))
      (he : r = 39) : a = 39 := by
    have hh : (a : ℝ) = 39 := le_antisymm ha (he ▸ hr)
    exact_mod_cast hh
  have fixed {a b : ℤ} {r : ℝ} (ha : a = 2) (hb : b = 2)
      (hr : (a : ℝ) ≤ r ∧ r ≤ (b : ℝ)) : r = 2 := by
    subst a
    subst b
    norm_num at hr
    exact le_antisymm hr.2 hr.1
  change (-1 ≤ w.1 ∧ w.1 ≤ 39) ∧ (-1 ≤ w.2 ∧ w.2 ≤ 39) ∧ _
  refine ⟨⟨la.trans hm.1.1, hm.1.2.trans ub⟩, ⟨lc.trans hm.2.1, hm.2.2.trans ud⟩,
    ?_, ?_, ?_, ?_⟩
  · intro he
    obtain ⟨h, ha₂, hb₂⟩ := e (atLow la hm.1.1 he)
    exact ⟨h, fixed ha₂ hb₂ hm.2⟩
  · intro he
    obtain ⟨h, ha₂, hb₂⟩ := f (atHigh ub hm.1.2 he)
    exact ⟨h, fixed ha₂ hb₂ hm.2⟩
  · intro he
    obtain ⟨h, ha₁, hb₁⟩ := g (atLow lc hm.2.1 he)
    exact ⟨h, fixed ha₁ hb₁ hm.1⟩
  · intro he
    obtain ⟨h, ha₁, hb₁⟩ := k (atHigh ud hm.2.2 he)
    exact ⟨h, fixed ha₁ hb₁ hm.1⟩

private theorem same_patch {A : ℕ → ℕ → Bool} {i j u v : ℕ} {p q : Fin 27} {z : ℝ × ℝ}
    (hp : InBox (patch A i j p) z) (hq : InBox (patch A u v q) z)
    (hne : wire i j p ≠ wire u v q) : i = u ∧ j = v := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, l, r, btm, top⟩ := patch_box hp
  obtain ⟨⟨a', b'⟩, ⟨c', d'⟩, l', r', btm', top'⟩ := patch_box hq
  simp only [unoffset] at *
  have xeq {a b : ℕ} {x : ℝ} (h : a < b) (h₁ : x - 40 * (a : ℝ) ≤ 39)
      (h₂ : -1 ≤ x - 40 * (b : ℝ)) : a + 1 = b ∧ x - 40 * (a : ℝ) = 39 ∧
      x - 40 * (b : ℝ) = -1 := by
    have hle : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    have he : (a : ℝ) + 1 = b := by linarith
    refine ⟨by exact_mod_cast he, by linarith, by linarith⟩
  have eq_at {a b : ℕ} {x : ℝ} (h₁ : x - 40 * (a : ℝ) = 2)
      (h₂ : x - 40 * (b : ℝ) = 2) : a = b := by
    have he : (a : ℝ) = b := by linarith
    exact_mod_cast he
  rcases lt_trichotomy i u with h | rfl | h
  · obtain ⟨he, hR, hL⟩ := xeq h b a'
    obtain ⟨rfl, hy⟩ := r hR
    obtain ⟨rfl, hy'⟩ := l' hL
    subst u
    obtain rfl := eq_at hy hy'
    exact (hne (by simp [wire])).elim
  · rcases lt_trichotomy j v with h | rfl | h
    · obtain ⟨he, hT, hB⟩ := xeq h d c'
      obtain ⟨rfl, _⟩ := top hT
      obtain ⟨rfl, _⟩ := btm' hB
      subst v
      exact (hne (by simp [wire])).elim
    · exact ⟨rfl, rfl⟩
    · obtain ⟨he, hT, hB⟩ := xeq h d' c
      obtain ⟨rfl, _⟩ := top' hT
      obtain ⟨rfl, _⟩ := btm hB
      subst j
      exact (hne (by simp [wire])).elim
  · obtain ⟨he, hR, hL⟩ := xeq h b' a
    obtain ⟨rfl, hy⟩ := r' hR
    obtain ⟨rfl, hy'⟩ := l hL
    subst i
    obtain rfl := eq_at hy hy'
    exact (hne (by simp [wire])).elim

private def H (a y b : ℤ) : Stroke := ⟨(a, y), (b, y)⟩
private def V (x a b : ℤ) : Stroke := ⟨(x, a), (x, b)⟩
private def seam (i : ℕ) : ℤ := 40 * (i : ℤ) - 1
private def track (i : ℕ) : ℤ := 40 * (i : ℤ) + 2

private theorem port_shapes (A : ℕ → ℕ → Bool) (i j : ℕ) :
    patch A i j 0 = H (seam i) (track j) (patch A i j 0).hi.1 ∧
    patch A i j 1 = H (patch A i j 1).lo.1 (track j) (seam (i + 1)) ∧
    patch A i j 2 = V (track i) (seam j) (patch A i j 2).hi.2 ∧
    patch A i j 3 = V (track i) (patch A i j 3).lo.2 (seam (j + 1)) := by
  have h₀ := (tiles_shape (kind A i j) 0).2
  have h₁ := (tiles_shape (kind A i j) 1).2
  have h₂ := (tiles_shape (kind A i j) 2).2
  have h₃ := (tiles_shape (kind A i j) 3).2
  norm_num [EndsInTile] at h₀ h₁ h₂ h₃
  obtain ⟨ha₀, hb₀, _⟩ := h₀
  obtain ⟨ha₁, hb₁, _⟩ := h₁
  obtain ⟨ha₂, hb₂, _⟩ := h₂
  obtain ⟨ha₃, hb₃, _⟩ := h₃
  simp only [Prod.ext_iff] at ha₀ ha₁ ha₂ ha₃
  simp [patch, shift, H, V, seam, track, offset, Stroke.mk.injEq, Prod.mk.injEq,
    ha₀.1, ha₀.2, ha₁.1, ha₁.2, ha₂.1, ha₂.2, ha₃.1, ha₃.2, hb₀, hb₁, hb₂, hb₃]
  constructor <;> omega

private theorem inH {a y b : ℤ} {z : ℝ × ℝ} :
    InBox (H a y b) z ↔ ((a : ℝ) ≤ z.1 ∧ z.1 ≤ (b : ℝ)) ∧ z.2 = (y : ℝ) := by
  simp [InBox, H, le_antisymm_iff, and_comm]

private theorem inV {x a b : ℤ} {z : ℝ × ℝ} :
    InBox (V x a b) z ↔ z.1 = (x : ℝ) ∧ ((a : ℝ) ≤ z.2 ∧ z.2 ≤ (b : ℝ)) := by
  simp [InBox, V, le_antisymm_iff, and_comm]

private theorem straightH {a y b : ℤ} : Straight (H a y b) ↔ a < b := by
  simp [Straight, H, lt_iff_le_and_ne]

private theorem straightV {x a b : ℤ} : Straight (V x a b) ↔ a < b := by
  simp [Straight, V, lt_iff_le_and_ne]

private def previous (x : ℕ) (b a : ℤ) : ℤ := if 0 < x then a else b
private def following (x n : ℕ) (b c : ℤ) : ℤ := if x < n then c else b

private theorem join_interval {n i : ℕ} {a b c : ℤ} {z : ℝ}
    (hn : 0 < n) (ha : a < b) (hc : b < c) :
    ((previous i b a : ℤ) : ℝ) ≤ z ∧ z ≤ ((following i n b c : ℤ) : ℝ) ↔
      (0 < i ∧ (a : ℝ) ≤ z ∧ z ≤ (b : ℝ)) ∨ (i < n ∧ (b : ℝ) ≤ z ∧ z ≤ (c : ℝ)) := by
  have ha' : (a : ℝ) < (b : ℝ) := by exact_mod_cast ha
  have hc' : (b : ℝ) < (c : ℝ) := by exact_mod_cast hc
  unfold previous following
  split_ifs <;> grind

private theorem join_lt {n i : ℕ} {a b c : ℤ}
    (h : i ≤ n) (hn : 0 < n) (ha : a < b) (hc : b < c) :
    previous i b a < following i n b c := by
  unfold previous following
  split_ifs <;> omega

-- Adjacent ports meet at the seam between tiles. Replace both halves of a shared
-- port by a single stroke, keeping just one half at the perimeter of the array.
private def combined (A : ℕ → ℕ → Bool) (n : ℕ) (w : ℕ × ℕ × Fin 27) : Stroke :=
  let (i, j, p) := w
  if p = 0 then
    H (previous i (seam i) (patch A (i - 1) j 1).lo.1) (track j)
      (following i n (seam i) (patch A i j 0).hi.1)
  else if p = 2 then
    V (track i) (previous j (seam j) (patch A i (j - 1) 3).lo.2)
      (following j n (seam j) (patch A i j 2).hi.2)
  else patch A i j p

private def Footprint (A : ℕ → ℕ → Bool) (n : ℕ) (w : ℕ × ℕ × Fin 27) (z : ℝ × ℝ) : Prop :=
  ∃ i < n, ∃ j < n, ∃ p, wire i j p = w ∧ InBox (patch A i j p) z

private theorem footprint_H {A : ℕ → ℕ → Bool} {n i j : ℕ} {z : ℝ × ℝ} (hj : j < n) :
    Footprint A n (i, j, 0) z ↔
      (0 < i ∧ i ≤ n ∧ InBox (patch A (i - 1) j 1) z) ∨
      (i < n ∧ InBox (patch A i j 0) z) := by
  constructor
  · rintro ⟨u, hu, v, hv, p, he, hm⟩
    have hq : wire u v p = wire i j 0 := by simpa [wire] using he
    rcases wire_eq hq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, h | h⟩ | ⟨_, h | h⟩
    · exact Or.inr ⟨hu, hm⟩
    · obtain ⟨h, rfl, _⟩ := h
      subst i
      exact Or.inl ⟨by omega, by omega, by simpa using hm⟩
    all_goals simp at h
  · rintro (⟨hi, hn, hm⟩ | ⟨hi, hm⟩)
    · exact ⟨i - 1, by omega, j, hj, 1, by simp [wire]; omega, hm⟩
    · exact ⟨i, hi, j, hj, 0, by simp [wire], hm⟩

private theorem footprint_V {A : ℕ → ℕ → Bool} {n i j : ℕ} {z : ℝ × ℝ} (hi : i < n) :
    Footprint A n (i, j, 2) z ↔
      (0 < j ∧ j ≤ n ∧ InBox (patch A i (j - 1) 3) z) ∨
      (j < n ∧ InBox (patch A i j 2) z) := by
  constructor
  · rintro ⟨u, hu, v, hv, p, he, hm⟩
    have hq : wire u v p = wire i j 2 := by simpa [wire] using he
    rcases wire_eq hq with ⟨rfl, rfl, rfl⟩ | ⟨_, h | h⟩ | ⟨rfl, h | h⟩
    · exact Or.inr ⟨hv, hm⟩
    · simp at h
    · simp at h
    · obtain ⟨h, rfl, _⟩ := h
      subst j
      exact Or.inl ⟨by omega, by omega, by simpa using hm⟩
    · simp at h
  · rintro (⟨hj, hn, hm⟩ | ⟨hj, hm⟩)
    · exact ⟨i, hi, j - 1, by omega, 3, by simp [wire]; omega, hm⟩
    · exact ⟨i, hi, j, hj, 2, by simp [wire], hm⟩

private theorem combined_H {A : ℕ → ℕ → Bool} {n i j : ℕ} (hi : i ≤ n) (hj : j < n) :
    Straight (combined A n (i, j, 0)) ∧
      ∀ z, InBox (combined A n (i, j, 0)) z ↔ Footprint A n (i, j, 0) z := by
  have hR := (port_shapes A i j).1
  have hL₀ := (port_shapes A (i - 1) j).2.1
  have ha (hp : 0 < i) : (patch A (i - 1) j 1).lo.1 < seam i := by
    have hs := straight_shift (i := (i - 1)) (j := j)
      (tiles_shape (kind A (i - 1) j) 1).1
    change Straight (patch A (i - 1) j 1) at hs
    have he : i - 1 + 1 = i := by omega
    nth_rw 1 [hL₀] at hs
    rwa [he, straightH] at hs
  have hc : seam i < (patch A i j 0).hi.1 := by
    have hs := straight_shift (i := i) (j := j)
      (tiles_shape (kind A i j) 0).1
    change Straight (patch A i j 0) at hs
    nth_rw 1 [hR] at hs
    exact straightH.mp hs
  by_cases h : 0 < i
  · have he : i - 1 + 1 = i := by omega
    rw [he] at hL₀
    refine ⟨straightH.mpr (join_lt hi (by omega) (ha h) hc), fun z => ?_⟩
    rw [footprint_H hj]
    nth_rw 1 [hL₀, hR]
    change InBox (H _ _ _) z ↔ _
    rw [inH, inH, inH, join_interval (by omega : 0 < n) (ha h) hc]
    tauto
  · have h' : i = 0 := by omega
    have hlt : i < n := by omega
    constructor
    · simpa [combined, previous, following, h, hlt, straightH] using hc
    · intro z
      rw [footprint_H hj]
      simp only [h, false_and, false_or, hlt, true_and]
      nth_rw 1 [hR]
      simp [combined, previous, following, h, hlt]

private theorem combined_V {A : ℕ → ℕ → Bool} {n i j : ℕ} (hi : i < n) (hj : j ≤ n) :
    Straight (combined A n (i, j, 2)) ∧
      ∀ z, InBox (combined A n (i, j, 2)) z ↔ Footprint A n (i, j, 2) z := by
  have hR := (port_shapes A i j).2.2.1
  have hL₀ := (port_shapes A i (j - 1)).2.2.2
  have ha (hp : 0 < j) : (patch A i (j - 1) 3).lo.2 < seam j := by
    have hs := straight_shift (i := i) (j := (j - 1))
      (tiles_shape (kind A i (j - 1)) 3).1
    change Straight (patch A i (j - 1) 3) at hs
    have he : j - 1 + 1 = j := by omega
    nth_rw 1 [hL₀] at hs
    rwa [he, straightV] at hs
  have hc : seam j < (patch A i j 2).hi.2 := by
    have hs := straight_shift (i := i) (j := j)
      (tiles_shape (kind A i j) 2).1
    change Straight (patch A i j 2) at hs
    nth_rw 1 [hR] at hs
    exact straightV.mp hs
  by_cases h : 0 < j
  · have he : j - 1 + 1 = j := by omega
    rw [he] at hL₀
    refine ⟨straightV.mpr (join_lt hj (by omega) (ha h) hc), fun z => ?_⟩
    rw [footprint_V hi]
    nth_rw 1 [hL₀, hR]
    change InBox (V _ _ _) z ↔ _
    rw [inV, inV, inV, join_interval (by omega : 0 < n) (ha h) hc]
    tauto
  · have h' : j = 0 := by omega
    have hlt : j < n := by omega
    constructor
    · simpa [combined, previous, following, h, hlt, straightV] using hc
    · intro z
      rw [footprint_V hi]
      simp only [h, false_and, false_or, hlt, true_and]
      nth_rw 1 [hR]
      simp [combined, previous, following, h, hlt]

private theorem combined_spec {A : ℕ → ℕ → Bool} {n i j : ℕ} (hi : i < n) (hj : j < n)
    (p : Fin 27) :
    Straight (combined A n (wire i j p)) ∧
      ∀ z, InBox (combined A n (wire i j p)) z ↔ Footprint A n (wire i j p) z := by
  by_cases h₀ : p = 0
  · subst p
    simpa [wire] using combined_H (A := A) hi.le hj
  by_cases h₁ : p = 1
  · subst p
    simpa [wire] using combined_H (A := A) (by omega : i + 1 ≤ n) hj
  by_cases h₂ : p = 2
  · subst p
    simpa [wire] using combined_V (A := A) hi hj.le
  by_cases h₃ : p = 3
  · subst p
    simpa [wire] using combined_V (A := A) hi (by omega : j + 1 ≤ n)
  have he : combined A n (wire i j p) = patch A i j p := by
    simp [combined, wire, h₀, h₁, h₂, h₃]
  refine ⟨he ▸ straight_shift (tiles_shape (kind A i j) p).1, fun z => ?_⟩
  rw [he]
  constructor
  · exact fun hz => ⟨i, hi, j, hj, p, rfl, hz⟩
  · rintro ⟨u, hu, v, hv, q, hq, hz⟩
    rcases wire_eq hq with ⟨rfl, rfl, rfl⟩ | ⟨_, h | h⟩ | ⟨_, h | h⟩
    · exact hz
    · exact (h₀ h.2.2).elim
    · exact (h₁ h.2.2).elim
    · exact (h₂ h.2.2).elim
    · exact (h₃ h.2.2).elim

private theorem patch_endpoints {A : ℕ → ℕ → Bool} {n i j : ℕ} (hi : i < n) (hj : j < n)
    {p : Fin 27} {z : ℤ × ℤ} (hz : inner z)
    (h : z = (tiles (kind A i j) p).lo ∨ z = (tiles (kind A i j) p).hi) :
    offset i j z = (combined A n (wire i j p)).lo ∨
      offset i j z = (combined A n (wire i j p)).hi := by
  have hp := (tiles_shape (kind A i j) p).2
  by_cases h₀ : p = 0
  · subst p
    have hs := (port_shapes A i j).1
    norm_num [EndsInTile] at hp
    have hne : z ≠ (tiles (kind A i j) 0).lo := by
      intro he
      rw [he, hp.1] at hz
      norm_num [inner] at hz
    obtain rfl := h.resolve_left hne
    right
    have hy := congrArg (fun s : Stroke => s.hi.2) hs
    simpa [combined, wire, H, following, hi, patch, shift, offset] using hy
  by_cases h₁ : p = 1
  · subst p
    have hs := (port_shapes A i j).2.1
    norm_num [EndsInTile] at hp
    have hne : z ≠ (tiles (kind A i j) 1).hi := by
      intro he
      rw [he, hp.1] at hz
      norm_num [inner] at hz
    obtain rfl := h.resolve_right hne
    left
    have hy := congrArg (fun s : Stroke => s.lo.2) hs
    simpa [combined, wire, H, previous, patch, shift, offset] using hy
  by_cases h₂ : p = 2
  · subst p
    have hs := (port_shapes A i j).2.2.1
    norm_num [EndsInTile] at hp
    have hne : z ≠ (tiles (kind A i j) 2).lo := by
      intro he
      rw [he, hp.1] at hz
      norm_num [inner] at hz
    obtain rfl := h.resolve_left hne
    right
    have hx := congrArg (fun s : Stroke => s.hi.1) hs
    simpa [combined, wire, V, following, hj, patch, shift, offset] using hx
  by_cases h₃ : p = 3
  · subst p
    have hs := (port_shapes A i j).2.2.2
    norm_num [EndsInTile] at hp
    have hne : z ≠ (tiles (kind A i j) 3).hi := by
      intro he
      rw [he, hp.1] at hz
      norm_num [inner] at hz
    obtain rfl := h.resolve_right hne
    left
    have hx := congrArg (fun s : Stroke => s.lo.1) hs
    simpa [combined, wire, V, previous, patch, shift, offset] using hx
  simpa [combined, wire, patch, shift, h₀, h₁, h₂, h₃] using
    h.imp (congrArg (offset i j)) (congrArg (offset i j))

private def Realized (n : ℕ) (v : Fin (bound n)) : Prop :=
  ∃ i < n, ∃ j < n, ∃ p, number (wire i j p) = v.val

-- The unused vertex numbers denote isolated segments on a line below the array.
open Classical in
private noncomputable def drawing (A : ℕ → ℕ → Bool) (n : ℕ) (v : Fin (bound n)) : Stroke :=
  if _h : Realized n v then combined A n (Function.invFun number v.val)
  else H (3 * (v.val : ℤ)) (-2) (3 * (v.val : ℤ) + 1)

private theorem inv_number (w : ℕ × ℕ × Fin 27) : Function.invFun number (number w) = w :=
  Function.leftInverse_invFun number_injective w

private theorem drawing_pin {A : ℕ → ℕ → Bool} {n i j : ℕ} (hi : i < n) (hj : j < n)
    (p : Fin 27) : drawing A n (wireFin hi hj p) = combined A n (wire i j p) := by
  have h : Realized n (wireFin hi hj p) := ⟨i, hi, j, hj, p, rfl⟩
  rw [drawing, dite_eq_left h]
  exact congrArg (combined A n) (inv_number _)

private theorem drawing_straight (A : ℕ → ℕ → Bool) (n : ℕ) (v : Fin (bound n)) :
    Straight (drawing A n v) := by
  by_cases h : Realized n v
  · obtain ⟨i, hi, j, hj, p, he⟩ := h
    rw [← Fin.ext (show (wireFin hi hj p).val = v.val from he), drawing_pin]
    exact (combined_spec hi hj p).1
  · simp [drawing, h, straightH]

private theorem drawing_footprint {A : ℕ → ℕ → Bool} {n : ℕ} {v : Fin (bound n)}
    {z : ℝ × ℝ} (hv : Realized n v) (hz : InBox (drawing A n v) z) :
    ∃ (i j : Fin n) (p : Fin 27), wireFin i.isLt j.isLt p = v ∧ InBox (patch A i j p) z := by
  obtain ⟨i, hi, j, hj, p, he⟩ := hv
  have heq : wireFin hi hj p = v := Fin.ext he
  rw [← heq, drawing_pin] at hz
  obtain ⟨a, ha, b, hb, q, hw, hm⟩ := ((combined_spec hi hj p).2 z).mp hz
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, q, Fin.ext ((congrArg number hw).trans he), hm⟩

private theorem drawing_above {A : ℕ → ℕ → Bool} {n : ℕ} {x : Fin (bound n)} {z : ℝ × ℝ}
    (hx : Realized n x) (hz : InBox (drawing A n x) z) : -1 ≤ z.2 := by
  obtain ⟨j, h, p, -, hm⟩ := drawing_footprint hx hz
  have hl := (patch_box hm).2.1.1
  have hn : (0 : ℝ) ≤ (h.val : ℝ) := Nat.cast_nonneg h.val
  simp only [unoffset] at hl
  linarith

private theorem isolated_disjoint {A : ℕ → ℕ → Bool} {n : ℕ} {x y : Fin (bound n)}
    {z : ℝ × ℝ} (hne : x ≠ y) (hx : ¬ Realized n x)
    (hp : InBox (drawing A n x) z) (hq : InBox (drawing A n y) z) : False := by
  simp only [drawing, dite_eq_right hx, inH] at hp
  have hz : z.2 = -2 := by exact_mod_cast hp.2
  by_cases hy : Realized n y
  · have := drawing_above hy hq
    linarith
  · simp only [drawing, dite_eq_right hy, inH] at hq
    have hlt : x.val < y.val ∨ y.val < x.val :=
      lt_or_gt_of_ne (fun he => hne (Fin.ext he))
    rcases hp.1 with ⟨a, b⟩
    rcases hq.1 with ⟨c, d⟩
    push_cast at a b c d
    rcases hlt with hlt | hlt
    · have hh : (x.val : ℝ) + 1 ≤ (y.val : ℝ) := by exact_mod_cast hlt
      linarith
    · have hh : (y.val : ℝ) + 1 ≤ (x.val : ℝ) := by exact_mod_cast hlt
      linarith

private def Touch (s t : Stroke) (p : ℤ × ℤ) : Prop :=
  p = s.lo ∨ p = s.hi ∨ p = t.lo ∨ p = t.hi

private theorem shift_grid {i j : ℕ} {z : ℝ × ℝ} {p : ℤ × ℤ} :
    unoffset i j z = gridPoint p ↔ z = gridPoint (offset i j p) := by
  simp only [unoffset, gridPoint, offset, Prod.ext_iff, Int.cast_add,
    Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  constructor <;> rintro ⟨hx, hy⟩ <;> constructor <;> linarith

private theorem touch_combined {A : ℕ → ℕ → Bool} {n i j : ℕ} (hi : i < n) (hj : j < n)
    {p q : Fin 27} {z : ℤ × ℤ} (hz : inner z)
    (h : Touch (tiles (kind A i j) p) (tiles (kind A i j) q) z) :
    Touch (drawing A n (wireFin hi hj p)) (drawing A n (wireFin hi hj q)) (offset i j z) := by
  rw [drawing_pin, drawing_pin]
  unfold Touch at h ⊢
  rcases h with h | h | h | h
  · exact (patch_endpoints hi hj hz (Or.inl h)).imp id Or.inl
  · exact (patch_endpoints hi hj hz (Or.inr h)).imp id Or.inl
  · exact Or.inr (Or.inr (patch_endpoints hi hj hz (Or.inl h)))
  · exact Or.inr (Or.inr (patch_endpoints hi hj hz (Or.inr h)))

private theorem drawing_intersection {A : ℕ → ℕ → Bool} {n : ℕ} {x y : Fin (bound n)}
    (hne : x ≠ y) {z : ℝ × ℝ} (hx : InBox (drawing A n x) z) (hy : InBox (drawing A n y) z) :
    (Graph (instanceOf A n)).Adj x y ∧
      ∃ p, z = gridPoint p ∧ Touch (drawing A n x) (drawing A n y) p := by
  by_cases h₁ : Realized n x
  swap
  · exact (isolated_disjoint hne h₁ hx hy).elim
  by_cases h₂ : Realized n y
  swap
  · exact (isolated_disjoint hne.symm h₂ hy hx).elim
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, p, rfl, hp⟩ := drawing_footprint h₁ hx
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, q, hq, hqz⟩ := drawing_footprint h₂ hy
  subst y
  have hne' : wire i j p ≠ wire u v q := fun h => hne (Fin.ext (congrArg number h))
  obtain ⟨rfl, rfl⟩ := same_patch hp hqz hne'
  have hpq : p ≠ q := fun h => hne' (congrArg (wire i j) h)
  obtain ⟨hm, he⟩ := local_intersection hpq (box_shift.mp hp) (box_shift.mp hqz)
  have cert := tiles_hit (kind A i j) p q hpq hm
  exact ⟨adj_wire hi hj hpq hm, _, shift_grid.mp he, touch_combined hi hj cert.2.1 cert.2.2⟩

private theorem instance_cpg (A : ℕ → ℕ → Bool) (n : ℕ) : IsB0CPG (Graph (instanceOf A n)) := by
  let stroke := drawing A n
  have hbox (x : Fin (bound n)) (z : ℝ × ℝ) :
      z ∈ gridPath (fun v => (stroke v).lo) (fun v => (stroke v).hi) x ↔ InBox (stroke x) z :=
    mem_segment_iff_box (drawing_straight A n x) z
  refine ⟨fun v => (stroke v).lo, fun v => (stroke v).hi,
    fun v => (drawing_straight A n v).2, ?_, ?_⟩
  · intro x y hne
    apply Set.disjoint_left.mpr
    intro z hx hy
    obtain ⟨_, p, he, ht⟩ := drawing_intersection hne ((hbox x z).mp hx.1) ((hbox y z).mp hy.1)
    rcases ht with h | h | h | h <;> subst p
    · exact hx.2 (Or.inl he)
    · exact hx.2 (Or.inr (Set.mem_singleton_iff.mpr he))
    · exact hy.2 (Or.inl he)
    · exact hy.2 (Or.inr (Set.mem_singleton_iff.mpr he))
  · intro x y hne
    constructor
    · intro h
      have forward {a b : Fin (bound n)} (he : (a.val, b.val) ∈ (instanceOf A n).2.1) :
          ∃ p : ℤ × ℤ, InBox (stroke a) (gridPoint p) ∧ InBox (stroke b) (gridPoint p) ∧
            Touch (stroke a) (stroke b) p := by
        obtain ⟨_, _, ⟨i, hi, j, hj, p, q, hlt, hm, rfl, rfl⟩, hx, hy⟩ := encodedArc.mp he
        have ha : wireFin hi hj p = a := Fin.ext hx
        have hb : wireFin hi hj q = b := Fin.ext hy
        rw [← ha, ← hb]
        have cert := tiles_hit (kind A i j) p q hlt.ne hm
        let r := lower (tiles (kind A i j) p) (tiles (kind A i j) q)
        have ho : unoffset i j (gridPoint (offset i j r)) = gridPoint r := shift_grid.mpr rfl
        refine ⟨offset i j r, ?_, ?_, touch_combined hi hj cert.2.1 cert.2.2⟩
        · dsimp only [stroke]
          rw [drawing_pin]
          exact ((combined_spec hi hj p).2 _).mpr
            ⟨i, hi, j, hj, p, rfl, box_shift.mpr (ho.symm ▸ (hit_mem hm).1)⟩
        · dsimp only [stroke]
          rw [drawing_pin]
          exact ((combined_spec hi hj q).2 _).mpr
            ⟨i, hi, j, hj, q, rfl, box_shift.mpr (ho.symm ▸ (hit_mem hm).2)⟩
      rcases h.2 with hxy | hyx
      · obtain ⟨p, hp, hq, ht⟩ := forward hxy
        exact ⟨p, (hbox x _).mpr hp, (hbox y _).mpr hq, ht⟩
      · obtain ⟨p, hq, hp, ht⟩ := forward hyx
        exact ⟨p, (hbox x _).mpr hp, (hbox y _).mpr hq, by
          simpa only [Touch, or_left_comm, or_comm, or_assoc] using ht⟩
    · rintro ⟨p, hp, hq, ht⟩
      exact (drawing_intersection hne ((hbox x _).mp hp) ((hbox y _).mp hq)).1

/-! ### Emitting the array in polynomial time -/

private theorem polyUnary {f : List Bool → List Bool} (h : IsPolyTime f) :
    IsPolyTime fun s => List.replicate (f s).length false := by
  simpa [Function.comp_def] using h.comp (polySize Polynomial.X)

private theorem polyInput : IsPolyTime (id : List Bool → List Bool) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

-- Each state has three frames (remaining indices, input, space reserve) and a raw
-- output suffix. Consuming indices in descending order lets us prepend each new block.
private def tally (q : Polynomial ℕ) (x fuel out : List Bool) : List Bool :=
  let reserve := List.replicate (q.eval (fuel.length + 2 * x.length + 2)) false
  delimit fuel ++ (delimit x ++ (delimit reserve ++ out))

private def readOutput (s : List Bool) : List Bool := afterFrame (afterFrame (afterFrame s))

private theorem tally_run {q : Polynomial ℕ} {x : List Bool} {blocks : ℕ → List Bool}
    {step : List Bool → List Bool}
    (stop : ∀ out, step (tally q x [] out) = tally q x [] out)
    (move : ∀ b fuel out, step (tally q x (b :: fuel) out) =
      tally q x fuel (blocks fuel.length ++ out))
    (fuel out : List Bool) (m : ℕ) (hm : fuel.length ≤ m) :
    step^[m] (tally q x fuel out) =
      tally q x [] ((List.range fuel.length).flatMap blocks ++ out) := by
  induction fuel generalizing out m with
  | nil => simpa using Function.iterate_fixed (stop out) m
  | cons b fuel ih =>
    cases m with
    | zero => simp at hm
    | succ m =>
      rw [Function.iterate_succ_apply, move, ih _ _ (by simpa using hm)]
      simp [List.range_succ]

private theorem polyTable {f : List Bool → ℕ → List Bool}
    (hf : IsPolyTime fun s : List Bool => f (firstFrame s) (afterFrame s).length)
    {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun x => (List.range (g x).length).flatMap (f x) := by
  obtain ⟨p, hp⟩ := hf.length_bound
  let q := Polynomial.X * p
  have budget (x w : List Bool) : (f x w.length).length ≤
      q.eval (w.length + 2 * x.length + 3) - q.eval (w.length + 2 * x.length + 2) := by
    have he := hp (delimit x ++ w)
    simp only [firstFrame_delimit, afterFrame_delimit, List.length_append, length_delimit] at he
    let l := w.length + 2 * x.length + 2
    have hl : 2 * x.length + 1 + w.length ≤ l := by dsimp [l]; omega
    have hs : l ≤ l + 1 := Nat.le_succ l
    have he' := he.trans (TM2Composition.eval_mono p (hl.trans hs))
    change (f x w.length).length ≤ q.eval (l + 1) - q.eval l
    simp only [q, Polynomial.eval_mul, Polynomial.eval_X, Nat.add_mul, one_mul]
    have hm := Nat.mul_le_mul_left l (TM2Composition.eval_mono p hs)
    omega
  have hpadded {a b c : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
      (hc : IsPolyTime c) : IsPolyTime fun s => tally q (a s) (b s) (c s) := by
    have hlen : IsPolyTime fun s => delimit (a s) ++ (b s ++ [false]) :=
      polyAppend (ha.comp polyDelimit) (polyAppend hb (polyConst _))
    apply polyPack hb (polyPack ha _)
    refine polyPack ?_ hc
    convert hlen.comp (polySize q) using 1
    funext x
    simp only [Function.comp_apply, List.length_append, length_delimit,
      List.length_cons, List.length_nil, Nat.zero_add]
    congr 2
    omega
  have ho : IsPolyTime readOutput := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hchunk : IsPolyTime fun s => f (firstFrame (afterFrame s)) (firstFrame s).tail.length := by
    convert (polyPack (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp polyTail)).comp hf
      using 1
    funext x
    simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit]
  let next (s : List Bool) :=
    let x := firstFrame (afterFrame s)
    let t := (firstFrame s).tail
    tally q x t (f x t.length ++ readOutput s)
  have hn : IsPolyTime next :=
    hpadded (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp polyTail)
      (polyAppend hchunk ho)
  -- This guard makes the step nonexpanding even on strings that encode no valid state.
  let step (s : List Bool) :=
    if (firstFrame s).isEmpty then s
    else if decide ((next s).length ≤ s.length) then next s else s
  have fits : IsPolyTime fun s : List Bool => decide ((next s).length ≤ s.length) :=
    (polyPair polyInput hn).comp polyLengthLe
  have hs : IsPolyTime step :=
    polyIte (polyFirstFrame.comp polyIsEmpty) polyInput (polyIte fits hn polyInput)
  have hiter := hs.iterate 0 (fun s => by
    simp only [step, length_bitEncode_bits, decide_eq_true_eq]
    split_ifs <;> omega)
  have hrun := ((hpadded polyInput hg (polyConst [])).comp hiter).comp ho
  convert hrun using 1
  funext x
  have stop (out) : step (tally q x [] out) = tally q x [] out := by
    simp [step, tally]
  have move (b fuel out) : step (tally q x (b :: fuel) out) =
      tally q x fuel (f x fuel.length ++ out) := by
    have hnext : next (tally q x (b :: fuel) out) =
        tally q x fuel (f x fuel.length ++ out) := by
      simp [next, readOutput, tally]
    have hlen : (tally q x fuel (f x fuel.length ++ out)).length ≤
        (tally q x (b :: fuel) out).length := by
      have hq := budget x fuel
      have hm := TM2Composition.eval_mono q
        (show fuel.length + 2 * x.length + 2 ≤ fuel.length + 2 * x.length + 3 by omega)
      simp only [tally, List.length_append, length_delimit, List.length_replicate, List.length_cons]
      rw [show fuel.length + 1 + 2 * x.length + 2 = fuel.length + 2 * x.length + 3 by omega]
      omega
    have hne : (firstFrame (tally q x (b :: fuel) out)).isEmpty = false := by simp [tally]
    simp only [step, hne, Bool.false_eq_true, ite_false, hnext, decide_eq_true hlen, ite_true]
  simp only [Function.comp_apply, id_eq]
  rw [tally_run (blocks := f x) stop move _ _ _ (by
    rw [length_bitEncode_bits]
    simp only [tally, List.length_append, length_delimit]
    omega)]
  simp [readOutput, tally]

-- Before the first zero the scan skips the vertex count. Afterwards its state
-- records whether to emit the current endpoint. Each separator flips that bit.
private def endpoint (right : Bool) : Option Bool → Bool → Option Bool × List Bool
  | none, true => (none, [])
  | none, false => (some (!right), [])
  | some keep, true => (some keep, if keep then [true, false] else [])
  | some keep, false => (some (!keep), if keep then [false] else [])

private def sides (side : Bool) : List Bool → List Bool := scan (endpoint side) (fun _ => []) none

private theorem sides_graph (side : Bool) (n : ℕ) (es : List (ℕ × ℕ)) :
    sides side (encodeE n es) =
      ((es.map fun e => List.replicate (if side then e.2 else e.1) false).map delimit).flatten := by
  let run := scan (endpoint side) (fun _ => [])
  have skip (k : ℕ) (tail : List Bool) :
      run none (List.replicate k true ++ false :: tail) = run (some (!side)) tail := by
    induction k with
    | zero => rfl
    | succ k ih => simpa [run, List.replicate_succ, scan, endpoint] using ih
  have pass (s : Bool) (k : ℕ) (tail : List Bool) :
      run (some s) (List.replicate k true ++ false :: tail) =
        (if s then delimit (List.replicate k false) else []) ++ run (some (!s)) tail := by
    induction k with
    | zero => cases s <;> rfl
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, run, scan, endpoint] at ih ⊢
      rw [ih]
      split_ifs <;> rfl
  change run none (encodeE n es) = _
  rw [encodeE, skip]
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
      List.map_cons, List.flatten_cons, pass] at *
    cases side <;> simpa using ih

private def differentPair (c a b : List Bool) : Bool :=
  decide ((firstFrame c).length ≠ a.length ∨ (afterFrame c).length ≠ b.length)

private def hasEdge (x : List Bool) (i j : ℕ) : Bool :=
  !(all2 differentPair (delimit (List.replicate i false) ++ List.replicate j false)
    (sides false x) (sides true x))

private theorem hasEdge_graph (n : ℕ) (es : List (ℕ × ℕ)) (i j : ℕ) :
    hasEdge (encodeE n es) i j ↔ (i, j) ∈ es := by
  rw [hasEdge, sides_graph, sides_graph, all2_frames]
  have hz : ((es.map fun e => List.replicate e.1 false).zip
      (es.map fun e => List.replicate e.2 false)) =
      es.map (fun e => (List.replicate e.1 false, List.replicate e.2 false)) := by
    induction es with
    | nil => rfl
    | cons e es ih => simp [ih]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hz]
  simp only [List.length_map, decide_true, Bool.true_and,
    Bool.not_eq_true', ← Bool.not_eq_true, List.all_eq_true, List.forall_mem_map,
    differentPair, firstFrame_delimit, afterFrame_delimit, List.length_replicate,
    decide_eq_true_eq]
  constructor
  · intro h
    by_contra hm
    apply h
    rintro ⟨a, b⟩ he
    by_contra hn
    push Not at hn
    exact hm (by simpa [hn.1, hn.2] using he)
  · intro h hc
    rcases hc (i, j) h with h | h <;> exact h rfl

private theorem polyLengthEq {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun x => decide ((a x).length = (b x).length) := by
  have h₁ := (polyPair ha hb).comp polyLengthLe
  have h₂ := (polyPair hb ha).comp polyLengthLe
  convert IsPolyTime.combine Bool.and h₁ h₂ using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [le_antisymm_iff, Bool.and_comm]

private theorem polyHasEdge {x a b : List Bool → List Bool} (hx : IsPolyTime x)
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => hasEdge (x s) (a s).length (b s).length := by
  have hside (s : Bool) : IsPolyTime (sides s) := polyScan _ _ _
  refine polyNotB (polyAll2 (P := differentPair) ?_
    (polyPack (polyUnary ha) (polyUnary hb)) (hx.comp (hside false)) (hx.comp (hside true)))
  convert polyNotB (IsPolyTime.combine Bool.and
    (polyLengthEq (polyFirstFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyFirstFrame))
    (polyLengthEq (polyFirstFrame.comp polyAfterFrame)
      (polyAfterFrame.comp polyAfterFrame))) using 1
  funext s
  apply Bool.eq_iff_iff.mpr
  simp [differentPair]

private def cellBits (x : List Bool) (i j : ℕ) : List Bool :=
  (localEdges (kind (hasEdge x) i j)).flatMap fun (p, q) =>
    delimit (delimit (label (wire i j p)) ++ label (wire i j q))

private theorem polyCell {x a b : List Bool → List Bool} (hx : IsPolyTime x)
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => cellBits (x s) (a s).length (b s).length := by
  have word (p : Fin 27) : IsPolyTime fun s => label (wire (a s).length (b s).length p) := by
    let u := if p = 1 then 1 else 0
    let v := if p = 3 then 1 else 0
    let w : Fin 27 := if p = 1 then 0 else if p = 3 then 2 else p
    have hu : IsPolyTime fun s => List.replicate ((a s).length + u) false := by
      simpa [List.replicate_append_replicate] using
        polyAppend (polyUnary ha) (polyConst (List.replicate u false))
    have hv : IsPolyTime fun s => List.replicate ((b s).length + v) false := by
      simpa [List.replicate_append_replicate] using
        polyAppend (polyUnary hb) (polyConst (List.replicate v false))
    exact polyPack hu (polyPack hv (polyConst (true :: List.replicate w.val false ++ [true])))
  have emit (l : List (Fin 27 × Fin 27)) : IsPolyTime fun s =>
      l.flatMap fun (p, q) => delimit (delimit (label (wire (a s).length (b s).length p)) ++
        label (wire (a s).length (b s).length q)) := by
    induction l with
    | nil => exact polyConst []
    | cons e l ih =>
      exact polyAppend ((polyPack (word e.1) (word e.2)).comp polyDelimit) ih
  convert polyIte (polyLengthEq ha hb) (emit (localEdges 1))
    (polyIte (polyHasEdge hx ha hb) (emit (localEdges 2)) (emit (localEdges 0))) using 1
  funext s
  simp only [cellBits, kind, decide_eq_true_eq]
  split_ifs <;> rfl

private def convert (x : List Bool) : List Bool := bitEncode (instanceOf (hasEdge x) x.length)

-- The two range loops visit the tiles in the order used by the edge list.
private theorem edgeEncoding (x : List Bool) (n : ℕ) :
    bitEncode (instanceOf (hasEdge x) n).2.1 =
      (List.range n).flatMap fun i => (List.range n).flatMap (cellBits x i) := by
  have pair (u v : ℕ) : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [instanceOf, arcList, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
    List.flatMap_map, SProd.sprod, List.product, List.flatMap_assoc]
  apply congrArg (List.flatMap · (List.range n))
  funext i
  apply congrArg (List.flatMap · (List.range n))
  funext j
  simp only [cellBits, Prod.map, pair, encode_number]

private theorem polyConvert : IsPolyTime convert := by
  have table : IsPolyTime fun x : List Bool =>
      (List.range x.length).flatMap fun i => (List.range x.length).flatMap (cellBits x i) := by
    refine polyTable (f := fun x i => (List.range x.length).flatMap (cellBits x i)) ?_ polyInput
    refine polyTable (f := fun s j => cellBits (firstFrame s) (afterFrame s).length j)
      ?_ polyFirstFrame
    exact polyCell (polyFirstFrame.comp polyFirstFrame) (polyFirstFrame.comp polyAfterFrame)
      polyAfterFrame
  have arcs : IsPolyTime fun x : List Bool => bitEncode (instanceOf (hasEdge x) x.length).2.1 := by
    simpa only [edgeEncoding] using table
  refine polyPack (f := fun x => bitEncode (bound x.length)) ?_
    (polyPack arcs (polyConst (bitEncode (3 : ℕ))))
  simp only [bound, BinaryNatEncoding.bitEncode_nat, Emit3.encodeNat_two_pow]
  have count := polySize (Polynomial.C 4 * Polynomial.X + Polynomial.C 30)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C] at count
  exact polyAppend count (polyConst [true])

-- The array has one row and column per input bit. All endpoints of encoded
-- edges lie below n, so the remaining indices impose no color constraints.
private theorem pad_colors {x : List Bool} {n : ℕ} {es : List (ℕ × ℕ)}
    (hx : x = encodeE n es) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (∃ c : Fin x.length → Fin 3, ∀ i j : Fin x.length,
      hasEdge x i j → i ≠ j → c i ≠ c j) ↔ (edgeGraph n es).Colorable 3 := by
  subst x
  have hn : n ≤ (encodeE n es).length := by simp [encodeE]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨⟨c ∘ Fin.castLE hn, ?_⟩⟩
    intro i j h
    have hij : Fin.castLE hn i ≠ Fin.castLE hn j := by
      intro hh
      exact h.1 (Fin.ext (congrArg (fun a : Fin (encodeE n es).length => a.val) hh))
    refine h.2.elim (fun he => hc _ _ ((hasEdge_graph ..).mpr he) hij)
      (fun he => (hc _ _ ((hasEdge_graph ..).mpr he) hij.symm).symm)
  · rintro ⟨c⟩
    let pad (i : Fin (encodeE n es).length) : Fin 3 :=
      if hi : i.val < n then c ⟨i.val, hi⟩ else 0
    refine ⟨pad, fun i j he hne => ?_⟩
    have hm := (hasEdge_graph ..).mp he
    obtain ⟨hi, hj, hnij⟩ := hb _ hm
    simp only [pad, dite_eq_left hi, dite_eq_left hj]
    exact c.valid ⟨fun h => hnij (congrArg (fun a : Fin n => a.val) h), Or.inl hm⟩

private theorem convert_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    threeColorabilityB0CPGDec (convert (encodeE n es)) = col3Dec (encodeE n es) := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true]
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  simp only [convert, threeColorabilityB0CPGDec, bitDecode_bitEncode,
    WellFormed, instanceOf, GraphColoring.GraphColoringFeasible]
  have hw := proper_instance (hasEdge (encodeE n es)) (encodeE n es).length
  have hcpg := instance_cpg (hasEdge (encodeE n es)) (encodeE n es).length
  have hc := (coloring_iff (hasEdge (encodeE n es)) (encodeE n es).length).trans
    (pad_colors rfl hb)
  exact ⟨fun h => ⟨hb', hc.mp (of_decide_eq_true h).2⟩,
    fun h => decide_eq_true ⟨⟨hw, True.intro, hcpg⟩, hc.mpr h.2⟩⟩

/-- **SAT reduces to 3-COLORABILITY OF B0-CPG GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Deniz, Galby, Munaro and
Ries (2018), Theorem 5. -/
public theorem satDec_polyManyOneRed_threeColorabilityB0CPG :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeColorabilityB0CPGDec
    := by
  refine ⟨convert ∘ reduceCol, isPolyTime_reduceCol.comp polyConvert, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he]
  exact (convert_correct hb).symm

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityB0CPG
