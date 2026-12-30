/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Ribbon
import Mathlib.Tactic.IntervalCases

/-!
# Local coloring rules for cubic matching tiles

Each block has twelve vertices. The crossing consists of a square with an eight-vertex wire
at its south terminal. This forces opposite colors on all four external edges, ruling out
the extra mode of the square alone. Unused space is filled by four-cliques.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic

/-- Internal graphs of the twelve-vertex blocks. The wire can be drawn in four orientations. -/
inductive Shape
  | clause | wire | cross | idle
  deriving DecidableEq

/-- Local vertex number of the terminal at offset `j < 6` on a clause, or 12 otherwise. -/
def tip (j : ℕ) : ℕ := [8, 7, 5, 2, 3, 11].getD j 12

namespace Shape

/-- Neighbor lists in vertex order, with 12 for the external neighbor of a terminal. -/
def rows : Shape → List (ℕ × ℕ × ℕ)
  | .clause =>
    [(1, 2, 3), (0, 4, 6), (0, 5, 12), (0, 9, 12), (1, 6, 10), (2, 7, 12),
     (1, 4, 8), (5, 8, 12), (6, 7, 12), (3, 10, 11), (4, 9, 11), (9, 10, 12)]
  | .wire =>
    [(1, 2, 3), (0, 4, 6), (0, 5, 7), (0, 7, 12), (1, 6, 12), (2, 6, 7),
     (1, 4, 5), (2, 3, 5), (9, 10, 11), (8, 10, 11), (8, 9, 11), (8, 9, 10)]
  | .cross =>
    [(1, 2, 3), (0, 4, 6), (0, 5, 7), (0, 7, 12), (1, 6, 8), (2, 6, 7),
     (1, 4, 5), (2, 3, 5), (4, 9, 11), (8, 10, 12), (9, 11, 12), (8, 10, 12)]
  | .idle =>
    [(1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2), (5, 6, 7), (4, 6, 7),
     (4, 5, 7), (4, 5, 6), (9, 10, 11), (8, 10, 11), (8, 9, 11), (8, 9, 10)]

/-- The three neighbors of vertex `i < 12`, with 12 in the third position for an external
neighbor. Outside the block the default triple is zero. -/
def nb (g : Shape) (i : ℕ) : ℕ × ℕ × ℕ := g.rows.getD i (0, 0, 0)

/-- Local adjacency in a block. -/
def internal (g : Shape) (i j : ℕ) : Prop :=
  j < 12 ∧ (j = (g.nb i).1 ∨ j = (g.nb i).2.1 ∨ j = (g.nb i).2.2)

/-- A terminal has two internal neighbors and one external neighbor. -/
def terminal (g : Shape) (i : ℕ) : Prop := (g.nb i).2.2 = 12

/-- For each vertex `i < 12` the three entries strictly increase and exclude `i`.
Only the last entry can be outside the block, in which case it is 12. -/
theorem neighbors (g : Shape) {i : ℕ} (hi : i < 12) :
    let p := g.nb i
    p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 ≤ 12 ∧ i ≠ p.1 ∧ i ≠ p.2.1 ∧ i ≠ p.2.2 := by
  have h : ∀ i : Fin 12, let p := g.nb i
    p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 ≤ 12 ∧
      i.val ≠ p.1 ∧ i.val ≠ p.2.1 ∧ i.val ≠ p.2.2 := by
    cases g <;> decide
  exact h ⟨i, hi⟩

/-- Internal adjacency is symmetric for two indices below twelve. -/
theorem symm (g : Shape) {i j : ℕ} (hi : i < 12) (hj : j < 12) :
    g.internal i j ↔ g.internal j i := by
  have h : ∀ i j : Fin 12, g.internal i j ↔ g.internal j i := by
    unfold internal
    cases g <;> decide
  exact h ⟨i, hi⟩ ⟨j, hj⟩

/-- In a block with internal bits `x` and external neighbor bits `y`, the sum in
every closed neighborhood is two. Only values of `y` at terminals are read. -/
def Balanced (g : Shape) (x y : ℕ → Bool) : Prop :=
  ∀ i < 12, let p := g.nb i
    (x i).toNat + (x p.1).toNat + (x p.2.1).toNat +
      (if p.2.2 = 12 then y i else x p.2.2).toNat = 2

/-- Every external edge incident to the block has opposite endpoint colors. -/
def Opposite (g : Shape) (x y : ℕ → Bool) : Prop :=
  ∀ i < 12, g.terminal i → y i = !(x i)

/-- Terminal requirements for each block. They use only `x` at terminals. -/
def Fits (g : Shape) (x : ℕ → Bool) : Prop :=
  match g with
  | .clause => Triples.pattern (fun j => x (tip j))
  | .wire => x 4 = !(x 3)
  | .cross => x 10 = !(x 3) ∧ x 9 = !(x 11)
  | .idle => True

variable {x y : ℕ → Bool}

private theorem comp (a b : Bool) : a = (!b) ↔ a.toNat + b.toNat = 1 := by
  cases a <;> cases b <;> decide

private theorem wire_rule (h : Balanced .wire x y) : Opposite .wire x y ∧ Fits .wire x := by
  let X (i) := (x i).toNat
  let Y (i) := (y i).toNat
  have e0 : X 0 + X 1 + X 2 + X 3 = 2 := h 0 (by decide)
  have e1 : X 1 + X 0 + X 4 + X 6 = 2 := h 1 (by decide)
  have e2 : X 2 + X 0 + X 5 + X 7 = 2 := h 2 (by decide)
  have e3 : X 3 + X 0 + X 7 + Y 3 = 2 := h 3 (by decide)
  have e4 : X 4 + X 1 + X 6 + Y 4 = 2 := h 4 (by decide)
  have e5 : X 5 + X 2 + X 6 + X 7 = 2 := h 5 (by decide)
  have e6 : X 6 + X 1 + X 4 + X 5 = 2 := h 6 (by decide)
  have e7 : X 7 + X 2 + X 3 + X 5 = 2 := h 7 (by decide)
  have hx : X 7 ≤ 1 := Bool.toNat_le _
  have hy : Y 3 ≤ 1 := Bool.toNat_le _
  have hz : Y 4 ≤ 1 := Bool.toNat_le _
  have eq : Y 3 + X 3 = 1 ∧ Y 4 + X 4 = 1 ∧ X 4 + X 3 = 1 := by omega
  refine ⟨fun i hi ht => ?_, (comp _ _).mpr eq.2.2⟩
  have : i = 3 ∨ i = 4 := by
    interval_cases i <;> first | decide | exact absurd ht (by unfold terminal; decide)
  rcases this with rfl | rfl
  · exact (comp _ _).mpr eq.1
  exact (comp _ _).mpr eq.2.1

private theorem cross_rule (h : Balanced .cross x y) :
    Opposite .cross x y ∧ Fits .cross x := by
  let X (i) := (x i).toNat
  let Y (i) := (y i).toNat
  have e0 : X 0 + X 1 + X 2 + X 3 = 2 := h 0 (by decide)
  have e1 : X 1 + X 0 + X 4 + X 6 = 2 := h 1 (by decide)
  have e2 : X 2 + X 0 + X 5 + X 7 = 2 := h 2 (by decide)
  have e3 : X 3 + X 0 + X 7 + Y 3 = 2 := h 3 (by decide)
  have e4 : X 4 + X 1 + X 6 + X 8 = 2 := h 4 (by decide)
  have e5 : X 5 + X 2 + X 6 + X 7 = 2 := h 5 (by decide)
  have e6 : X 6 + X 1 + X 4 + X 5 = 2 := h 6 (by decide)
  have e7 : X 7 + X 2 + X 3 + X 5 = 2 := h 7 (by decide)
  have e8 : X 8 + X 4 + X 9 + X 11 = 2 := h 8 (by decide)
  have e9 : X 9 + X 8 + X 10 + Y 9 = 2 := h 9 (by decide)
  have e10 : X 10 + X 9 + X 11 + Y 10 = 2 := h 10 (by decide)
  have e11 : X 11 + X 8 + X 10 + Y 11 = 2 := h 11 (by decide)
  have hx : X 7 ≤ 1 := Bool.toNat_le _
  have hy : Y 3 ≤ 1 := Bool.toNat_le _
  have hz : X 8 ≤ 1 := Bool.toNat_le _
  have e : Y 3 + X 3 = 1 ∧ X 8 + X 4 = 1 ∧ X 4 + X 3 = 1 := by omega
  have h9 : Y 9 ≤ 1 := Bool.toNat_le _
  have h10 : Y 10 ≤ 1 := Bool.toNat_le _
  have h11 : Y 11 ≤ 1 := Bool.toNat_le _
  have g9 : X 9 ≤ 1 := Bool.toNat_le _
  have g10 : X 10 ≤ 1 := Bool.toNat_le _
  have g11 : X 11 ≤ 1 := Bool.toNat_le _
  have eq : Y 9 + X 9 = 1 ∧ Y 10 + X 10 = 1 ∧ Y 11 + X 11 = 1 ∧
      X 10 + X 3 = 1 ∧ X 9 + X 11 = 1 := by omega
  refine ⟨fun i hi ht => ?_, (comp _ _).mpr eq.2.2.2.1, (comp _ _).mpr eq.2.2.2.2⟩
  have : i = 3 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by
    interval_cases i <;> first | decide | exact absurd ht (by unfold terminal; decide)
  rcases this with rfl | rfl | rfl | rfl
  · exact (comp _ _).mpr e.1
  · exact (comp _ _).mpr eq.1
  · exact (comp _ _).mpr eq.2.1
  exact (comp _ _).mpr eq.2.2.1

private theorem clause_rule (h : Balanced .clause x y) (o : Opposite .clause x y) :
    Fits .clause x := by
  let X (i) := (x i).toNat
  let Y (i) := (y i).toNat
  have e0 : X 0 + X 1 + X 2 + X 3 = 2 := h 0 (by decide)
  have e1 : X 1 + X 0 + X 4 + X 6 = 2 := h 1 (by decide)
  have e2 : X 2 + X 0 + X 5 + Y 2 = 2 := h 2 (by decide)
  have e3 : X 3 + X 0 + X 9 + Y 3 = 2 := h 3 (by decide)
  have e4 : X 4 + X 1 + X 6 + X 10 = 2 := h 4 (by decide)
  have e5 : X 5 + X 2 + X 7 + Y 5 = 2 := h 5 (by decide)
  have e6 : X 6 + X 1 + X 4 + X 8 = 2 := h 6 (by decide)
  have e7 : X 7 + X 5 + X 8 + Y 7 = 2 := h 7 (by decide)
  have e8 : X 8 + X 6 + X 7 + Y 8 = 2 := h 8 (by decide)
  have e9 : X 9 + X 3 + X 10 + X 11 = 2 := h 9 (by decide)
  have e10 : X 10 + X 4 + X 9 + X 11 = 2 := h 10 (by decide)
  have e11 : X 11 + X 9 + X 10 + Y 11 = 2 := h 11 (by decide)
  have o2 : Y 2 + X 2 = 1 := (comp _ _).mp (o 2 (by decide) (by rfl))
  have o3 : Y 3 + X 3 = 1 := (comp _ _).mp (o 3 (by decide) (by rfl))
  have o5 : Y 5 + X 5 = 1 := (comp _ _).mp (o 5 (by decide) (by rfl))
  have o7 : Y 7 + X 7 = 1 := (comp _ _).mp (o 7 (by decide) (by rfl))
  have o8 : Y 8 + X 8 = 1 := (comp _ _).mp (o 8 (by decide) (by rfl))
  have o11 : Y 11 + X 11 = 1 := (comp _ _).mp (o 11 (by decide) (by rfl))
  have hb : X 1 ≤ 1 := Bool.toNat_le _
  have eq : X 5 + X 8 = 1 ∧ X 7 + X 2 = 1 ∧ X 11 + X 3 = 1 ∧
      1 ≤ X 8 + X 2 + X 3 ∧ X 8 + X 2 + X 3 ≤ 2 := by omega
  have mix (a b c : Bool) :
      1 ≤ a.toNat + b.toNat + c.toNat ∧ a.toNat + b.toNat + c.toNat ≤ 2 → mixed a b c := by
    cases a <;> cases b <;> cases c <;> simp [mixed]
  exact ⟨(comp _ _).mpr eq.1, (comp _ _).mpr eq.2.1, (comp _ _).mpr eq.2.2.1,
    mix (x 8) (x 2) (x 3) eq.2.2.2⟩

/-- In a balanced wire, crossing, or idle block, every external edge is opposite. -/
theorem force {g : Shape} (h : g.Balanced x y) (hg : g ≠ .clause) : g.Opposite x y := by
  cases g with
  | clause => contradiction
  | wire => exact (wire_rule h).1
  | cross => exact (cross_rule h).1
  | idle =>
    intro i hi ht
    interval_cases i <;> exact absurd ht (by unfold terminal; decide)

/-- Every balanced block with opposite external edges has the specified terminal pattern. -/
theorem read {g : Shape} (h : g.Balanced x y) (o : g.Opposite x y) : g.Fits x := by
  cases g with
  | clause => exact clause_rule h o
  | wire => exact (wire_rule h).2
  | cross => exact (cross_rule h).2
  | idle => trivial

private def paint (g : Shape) (a b c : Bool) : ℕ → Bool :=
  let row := match g with
    | .clause =>
      [a, decide (a.toNat + b.toNat + c.toNat = 1), b, c, c, !a, b, !b, a, !a, a, !c]
    | .wire => [a, !a, !a, a, !a, a, a, !a, false, false, true, true]
    | .cross => [a, !a, !a, a, !a, a, a, !a, a, !b, !a, b]
    | .idle => [false, false, true, true, false, false, true, true, false, false, true, true]
  fun i => row.getD i false

private theorem paints (g : Shape) (a b c : Bool) (h : g = .clause → mixed a b c) :
    let z := paint g a b c
    ∀ y, g.Opposite z y → g.Balanced z y := by
  let z := paint g a b c
  have valid : ∀ i : Fin 12, let p := g.nb i
      (z i).toNat + (z p.1).toNat + (z p.2.1).toNat +
        (if p.2.2 = 12 then !(z i) else z p.2.2).toNat = 2 := by
    unfold z
    cases g with
    | idle => clear h; revert a b c; decide +kernel
    | wire => clear h; revert a b c; decide +kernel
    | cross => clear h; revert a b c; decide +kernel
    | clause =>
      specialize h rfl
      unfold mixed at h
      revert a b c
      decide +kernel
  intro _ y o i hi
  change (z i).toNat + _ + _ + _ = 2
  have eq : (if (g.nb i).2.2 = 12 then y i else z (g.nb i).2.2) =
      (if (g.nb i).2.2 = 12 then !(z i) else z (g.nb i).2.2) := by
    split
    · exact o i hi (by assumption)
    rfl
  rw [eq]
  exact valid ⟨i, hi⟩

/-- Any permitted pattern extends to a coloring of the block that is balanced
for every choice of opposite external neighbors. -/
theorem extend {g : Shape} (h : g.Fits x) :
    ∃ z, (∀ i < 12, g.terminal i → z i = x i) ∧ ∀ y, g.Opposite z y → g.Balanced z y := by
  cases g with
  | idle =>
    refine ⟨_, ?_, paints .idle false false false (by simp)⟩
    intro i hi ht
    interval_cases i <;> exact absurd ht (by unfold terminal; decide)
  | wire =>
    refine ⟨_, ?_, paints .wire (x 3) false false (by simp)⟩
    intro i hi ht
    interval_cases i <;>
      first | rfl | exact Eq.symm h | exact absurd ht (by unfold terminal; decide)
  | cross =>
    refine ⟨_, ?_, paints .cross (x 3) (x 11) false (by simp)⟩
    intro i hi ht
    interval_cases i <;>
      first | rfl | exact Eq.symm h.1 | exact Eq.symm h.2
            | exact absurd ht (by unfold terminal; decide)
  | clause =>
    refine ⟨_, ?_, paints .clause (x 8) (x 2) (x 3) (fun _ => h.2.2.2)⟩
    intro i hi ht
    interval_cases i <;>
      first | rfl | exact Eq.symm h.1 | exact Eq.symm h.2.1 | exact Eq.symm h.2.2.1
            | exact absurd ht (by unfold terminal; decide)

end Shape
end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic
