/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CubicTile.BookLayout
public import CSLibExt.Complexity.NPComplete.RayIntersectionClique.Grid

/-!
# An independent set cell for a dense clause

Each bit runs around an even cycle, one adjacent pair per tap. A tight choice takes
one vertex per pair. Each three-clause NAND encoding adds cliques of sizes three,
two and two, with each literal joined to the value at its tap making it false.
The three final singleton cliques pin the two boundary conditions and the presence
of the variable. The two sign-dependent edges complement the north input to one gate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free.Cell

export RayIntersectionClique.Grid (groups)

/-- The ten sign, occurrence and boundary conflicts listed last in the drawing tables,
including the two unused pin edges `(0, 308)` and `(201, 309)`. -/
def extraEdges : List (ℕ × ℕ) :=
  [(38, 294), (39, 294), (36, 297), (37, 297), (0, 308), (1, 308), (200, 309), (201, 309),
   (186, 310), (187, 310)]

/-- Edges present for every occurrence mask and boundary condition. -/
def fixed : List (ℕ × ℕ) :=
  CubicTile.Book.conflicts.filter fun e => !extraEdges.contains e

/-- The conflicts of `CubicTile.Book` in drawing order, with the ten extra edges last. -/
def superEdges : List (ℕ × ℕ) := fixed ++ extraEdges

/-- Internal edges with the presence and negation bits set to `d` and `neg` and
the indicated left and right boundaries enabled. -/
def edges (d neg left right : Bool) : List (ℕ × ℕ) :=
  fixed ++ ([(38 + (!neg).toNat, 294), (36 + neg.toNat, 297), (186 + (!d).toNat, 310)] ++
    ((if left then [(1, 308)] else []) ++ (if right then [(200, 309)] else [])))

/-- The result of folding this slot into a clause prefix. -/
def east (w n d neg : Bool) : Bool := w || (d && (n ^^ neg))

/-- The zero and one values at a port have consecutive vertex numbers, in that order. -/
def port (base : ℕ) (b : Bool) : ℕ := base + b.toNat

/-- A selection hits every group and takes at most one endpoint of each internal edge. -/
def Tight (s : ℕ → Bool) (d neg left right : Bool) : Prop :=
  (∀ g ∈ groups, ∃ v ∈ g, s v = true) ∧
    ∀ e ∈ edges d neg left right, ¬ (s e.1 = true ∧ s e.2 = true)

/-- `s` selects the west bit `w`, the same bit `n` at both north and south, and
`east w n d neg` at the east port. -/
def Signals (s : ℕ → Bool) (w n d neg : Bool) : Prop :=
  s (port 18 w) = true ∧ s (port 40 n) = true ∧ s (port 176 n) = true ∧
    s (port 202 (east w n d neg)) = true

set_option maxRecDepth 4096 in
private theorem super_perm : superEdges.Perm CubicTile.Book.conflicts := by
  have h : (CubicTile.Book.conflicts.filter fun e => !(!extraEdges.contains e)) = extraEdges := by
    decide +kernel
  have p := List.filter_append_perm (fun e => !extraEdges.contains e) CubicTile.Book.conflicts
  rw [h] at p
  exact p

/-- Every pair `(x, y)` in `superEdges` satisfies `x < y < 311`. -/
theorem super_bounds : ∀ e ∈ superEdges, e.1 < e.2 ∧ e.2 < 311 :=
  fun _ he => CubicTile.Book.bounds (super_perm.mem_iff.mp he)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- The kernel checks the explicit table of 386 possible edges.
/-- If `x < y` belong to the same cell group, then `(x, y)` is a fixed edge. -/
theorem clique :
    ∀ g ∈ groups, ∀ x ∈ g, ∀ y ∈ g, x < y → (x, y) ∈ fixed := by
  have h : groups.all (fun g => g.all (fun x => g.all (fun y =>
      !(x < y) || fixed.contains (x, y)))) = true := by decide +kernel
  simpa [List.all_eq_true, or_iff_not_imp_left] using h

private theorem extras_sub (d neg l r : Bool) :
    ∀ e ∈ ([(38 + (!neg).toNat, 294), (36 + neg.toNat, 297), (186 + (!d).toNat, 310)] ++
      ((if l then [(1, 308)] else []) ++ (if r then [(200, 309)] else []))),
      e ∈ extraEdges := by
  cases d <;> cases neg <;> cases l <;> cases r <;> decide

/-- For any occurrence bits and boundary flags, every internal edge belongs to `superEdges`. -/
theorem edges_sub (d neg l r : Bool) : ∀ e ∈ edges d neg l r, e ∈ superEdges := by
  intro e he
  rw [edges, List.mem_append] at he
  rw [superEdges, List.mem_append]
  exact he.imp_right (extras_sub d neg l r e)

/-- The internal edge list has no repetitions for any occurrence bits or boundary flags. -/
theorem edges_nodup (d neg l r : Bool) : (edges d neg l r).Nodup := by
  have h := List.nodup_append.mp (super_perm.symm.nodup CubicTile.Book.conflicts_spec.2)
  rw [edges, List.nodup_append]
  refine ⟨h.1, ?_, fun _ hx _ hy => h.2.2 _ hx _ (extras_sub d neg l r _ hy)⟩
  cases d <;> cases neg <;> cases l <;> cases r <;> decide

end MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free.Cell
