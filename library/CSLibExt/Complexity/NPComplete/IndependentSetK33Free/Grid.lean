/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Defs
public import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.WireLogic

/-!
# A row-major list of edges

A cell owns its internal edges and the wires to its right and lower neighbors.
The first endpoint identifies the owner, even when the width is one.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

open Cell TriangleFreeIndependentSet

/-- Vertex with local number `x` in row `i`, column `j` of a grid of width `n`. -/
def addr (n i j x : ℕ) : ℕ := (i * n + j) * 311 + x

/-- Edges internal to the cell at `(i,j)`, in local coordinates. -/
def localEdges (n : ℕ) (bits : List Bool) (i j : ℕ) :=
  edges (present bits n i j) (negSlot bits n i j) (decide (j = 0)) (decide (j + 1 = n))

/-- A pair of edges prohibiting unequal choices at two ports. -/
def links (x y : ℕ) : List (ℕ × ℕ) := [(x, y + 1), (x + 1, y)]

/-- The internal edges and the outgoing links of a cell. -/
def chunk (m n : ℕ) (bits : List Bool) (i j : ℕ) : List (ℕ × ℕ) :=
  ((localEdges n bits i j).map fun e => (addr n i j e.1, addr n i j e.2)) ++
  ((if j + 1 < n then links (addr n i j 202) (addr n i (j + 1) 18) else []) ++
   (if i + 1 < m then links (addr n i j 176) (addr n (i + 1) j 40) else []))

/-- Concatenate a list per cell from left to right, top to bottom. -/
def board {α : Type*} (m n : ℕ) (f : ℕ → ℕ → List α) : List α :=
  (List.range m).flatMap fun i => (List.range n).flatMap (f i)

/-- The instance has `311 * (m * n)` vertices, the concatenated cell chunks in row order,
and a target independent set size of `150 * (m * n)`. -/
def grid (m n : ℕ) (bits : List Bool) : TriangleFreeIndependentSetInstance :=
  (m * n * 311, board m n (chunk m n bits), m * n * 150)

variable {m n i j x y : ℕ} {bits : List Bool}

/-- An element occurs in `board m n f` exactly when it occurs in `f i j` for some
row `i < m` and column `j < n`. -/
theorem mem_board {α : Type*} {a : α} {f : ℕ → ℕ → List α} :
    a ∈ board m n f ↔ ∃ i < m, ∃ j < n, a ∈ f i j := by
  simp only [board, List.mem_flatMap, List.mem_range]

private theorem addr_lt (hi : i < m) (hj : j < n) (hx : x < 311) :
    addr n i j x < m * n * 311 := by
  have h := Nat.mul_le_mul_right n hi
  rw [Nat.succ_mul] at h
  unfold addr
  omega

/-- Every local edge `(x, y)` satisfies `x < y < 311`, regardless of the mask or cell indices. -/
theorem local_bounds (h : (x, y) ∈ localEdges n bits i j) : x < y ∧ y < 311 :=
  super_bounds _ (edges_sub _ _ _ _ _ h)

/-- A pair belongs to the chunk at `(i, j)` exactly when it is a local edge translated by
`addr n i j`, a link from port 202 to port 18 in column `j + 1` when `j + 1 < n`, or a link
from port 176 to port 40 in row `i + 1` when `i + 1 < m`. Each link joins opposite bits. -/
theorem mem_chunk :
    (x, y) ∈ chunk m n bits i j ↔
      (∃ e ∈ localEdges n bits i j, x = addr n i j e.1 ∧ y = addr n i j e.2) ∨
      (j + 1 < n ∧ ∃ b : Bool, x = addr n i j (port 202 b) ∧
        y = addr n i (j + 1) (port 18 (!b))) ∨
      (i + 1 < m ∧ ∃ b : Bool, x = addr n i j (port 176 b) ∧
        y = addr n (i + 1) j (port 40 (!b))) := by
  simp only [chunk, List.mem_append, List.mem_map, Prod.mk.injEq]
  apply or_congr
  · simp only [eq_comm (a := x), eq_comm (a := y)]
  · apply or_congr <;> split <;>
      simp_all [links, Bool.exists_bool, port, addr]

private theorem chunk_bounds (hi : i < m) (hj : j < n) (h : (x, y) ∈ chunk m n bits i j) :
    addr n i j 0 ≤ x ∧ x < addr n i j 311 ∧ x < y ∧ y < m * n * 311 := by
  rcases mem_chunk.mp h with ⟨⟨u, v⟩, he, rfl, rfl⟩ | ⟨hj', b, rfl, rfl⟩ | ⟨hi', b, rfl, rfl⟩
  · obtain ⟨hu, hv⟩ := local_bounds he
    exact ⟨by simp [addr], by simp [addr]; omega, by simpa [addr], addr_lt hi hj hv⟩
  · refine ⟨?_, ?_, ?_, addr_lt hi hj' (by cases b <;> decide)⟩ <;>
      cases b <;> simp [addr, port] <;> omega
  · refine ⟨?_, ?_, ?_, addr_lt hi' hj (by cases b <;> decide)⟩ <;>
      cases b <;> simp [addr, port, Nat.succ_mul] <;> omega

/-- Every edge `(x, y)` of `grid m n bits` satisfies `x < y < m * n * 311`. -/
theorem grid_bounds (h : (x, y) ∈ (grid m n bits).2.1) : x < y ∧ y < m * n * 311 := by
  obtain ⟨i, hi, j, hj, he⟩ := mem_board.mp h
  exact (chunk_bounds hi hj he).2.2

private theorem chunk_nodup (hj : j < n) : (chunk m n bits i j).Nodup := by
  unfold chunk
  have hn : 0 < n := Nat.zero_lt_of_lt hj
  refine List.nodup_append.mpr ⟨List.Nodup.map ?_ (edges_nodup _ _ _ _), ?_, ?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    simpa [addr] using h
  · split <;> split <;> simp [links, addr, List.nodup_cons]
  · rintro _ he e hv rfl
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp he
    obtain ⟨_, hb⟩ := local_bounds hab
    rcases List.mem_append.mp hv with h | h <;> split at h <;>
      simp [links, addr, Nat.succ_mul] at h <;> omega

/-- The grid edge list has no repetitions for any dimensions and any bit list. -/
theorem grid_nodup (m n : ℕ) (bits : List Bool) : (grid m n bits).2.1.Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i hi
    apply List.nodup_flatMap.mpr
    refine ⟨fun j hj => chunk_nodup (List.mem_range.mp hj), ?_⟩
    apply List.pairwise_lt_range.imp_of_mem
    rintro j k hj hk hjk ⟨x, y⟩ hx hy
    have a := chunk_bounds (List.mem_range.mp hi) (List.mem_range.mp hj) hx
    have b := chunk_bounds (List.mem_range.mp hi) (List.mem_range.mp hk) hy
    simp only [addr] at a b
    omega
  · apply List.pairwise_lt_range.imp_of_mem
    rintro i k hi hk hik ⟨x, y⟩ hx hy
    obtain ⟨j, hj, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨l, hl, hy⟩ := List.mem_flatMap.mp hy
    have a := chunk_bounds (List.mem_range.mp hi) (List.mem_range.mp hj) hx
    have b := chunk_bounds (List.mem_range.mp hk) (List.mem_range.mp hl) hy
    have h := Nat.mul_le_mul_right n hik
    rw [Nat.succ_mul] at h
    have := List.mem_range.mp hj
    simp only [addr] at a b
    omega

end MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free
