/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


public import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Lattice
public import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Rails
public import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Patch
public import Mathlib.Data.List.ProdSigma

/-!
# Emitting the rectangular array

Translate each cell into its own integer rectangle. The rectangles are disjoint, so
the list length gives the exact cardinality of the decoded point set. This identifies
the extra-site budget with the number of isolated groups.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree.Board

open Patch Patch.Zone Finset

local notation "Pt" => (ℤ × ℤ)

/-- The tile parameter at a row and column in the padded array. -/
def mode (b : Board) (d : Loc) : Mode where
  cap := if d.1 = 0 then (if d.2 % 2 = 0 then .right else .left) else .down
  tap := b.tap d.1 d.2
  last := decide (d.2 + 1 = b.width)
  bottom := decide (d.1 + 1 = b.rows)

/-- Row-major addresses, with rows first in each pair. -/
def cells (b : Board) := (List.range b.rows) ×ˢ (List.range b.width)

def guards : List Guard := [.cross, .left, .upper, .relay]

/-- One compulsory choice for each isolated group in each cell. -/
def keys (b : Board) := (b.cells ×ˢ guards).toFinset

/-- Coordinates in the plane, with column displacement first. -/
def place (d p : Loc) : Pt := (↑(26 * d.2 + p.1), ↑(31 * d.1 + p.2))

def code (d p : Loc) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((26 * d.2 + p.1, 0), (31 * d.1 + p.2, 0))

def emit (b : Board) := b.cells.flatMap fun d ↦ (sites (b.mode d)).map (code d)

/-- The budget counts terminals once, adds four points per cell, and subtracts one
to convert the number of points to a tree length. -/
def instanceOf (b : Board) : RectilinearSteinerTreeInstance :=
  (b.emit, b.emit.length + 4 * (b.rows * b.width) - 1)

def terminals (b : Board) := points b.instanceOf

variable {b : Board} {d e p q : Loc}

/-- By `List.mem_product`, a cell address lies in the array exactly when both
indices are in range. -/
theorem mem_cells : d ∈ b.cells ↔ d.1 < b.rows ∧ d.2 < b.width := by
  rcases d with ⟨i, c⟩
  simp [cells]

/-- By `List.mem_product`, every guard gives a key at precisely the cell addresses. -/
theorem mem_keys {g : Guard} : (d, g) ∈ b.keys ↔ d ∈ b.cells := by
  have hg : g ∈ guards := by cases g <;> decide
  simp [keys, hg]

/-- The list product contributes exactly four keys for every address. -/
theorem card_keys (b : Board) : b.keys.card = 4 * (b.rows * b.width) := by
  have hc : b.cells.Nodup := List.nodup_range.product List.nodup_range
  have hg : guards.Nodup := by decide
  have h : (b.cells ×ˢ guards).Nodup := hc.product hg
  rw [keys, List.toFinset_card_of_nodup h, List.length_product, cells,
    List.length_product, List.length_range, List.length_range, mul_comm]
  rfl

theorem mem_terminals {u : Pt} : u ∈ b.terminals ↔
    ∃ d ∈ b.cells, ∃ z, ∃ p ∈ piece (b.mode d) z, place d p = u := by
  simp only [terminals, points, instanceOf, emit, List.mem_toFinset, List.map_flatMap,
    List.map_map, List.mem_flatMap, List.mem_map, mem_sites, Function.comp_apply,
    toInt, code, Int.ofNat_zero, sub_zero, place]
  grind

theorem mem_piece {z : Zone} (hd : d ∈ b.cells) (hp : p ∈ piece (b.mode d) z) :
    place d p ∈ b.terminals :=
  mem_terminals.mpr ⟨d, hd, z, p, hp, rfl⟩

/-- The individual cell and its local site are recovered uniquely from any translated
terminal, even if the cell parameters differ. -/
theorem place_inj {m n : Mode} (hp : p ∈ sites m) (hq : q ∈ sites n)
    (he : place d p = place e q) : d = e ∧ p = q := by
  obtain ⟨z, hp⟩ := mem_sites.mp hp
  obtain ⟨t, hq⟩ := mem_sites.mp hq
  have := (piece_info m z).2.2 p hp
  have := (piece_info n t).2.2 q hq
  simp only [place, Prod.ext_iff] at he ⊢
  omega

/-- The length of the emitted list equals the terminal count. This follows from
`List.nodup_flatMap` using distinct sites in disjoint cells. -/
theorem card_terminals (b : Board) : b.terminals.card = b.emit.length := by
  unfold terminals points instanceOf
  simp only
  rw [← List.length_map (f := fun p ↦ (toInt p.1, toInt p.2))]
  apply List.toFinset_card_of_nodup
  have eq (d p : Loc) : (toInt (code d p).1, toInt (code d p).2) = place d p := by
    simp [place, code, toInt]
  simp only [emit, List.map_flatMap, List.map_map, Function.comp_def, eq]
  have hc : b.cells.Nodup := List.nodup_range.product List.nodup_range
  refine List.nodup_flatMap.mpr ⟨fun d _ ↦ (sites_nodup _).map_on ?_,
    hc.pairwise_of_forall_ne ?_⟩
  · exact fun p hp q hq e ↦ (place_inj hp hq e).2
  · intro d _ e _ hne
    apply List.disjoint_iff_ne.mpr
    intro u hu v hv heq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
    exact hne (place_inj hp hq heq).1

theorem adjacent_iff : rectilinear (place d p) (place d q) ≤ 1 ↔ near p q := by
  simp only [rectilinear, place, near, decide_eq_true_eq, abs_eq_max_neg]
  omega

theorem nonempty_terminals (hr : 0 < b.rows) (hw : 0 < b.width) :
    b.terminals.Nonempty := by
  have hd : (0, 0) ∈ b.cells := mem_cells.mpr ⟨hr, hw⟩
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ (piece_info (b.mode (0, 0)) west).1
  exact ⟨_, mem_piece hd hp⟩

theorem good (hr : 0 < b.rows) (hw : 0 < b.width) : WellFormed b.instanceOf := by
  have := Nat.mul_pos hr hw
  unfold WellFormed instanceOf
  dsimp only
  omega

/-- For positive dimensions, feasibility is equivalent to connecting the terminals
with at most one extra point per key in total, by `feasible_iff_joined`. -/
theorem feasible_iff (hr : 0 < b.rows) (hw : 0 < b.width) :
    RectilinearSteinerTreeFeasible b.instanceOf ↔
      ∃ s : Finset Pt, b.terminals ⊆ s ∧ Joined s ∧ (s \ b.terminals).card ≤ b.keys.card := by
  rw [feasible_iff_joined (nonempty_terminals hr hw)]
  refine exists_congr fun s ↦ and_congr_right fun hs ↦ and_congr_right fun _ ↦ ?_
  change b.terminals ⊆ s at hs
  rw [card_sdiff_of_subset hs, card_keys, card_terminals]
  change s.card ≤ b.emit.length + 4 * (b.rows * b.width) - 1 + 1 ↔ _
  have := Nat.mul_pos hr hw
  omega

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree.Board
