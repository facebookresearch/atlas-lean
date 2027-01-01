/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningHardness.Rows
public import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningHardness.Sampling
public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
public import CSLibExt.Computability.Complexity.DenseSATInNP

/-!
# From dense SAT words to corrected figures

Use the padded representation of dense SAT so that the two bits of a slot can be indexed
directly. Enumerate each possible pixel exactly once in a bounding square, making the
construction independent of any enumeration of the abstract set of tiles.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Reduction

open Core Grid Dilation MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid
open Cslib.Complexity.DenseSAT

@[expose] public section

/-- Number of padded columns, one for each complete pair of input bits. -/
def cols (w : List Bool) := w.length / 2

/-- The padded representation after its first unary header. -/
def rest (w : List Bool) := (PadDense.padDense w).drop (cols w + 1)

/-- The second unary header counts complete clauses. -/
def count (w : List Bool) := ((rest w).takeWhile id).length

/-- Flat positive and negative flags in row order, without the unary headers. -/
def payload (w : List Bool) := (rest w).drop (count w + 1)

/-- The sign at the row-major index `(i,j)` of the padded flags. Missing bits default to
false and the first of two set flags has priority. -/
def sign (w : List Bool) (i j : ℕ) : Option Bool :=
  let k := i * (2 * cols w) + 2 * j
  if (payload w).getD k false then some true else
    if (payload w).getD (k + 1) false then some false else none

/-- The panel used for the given raw input. -/
def matrix (w : List Bool) := formula (count w) (cols w) (sign w)

/-- The tile family for the padded sign array. -/
def tiles (w : List Bool) := (matrix w).net.tiles

/-- The coarse figure, before removing diagonal contacts. -/
def figure (w : List Bool) := board (tiles w)

/-- A common exclusive upper bound on coarse coordinates, including tile origins. -/
def side (w : List Bool) := 1000 * (count w + cols w + 1)

/-- The side length of one dilated block. -/
def factor (w : List Bool) := scale (figure w).card

/-- The corrected figure in lexicographic order inside a bounding square. -/
noncomputable def pixels (w : List Bool) : List Cell := by
  classical
  let z := List.range (side w * factor w)
  exact (z ×ˢ z).filter (fun p => decide (Pixel (figure w) (factor w) p))

/-- The fine cut threshold, with allowance for all repair pixels. -/
def cost (w : List Bool) := factor w * budget (tiles w) + 16 * (figure w).card

/-- Encode the corrected instance, using the empty figure for a word with no complete clause. -/
noncomputable def emit (w : List Bool) : List Bool :=
  if count w = 0 then bitEncode (([], 0) : MinimumEdgeLengthRectangularPartitioningInstance)
  else bitEncode (pixels w, cost w)

end

private theorem headers (w : List Bool) : count w = (decodeCNF w).length ∧
    payload w = Construction.paddedBits (cols w) (decodeCNF w) := by
  have drop (n : ℕ) (x : List Bool) :
      (List.replicate n true ++ false :: x).drop (n + 1) = x := by
    induction n with
    | zero => rfl
    | succ n ih => simpa only [List.replicate_succ, List.cons_append, List.drop_succ_cons] using ih
  have take (n : ℕ) (x : List Bool) :
      ((List.replicate n true ++ false :: x).takeWhile id).length = n := by
    simp
  by_cases h : (decodeCNF w).isEmpty = true
  · have he := List.isEmpty_iff.mp h
    simp [payload, count, rest, PadDense.padDense, he, Construction.paddedBits]
  · have hr : rest w = List.replicate (decodeCNF w).length true ++ false ::
        Construction.paddedBits (cols w) (decodeCNF w) := by
      unfold rest cols PadDense.padDense
      rw [ite_eq_right h, drop]
    have hc : count w = (decodeCNF w).length := by rw [count, hr, take]
    exact ⟨hc, by rw [payload, hc, hr, drop]⟩

private theorem sign_eq (w : List Bool) {i j : ℕ} (hi : i < (decodeCNF w).length)
    (hj : j < cols w) (b : Bool) : sign w i j = some b ↔ (decodeCNF w)[i][j]? = some (some b) := by
  have hφ : ∀ c ∈ decodeCNF w, c.length ≤ cols w := PadDense.decodeCNF_clause_length_le w
  have he := Construction.getD_paddedBits hφ hi (k := 2 * j) (by omega)
  have ho := Construction.getD_paddedBits hφ hi (k := 2 * j + 1) (by omega)
  simp only [show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega,
    decide_true] at he
  simp only [show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega,
    show (1 : ℕ) ≠ 0 by decide, decide_false, ← Nat.add_assoc] at ho
  simp only [sign, (headers w).2, he, ho]
  cases b <;> split_ifs <;> grind

private theorem sat_iff (w : List Bool) : SAT w ↔ Satisfied (count w) (cols w) (sign w) := by
  rw [(headers w).1]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun j => a.getD j false, fun i hi => ?_⟩
    obtain ⟨j, b, hc, hb⟩ := ha _ (List.getElem_mem hi)
    have hj : j < cols w := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hc).choose
      (PadDense.decodeCNF_clause_length_le w _ (List.getElem_mem hi))
    refine ⟨j, hj, (sign_eq w hi hj _).mpr ?_⟩
    simpa only [List.getD_eq_getElem?_getD, hb, Option.getD_some] using hc
  · rintro ⟨t, ht⟩
    refine ⟨(List.range (cols w)).map t, fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨j, hj, hs⟩ := ht i hi
    exact ⟨j, t j, (sign_eq w hi hj _).mp hs,
      by rw [List.getElem?_map, List.getElem?_range hj]; rfl⟩

/-- All tile origins have room for a four-by-four box inside the square of side `side w`,
and every tile has side at most four. -/
public theorem tile_bound (w : List Bool) {t : Tile} (h : t ∈ tiles w) :
    t.o.1 + 3 < side w ∧ t.o.2 + 3 < side w ∧ t.n < 5 := by
  obtain ⟨p, a, ha, rfl⟩ := Net.mem_tiles.mp h
  obtain ⟨hx, hy, _⟩ := Panel.mem_sites.mp ha.1
  obtain ⟨hw, hh, _⟩ := formula_size (cols w) (count w) (sign w)
  rw [matrix, hw, width] at hx
  rw [matrix, hh, depth] at hy
  have hu : (offset a).1 ≤ 3 ∧ (offset a).2 ≤ 3 := by
    rcases a with _ | ⟨v, b⟩
    · decide +kernel
    · cases v <;> cases b <;> decide +kernel
  simp only [Net.tile, anchor, Prod.fst_add, Prod.snd_add, side]
  split_ifs <;> omega

/-- All coarse cells have coordinates strictly below `side w`. -/
public theorem figure_bound (w : List Bool) (p : Cell) (h : p ∈ figure w) :
    p.1 < side w ∧ p.2 < side w := by
  obtain ⟨t, ht, hp⟩ := mem_board.mp h
  obtain ⟨q, hq, rfl⟩ := Tile.mem_region.mp hp
  have hb := tile_bound w ht
  simp only [Prod.fst_add, Prod.snd_add]
  unfold Tile.shape at hq
  split at hq
  · rw [List.mem_singleton] at hq
    subst q
    dsimp
    omega
  · rw [mem_cells] at hq
    omega

private theorem pixel_spec (w : List Bool) : (pixels w).Nodup ∧
    Enumerates (figure w) (factor w) (pixels w) := by
  unfold pixels
  refine ⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩
  rintro ⟨x, y⟩
  simp only [List.mem_filter, List.mem_product, List.mem_range, decide_eq_true_eq]
  exact and_iff_right_of_imp (pixel_bound (by unfold factor scale; omega) (figure_bound w))

private theorem coarse_iff (w : List Bool) : SAT w ↔
    MinimumEdgeLengthRectangularPartitioningFeasible ((figure w).toList, budget (tiles w)) := by
  have hs := (formula_size (cols w) (count w) (sign w)).2.2
  exact (sat_iff w).trans ((formula_iff _ _ _).symm.trans
    (Panel.feasible hs (P := (figure w).toList) (Finset.toList_toFinset _)
      (Finset.nodup_toList _)).symm)

private theorem accept {Q : List Cell} {k : ℕ} (hn : Q.Nodup) (hc : NoCornerContact Q) :
    minimumEdgeLengthRectangularPartitioningDec (bitEncode (Q, k)) = true ↔
      MinimumEdgeLengthRectangularPartitioningFeasible (Q, k) := by
  have hw : WellFormed (Q, k) := ⟨hn, hc⟩
  simp [minimumEdgeLengthRectangularPartitioningDec, bitDecode_bitEncode, hw]

private theorem corrected (w : List Bool) :
    minimumEdgeLengthRectangularPartitioningDec (bitEncode (pixels w, cost w)) = true ↔ SAT w := by
  classical
  obtain ⟨hn, hq⟩ := pixel_spec w
  have hL : 2 ≤ factor w := by unfold factor scale; omega
  have hb : budget (tiles w) ≤ 2 * (figure w).card := by
    have ha := card_adj_le (figure w)
    unfold budget
    unfold figure at ha ⊢
    omega
  have hf := Dilation.feasible (P := (figure w).toList) (Finset.nodup_toList _) hn
    (B := budget (tiles w)) (by rw [Finset.toList_toFinset]; exact hq)
    (by rw [Finset.toList_toFinset]; exact hb)
  rw [Finset.toList_toFinset] at hf
  rw [accept hn (noCorner hL hq), cost, factor, coarse_iff]
  exact hf.symm

/-- The emitter preserves the decision on every word, including partial encodings. -/
public theorem emit_correct (w : List Bool) :
    denseSatDec w = minimumEdgeLengthRectangularPartitioningDec (emit w) := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [denseSatDec, decide_eq_true_eq, emit]
  split
  · next h =>
    have hempty : decodeCNF w = [] := List.length_eq_zero_iff.mp ((headers w).1.symm.trans h)
    have hs : SAT w := ⟨[], by simp [cnfSat, hempty]⟩
    have hw : WellFormed ([], 0) := by simp [WellFormed, NoCornerContact]
    have hf : MinimumEdgeLengthRectangularPartitioningFeasible ([], 0) :=
      ⟨[], by simp [IsRectPartition], le_rfl⟩
    simp [minimumEdgeLengthRectangularPartitioningDec, bitDecode_bitEncode, hs, hw, hf]
  · exact (corrected w).symm

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Reduction
