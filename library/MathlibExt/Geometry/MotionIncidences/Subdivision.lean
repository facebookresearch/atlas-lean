/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.LineVisits
import MathlibExt.Geometry.MotionIncidences.SurfaceZeros
import Mathlib.Tactic.Linarith

/-!
# Subdivision of the crossing count

Partition the ordered pairs by the sign patterns at their affine
intersections, keeping all repetitions. Assign a cell every line that
visits its pattern. Use the surface estimate on the discarded pairs,
and recompute the cutoff for each cell.
-/

namespace MathlibExt.Geometry.MotionIncidences

local notation "Poly" => MvPolynomial (Fin 4) ℝ

private theorem cover (S : Finset Line) (fs : List Poly) :
    ∃ B : Finset (List Bool), (edges S).card ≤ (zeros S fs.prod).card +
      ∑ s ∈ B, (cell (edges S) location fs s).card := by
  classical
  let E := edges S
  let B := E.image (fun p => pattern fs (location p))
  have h : E ⊆ zeros S fs.prod ∪ B.biUnion (cell E location fs) := by
    intro p hp
    by_cases hn : MvPolynomial.eval (location p) fs.prod = 0
    · exact Finset.mem_union_left _ (mem_traceOn.mpr ⟨hp, hn⟩)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨_, Finset.mem_image_of_mem _ hp, mem_cell.mpr ⟨hp, hn, rfl⟩⟩)
  exact ⟨B, (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _))⟩

private theorem local_bound (S : Finset Line) (fs : List Poly) (s : List Bool) :
    let T := traceOn S {L | Visits fs s L}
    (cell (edges S) location fs s).card ≤ (edges T).card + 4 * T.card * cutoff S.card := by
  refine card_local (fun _ h => (mem_traceOn.mp h).1) (fun _ h => (mem_cell.mp h).1) ?_
  intro p hp
  obtain ⟨he, hz, hs⟩ := mem_cell.mp hp
  obtain ⟨ha, hb, hg⟩ := mem_pairs.mp he
  obtain ⟨hx, h₃⟩ := Cross.spec (p := p) hg.2.1
  exact Finset.mem_product.mpr ⟨mem_traceOn.mpr ⟨ha, _, hx.1, h₃, hz, hs⟩,
    mem_traceOn.mpr ⟨hb, _, hx.2, h₃, hz, hs⟩⟩

/-- For any finite line family `S` and `q = 2^r`, there are finitely many
cells with line sets `T s` and crossing counts `m s`. Their total line
count is at most `10q|S|`. They account for all but at most `45q|S|`
times the cutoff many edges. Each cell has at most a fraction `1/q³`
of the crossings, and its count exceeds its own edge count by at most
four times its line count times the cutoff of `S`. -/
public theorem subdivision (S : Finset Line) (r : ℕ) :
    let q := 2 ^ r
    ∃ (B : Finset (List Bool)) (T : List Bool → Finset Line) (m : List Bool → ℕ),
      (∑ s ∈ B, (T s).card) ≤ 10 * q * S.card ∧
      (edges S).card ≤ 45 * q * S.card * cutoff S.card + ∑ s ∈ B, m s ∧
      ∀ s ∈ B, q ^ 3 * m s ≤ (edges S).card ∧
        m s ≤ (edges (T s)).card + 4 * (T s).card * cutoff S.card := by
  obtain ⟨fs, _, h, hn, hb⟩ := partition (edges S) location r
  obtain ⟨B, hc⟩ := cover S fs
  refine ⟨B, fun s => traceOn S {L | Visits fs s L},
    fun s => (cell (edges S) location fs s).card, ?_, ?_, fun s _ => ⟨hb s, local_bound S fs s⟩⟩
  · have : 0 < (2 : ℕ) ^ r := by positivity
    exact (occupancy h S B).trans (Nat.mul_le_mul_right _ (by omega))
  · exact hc.trans (Nat.add_le_add_right ((card_zeros S h hn).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))) _)

end MathlibExt.Geometry.MotionIncidences
