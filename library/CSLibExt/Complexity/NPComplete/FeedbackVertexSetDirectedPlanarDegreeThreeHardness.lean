/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDirectedPlanarDegreeThreeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to FEEDBACK VERTEX SET on planar digraphs with in- and out-degree at most 3

This module proves `satDec_polyManyOneRed_feedbackVertexSetDirectedPlanarDegreeThree`: SAT reduces
to FEEDBACK VERTEX SET on planar digraphs with no in- or out-degree exceeding 3.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedPlanarDegreeThree

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity Cslib.Complexity.DenseSAT Cslib.Complexity.PolynomialEncoding
open DominatingSetPartialGrid.Construction (paddedBits length_padClause getD_paddedBits)
open DominatingSetPartialGrid.PadDense (padDense isPolyTime_padDense decodeCNF_clause_length_le
  decodeCNF_nonempty_length)
open FeedbackVertexSetDirectedDegreeTwo (FeedbackVertexSetDirectedInstance SimpleArcs
  DegreeAtMost Arc FeedbackVertexSetDirectedFeasible)

/-! ### Subgraphs of the triangular lattice are planar -/

-- `q` is the right, upper or upper right neighbour of the lattice point `p`.
private def Near (p q : ℤ × ℤ) : Prop :=
  (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 + 1 ∧ q.2 = p.2 + 1)

private def pt (p : ℤ × ℤ) : ℝ × ℝ := (p.1, p.2)

private theorem pt_injective : Function.Injective pt := fun p q h => by
  simpa [pt, Prod.ext_iff] using h

private theorem eq_zero_or_one {t : ℝ} (z : ℤ) (h : t = z) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    t = 0 ∨ t = 1 := by
  subst h
  have h₀' : 0 ≤ z := by exact_mod_cast h₀
  have h₁' : z ≤ 1 := by exact_mod_cast h₁
  obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
  · simp
  · simp

private theorem segment_comm (a b : ℝ × ℝ) : SimpleGraph.Segment a b = SimpleGraph.Segment b a := by
  suffices h : ∀ a b, SimpleGraph.Segment a b ⊆ SimpleGraph.Segment b a from
    Set.Subset.antisymm (h a b) (h b a)
  rintro a b p ⟨t, h₀, h₁, h₂, h₃⟩
  exact ⟨1 - t, by linarith, by linarith, by rw [h₂]; ring, by rw [h₃]; ring⟩

-- Two edges of the lattice meet at most in common ends.
private theorem segments_near {a b c d : ℤ × ℤ} (h₁ : Near a b) (h₂ : Near c d)
    (hne : a ≠ c ∨ b ≠ d) {p : ℝ × ℝ} (hp : p ∈ SimpleGraph.Segment (pt a) (pt b))
    (hq : p ∈ SimpleGraph.Segment (pt c) (pt d)) :
    (p = pt a ∨ p = pt b) ∧ (p = pt c ∨ p = pt d) := by
  obtain ⟨t, t₀, t₁, e₁, e₂⟩ := hp
  obtain ⟨s, s₀, s₁, e₃, e₄⟩ := hq
  suffices h : (t = 0 ∨ t = 1) ∧ (s = 0 ∨ s = 1) by
    refine ⟨h.1.imp ?_ ?_, h.2.imp ?_ ?_⟩ <;> rintro rfl <;> apply Prod.ext <;> linarith
  have e₅ := e₁.symm.trans e₃
  have e₆ := e₂.symm.trans e₄
  simp only [pt] at e₅ e₆
  -- Parallel edges: the difference of the parameters is an integer, and it is not zero.
  have same (z : ℤ) (hz : t - s = z) (h : z = 0 → a = c ∧ b = d) :
      (t = 0 ∨ t = 1) ∧ (s = 0 ∨ s = 1) := by
    have h₃ : -1 ≤ z := by exact_mod_cast (show (-1 : ℝ) ≤ z by linarith)
    have h₄ : z ≤ 1 := by exact_mod_cast (show (z : ℝ) ≤ 1 by linarith)
    obtain rfl | rfl | rfl : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    · exact ⟨.inl (by push_cast at hz; linarith), .inr (by push_cast at hz; linarith)⟩
    · exact absurd (h rfl) (by tauto)
    · exact ⟨.inr (by push_cast at hz; linarith), .inl (by push_cast at hz; linarith)⟩
  have cast {x y : ℤ} (h : (x : ℝ) = y) : x = y := by exact_mod_cast h
  obtain ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩ := h₁ <;>
  obtain ⟨d₁, d₂⟩ | ⟨d₁, d₂⟩ | ⟨d₁, d₂⟩ := h₂ <;>
  rw [b₁, d₁] at e₅ <;> rw [b₂, d₂] at e₆ <;> push_cast at e₅ e₆
  · have h : a.2 = c.2 := cast (by linarith)
    exact same (c.1 - a.1) (by push_cast; linarith) fun h₀ =>
      ⟨Prod.ext (by omega) h, Prod.ext (by omega) (by omega)⟩
  · exact ⟨eq_zero_or_one (c.1 - a.1) (by push_cast; linarith) t₀ t₁,
      eq_zero_or_one (a.2 - c.2) (by push_cast; linarith) s₀ s₁⟩
  · exact ⟨eq_zero_or_one (c.1 - a.1 + a.2 - c.2) (by push_cast; linarith) t₀ t₁,
      eq_zero_or_one (a.2 - c.2) (by push_cast; linarith) s₀ s₁⟩
  · exact ⟨eq_zero_or_one (c.2 - a.2) (by push_cast; linarith) t₀ t₁,
      eq_zero_or_one (a.1 - c.1) (by push_cast; linarith) s₀ s₁⟩
  · have h : a.1 = c.1 := cast (by linarith)
    exact same (c.2 - a.2) (by push_cast; linarith) fun h₀ =>
      ⟨Prod.ext h (by omega), Prod.ext (by omega) (by omega)⟩
  · exact ⟨eq_zero_or_one (c.2 - a.2 + a.1 - c.1) (by push_cast; linarith) t₀ t₁,
      eq_zero_or_one (a.1 - c.1) (by push_cast; linarith) s₀ s₁⟩
  · exact ⟨eq_zero_or_one (c.2 - a.2) (by push_cast; linarith) t₀ t₁,
      eq_zero_or_one (a.1 - c.1 + c.2 - a.2) (by push_cast; linarith) s₀ s₁⟩
  · exact ⟨eq_zero_or_one (c.1 - a.1) (by push_cast; linarith) t₀ t₁,
      eq_zero_or_one (a.2 - c.2 + c.1 - a.1) (by push_cast; linarith) s₀ s₁⟩
  · have h : a.1 - c.1 = a.2 - c.2 := cast (by push_cast; linarith)
    exact same (c.1 - a.1) (by push_cast; linarith) fun h₀ =>
      ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩

private theorem isPlanar_of_near {V : Type*} {G : SimpleGraph V} {f : V → ℤ × ℤ}
    (hf : Function.Injective f) (h : ∀ u v, G.Adj u v → Near (f u) (f v) ∨ Near (f v) (f u)) :
    G.IsPlanar := by
  have hg := pt_injective.comp hf
  refine Or.inr ⟨fun v => pt (f v), hg, fun u v huv he => huv.ne (hg he), ?_⟩
  rintro v w x y h₁ h₂ hne p ⟨hp, hq⟩
  have key {v w x y : V} (h₁ : Near (f v) (f w)) (h₂ : Near (f x) (f y))
      (hne : ({v, w} : Set V) ≠ {x, y}) (hp : p ∈ SimpleGraph.Segment (pt (f v)) (pt (f w)))
      (hq : p ∈ SimpleGraph.Segment (pt (f x)) (pt (f y))) :
      p ∈ ({pt (f v), pt (f w)} : Set (ℝ × ℝ)) ∩ {pt (f x), pt (f y)} :=
    segments_near h₁ h₂ (by by_contra! h; exact hne (by rw [hf h.1, hf h.2])) hp hq
  rcases h v w h₁ with h₁ | h₁ <;> rcases h x y h₂ with h₂ | h₂
  · exact key h₁ h₂ hne hp hq
  · rw [Set.pair_comm (pt (f x))]
    exact key h₁ h₂ (by rwa [Set.pair_comm y]) hp (segment_comm _ _ ▸ hq)
  · rw [Set.pair_comm (pt (f v))]
    exact key h₁ h₂ (by rwa [Set.pair_comm w]) (segment_comm _ _ ▸ hp) hq
  · rw [Set.pair_comm (pt (f v)), Set.pair_comm (pt (f x))]
    exact key h₁ h₂ (by rwa [Set.pair_comm w, Set.pair_comm y]) (segment_comm _ _ ▸ hp)
      (segment_comm _ _ ▸ hq)

/-! ### The digraph -/

-- The vertices are the cells of `m + 1` rows of `M` tiles; a tile has 12 cells, and its cell `k`
-- has the coordinates `(k % 4, k / 4)` in it. Column `2 * j` stands for the variable `j` and column
-- `2 * j + 1` for its negation. Row `i + 1` belongs to the clause `i`, and row 0 joins the two
-- columns of each variable.
private def vtx (M i c k : ℕ) : ℕ := 12 * (M * i + c) + k

-- The arcs of a tile: a condition, then the source and the target, each given by its row and column
-- relative to the tile and by its cell. Cells 6, 7, 11 and 10 form a directed 4-cycle, and each of
-- its four sides lies on one more directed cycle, through the ports 2 and 3 (vertical) and 8 and 9
-- (horizontal). Cell 5 is a further port on the side from 10 to 6; a solution has it only in a
-- column whose literal is in the clause.
private def table : List (ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [
  (0, (0, 0, 6), (0, 0, 7)), (0, (0, 0, 7), (0, 0, 11)), (0, (0, 0, 11), (0, 0, 10)),
  (0, (0, 0, 10), (0, 0, 6)), (0, (0, 0, 7), (0, 0, 2)), (0, (0, 0, 2), (0, 0, 6)),
  (0, (0, 0, 6), (0, 0, 5)), (0, (0, 0, 5), (0, 0, 9)), (0, (0, 0, 9), (0, 0, 10)),
  (0, (0, 0, 2), (0, 0, 3)), (0, (0, 0, 3), (0, 0, 2)), (0, (0, 0, 1), (0, 0, 5)),
  (0, (0, 0, 5), (0, 0, 1)), (0, (0, 0, 8), (0, 0, 9)), (0, (0, 0, 9), (0, 0, 8)),
  (1, (0, 0, 1), (0, 0, 2)), (1, (0, 0, 2), (0, 0, 1)),
  (2, (0, 0, 1), (0, 0, 0)), (2, (0, 0, 0), (0, 0, 1)),
  (3, (0, 0, 8), (0, 0, 4)), (3, (0, 0, 4), (0, 0, 8)),
  (4, (0, 0, 11), (0, 1, 8)), (4, (0, 1, 8), (0, 0, 7)), (5, (0, 0, 11), (0, 0, 7)),
  (6, (0, 0, 10), (1, 0, 3)), (6, (1, 0, 3), (0, 0, 11)),
  (7, (0, 0, 11), (1, 0, 3)), (7, (1, 0, 3), (0, 0, 11)),
  (7, (0, 0, 11), (0, 1, 8)), (7, (0, 1, 8), (0, 0, 11)),
  (8, (0, 0, 8), (0, 0, 9)), (8, (0, 0, 9), (0, 0, 8)), (8, (0, 0, 9), (0, 0, 10)),
  (8, (0, 0, 10), (0, 0, 9)), (8, (0, 0, 10), (1, 0, 3)), (8, (1, 0, 3), (0, 0, 10))]

-- The conditions of the arcs of the tile in row `i` and column `c`, where `b i c` says that the
-- clause `i` contains the literal of the column `c`.
private def ok (M m : ℕ) (b : ℕ → ℕ → Bool) (i c q : ℕ) : Bool :=
  if i = 0 then decide (q = 7 + c % 2)
  else decide (q = 0) || (decide (q = 1) && b (i - 1) c) || (decide (q = 2) && !b (i - 1) c) ||
    (decide (q = 3) && decide (c = 0)) || (decide (q = 4) && decide (c + 1 < M)) ||
    (decide (q = 5) && !decide (c + 1 < M)) || (decide (q = 6) && decide (i < m))

private def arc (M i c : ℕ) (e : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : ℕ × ℕ :=
  (vtx M (i + e.1.1) (c + e.1.2.1) e.1.2.2, vtx M (i + e.2.1) (c + e.2.2.1) e.2.2.2)

private def tile (M m : ℕ) (b : ℕ → ℕ → Bool) (i c : ℕ) : List (ℕ × ℕ) :=
  table.flatMap fun e => if ok M m b i c e.1 then [arc M i c e.2] else []

private def arcs (M m : ℕ) (b : ℕ → ℕ → Bool) : List (ℕ × ℕ) :=
  (List.range (m + 1)).flatMap fun i => (List.range M).flatMap fun c => tile M m b i c

private def inst (M m : ℕ) (b : ℕ → ℕ → Bool) : FeedbackVertexSetDirectedInstance :=
  (12 * (M * (m + 1)), arcs M m b, m * (M * 4) + M)

-- The truth value of the literal of the column `c`.
private def lit (α : ℕ → Bool) (c : ℕ) : Bool := if c % 2 = 0 then α (c / 2) else !α (c / 2)

/-! ### The digraph is well formed -/

private theorem vtx_decode {M i c k : ℕ} (hc : c < M) (hk : k < 12) :
    vtx M i c k / 12 / M = i ∧ vtx M i c k / 12 % M = c ∧ vtx M i c k % 12 = k := by
  have h : vtx M i c k / 12 = M * i + c := by unfold vtx; omega
  rw [h, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  exact ⟨rfl, rfl, by unfold vtx; omega⟩

private theorem vtx_lt {M m i c k : ℕ} (hi : i ≤ m) (hc : c < M) (hk : k < 12) :
    vtx M i c k < 12 * (M * (m + 1)) := by
  have h : M * i ≤ M * m := Nat.mul_le_mul_left _ hi
  unfold vtx
  rw [Nat.mul_succ]
  omega

private theorem exists_vtx {M m v : ℕ} (hv : v < 12 * (M * (m + 1))) :
    ∃ i ≤ m, ∃ c < M, ∃ k < 12, v = vtx M i c k := by
  have hM : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; simp at hv)
  refine ⟨v / 12 / M, ?_, v / 12 % M, Nat.mod_lt _ hM, v % 12, Nat.mod_lt _ (by omega), ?_⟩
  · exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (show v / 12 < M * (m + 1) by omega))
  · unfold vtx; rw [Nat.div_add_mod]; omega

private theorem mem_tile {M m i c : ℕ} {b : ℕ → ℕ → Bool} {a : ℕ × ℕ} :
    a ∈ tile M m b i c ↔ ∃ e ∈ table, ok M m b i c e.1 = true ∧ a = arc M i c e.2 := by
  simp only [tile, List.mem_flatMap]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  split <;> simp_all

private theorem mem_arcs {M m : ℕ} {b : ℕ → ℕ → Bool} {a : ℕ × ℕ} :
    a ∈ arcs M m b ↔
      ∃ i ≤ m, ∃ c < M, ∃ e ∈ table, ok M m b i c e.1 = true ∧ a = arc M i c e.2 := by
  simp only [arcs, List.mem_flatMap, List.mem_range, Nat.lt_succ_iff, mem_tile]

-- One end of an arc lies in its tile and the other one in this tile, on its right or above it.
private theorem table_ends : ∀ e ∈ table, e.2.1.2.2 < 12 ∧ e.2.2.2.2 < 12 ∧
    ((e.2.1.1 = 0 ∧ e.2.1.2.1 = 0) ∨ (e.2.2.1 = 0 ∧ e.2.2.2.1 = 0)) := by decide

private theorem table_inside {M m i c : ℕ} {b : ℕ → ℕ → Bool} (hM : M % 2 = 0) (hm : 0 < m)
    (hi : i ≤ m) (hc : c < M) {e : ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)} (he : e ∈ table)
    (h : ok M m b i c e.1 = true) :
    i + e.2.1.1 ≤ m ∧ c + e.2.1.2.1 < M ∧ i + e.2.2.1 ≤ m ∧ c + e.2.2.2.1 < M := by
  unfold ok at h
  fin_cases he <;> dsimp only at h ⊢ <;> split_ifs at h <;> simp at h <;> omega

-- The lower end of an arc lies in its tile.
private theorem min_arc {M i c : ℕ} {e : ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)} (he : e ∈ table) :
    min (arc M i c e.2).1 (arc M i c e.2).2 / 12 = M * i + c := by
  obtain ⟨h₁, h₂, h₃⟩ := table_ends e he
  have h₄ : M * i ≤ M * (i + e.2.1.1) := Nat.mul_le_mul_left _ (by omega)
  have h₅ : M * i ≤ M * (i + e.2.2.1) := Nat.mul_le_mul_left _ (by omega)
  unfold arc vtx
  rcases h₃ with ⟨h₃, h₆⟩ | ⟨h₃, h₆⟩ <;> simp only [h₃, h₆, Nat.add_zero] at * <;> omega

-- An entry of the table is determined by its ends and by whether it belongs to row 0.
private theorem table_pairwise :
    table.Pairwise fun e e' => e.2 ≠ e'.2 ∨ (e.1 < 7 ∧ 7 ≤ e'.1) := by decide

private theorem ok_row {M m i c q : ℕ} {b : ℕ → ℕ → Bool} (h : ok M m b i c q = true) :
    i = 0 ↔ 7 ≤ q := by
  unfold ok at h
  split_ifs at h with hi
  · simp only [decide_eq_true_eq] at h; omega
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; omega

private theorem arc_injective {M i c : ℕ} {e e' : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)}
    (h₁ : e.1.2.2 < 12) (h₂ : e.2.2.2 < 12) (h₃ : e'.1.2.2 < 12) (h₄ : e'.2.2.2 < 12)
    (h₅ : c + e.1.2.1 < M) (h₆ : c + e.2.2.1 < M) (h₇ : c + e'.1.2.1 < M) (h₈ : c + e'.2.2.1 < M)
    (h : arc M i c e = arc M i c e') : e = e' := by
  simp only [arc, Prod.mk.injEq] at h
  obtain ⟨a₁, a₂, a₃⟩ := vtx_decode (i := i + e.1.1) h₅ h₁
  obtain ⟨b₁, b₂, b₃⟩ := vtx_decode (i := i + e.2.1) h₆ h₂
  obtain ⟨c₁, c₂, c₃⟩ := vtx_decode (i := i + e'.1.1) h₇ h₃
  obtain ⟨d₁, d₂, d₃⟩ := vtx_decode (i := i + e'.2.1) h₈ h₄
  rw [h.1] at a₁ a₂ a₃
  rw [h.2] at b₁ b₂ b₃
  exact Prod.ext (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))
    (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))

private theorem arcs_nodup {M m : ℕ} (hM : M % 2 = 0) (hm : 0 < m) (b : ℕ → ℕ → Bool) :
    (arcs M m b).Nodup := by
  have mem {i c : ℕ} {e : ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)} {a : ℕ × ℕ}
      (h : a ∈ if ok M m b i c e.1 then [arc M i c e.2] else []) :
      ok M m b i c e.1 = true ∧ a = arc M i c e.2 := by
    split at h <;> simp_all
  have home {i c : ℕ} {a : ℕ × ℕ} (h : a ∈ tile M m b i c) : min a.1 a.2 / 12 = M * i + c := by
    obtain ⟨e, he, -, rfl⟩ := mem_tile.mp h
    exact min_arc he
  refine List.nodup_flatMap.mpr ⟨fun i hi => List.nodup_flatMap.mpr ⟨fun c hc =>
    List.nodup_flatMap.mpr ⟨fun e _ => by split <;> simp, ?_⟩, ?_⟩, ?_⟩
  · rw [List.mem_range] at hi hc
    refine table_pairwise.imp_of_mem fun {e e'} he he' h a h₁ h₂ => ?_
    obtain ⟨o₁, rfl⟩ := mem h₁
    obtain ⟨o₂, h₃⟩ := mem h₂
    have i₁ := table_inside hM hm (Nat.lt_succ_iff.mp hi) hc he o₁
    have i₂ := table_inside hM hm (Nat.lt_succ_iff.mp hi) hc he' o₂
    have e₁ := table_ends e he
    have e₂ := table_ends e' he'
    have := ok_row o₁
    have := ok_row o₂
    refine h.elim (fun h => h (arc_injective e₁.1 e₁.2.1 e₂.1 e₂.2.1 i₁.2.1 i₁.2.2.2 i₂.2.1
      i₂.2.2.2 h₃)) fun h => ?_
    omega
  · refine List.pairwise_lt_range.imp fun {c c'} h a h₁ h₂ => ?_
    have := (home h₁).symm.trans (home h₂)
    omega
  · refine List.pairwise_lt_range.imp fun {i i'} h a h₁ h₂ => ?_
    obtain ⟨c, hc, h₁⟩ := List.mem_flatMap.mp h₁
    obtain ⟨c', -, h₂⟩ := List.mem_flatMap.mp h₂
    have h₃ := (home h₁).symm.trans (home h₂)
    have h₄ : M * i + M ≤ M * i' := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
    rw [List.mem_range] at hc
    omega

-- The source (`s = true`) or the target of an arc.
private def side {α : Type} (s : Bool) (a : α × α) : α := if s then a.1 else a.2

private theorem side_arc (M i c : ℕ) (e : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) (s : Bool) :
    side s (arc M i c e) = vtx M (i + (side s e).1) (c + (side s e).2.1) (side s e).2.2 := by
  cases s <;> rfl

-- At most three entries of the table have a given cell as their source (target), in a row that is
-- or is not row 0 (`z`) or row 1 (`o`).
private theorem table_degree : ∀ (s z o : Bool) (k : Fin 12), (table.filter fun e =>
    decide ((side s e.2).2.2 = k.1 ∧ ((side s e.2).1 = 0 ∧ (7 ≤ e.1 ↔ z = true) ∨
      (side s e.2).1 = 1 ∧ (7 ≤ e.1 ↔ o = true)))).length ≤ 3 := by
  decide +kernel

private theorem degree_le {M m : ℕ} (hM : M % 2 = 0) (hm : 0 < m) (b : ℕ → ℕ → Bool) (s : Bool)
    {v : ℕ} (hv : v < 12 * (M * (m + 1))) :
    ((arcs M m b).filter fun a => side s a = v).length ≤ 3 := by
  obtain ⟨i₀, -, c₀, hc₀, k₀, hk₀, rfl⟩ := exists_vtx hv
  refine le_trans (List.Subperm.length_le (List.subperm_of_subset
    ((arcs_nodup hM hm b).filter _) (l₂ := (table.filter fun e => decide ((side s e.2).2.2 = k₀ ∧
      ((side s e.2).1 = 0 ∧ (7 ≤ e.1 ↔ decide (i₀ = 0) = true) ∨
      (side s e.2).1 = 1 ∧ (7 ≤ e.1 ↔ decide (i₀ = 1) = true)))).map fun e =>
        arc M (i₀ - (side s e.2).1) (c₀ - (side s e.2).2.1) e.2) fun a ha => ?_)) ?_
  · obtain ⟨ha, h₀⟩ := List.mem_filter.mp ha
    obtain ⟨i, hi, c, hc, e, he, h, rfl⟩ := mem_arcs.mp ha
    have hin := table_inside hM hm hi hc he h
    have hr := ok_row h
    have hk : (side s e.2).2.2 < 12 ∧ c + (side s e.2).2.1 < M ∧ (side s e.2).1 ≤ 1 := by
      have h₁ := table_ends e he
      have h₂ : ∀ e ∈ table, e.2.1.1 ≤ 1 ∧ e.2.2.1 ≤ 1 := by decide
      have h₃ := h₂ e he
      cases s <;> simp only [side, Bool.false_eq_true, ↓reduceIte] <;> omega
    rw [decide_eq_true_eq, side_arc] at h₀
    obtain ⟨a₁, a₂, a₃⟩ := vtx_decode (i := i₀) hc₀ hk₀
    obtain ⟨b₁, b₂, b₃⟩ := vtx_decode (i := i + (side s e.2).1) hk.2.1 hk.1
    rw [h₀] at b₁ b₂ b₃
    refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, by congr 1 <;> omega⟩
    simp only [decide_eq_true_eq]
    omega
  · rw [List.length_map]
    exact table_degree s (decide (i₀ = 0)) (decide (i₀ = 1)) ⟨k₀, hk₀⟩

-- The drawing puts the vertex `(i, c, k)` at the point `(4 * c + k % 4, 3 * i + k / 4)`.
private def coord (M v : ℕ) : ℤ × ℤ :=
  (4 * (v / 12 % M : ℕ) + (v % 12 % 4 : ℕ), 3 * (v / 12 / M : ℕ) + (v % 12 / 4 : ℕ))

private theorem coord_vtx {M i c k : ℕ} (hc : c < M) (hk : k < 12) :
    coord M (vtx M i c k) = (4 * (c : ℤ) + (k % 4 : ℕ), 3 * (i : ℤ) + (k / 4 : ℕ)) := by
  obtain ⟨h₁, h₂, h₃⟩ := vtx_decode (i := i) hc hk
  rw [coord, h₁, h₂, h₃]

private theorem coord_injective (M : ℕ) : Function.Injective (coord M) := by
  intro u v h
  simp only [coord, Prod.mk.injEq] at h
  have h₁ : u / 12 % M = v / 12 % M := by omega
  have h₂ : u / 12 / M = v / 12 / M := by omega
  have h₃ := Nat.div_add_mod (u / 12) M
  rw [h₁, h₂, Nat.div_add_mod] at h₃
  omega

private theorem near_arc {M m : ℕ} {b : ℕ → ℕ → Bool} (hM : M % 2 = 0) (hm : 0 < m) {a : ℕ × ℕ}
    (ha : a ∈ arcs M m b) :
    Near (coord M a.1) (coord M a.2) ∨ Near (coord M a.2) (coord M a.1) := by
  obtain ⟨i, hi, c, hc, e, he, h, rfl⟩ := mem_arcs.mp ha
  have hin := table_inside hM hm hi hc he h
  have h₁ := table_ends e he
  simp only [arc, coord_vtx hin.2.1 h₁.1, coord_vtx hin.2.2.2 h₁.2.1, Near]
  clear ha h hin h₁
  fin_cases he <;> dsimp only <;> omega

private theorem inst_wellFormed {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (b : ℕ → ℕ → Bool) :
    WellFormed (inst (2 * n) m b) := by
  have hM : 2 * n % 2 = 0 := Nat.mul_mod_right 2 n
  have h₀ : (inst (2 * n) m b).2.1 = arcs (2 * n) m b := rfl
  refine ⟨⟨arcs_nodup hM hm b, fun a ha => ?_⟩, ?_, fun v hv => ⟨?_, ?_⟩, ?_, ?_⟩
  · have h : a.1 ≠ a.2 := fun h => by
      rcases near_arc hM hm ha with h' | h' <;> rw [h] at h' <;> unfold Near at h' <;> omega
    obtain ⟨i, hi, c, hc, e, he, ho, rfl⟩ := mem_arcs.mp ha
    have hin := table_inside hM hm hi hc he ho
    have h₁ := table_ends e he
    exact ⟨vtx_lt hin.1 hin.2.1 h₁.1, vtx_lt hin.2.2.1 hin.2.2.2 h₁.2.1, h⟩
  · refine isPlanar_of_near (f := fun v => coord (2 * n) v)
      ((coord_injective _).comp Fin.val_injective) fun u v huv => ?_
    rcases huv.2 with h | h
    · exact near_arc hM hm h
    · exact (near_arc hM hm h).symm
  · exact degree_le hM hm b false hv
  · exact degree_le hM hm b true hv
  · change 0 < m * (2 * n * 4) + 2 * n
    omega
  · change m * (2 * n * 4) + 2 * n ≤ 12 * (2 * n * (m + 1))
    nlinarith

/-! ### The packing of directed cycles -/

-- The digraph has disjoint directed cycles indexed by the triples `(i, c, g)` below: four in each
-- tile of the rows `i` from 1 to `m`, and one for each column in row 0.
private def owners (M m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.Icc 1 m ×ˢ Finset.range M ×ˢ Finset.range 4 ∪ {0} ×ˢ Finset.range M ×ˢ {0}

private theorem mem_owners {M m i c g : ℕ} : (i, c, g) ∈ owners M m ↔
    (1 ≤ i ∧ i ≤ m) ∧ c < M ∧ g < 4 ∨ i = 0 ∧ c < M ∧ g = 0 := by
  simp only [owners, Finset.mem_union, Finset.mem_product, Finset.mem_Icc, Finset.mem_range,
    Finset.mem_singleton]

private theorem card_owners (M m : ℕ) : (owners M m).card = m * (M * 4) + M := by
  rw [owners, Finset.card_union_of_disjoint]
  · simp
  · refine Finset.disjoint_left.mpr ?_
    rintro ⟨i, c, g⟩ h₁ h₂
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton] at h₁ h₂
    omega

/-! ### From an assignment to a feedback vertex set -/

-- The chosen cells of a tile in a row `i ≥ 1`: `t` is the truth value of the literal of the column
-- `c`, and `l` and `e` say that `c < σ i` and `c = σ i`, where the literal of the column `σ i`
-- satisfies the clause.
private def cell (t l e : Bool) (k : ℕ) : Bool :=
  [false, !e, t, !t, false, e, !t && l, !t && !l, l || e, !(l || e), t && l, t && !l].getD k false

private def chosen (t : ℕ → Bool) (σ : ℕ → ℕ) (i c k : ℕ) : Bool :=
  if i = 0 then (if c % 2 = 0 then decide (k = 11) && t c
    else (decide (k = 9) && !t c) || ((decide (k = 8) || decide (k = 10)) && t c))
  else cell (t c) (c < σ i) (c = σ i) k

-- A rank that increases along the arcs between vertices that are not chosen. The cells 3 and 8 are
-- ranked with the tile below and the tile on the left.
private def cellRank (t l : Bool) (k : ℕ) : ℕ :=
  (if t then
      if l then [0, 0, 0, 0, 0, 2, 1, 2, 0, 3, 0, 3] else [0, 0, 0, 2, 0, 3, 2, 3, 0, 0, 1, 0]
    else if l then [0, 0, 2, 0, 0, 0, 0, 1, 0, 1, 3, 2]
    else [0, 0, 0, 0, 0, 4, 3, 0, 2, 0, 2, 1]).getD k 0

private def rank (t : ℕ → Bool) (σ : ℕ → ℕ) (i c k : ℕ) : ℕ :=
  let i' := if k = 3 then i - 1 else i
  let c' := if k = 8 then c - 1 else c
  cellRank (t c') (c' < σ i') k

-- The same for the ends of the arcs of a tile, by their entries in the table.
private def endChosen (t l e : Bool) (d : ℕ × ℕ × ℕ) : Bool :=
  if d.1 = 1 then !t else if d.2.1 = 1 then l else cell t l e d.2.2

private def ranked (d : ℕ × ℕ × ℕ) : Bool :=
  if d.1 = 1 then d.2 = (0, 3) else if d.2.1 = 1 then d.2.2 = 8 else d.2.2 ≠ 3 && d.2.2 ≠ 8

private theorem table_rank : ∀ t l e : Bool, (e = true → t = true ∧ l = false) →
    ∀ a ∈ table, a.1 < 7 → (a.1 = 2 → e = false) → (a.1 = 3 → l = true ∨ e = true) →
    (a.1 = 5 → l = false) →
    (endChosen t l e a.2.1 || (endChosen t l e a.2.2 || (ranked a.2.1 && (ranked a.2.2 &&
      decide (cellRank t l a.2.1.2.2 < cellRank t l a.2.2.2.2))))) = true := by
  decide +kernel

private theorem table_shape : ∀ a ∈ table, ∀ d ∈ [a.2.1, a.2.2],
    d = (1, 0, 3) ∨ d = (0, 1, 8) ∨ (d.1 = 0 ∧ d.2.1 = 0) := by decide

private theorem chosen_end {t : ℕ → Bool} {σ : ℕ → ℕ} {i c : ℕ} (hi : 0 < i) {d : ℕ × ℕ × ℕ}
    (hd : d = (1, 0, 3) ∨ d = (0, 1, 8) ∨ (d.1 = 0 ∧ d.2.1 = 0)) :
    chosen t σ (i + d.1) (c + d.2.1) d.2.2 = endChosen (t c) (c < σ i) (c = σ i) d := by
  rcases hd with rfl | rfl | ⟨h₁, h₂⟩
  · simp [chosen, endChosen, cell]
  · have h : c + 1 < σ i ∨ c + 1 = σ i ↔ c < σ i := by omega
    simp [chosen, endChosen, cell, hi.ne', ← h]
  · simp [chosen, endChosen, h₁, h₂, hi.ne']

private theorem rank_end {t : ℕ → Bool} {σ : ℕ → ℕ} {i c : ℕ} {d : ℕ × ℕ × ℕ}
    (hd : d = (1, 0, 3) ∨ d = (0, 1, 8) ∨ (d.1 = 0 ∧ d.2.1 = 0)) (hr : ranked d = true) :
    rank t σ (i + d.1) (c + d.2.1) d.2.2 = cellRank (t c) (c < σ i) d.2.2 := by
  rcases hd with rfl | rfl | ⟨h₁, h₂⟩
  · simp [rank]
  · simp [rank]
  · simp only [ranked, h₁, h₂, zero_ne_one, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hr
    simp [rank, h₁, h₂, hr.1, hr.2]

private theorem arc_chosen_or_rank {n m : ℕ} (hm : 0 < m) {b : ℕ → ℕ → Bool} {α : ℕ → Bool}
    {σ : ℕ → ℕ} (h₁ : ∀ i < m, σ (i + 1) < 2 * n) (h₂ : ∀ i < m, b i (σ (i + 1)) = true)
    (h₃ : ∀ i < m, lit α (σ (i + 1)) = true) {a : ℕ × ℕ} (ha : a ∈ arcs (2 * n) m b) :
    ∃ i ≤ m, ∃ c < 2 * n, ∃ k < 12, ∃ i' ≤ m, ∃ c' < 2 * n, ∃ k' < 12,
      a = (vtx (2 * n) i c k, vtx (2 * n) i' c' k') ∧
      (chosen (lit α) σ i c k = true ∨ chosen (lit α) σ i' c' k' = true ∨
        rank (lit α) σ i c k < rank (lit α) σ i' c' k') := by
  obtain ⟨i, hi, c, hc, e, he, h, rfl⟩ := mem_arcs.mp ha
  have hin := table_inside (Nat.mul_mod_right 2 n) hm hi hc he h
  have h₀ := table_ends e he
  refine ⟨_, hin.1, _, hin.2.1, _, h₀.1, _, hin.2.2.1, _, hin.2.2.2, _, h₀.2.1, rfl, ?_⟩
  clear ha hin h₀
  rcases Nat.eq_zero_or_pos i with rfl | h₄
  · -- The literals of two neighbouring columns of a variable are complementary.
    have hl : c % 2 = 0 → lit α (c + 1) = !lit α c := fun h => by
      simp [lit, h, show (c + 1) % 2 = 1 by omega, show (c + 1) / 2 = c / 2 by omega]
    unfold ok at h
    fin_cases he <;>
      first
      | exact absurd h (by simp; omega)
      | (simp at h
         simp only [chosen, h, hl]
         cases lit α c <;> simp [cell] <;> omega)
  · have h₅ := h₂ (i - 1) (by omega)
    have h₆ := h₃ (i - 1) (by omega)
    have h₇ := h₁ (i - 1) (by omega)
    rw [Nat.sub_add_cancel h₄] at h₅ h₆ h₇
    have h₈ : e.1 = 2 → b (i - 1) c = false := fun h' => by simpa [ok, h', h₄.ne'] using h
    have h₉ : e.1 = 5 → 2 * n ≤ c + 1 := fun h' => by simpa [ok, h', h₄.ne'] using h
    have h₁₀ : e.1 = 3 → c = 0 := fun h' => by simpa [ok, h', h₄.ne'] using h
    have h₈ := table_rank (lit α c) (c < σ i) (c = σ i)
      (fun h => by obtain rfl := of_decide_eq_true h; simp [h₆]) e he
      (by have := ok_row h; omega)
      (fun h' => decide_eq_false (by rintro rfl; exact absurd (h₅.symm.trans (h₈ h')) (by simp)))
      (fun h' => by have := h₁₀ h'; simp only [decide_eq_true_eq]; omega)
      (fun h' => decide_eq_false (by have := h₉ h'; omega))
    have s₁ := table_shape e he _ (List.mem_cons_self ..)
    have s₂ := table_shape e he _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h₈
    rw [chosen_end h₄ s₁, chosen_end h₄ s₂]
    refine h₈.imp id (Or.imp id fun h => ?_)
    rw [rank_end s₁ h.1, rank_end s₂ h.2.1]
    exact h.2.2

-- The chosen vertices, one in each cycle of the packing.
private def pickCell (t l e : Bool) (g : ℕ) : ℕ :=
  (([[6, 7, 10, 11], [2, 3], [1, 5], [8, 9]].getD g []).find? (cell t l e)).getD 0

private theorem exists_pickCell : ∀ t l e : Bool, (e = true → l = false) → ∀ k < 12,
    cell t l e k = true → ∃ g < 4, pickCell t l e g = k := by decide

private def pick (M : ℕ) (t : ℕ → Bool) (σ : ℕ → ℕ) : ℕ × ℕ × ℕ → ℕ
  | (0, c, _) => if c % 2 = 0 then (if t c then vtx M 0 c 11 else vtx M 0 (c + 1) 8)
      else vtx M 0 c (if t c then 10 else 9)
  | (i + 1, c, g) => vtx M (i + 1) c (pickCell (t c) (c < σ (i + 1)) (c = σ (i + 1)) g)

private theorem exists_pick {M m : ℕ} {t : ℕ → Bool} {σ : ℕ → ℕ}
    (ht : ∀ c, c % 2 = 0 → t (c + 1) = !t c) {i c k : ℕ} (hi : i ≤ m) (hc : c < M) (hk : k < 12)
    (h : chosen t σ i c k = true) : ∃ x ∈ owners M m, pick M t σ x = vtx M i c k := by
  unfold chosen at h
  rcases Nat.eq_zero_or_pos i with rfl | h₀
  · rw [ite_eq_left rfl] at h
    split_ifs at h with h₁
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨(0, c, 0), mem_owners.mpr (by omega), by simp [pick, h₁, h]⟩
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      rcases h with ⟨rfl, h⟩ | ⟨rfl | rfl, h⟩
      · exact ⟨(0, c, 0), mem_owners.mpr (by omega), by simp [pick, h₁, h]⟩
      · obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
        have h₂ : c % 2 = 0 := by omega
        have h₃ : t c = false := by simpa [ht c h₂] using h
        exact ⟨(0, c, 0), mem_owners.mpr (by omega), by simp [pick, h₂, h₃]⟩
      · exact ⟨(0, c, 0), mem_owners.mpr (by omega), by simp [pick, h₁, h]⟩
  · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [ite_eq_right h₀.ne'] at h
    obtain ⟨g, hg, h⟩ := exists_pickCell _ _ _ (by simp; omega) k hk h
    exact ⟨(i + 1, c, g), mem_owners.mpr (by omega), by rw [pick, h]⟩

private theorem feasible_of_assignment {n m : ℕ} (hm : 0 < m) {b : ℕ → ℕ → Bool} {α : ℕ → Bool}
    (h : ∀ i < m, ∃ c < 2 * n, b i c = true ∧ lit α c = true) :
    FeedbackVertexSetDirectedFeasible (inst (2 * n) m b) := by
  classical
  choose! τ hτ using h
  let σ (i : ℕ) : ℕ := τ (i - 1)
  have ht (c : ℕ) (hc : c % 2 = 0) : lit α (c + 1) = !lit α c := by
    simp [lit, hc, show (c + 1) % 2 = 1 by omega, show (c + 1) / 2 = c / 2 by omega]
  let S : Finset ℕ := (owners (2 * n) m).image (pick (2 * n) (lit α) σ)
  refine ⟨Finset.univ.filter fun v => v.1 ∈ S, ?_, fun l f hf => ?_⟩
  · refine (Finset.card_le_card_of_injOn Fin.val (fun v hv => (Finset.mem_filter.mp hv).2)
      Fin.val_injective.injOn).trans (Finset.card_image_le.trans (card_owners _ _).le)
  · by_contra! h₀
    have h₁ (j) : (f j).1 ∉ S := fun h => h₀ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    let r (v : ℕ) : ℕ := rank (lit α) σ (v / 12 / (2 * n)) (v / 12 % (2 * n)) (v % 12)
    have h₂ : StrictMono fun j => r (f j).1 := Fin.strictMono_iff_lt_succ.mpr fun j => by
      obtain ⟨i, hi, c, hc, k, hk, i', hi', c', hc', k', hk', he, h⟩ := arc_chosen_or_rank hm
        (σ := σ) (fun i hi => (hτ i hi).1) (fun i hi => (hτ i hi).2.1) (fun i hi => (hτ i hi).2.2)
        (hf.2 j)
      simp only [Prod.mk.injEq] at he
      obtain ⟨a₁, a₂, a₃⟩ := vtx_decode (i := i) hc hk
      obtain ⟨b₁, b₂, b₃⟩ := vtx_decode (i := i') hc' hk'
      simp only [r, he.1, he.2, a₁, a₂, a₃, b₁, b₂, b₃]
      rcases h with h | h | h
      · obtain ⟨x, hx, hx'⟩ := exists_pick ht hi hc hk h
        exact absurd (Finset.mem_image.mpr ⟨x, hx, hx'.trans he.1.symm⟩) (h₁ _)
      · obtain ⟨x, hx, hx'⟩ := exists_pick ht hi' hc' hk' h
        exact absurd (Finset.mem_image.mpr ⟨x, hx, hx'.trans he.2.symm⟩) (h₁ _)
      · exact h
    have h₃ := h₂ (Fin.last_pos : (0 : Fin (l + 2)) < Fin.last (l + 1))
    simp only [hf.1, lt_irrefl] at h₃

/-! ### From a feedback vertex set to an assignment -/

-- A set that meets each class of `J` and has at most as many vertices as `J` has classes meets each
-- of them once.
private theorem tight {β : Type} {S : Finset ℕ} {J : Finset β} {own : ℕ → β}
    (hS : S.card ≤ J.card) (hit : ∀ x ∈ J, ∃ v ∈ S, own v = x) :
    (∀ v ∈ S, own v ∈ J) ∧ ∀ u ∈ S, ∀ v ∈ S, own u = own v → u = v := by
  classical
  have h₁ : (S.image own).card ≤ S.card := Finset.card_image_le
  have h₂ : J = S.image own := Finset.eq_of_subset_of_card_le
    (fun x hx => Finset.mem_image.mpr (hit x hx)) (h₁.trans hS)
  exact ⟨fun v hv => h₂ ▸ Finset.mem_image_of_mem own hv, fun u hu v hv h =>
    Finset.card_image_iff.mp (le_antisymm h₁ (by rwa [← h₂])) hu hv h⟩

-- A feedback vertex set meets the closed walks of length 2, 3 and 4.
private theorem hits {i : FeedbackVertexSetDirectedInstance} (hi : SimpleArcs i)
    {S : Finset (Fin i.1)} (hS : ∀ (m : ℕ) (f : Fin (m + 2) → Fin i.1),
      SimpleGraph.IsDirectedCycle (Arc i) m f → ∃ j, f j ∈ S) :
    (∀ u v, (u, v) ∈ i.2.1 → (v, u) ∈ i.2.1 → u ∈ S.image Fin.val ∨ v ∈ S.image Fin.val) ∧
    (∀ u v w, (u, v) ∈ i.2.1 → (v, w) ∈ i.2.1 → (w, u) ∈ i.2.1 →
      u ∈ S.image Fin.val ∨ v ∈ S.image Fin.val ∨ w ∈ S.image Fin.val) ∧
    ∀ u v w x, (u, v) ∈ i.2.1 → (v, w) ∈ i.2.1 → (w, x) ∈ i.2.1 → (x, u) ∈ i.2.1 →
      u ∈ S.image Fin.val ∨ v ∈ S.image Fin.val ∨ w ∈ S.image Fin.val ∨ x ∈ S.image Fin.val := by
  have lt {u v : ℕ} (h : (u, v) ∈ i.2.1) : u < i.1 := (hi.2 _ h).1
  refine ⟨fun u v h₁ h₂ => ?_, fun u v w h₁ h₂ h₃ => ?_, fun u v w x h₁ h₂ h₃ h₄ => ?_⟩
  · obtain ⟨j, hj⟩ := hS 1 ![⟨u, lt h₁⟩, ⟨v, lt h₂⟩, ⟨u, lt h₁⟩]
      ⟨rfl, by simp [Fin.forall_fin_succ, Arc, h₁, h₂]⟩
    have := Finset.mem_image_of_mem Fin.val hj
    fin_cases j <;> simp_all
  · obtain ⟨j, hj⟩ := hS 2 ![⟨u, lt h₁⟩, ⟨v, lt h₂⟩, ⟨w, lt h₃⟩, ⟨u, lt h₁⟩]
      ⟨rfl, by simp [Fin.forall_fin_succ, Arc, h₁, h₂, h₃]⟩
    have := Finset.mem_image_of_mem Fin.val hj
    fin_cases j <;> simp_all
  · obtain ⟨j, hj⟩ := hS 3 ![⟨u, lt h₁⟩, ⟨v, lt h₂⟩, ⟨w, lt h₃⟩, ⟨x, lt h₄⟩, ⟨u, lt h₁⟩]
      ⟨rfl, by simp [Fin.forall_fin_succ, Arc, h₁, h₂, h₃, h₄]⟩
    have := Finset.mem_image_of_mem Fin.val hj
    fin_cases j <;> simp_all

-- The cycle of the packing with the vertex `(i, c, k)`; its last component is 4 if there is none.
private def owner (i c k : ℕ) : ℕ × ℕ × ℕ :=
  if i = 0 then (0, if k = 8 then c - 1 else c,
    if (k = 11 ∧ c % 2 = 0) ∨ ((k = 8 ∨ k = 9 ∨ k = 10) ∧ c % 2 = 1) then 0 else 4)
  else (i, c, if k = 6 ∨ k = 7 ∨ k = 10 ∨ k = 11 then 0 else if k = 2 ∨ k = 3 then 1
    else if k = 1 ∨ k = 5 then 2 else if k = 8 ∨ k = 9 then 3 else 4)

-- The constraints on the set `s` of chosen vertices from the directed cycles of a tile.
private def TileHit (M m : ℕ) (b : ℕ → ℕ → Bool) (s : ℕ → Prop) (i c : ℕ) : Prop :=
  (s (vtx M i c 6) ∨ s (vtx M i c 7) ∨ s (vtx M i c 11) ∨ s (vtx M i c 10)) ∧
  (s (vtx M i c 6) ∨ s (vtx M i c 7) ∨ s (vtx M i c 2)) ∧
  (s (vtx M i c 6) ∨ s (vtx M i c 5) ∨ s (vtx M i c 9) ∨ s (vtx M i c 10)) ∧
  (s (vtx M i c 2) ∨ s (vtx M i c 3)) ∧ (s (vtx M i c 1) ∨ s (vtx M i c 5)) ∧
  (s (vtx M i c 8) ∨ s (vtx M i c 9)) ∧
  (if b (i - 1) c then s (vtx M i c 1) ∨ s (vtx M i c 2)
    else s (vtx M i c 1) ∨ s (vtx M i c 0)) ∧
  (c = 0 → s (vtx M i c 8) ∨ s (vtx M i c 4)) ∧
  (if c + 1 < M then s (vtx M i c 7) ∨ s (vtx M i c 11) ∨ s (vtx M i (c + 1) 8)
    else s (vtx M i c 7) ∨ s (vtx M i c 11)) ∧
  (i < m → s (vtx M i c 11) ∨ s (vtx M i c 10) ∨ s (vtx M (i + 1) c 3))

private theorem tile_hit {M m : ℕ} {b : ℕ → ℕ → Bool} {s : ℕ → Prop}
    (h₂ : ∀ u v, (u, v) ∈ arcs M m b → (v, u) ∈ arcs M m b → s u ∨ s v)
    (h₃ : ∀ u v w, (u, v) ∈ arcs M m b → (v, w) ∈ arcs M m b → (w, u) ∈ arcs M m b →
      s u ∨ s v ∨ s w)
    (h₄ : ∀ u v w x, (u, v) ∈ arcs M m b → (v, w) ∈ arcs M m b → (w, x) ∈ arcs M m b →
      (x, u) ∈ arcs M m b → s u ∨ s v ∨ s w ∨ s x)
    {i c : ℕ} (h₀ : 0 < i) (hi : i ≤ m) (hc : c < M) : TileHit M m b s i c := by
  have A (e : ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) (he : e ∈ table) (ho : ok M m b i c e.1 = true) :
      arc M i c e.2 ∈ arcs M m b := mem_arcs.mpr ⟨i, hi, c, hc, e, he, ho, rfl⟩
  have o₀ : ok M m b i c 0 = true := by simp [ok, h₀.ne']
  refine ⟨h₄ _ _ _ _ (A (0, (0, 0, 6), (0, 0, 7)) (by decide) o₀)
      (A (0, (0, 0, 7), (0, 0, 11)) (by decide) o₀) (A (0, (0, 0, 11), (0, 0, 10)) (by decide) o₀)
      (A (0, (0, 0, 10), (0, 0, 6)) (by decide) o₀),
    h₃ _ _ _ (A (0, (0, 0, 6), (0, 0, 7)) (by decide) o₀)
      (A (0, (0, 0, 7), (0, 0, 2)) (by decide) o₀) (A (0, (0, 0, 2), (0, 0, 6)) (by decide) o₀),
    h₄ _ _ _ _ (A (0, (0, 0, 6), (0, 0, 5)) (by decide) o₀)
      (A (0, (0, 0, 5), (0, 0, 9)) (by decide) o₀) (A (0, (0, 0, 9), (0, 0, 10)) (by decide) o₀)
      (A (0, (0, 0, 10), (0, 0, 6)) (by decide) o₀),
    h₂ _ _ (A (0, (0, 0, 2), (0, 0, 3)) (by decide) o₀)
      (A (0, (0, 0, 3), (0, 0, 2)) (by decide) o₀),
    h₂ _ _ (A (0, (0, 0, 1), (0, 0, 5)) (by decide) o₀)
      (A (0, (0, 0, 5), (0, 0, 1)) (by decide) o₀),
    h₂ _ _ (A (0, (0, 0, 8), (0, 0, 9)) (by decide) o₀)
      (A (0, (0, 0, 9), (0, 0, 8)) (by decide) o₀), ?_, fun h => ?_, ?_, fun h => ?_⟩
  · split_ifs with h
    · have o₁ : ok M m b i c 1 = true := by simp [ok, h₀.ne', h]
      exact h₂ _ _ (A (1, (0, 0, 1), (0, 0, 2)) (by decide) o₁)
        (A (1, (0, 0, 2), (0, 0, 1)) (by decide) o₁)
    · have o₂ : ok M m b i c 2 = true := by simp [ok, h₀.ne', h]
      exact h₂ _ _ (A (2, (0, 0, 1), (0, 0, 0)) (by decide) o₂)
        (A (2, (0, 0, 0), (0, 0, 1)) (by decide) o₂)
  · have o₃ : ok M m b i c 3 = true := by simp [ok, h₀.ne', h]
    exact h₂ _ _ (A (3, (0, 0, 8), (0, 0, 4)) (by decide) o₃)
      (A (3, (0, 0, 4), (0, 0, 8)) (by decide) o₃)
  · split_ifs with h
    · have o₄ : ok M m b i c 4 = true := by simp [ok, h₀.ne', h]
      exact h₃ _ _ _ (A (0, (0, 0, 7), (0, 0, 11)) (by decide) o₀)
        (A (4, (0, 0, 11), (0, 1, 8)) (by decide) o₄) (A (4, (0, 1, 8), (0, 0, 7)) (by decide) o₄)
    · have o₅ : ok M m b i c 5 = true := by simp [ok, h₀.ne', Nat.not_lt.mp h]
      exact h₂ _ _ (A (0, (0, 0, 7), (0, 0, 11)) (by decide) o₀)
        (A (5, (0, 0, 11), (0, 0, 7)) (by decide) o₅)
  · have o₆ : ok M m b i c 6 = true := by simp [ok, h₀.ne', h]
    exact h₃ _ _ _ (A (0, (0, 0, 11), (0, 0, 10)) (by decide) o₀)
      (A (6, (0, 0, 10), (1, 0, 3)) (by decide) o₆) (A (6, (1, 0, 3), (0, 0, 11)) (by decide) o₆)

-- The constraints from the directed cycles of row 0.
private def RowHit (M : ℕ) (s : ℕ → Prop) (c : ℕ) : Prop :=
  (c % 2 = 0 → (s (vtx M 0 c 11) ∨ s (vtx M 1 c 3)) ∧
    (s (vtx M 0 c 11) ∨ s (vtx M 0 (c + 1) 8))) ∧
  (c % 2 = 1 → (s (vtx M 0 c 8) ∨ s (vtx M 0 c 9)) ∧ (s (vtx M 0 c 9) ∨ s (vtx M 0 c 10)) ∧
    (s (vtx M 0 c 10) ∨ s (vtx M 1 c 3)))

private theorem row_hit {M m : ℕ} {b : ℕ → ℕ → Bool} {s : ℕ → Prop}
    (h₂ : ∀ u v, (u, v) ∈ arcs M m b → (v, u) ∈ arcs M m b → s u ∨ s v) {c : ℕ} (hc : c < M) :
    RowHit M s c := by
  have A (e : ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) (he : e ∈ table) (ho : ok M m b 0 c e.1 = true) :
      arc M 0 c e.2 ∈ arcs M m b := mem_arcs.mpr ⟨0, m.zero_le, c, hc, e, he, ho, rfl⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have o₇ : ok M m b 0 c 7 = true := by simp [ok, h]
    exact ⟨h₂ _ _ (A (7, (0, 0, 11), (1, 0, 3)) (by decide) o₇)
      (A (7, (1, 0, 3), (0, 0, 11)) (by decide) o₇),
      h₂ _ _ (A (7, (0, 0, 11), (0, 1, 8)) (by decide) o₇)
      (A (7, (0, 1, 8), (0, 0, 11)) (by decide) o₇)⟩
  · have o₈ : ok M m b 0 c 8 = true := by simp [ok, h]
    exact ⟨h₂ _ _ (A (8, (0, 0, 8), (0, 0, 9)) (by decide) o₈)
      (A (8, (0, 0, 9), (0, 0, 8)) (by decide) o₈),
      h₂ _ _ (A (8, (0, 0, 9), (0, 0, 10)) (by decide) o₈)
      (A (8, (0, 0, 10), (0, 0, 9)) (by decide) o₈),
      h₂ _ _ (A (8, (0, 0, 10), (1, 0, 3)) (by decide) o₈)
      (A (8, (1, 0, 3), (0, 0, 10)) (by decide) o₈)⟩

-- A tile has at most one chosen vertex in each cycle of the packing, and none in the cells 0 and 4.
private def TileOnce (M : ℕ) (s : ℕ → Prop) (i c : ℕ) : Prop :=
  ¬(s (vtx M i c 6) ∧ s (vtx M i c 7)) ∧ ¬(s (vtx M i c 6) ∧ s (vtx M i c 10)) ∧
  ¬(s (vtx M i c 6) ∧ s (vtx M i c 11)) ∧ ¬(s (vtx M i c 7) ∧ s (vtx M i c 10)) ∧
  ¬(s (vtx M i c 7) ∧ s (vtx M i c 11)) ∧ ¬(s (vtx M i c 10) ∧ s (vtx M i c 11)) ∧
  ¬(s (vtx M i c 2) ∧ s (vtx M i c 3)) ∧ ¬(s (vtx M i c 1) ∧ s (vtx M i c 5)) ∧
  ¬(s (vtx M i c 8) ∧ s (vtx M i c 9)) ∧ ¬s (vtx M i c 0) ∧ ¬s (vtx M i c 4)

private theorem once {M m : ℕ} {b : ℕ → ℕ → Bool} {S : Finset ℕ} (hM : M % 2 = 0)
    (hS : S.card ≤ (owners M m).card)
    (T : ∀ {i c}, 0 < i → i ≤ m → c < M → TileHit M m b (· ∈ S) i c)
    (R : ∀ {c}, c < M → RowHit M (· ∈ S) c) :
    (∀ {i c}, 0 < i → c < M → TileOnce M (· ∈ S) i c) ∧
      ∀ {c}, c % 2 = 0 → c < M → ¬(vtx M 0 c 11 ∈ S ∧ vtx M 0 (c + 1) 8 ∈ S) ∧
        ¬(vtx M 0 (c + 1) 9 ∈ S ∧ vtx M 0 (c + 1) 10 ∈ S) := by
  let own (v : ℕ) : ℕ × ℕ × ℕ := owner (v / 12 / M) (v / 12 % M) (v % 12)
  have own_vtx {i c k : ℕ} (hc : c < M) (hk : k < 12) : own (vtx M i c k) = owner i c k := by
    obtain ⟨a₁, a₂, a₃⟩ := vtx_decode (i := i) hc hk
    simp only [own, a₁, a₂, a₃]
  obtain ⟨t₁, t₂⟩ := tight (own := own) hS (by
    rintro ⟨i, c, g⟩ hx
    have key {k c' : ℕ} (hc : c' < M) (hk : k < 12) (h : owner i c' k = (i, c, g))
        (hv : vtx M i c' k ∈ S) : ∃ v ∈ S, own v = (i, c, g) := ⟨_, hv, (own_vtx hc hk).trans h⟩
    rcases mem_owners.mp hx with ⟨⟨h₀, hi⟩, hc, hg⟩ | ⟨rfl, hc, rfl⟩
    · obtain ⟨a₁, -, -, a₂, a₃, a₄, -⟩ := T h₀ hi hc
      interval_cases g
      · rcases a₁ with h | h | h | h <;>
          exact key hc (by omega) (by simp [owner, Nat.ne_of_gt h₀]) h
      · rcases a₂ with h | h <;> exact key hc (by omega) (by simp [owner, Nat.ne_of_gt h₀]) h
      · rcases a₃ with h | h <;> exact key hc (by omega) (by simp [owner, Nat.ne_of_gt h₀]) h
      · rcases a₄ with h | h <;> exact key hc (by omega) (by simp [owner, Nat.ne_of_gt h₀]) h
    · rcases Nat.mod_two_eq_zero_or_one c with h₀ | h₀
      · rcases ((R hc).1 h₀).2 with h | h
        · exact key hc (by omega) (by simp [owner, h₀]) h
        · exact key (c' := c + 1) (by omega) (by omega) (by simp [owner]; omega) h
      · rcases ((R hc).2 h₀).2.1 with h | h <;>
          exact key hc (by omega) (by simp [owner, h₀]) h)
  clear T R hS
  have key {i c c' k k' : ℕ} (hc : c < M) (hc' : c' < M) (hk : k < 12) (hk' : k' < 12)
      (hne : k ≠ k') (ho : owner i c k = owner i c' k') :
      ¬(vtx M i c k ∈ S ∧ vtx M i c' k' ∈ S) := fun h => hne (by
    have h := t₂ _ h.1 _ h.2 (by rw [own_vtx hc hk, own_vtx hc' hk', ho])
    rw [← (vtx_decode (i := i) hc hk).2.2, h, (vtx_decode hc' hk').2.2])
  have dead {i c k : ℕ} (hc : c < M) (hk : k < 12) (h₀ : 0 < i) (ho : owner i c k = (i, c, 4)) :
      vtx M i c k ∉ S := fun h => by
    have := t₁ _ h
    rw [own_vtx hc hk, ho, mem_owners] at this
    omega
  refine ⟨fun {i c} h₀ hc => ?_, fun {c} h₀ hc => ⟨key hc (by omega) (by omega) (by omega)
    (by omega) (by simp [owner, h₀]; omega), key (by omega) (by omega) (by omega) (by omega)
    (by omega) (by simp [owner])⟩⟩
  have h₁ := Nat.ne_of_gt h₀
  refine ⟨key hc hc ?_ ?_ ?_ ?_, key hc hc ?_ ?_ ?_ ?_, key hc hc ?_ ?_ ?_ ?_,
    key hc hc ?_ ?_ ?_ ?_, key hc hc ?_ ?_ ?_ ?_, key hc hc ?_ ?_ ?_ ?_, key hc hc ?_ ?_ ?_ ?_,
    key hc hc ?_ ?_ ?_ ?_, key hc hc ?_ ?_ ?_ ?_, dead hc ?_ h₀ ?_, dead hc ?_ h₀ ?_⟩ <;>
    first | omega | simp [owner, h₁]

-- A literal that is true in a row is true in the row below.
private theorem down {M m : ℕ} {b : ℕ → ℕ → Bool} {s : ℕ → Prop} {i c : ℕ} (hi : i < m)
    (h₁ : TileHit M m b s i c) (h₂ : TileOnce M s i c) (h₃ : TileOnce M s (i + 1) c)
    (h : s (vtx M (i + 1) c 2)) : s (vtx M i c 2) := by
  obtain ⟨-, h₁, -, -, -, -, -, -, -, h₄⟩ := h₁
  obtain ⟨-, a₁, a₂, a₃, a₄, -⟩ := h₂
  obtain ⟨-, -, -, -, -, -, a₅, -⟩ := h₃
  rcases h₄ hi with h₄ | h₄ | h₄
  · exact (h₁.resolve_left fun h => a₂ ⟨h, h₄⟩).resolve_left fun h => a₄ ⟨h, h₄⟩
  · exact (h₁.resolve_left fun h => a₁ ⟨h, h₄⟩).resolve_left fun h => a₃ ⟨h, h₄⟩
  · exact absurd ⟨h, h₄⟩ a₅

-- Not both literals of a variable are true.
private theorem not_both {M : ℕ} {s : ℕ → Prop} {c : ℕ} (hc : c % 2 = 0)
    (h₁ : RowHit M s c) (h₂ : RowHit M s (c + 1)) (h₃ : TileOnce M s 1 c)
    (h₄ : TileOnce M s 1 (c + 1)) (h₅ : ¬(s (vtx M 0 c 11) ∧ s (vtx M 0 (c + 1) 8)))
    (h₆ : ¬(s (vtx M 0 (c + 1) 9) ∧ s (vtx M 0 (c + 1) 10))) :
    ¬(s (vtx M 1 c 2) ∧ s (vtx M 1 (c + 1) 2)) := by
  rintro ⟨p₁, p₂⟩
  obtain ⟨a₁, -⟩ := h₁.1 hc
  obtain ⟨a₂, -, a₃⟩ := h₂.2 (by omega)
  obtain ⟨-, -, -, -, -, -, h₃, -⟩ := h₃
  obtain ⟨-, -, -, -, -, -, h₄, -⟩ := h₄
  have h₇ := a₁.resolve_right fun h => h₃ ⟨p₁, h⟩
  have h₈ := a₂.resolve_left fun h => h₅ ⟨h₇, h⟩
  exact h₄ ⟨p₂, a₃.resolve_left fun h => h₆ ⟨h₈, h⟩⟩

-- The cells 7 and 11 are not chosen in a tile where the cell 8 is chosen and the cell 5 is not.
private theorem not_east {M m : ℕ} {b : ℕ → ℕ → Bool} {s : ℕ → Prop} {i c : ℕ}
    (h₁ : TileHit M m b s i c) (h₂ : TileOnce M s i c) (h₃ : s (vtx M i c 8))
    (h₄ : ¬s (vtx M i c 5)) : ¬s (vtx M i c 7) ∧ ¬s (vtx M i c 11) := by
  obtain ⟨-, -, h₁, -⟩ := h₁
  obtain ⟨a₁, -, a₂, a₃, -, a₄, -, -, a₅, -⟩ := h₂
  have h₁ := (h₁.imp_right (·.resolve_left h₄)).imp_right (·.resolve_left fun h => a₅ ⟨h₃, h⟩)
  exact ⟨fun h => h₁.elim (fun h' => a₁ ⟨h', h⟩) fun h' => a₃ ⟨h, h'⟩,
    fun h => h₁.elim (fun h' => a₂ ⟨h', h⟩) fun h' => a₄ ⟨h', h⟩⟩

-- In every row the cell 5 of some tile is chosen.
private theorem exists_port {M m : ℕ} {b : ℕ → ℕ → Bool} {s : ℕ → Prop} {i : ℕ} (hM : 0 < M)
    (h₁ : ∀ c < M, TileHit M m b s i c) (h₂ : ∀ c < M, TileOnce M s i c) :
    ∃ c < M, s (vtx M i c 5) := by
  by_contra! h
  have h₃ (c : ℕ) (hc : c < M) : s (vtx M i c 8) := by
    induction c with
    | zero =>
      obtain ⟨-, -, -, -, -, -, -, h₃, -⟩ := h₁ 0 hc
      obtain ⟨-, -, -, -, -, -, -, -, -, -, h₄⟩ := h₂ 0 hc
      exact (h₃ rfl).resolve_right h₄
    | succ c ih =>
      have hc' : c < M := by omega
      have h₄ := not_east (h₁ c hc') (h₂ c hc') (ih hc') (h c hc')
      obtain ⟨-, -, -, -, -, -, -, -, h₃, -⟩ := h₁ c hc'
      rw [ite_eq_left hc] at h₃
      exact (h₃.resolve_left h₄.1).resolve_left h₄.2
  have hM' : M - 1 < M := by omega
  have h₄ := not_east (h₁ _ hM') (h₂ _ hM') (h₃ _ hM') (h _ hM')
  obtain ⟨-, -, -, -, -, -, -, -, h₃, -⟩ := h₁ _ hM'
  rw [ite_eq_right (by omega)] at h₃
  exact h₃.elim h₄.1 h₄.2

-- A tile with its cell 5 chosen has its literal in the clause, and the literal is true.
private theorem port {M m : ℕ} {b : ℕ → ℕ → Bool} {s : ℕ → Prop} {i c : ℕ}
    (h₁ : TileHit M m b s i c) (h₂ : TileOnce M s i c) (h : s (vtx M i c 5)) :
    b (i - 1) c = true ∧ s (vtx M i c 2) := by
  obtain ⟨-, -, -, -, -, -, h₁, -⟩ := h₁
  obtain ⟨-, -, -, -, -, -, -, a₁, -, a₂, -⟩ := h₂
  split_ifs at h₁ with hb
  · exact ⟨hb, h₁.resolve_left fun h' => a₁ ⟨h', h⟩⟩
  · exact absurd (h₁.resolve_left fun h' => a₁ ⟨h', h⟩) a₂

private theorem assignment_of_feasible {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {b : ℕ → ℕ → Bool}
    (h : FeedbackVertexSetDirectedFeasible (inst (2 * n) m b)) :
    ∃ α : ℕ → Bool, ∀ i < m, ∃ c < 2 * n, b i c = true ∧ lit α c = true := by
  classical
  obtain ⟨S₀, hcard, hS₀⟩ := h
  obtain ⟨h₂, h₃, h₄⟩ := hits (inst_wellFormed hn hm b).1 hS₀
  have hS : (S₀.image Fin.val).card ≤ (owners (2 * n) m).card :=
    Finset.card_image_le.trans (hcard.trans (card_owners _ _).ge)
  generalize S₀.image Fin.val = S at h₂ h₃ h₄ hS
  have T {i c : ℕ} (h₀ : 0 < i) (hi : i ≤ m) (hc : c < 2 * n) :
      TileHit (2 * n) m b (· ∈ S) i c := tile_hit h₂ h₃ h₄ h₀ hi hc
  have R {c : ℕ} (hc : c < 2 * n) : RowHit (2 * n) (· ∈ S) c := row_hit h₂ hc
  obtain ⟨T', R'⟩ := once (Nat.mul_mod_right 2 n) hS T R
  have hd {i c : ℕ} (hc : c < 2 * n) (h₀ : 1 ≤ i) (hi : i ≤ m) :
      vtx (2 * n) i c 2 ∈ S → vtx (2 * n) 1 c 2 ∈ S := by
    induction i, h₀ using Nat.le_induction with
    | base => exact id
    | succ i h₀ ih =>
      exact fun h => ih (by omega)
        (down hi (T h₀ (by omega) hc) (T' h₀ hc) (T' (Nat.succ_pos i) hc) h)
  refine ⟨fun j => decide (vtx (2 * n) 1 (2 * j) 2 ∈ S), fun i hi => ?_⟩
  obtain ⟨c, hc, h⟩ := exists_port (i := i + 1) (by omega) (fun c hc => T (Nat.succ_pos i) hi hc)
    fun c hc => T' (Nat.succ_pos i) hc
  obtain ⟨hb, h⟩ := port (T (Nat.succ_pos i) hi hc) (T' (Nat.succ_pos i) hc) h
  replace h := hd hc (Nat.succ_pos i) hi h
  refine ⟨c, hc, hb, ?_⟩
  unfold lit
  split_ifs with h₅
  · exact decide_eq_true (by rwa [show 2 * (c / 2) = c by omega])
  · obtain ⟨c, rfl⟩ : ∃ c', c = 2 * c' + 1 := ⟨c / 2, by omega⟩
    have h₆ := R' (Nat.mul_mod_right 2 c) (by omega)
    have h₇ := not_both (Nat.mul_mod_right 2 c) (R (by omega)) (R hc) (T' Nat.one_pos (by omega))
      (T' Nat.one_pos hc) h₆.1 h₆.2
    rw [show (2 * c + 1) / 2 = c by omega]
    simpa using fun h₈ => h₇ ⟨h₈, h⟩

/-! ### The reduction from dense SAT -/

-- The number of clauses and the incidences, read off the padded incidence matrix `padDense w`.
private def clauses (w : List Bool) : ℕ :=
  ((padDense w).length - (w.length / 2 + 2)) / (2 * (w.length / 2) + 1)

private def bit (w : List Bool) (i c : ℕ) : Bool :=
  (padDense w).getD (w.length / 2 + clauses w + 2 + (i * (2 * (w.length / 2)) + c)) false

private def reduce (w : List Bool) : FeedbackVertexSetDirectedInstance :=
  if (padDense w).length = 0 then (1, [], 1)
  else inst (2 * (w.length / 2)) (clauses w) (bit w)

private theorem polyRaw_getD : PolyRaw fun p : List Bool × ℕ => p.1.getD p.2 false := by
  refine (PolyRaw.dropTakeOne.comp (PolyRaw.of_bits (FrameLoop.polyHead polyId))).congr ?_
  rintro ⟨l, i⟩
  induction i generalizing l with
  | zero => cases l <;> rfl
  | succ i ih => cases l with
    | nil => rfl
    | cons b l => exact ih l

private theorem polyRaw_clauses : PolyRaw clauses :=
  PolyRaw.natDiv (PolyRaw.natSub ((PolyRaw.of_bits isPolyTime_padDense).comp PolyRaw.length)
    (PolyRaw.natAdd (PolyRaw.natDiv PolyRaw.length (PolyRaw.const 2)) (PolyRaw.const 2)))
    (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2)
      (PolyRaw.natDiv PolyRaw.length (PolyRaw.const 2))) (PolyRaw.const 1))

private theorem polyRaw_columns : PolyRaw fun w : List Bool => 2 * (w.length / 2) :=
  PolyRaw.natMul (PolyRaw.const 2) (PolyRaw.natDiv PolyRaw.length (PolyRaw.const 2))

section PolyRaw

variable {γ : Type} [BitstringEncoding γ] {w : γ → List Bool} {i c k q : γ → ℕ}

private theorem polyRaw_eq (hi : PolyRaw i) (hc : PolyRaw c) :
    PolyRaw fun x => decide (i x = c x) := (hi.pair hc).comp PolyRaw.natEq

private theorem polyRaw_lt (hi : PolyRaw i) (hc : PolyRaw c) :
    PolyRaw fun x => decide (i x < c x) := (hi.pair hc).comp PolyRaw.natLt

private theorem polyRaw_bit (hw : PolyRaw w) (hi : PolyRaw i) (hc : PolyRaw c) :
    PolyRaw fun x => bit (w x) (i x) (c x) :=
  ((hw.comp (PolyRaw.of_bits isPolyTime_padDense)).pair (PolyRaw.natAdd (PolyRaw.natAdd
    (PolyRaw.natAdd (hw.comp (PolyRaw.natDiv PolyRaw.length (PolyRaw.const 2)))
      (hw.comp polyRaw_clauses)) (PolyRaw.const 2))
    (PolyRaw.natAdd (PolyRaw.natMul hi (hw.comp polyRaw_columns)) hc))).comp polyRaw_getD

private theorem polyRaw_vtx (hw : PolyRaw w) (hi : PolyRaw i) (hc : PolyRaw c) (hk : PolyRaw k) :
    PolyRaw fun x => vtx (2 * ((w x).length / 2)) (i x) (c x) (k x) :=
  PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 12)
    (PolyRaw.natAdd (PolyRaw.natMul (hw.comp polyRaw_columns) hi) hc)) hk

private theorem polyRaw_ok (hw : PolyRaw w) (hi : PolyRaw i) (hc : PolyRaw c) (hq : PolyRaw q) :
    PolyRaw fun x => ok (2 * ((w x).length / 2)) (clauses (w x)) (bit (w x)) (i x) (c x) (q x) := by
  have e (n : ℕ) : PolyRaw fun x => decide (q x = n) := polyRaw_eq hq (PolyRaw.const n)
  have hb := polyRaw_bit hw (PolyRaw.natSub hi (PolyRaw.const 1)) hc
  have hl := polyRaw_lt (PolyRaw.natAdd hc (PolyRaw.const 1)) (hw.comp polyRaw_columns)
  have hm := polyRaw_lt hi (hw.comp polyRaw_clauses)
  have h := PolyRaw.ite (polyRaw_eq hi (PolyRaw.const 0))
    (polyRaw_eq hq (PolyRaw.natAdd (PolyRaw.const 7) ((hc.pair (PolyRaw.const 2)).comp
      BinaryNatArith.natMod_raw)))
    (PolyRaw.boolOp (· || ·) (PolyRaw.boolOp (· || ·) (PolyRaw.boolOp (· || ·)
      (PolyRaw.boolOp (· || ·) (PolyRaw.boolOp (· || ·) (PolyRaw.boolOp (· || ·) (e 0)
        (PolyRaw.boolOp (· && ·) (e 1) hb)) (PolyRaw.boolOp (· && !·) (e 2) hb))
        (PolyRaw.boolOp (· && ·) (e 3) (polyRaw_eq hc (PolyRaw.const 0))))
        (PolyRaw.boolOp (· && ·) (e 4) hl)) (PolyRaw.boolOp (· && !·) (e 5) hl))
      (PolyRaw.boolOp (· && ·) (e 6) hm))
  exact h.congr fun x => by simp only [ok, decide_eq_true_eq]

private theorem polyRaw_arc {e : γ → ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)} (hw : PolyRaw w)
    (hi : PolyRaw i) (hc : PolyRaw c) (he : PolyRaw e) :
    PolyRaw fun x => if ok (2 * ((w x).length / 2)) (clauses (w x)) (bit (w x)) (i x) (c x) (e x).1
      then [arc (2 * ((w x).length / 2)) (i x) (c x) (e x).2] else [] := by
  have hv {d : γ → ℕ × ℕ × ℕ} (hd : PolyRaw d) : PolyRaw fun x =>
      vtx (2 * ((w x).length / 2)) (i x + (d x).1) (c x + (d x).2.1) (d x).2.2 :=
    polyRaw_vtx hw (PolyRaw.natAdd hi (hd.comp PolyRaw.fst))
      (PolyRaw.natAdd hc ((hd.comp PolyRaw.snd).comp PolyRaw.fst))
      ((hd.comp PolyRaw.snd).comp PolyRaw.snd)
  exact PolyRaw.ite (polyRaw_ok hw hi hc (he.comp PolyRaw.fst))
    (PolyRaw.singleton ((hv ((he.comp PolyRaw.snd).comp PolyRaw.fst)).pair
      (hv ((he.comp PolyRaw.snd).comp PolyRaw.snd)))) PolyRaw.nil

end PolyRaw

private theorem polyRaw_tile : PolyRaw fun x : (List Bool × ℕ) × ℕ =>
    tile (2 * (x.1.1.length / 2)) (clauses x.1.1) (bit x.1.1) x.1.2 x.2 := by
  unfold tile
  generalize table = t
  exact PolyRaw.listFlatMap (h := fun _ : (List Bool × ℕ) × ℕ => t)
    (f := fun x e => if ok (2 * (x.1.1.length / 2)) (clauses x.1.1) (bit x.1.1) x.1.2 x.2 e.1
      then [arc (2 * (x.1.1.length / 2)) x.1.2 x.2 e.2] else []) (PolyRaw.const t)
    (polyRaw_arc ((PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.fst)
      ((PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.snd) (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd)

private theorem polyRaw_arcs :
    PolyRaw fun w => arcs (2 * (w.length / 2)) (clauses w) (bit w) := by
  obtain ⟨p, hp⟩ := isPolyTime_padDense.length_bound
  have le (w : List Bool) : w.length ≤ (bitEncode w).length := by
    rw [FrameLoop.length_bitEncode_bits]; omega
  have hr : PolyRaw fun w => List.range (clauses w + 1) :=
    PolyRaw.range (PolyRaw.natAdd polyRaw_clauses (PolyRaw.const 1)) (p + 1) fun w => by
      have h₁ : clauses w ≤ (padDense w).length := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
      have h₂ := MetaMathlibExt.TM2Composition.eval_mono p (le w)
      have h₃ := hp w
      simp only [Polynomial.eval_add, Polynomial.eval_one]
      omega
  have hc : PolyRaw fun w : List Bool => List.range (2 * (w.length / 2)) :=
    PolyRaw.range polyRaw_columns Polynomial.X fun w => by
      have := le w
      simp only [Polynomial.eval_X]
      omega
  unfold arcs
  refine PolyRaw.listFlatMap (h := fun w : List Bool => List.range (clauses w + 1))
    (f := fun (w : List Bool) (i : ℕ) => (List.range (2 * (w.length / 2))).flatMap fun c =>
      tile (2 * (w.length / 2)) (clauses w) (bit w) i c) hr ?_
  exact PolyRaw.listFlatMap (h := fun x : List Bool × ℕ => List.range (2 * (x.1.length / 2)))
    (f := fun x c => tile (2 * (x.1.length / 2)) (clauses x.1) (bit x.1) x.2 c)
    (PolyRaw.fst.comp hc) polyRaw_tile

private theorem polyRaw_reduce : PolyRaw reduce := by
  have hm := PolyRaw.natMul polyRaw_columns (PolyRaw.natAdd polyRaw_clauses (PolyRaw.const 1))
  have h := PolyRaw.ite (polyRaw_eq ((PolyRaw.of_bits isPolyTime_padDense).comp PolyRaw.length)
      (PolyRaw.const 0))
    (PolyRaw.const ((1, [], 1) : FeedbackVertexSetDirectedInstance))
    ((PolyRaw.natMul (PolyRaw.const 12) hm).pair (polyRaw_arcs.pair (PolyRaw.natAdd
      (PolyRaw.natMul polyRaw_clauses (PolyRaw.natMul polyRaw_columns (PolyRaw.const 4)))
      polyRaw_columns)))
  exact h.congr fun w => by simp only [reduce, inst, decide_eq_true_eq]

private theorem length_paddedBits {n : ℕ} {φ : CNF} (h : ∀ c ∈ φ, c.length ≤ n) :
    (paddedBits n φ).length = φ.length * (2 * n) := by
  rw [paddedBits, List.length_flatMap, List.sum_eq_length_nsmul _ (2 * n), List.length_map,
    smul_eq_mul]
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  exact length_padClause (h c hc)

private theorem reduce_correct (w : List Bool) :
    SAT w ↔ WellFormed (reduce w) ∧ FeedbackVertexSetDirectedFeasible (reduce w) := by
  by_cases hφ : decodeCNF w = []
  · have hp : padDense w = [] := by simp [padDense, hφ]
    have hr : reduce w = (1, [], 1) := by simp [reduce, hp]
    rw [hr]
    refine iff_of_true ⟨[], by simp [cnfSat, hφ]⟩ ⟨⟨⟨by simp, by simp⟩, .inr ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine ⟨fun _ => (0, 0), fun a b _ => Subsingleton.elim (α := Fin 1) a b, ?_, ?_⟩
      · intro a b h
        exact absurd (Subsingleton.elim (α := Fin 1) a b) h.ne
      · intro a b _ _ h
        exact absurd (Subsingleton.elim (α := Fin 1) a b) h.ne
    · simp [DegreeAtMost]
    · simp
    · simp
    · exact ⟨∅, by simp, fun m f hf => absurd (hf.2 0) (by simp [Arc])⟩
  · obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length (w := w) (by simpa using hφ)
    have hc := decodeCNF_clause_length_le w
    set φ := decodeCNF w with hφ'
    set n := w.length / 2 with hn'
    have hp : padDense w = List.replicate n true ++ false ::
        (List.replicate φ.length true ++ false :: paddedBits n φ) := by
      simp [padDense, hφ, ← hφ', ← hn']
    have hl : (padDense w).length = n + (φ.length + φ.length * (2 * n) + 2) := by
      rw [hp]
      simp [length_paddedBits hc]
      omega
    have hcl : clauses w = φ.length := by
      rw [clauses, hl, ← hn', show n + (φ.length + φ.length * (2 * n) + 2) - (n + 2) =
        φ.length * (2 * n + 1) by rw [Nat.mul_succ]; omega]
      exact Nat.mul_div_cancel _ (by omega)
    have hb {i c : ℕ} (hi : i < φ.length) (hc' : c < 2 * n) : bit w i c = true ↔
        φ[i][c / 2]? = some (some (decide (c % 2 = 0))) := by
      have hp' : padDense w = (List.replicate n true ++ false ::
          (List.replicate φ.length true ++ [false])) ++ paddedBits n φ := by simp [hp]
      rw [bit, hcl, hp', ← hn', ← getD_paddedBits hc hi hc',
        List.getD_append_right _ _ _ _ (by simp; omega)]
      congr! 2
      simp
      omega
    have hr : reduce w = inst (2 * n) φ.length (bit w) := by
      rw [reduce, ite_eq_right (by omega), hcl]
    rw [hr, and_iff_right (inst_wellFormed hn hm _)]
    constructor
    · rintro ⟨a, ha⟩
      refine feasible_of_assignment (α := fun j => a.getD j false) hm fun i hi => ?_
      obtain ⟨j, b, h₁, h₂⟩ := ha _ (List.getElem_mem hi)
      have hj : j < n := (List.getElem?_eq_some_iff.mp h₁).1.trans_le (hc _ (List.getElem_mem hi))
      have h₃ : a.getD j false = b := by rw [List.getD_eq_getElem?_getD, h₂]; rfl
      cases b with
      | true =>
        refine ⟨2 * j, by omega, (hb hi (by omega)).mpr (by simpa using h₁), ?_⟩
        simpa [lit] using h₃
      | false =>
        refine ⟨2 * j + 1, by omega, (hb hi (by omega)).mpr ?_, ?_⟩
        · simpa [show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega] using h₁
        · simpa [lit, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega] using h₃
    · intro h
      obtain ⟨α, hα⟩ := assignment_of_feasible hn hm h
      refine ⟨(List.range n).map α, fun cl hcl => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcl
      obtain ⟨c, hc', h₁, h₂⟩ := hα i hi
      refine ⟨c / 2, decide (c % 2 = 0), (hb hi hc').mp h₁, ?_⟩
      have h₃ : α (c / 2) = decide (c % 2 = 0) := by
        unfold lit at h₂
        split_ifs at h₂ with h₄ <;> simp_all
      simp [h₃, show c / 2 < n by omega]

/-- **SAT reduces to FEEDBACK VERTEX SET on planar digraphs with in- and out-degree at most 3.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT7], comment; Bai, Cao and Xiao
(2026), Theorem 8. -/
public theorem satDec_polyManyOneRed_feedbackVertexSetDirectedPlanarDegreeThree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec feedbackVertexSetDirectedPlanarDegreeThreeDec := by
  refine (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨fun w => bitEncode (reduce w), polyRaw_reduce.isPolyTime.comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun w => ?_⟩
  simp only [denseSatDec, feedbackVertexSetDirectedPlanarDegreeThreeDec, bitDecode_bitEncode]
  exact decide_eq_decide.mpr (reduce_correct w)

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedPlanarDegreeThree
