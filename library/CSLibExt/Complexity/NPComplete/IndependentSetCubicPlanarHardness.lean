/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetCubicPlanarDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to independent set on cubic planar graphs

Use the dense SAT reduction and the padded incidence matrix of `DominatingSetPartialGrid`.
Each row represents a clause, with two columns per variable, positive first. The graph is
assembled from fixed tiles. Its threshold is the sum of their independent set bounds, so a
solution must be optimal in every tile.

The four ports, numbered north, east, south, west, are joined to the opposite ports in adjacent
tiles. At a crossing, an optimum uses a vertical and a horizontal port. A tap, used at a literal
occurrence, may instead use just the south port. Boundary tiles force a tap in each row and
prevent both columns of a variable from using south ports. Thus the taps witness a consistent
choice of one true literal per clause.

`best` checks the tile bounds by branching within fixed blocks, ignoring edges between blocks.
`choices` gives matching witnesses checked against all the edges. Neither search nor geometric
coordinates are part of the polynomial-time instance map.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetCubicPlanar

open Cslib.Complexity Cslib.Complexity.PolynomialEncoding MetaMathlibExt
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open DominatingSetPartialGrid.Construction DominatingSetPartialGrid.PadDense

private abbrev Pt := ℕ × ℕ
private abbrev Row := ℕ × List ℕ
private abbrev Block := List Row

private inductive Tile
  | cross | tap | stop | corner | left | bendR | right | bendL
  deriving DecidableEq

private def ports : Tile → List ℕ
  | .cross | .tap => [0, 1, 2, 3]
  | .stop => [2]
  | .corner => []
  | .left => [1]
  | .right => [3]
  | .bendR => [0, 1]
  | .bendL => [0, 3]

private def cost : Tile → ℕ
  | .cross => 18
  | .corner => 1
  | .stop => 2
  | _ => 5

private def ok : Tile → Bool → Bool → Bool → Bool → Bool
  | .cross, n, e, s, w => (n || s) && (e || w)
  | .tap, n, e, s, w => s || (n && (e || w))
  | .stop, _, _, _, _ | .corner, _, _, _, _ => true
  | .left, _, e, _, _ => e
  | .right, _, _, _, w => w
  | .bendR, n, e, _, _ => n || e
  | .bendL, n, _, _, w => n || w

-- Local coordinates in the square [0,1000]², indexed by vertex number.
private def pts : Tile → List Pt
  | .cross => [(500, 1000), (1000, 500), (500, 0), (0, 500), (507, 845), (845, 493), (493, 155),
      (155, 507), (240, 760), (760, 760), (760, 240), (240, 240), (276, 706), (706, 724), (724,
      294), (294, 276), (321, 635), (635, 679), (679, 365), (365, 321), (500, 556), (500, 444),
      (362, 725), (409, 697), (407, 749), (632, 726), (587, 693), (590, 747), (663, 955), (727,
      890), (773, 957), (958, 655), (895, 731), (951, 785), (638, 275), (591, 303), (593, 251),
      (368, 274), (413, 307), (410, 253), (337, 45), (273, 110), (227, 43), (42, 345), (105,
      269), (49, 215)]
  | .tap => [(500, 1000), (1000, 500), (500, 0), (0, 500), (500, 468), (667, 710), (318, 387),
      (500, 629), (682, 387), (455, 194), (333, 710), (545, 194)]
  | .stop => [(440, 60), (560, 60), (500, 0), (504, 90), (500, 140)]
  | .corner => [(400, 500), (600, 500), (502, 548), (500, 635)]
  | .left => [(745, 648), (1000, 500), (685, 588), (685, 708), (655, 652), (605, 648), (745,
      352), (685, 292), (685, 412), (655, 356), (605, 352)]
  | .bendR => [(500, 1000), (1000, 500), (500, 735), (560, 675), (440, 675), (496, 645), (500,
      595), (717, 500), (657, 440), (657, 560), (627, 504), (577, 500)]
  | .right => [(255, 352), (315, 412), (315, 292), (0, 500), (345, 348), (395, 352), (255, 648),
      (315, 708), (315, 588), (345, 644), (395, 648)]
  | .bendL => [(500, 1000), (500, 735), (560, 675), (0, 500), (440, 675), (496, 645), (500,
      595), (283, 500), (343, 560), (343, 440), (373, 496), (423, 500)]

-- Each row lists a vertex and all its neighbors within the tile. The blocks only partition
-- the vertices for proving upper bounds; the neighbor lists still include cross-block edges.
private def parts : Tile → List Block
  | .cross => [[(0, [4, 28]), (1, [5, 31]), (2, [6, 40]), (3, [7, 43]), (4, [0, 8, 9]), (5, [1,
      9, 10]), (6, [2, 10, 11]), (7, [3, 8, 11]), (8, [4, 7, 12]), (9, [4, 5, 13]), (10, [5, 6,
      14]), (11, [6, 7, 15]), (12, [8, 16, 22]), (13, [9, 17, 25]), (14, [10, 18, 34]), (15,
      [11, 19, 37]), (16, [12, 17, 20]), (17, [13, 16, 20]), (18, [14, 19, 21]), (19, [15, 18,
      21]), (20, [16, 17, 21]), (21, [18, 19, 20])], [(22, [12, 23, 24]), (23, [22, 24, 26]),
      (24, [22, 23, 27]), (25, [13, 26, 27]), (26, [23, 25, 27]), (27, [24, 25, 26])], [(28, [0,
      29, 30]), (29, [28, 30, 32]), (30, [28, 29, 33]), (31, [1, 32, 33]), (32, [29, 31, 33]),
      (33, [30, 31, 32])], [(34, [14, 35, 36]), (35, [34, 36, 38]), (36, [34, 35, 39]), (37,
      [15, 38, 39]), (38, [35, 37, 39]), (39, [36, 37, 38])], [(40, [2, 41, 42]), (41, [40, 42,
      44]), (42, [40, 41, 45]), (43, [3, 44, 45]), (44, [41, 43, 45]), (45, [42, 43, 44])]]
  | .tap => [[(4, [6, 7, 8]), (5, [0, 1, 7]), (6, [3, 4, 9]), (1, [5, 8]), (7, [4, 5, 10]), (8,
      [1, 4, 11]), (0, [5, 10]), (9, [2, 6, 11]), (10, [0, 3, 7]), (2, [9, 11]), (11, [2, 8,
      9]), (3, [6, 10])]]
  | .stop => [[(2, [0, 1]), (0, [2, 3, 4]), (1, [2, 3, 4]), (3, [0, 1, 4]), (4, [0, 1, 3])]]
  | .corner => [[(0, [1, 2, 3]), (1, [0, 2, 3]), (2, [0, 1, 3]), (3, [0, 1, 2])]]
  | .left => [[(1, [0, 6])], [(0, [1, 2, 3]), (2, [0, 4, 5]), (3, [0, 4, 5]), (4, [2, 3, 5]),
      (5, [2, 3, 4])], [(6, [1, 7, 8]), (7, [6, 9, 10]), (8, [6, 9, 10]), (9, [7, 8, 10]), (10,
      [7, 8, 9])]]
  | .bendR => [[(0, [1, 2]), (1, [0, 7])], [(2, [0, 3, 4]), (3, [2, 5, 6]), (4, [2, 5, 6]), (5,
      [3, 4, 6]), (6, [3, 4, 5])], [(7, [1, 8, 9]), (8, [7, 10, 11]), (9, [7, 10, 11]), (10, [8,
      9, 11]), (11, [8, 9, 10])]]
  | .right => [[(3, [0, 6])], [(0, [1, 2, 3]), (1, [0, 4, 5]), (2, [0, 4, 5]), (4, [1, 2, 5]),
      (5, [1, 2, 4])], [(6, [3, 7, 8]), (7, [6, 9, 10]), (8, [6, 9, 10]), (9, [7, 8, 10]), (10,
      [7, 8, 9])]]
  | .bendL => [[(0, [1, 3]), (3, [0, 7])], [(1, [0, 2, 4]), (2, [1, 5, 6]), (4, [1, 5, 6]), (5,
      [2, 4, 6]), (6, [2, 4, 5])], [(7, [3, 8, 9]), (8, [7, 10, 11]), (9, [7, 10, 11]), (10, [8,
      9, 11]), (11, [8, 9, 10])]]

-- One optimum for each minimal admissible set of ports.
private def choices : Tile → List (List ℕ)
  | .cross => [[0, 1, 6, 7, 9, 12, 14, 15, 17, 21, 24, 26, 30, 32, 36, 38, 42, 44], [0, 3, 5, 6,
      8, 13, 14, 15, 16, 21, 24, 26, 30, 32, 36, 38, 42, 44], [1, 2, 4, 7, 10, 12, 13, 15, 18,
      20, 24, 26, 30, 32, 36, 38, 42, 44], [2, 3, 4, 5, 11, 12, 13, 14, 19, 20, 24, 26, 30, 32,
      36, 38, 42, 44]]
  | .tap => [[2, 5, 6, 8, 10], [0, 1, 6, 7, 11], [0, 3, 7, 8, 9]]
  | .stop => [[0, 1]]
  | .corner => [[3]]
  | .left => [[1, 2, 3, 7, 8]]
  | .bendR => [[0, 3, 4, 8, 9], [1, 3, 4, 8, 9]]
  | .right => [[1, 2, 3, 7, 8]]
  | .bendL => [[0, 2, 4, 8, 9], [2, 3, 4, 8, 9]]

private def rows (t : Tile) := (parts t).flatten
private def ids (t : Tile) := (rows t).map Prod.fst
private def Free (s : ℕ → Bool) (b : Block) : Prop :=
  ∀ r ∈ b, s r.1 = true → ∀ j ∈ r.2, s j = false

-- Branch on the first vertex, deleting its neighbors in the branch that takes it.
private def rest (r : Row) (b : Block) := b.filter fun a => !r.2.contains a.1

private def best : ℕ → Block → ℕ
  | 0, _ | _, [] => 0
  | k + 1, r :: b => max (best k b) (best k (rest r b) + 1)

private theorem best_bound (s : ℕ → Bool) (k : ℕ) (b : Block) (hk : b.length ≤ k)
    (h : Free s b) : b.countP (s ∘ Prod.fst) ≤ best k b := by
  induction k generalizing b with
  | zero => simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk), best]
  | succ k ih =>
    cases b with
    | nil => simp [best]
    | cons r b =>
      have hle : b.length ≤ k := by simpa using hk
      rw [best, List.countP_cons]
      cases hr : s r.1 with
      | false =>
        simp only [Function.comp_apply, hr, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact le_max_of_le_left (ih b hle (fun _ ha => h _ (List.mem_cons_of_mem _ ha)))
      | true =>
        have heq : (rest r b).countP (s ∘ Prod.fst) = b.countP (s ∘ Prod.fst) := by
          simp only [rest, List.countP_eq_length_filter, List.filter_filter]
          congr 1
          apply List.filter_congr
          intro a ha
          by_cases hm : a.1 ∈ r.2
          · simp [hm, h r (by simp) hr a.1 hm]
          · simp [hm]
        simp only [Function.comp_apply, hr, ↓reduceIte]
        apply le_max_of_le_right
        apply Nat.add_le_add_right
        rw [← heq]
        exact ih _ ((List.length_filter_le _ _).trans hle)
          (fun _ ha => h _ (List.mem_cons_of_mem _ (List.mem_filter.mp ha).1))

private def bound (t : Tile) (banned : List ℕ) : ℕ :=
  ((parts t).map fun b => best b.length (b.filter fun r => !banned.contains r.1)).sum

private theorem local_bound {t : Tile} {s : ℕ → Bool} (h : Free s (rows t))
    (ban : List ℕ) (hb : ∀ j ∈ ban, s j = false) : (ids t).countP s ≤ bound t ban := by
  rw [ids, List.countP_map, rows, List.countP_flatten, bound]
  apply List.sum_le_sum
  intro b he
  have hf : Free s b := fun a ha => h a (List.mem_flatten.mpr ⟨b, he, ha⟩)
  let d := b.filter fun r => !ban.contains r.1
  have heq : d.countP (s ∘ Prod.fst) = b.countP (s ∘ Prod.fst) := by
    simp only [d, List.countP_eq_length_filter, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro r _
    by_cases hr : r.1 ∈ ban
    · simp [hr, hb _ hr]
    · simp [hr]
  rw [← heq]
  exact best_bound s _ d (List.length_filter_le ..) (fun a ha => hf a (List.mem_filter.mp ha).1)

private def bans : Tile → List (List ℕ)
  | .cross => [[0, 2], [1, 3]]
  | .tap => [[0, 2], [1, 2, 3]]
  | .stop | .corner => []
  | .left => [[1]]
  | .right => [[3]]
  | .bendR => [[0, 1]]
  | .bendL => [[0, 3]]

set_option maxHeartbeats 5000000 in
-- The kernel branches on subsets of the 22-vertex crossing block with each ban in turn.
private theorem checked_bound (t : Tile) : bound t [] ≤ cost t ∧
    ∀ b ∈ bans t, bound t b < cost t := by
  cases t <;> decide +kernel

private theorem tile_le {t : Tile} {s : ℕ → Bool} (h : Free s (rows t)) :
    (ids t).countP s ≤ cost t := (local_bound h [] (by simp)).trans (checked_bound t).1

private theorem tile_sound {t : Tile} {s : ℕ → Bool} (h : Free s (rows t))
    (hk : cost t ≤ (ids t).countP s) : ok t (s 0) (s 1) (s 2) (s 3) = true := by
  have hh : ∀ b ∈ bans t, ¬ (∀ j ∈ b, s j = false) := fun b hb he =>
    (not_lt_of_ge (hk.trans (local_bound h b he))) ((checked_bound t).2 b hb)
  cases t <;> simp [bans, ok] at hh ⊢ <;> grind

private def uses (a : List ℕ) (i : ℕ) := a.contains i

set_option maxHeartbeats 1500000 in
-- Check the size and every neighbor constraint of each witness by kernel reduction.
private theorem choice_prop (t : Tile) : ∀ a ∈ choices t,
    (ids t).countP (uses a) = cost t ∧
      ∀ r ∈ rows t, uses a r.1 = true → ∀ j ∈ r.2, uses a j = false := by
  cases t <;> decide +kernel

private theorem tile_complete (t : Tile) (s : ℕ → Bool) (h : ok t (s 0) (s 1) (s 2) (s 3)) :
    ∃ a : ℕ → Bool, Free a (rows t) ∧ (ids t).countP a = cost t ∧
      ∀ i ∈ ports t, a i = true → s i = true := by
  have hc : ∀ n e u w : Bool, ok t n e u w → ∃ a ∈ choices t,
      ∀ i ∈ ports t, uses a i → ([n, e, u, w].getD i false) = true := by
    cases t <;> decide +kernel
  obtain ⟨a, ha, hs⟩ := hc _ _ _ _ h
  refine ⟨uses a, (choice_prop t a ha).2, (choice_prop t a ha).1, fun i hi hi' => ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by cases t <;> simp [ports] at hi <;> grind
  rcases this with rfl | rfl | rfl | rfl <;> exact hs _ hi hi'

/-! ## Compiling a tiling

A vertex is a site together with a local number. Enumerating the vertices gives the labels
in the instance. Each edge is emitted only at the smaller label.
-/
private abbrev Site := ℕ × ℕ
private abbrev Node := Site × ℕ
private abbrev Tiling := Site → Tile

private def inside (t : Tile) (i : ℕ) :=
  (rows t).flatMap fun r => if i = r.1 then r.2 else []

private def mate (c : Site) (i : ℕ) : Node :=
  if i = 0 then ((c.1, c.2 + 1), 2)
  else if i = 1 then ((c.1 + 1, c.2), 3)
  else if i = 2 then ((c.1, c.2 - 1), 0)
  else ((c.1 - 1, c.2), 1)

private def nodes (l : List Site) (T : Tiling) :=
  l.flatMap fun c => (ids (T c)).map (c, ·)

private def links (T : Tiling) (v : Node) :=
  ((inside (T v.1) v.2).map (v.1, ·)) ++
    if v.2 ∈ ports (T v.1) then [mate v.1 v.2] else []

private def Joined (l : List Site) (T : Tiling) : Prop :=
  ∀ c ∈ l, ∀ i ∈ ports (T c),
    (mate c i).1 ∈ l ∧ (mate c i).1 ≠ c ∧
    (mate c i).2 ∈ ports (T (mate c i).1) ∧ mate (mate c i).1 (mate c i).2 = (c, i)

set_option maxHeartbeats 1000000 in
-- Each incidence requires looking up its reverse in the whole table.
private theorem row_check (t : Tile) : (ids t).Nodup ∧ (∀ i ∈ ports t, i ∈ ids t) ∧
    (∀ i ∈ ids t, (inside t i).Nodup ∧ (inside t i).length + (if i ∈ ports t then 1 else 0) = 3 ∧
      ∀ j ∈ inside t i, j ∈ ids t ∧ i ≠ j ∧ i ∈ inside t j) ∧
    0 < cost t ∧ cost t ≤ (ids t).length := by
  cases t <;> decide +kernel

private theorem mem_nodes {l : List Site} {T : Tiling} {v : Node} :
    v ∈ nodes l T ↔ v.1 ∈ l ∧ v.2 ∈ ids (T v.1) := by
  rcases v with ⟨c, i⟩
  simp [nodes, Prod.mk.injEq, and_left_comm, and_assoc, and_comm]

private theorem distinct_nodes {l : List Site} (hl : l.Nodup) (T : Tiling) : (nodes l T).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun c _ => (row_check (T c)).1.map (by simp [Function.Injective]),
    hl.pairwise_of_forall_ne ?_⟩
  intro c _ d _ hne x hx hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, _, he⟩ := List.mem_map.mp hy
  exact hne (congrArg Prod.fst he.symm)

private theorem mem_links {T : Tiling} {c : Site} {i : ℕ} {v : Node} :
    v ∈ links T (c, i) ↔ (v.1 = c ∧ v.2 ∈ inside (T c) i) ∨
      (i ∈ ports (T c) ∧ v = mate c i) := by
  rcases v with ⟨d, j⟩
  by_cases h : i ∈ ports (T c) <;> simp [links, h, eq_comm, and_comm]

private theorem links_good {l : List Site} {T : Tiling} (h : Joined l T) (v : Node)
    (hv : v ∈ nodes l T) : (links T v).Nodup ∧ (links T v).length = 3 ∧
      ∀ u ∈ links T v, u ∈ nodes l T ∧ v ≠ u ∧ v ∈ links T u := by
  obtain ⟨c, i⟩ := v
  obtain ⟨hc, hi⟩ := mem_nodes.mp hv
  obtain ⟨hd, he, hr⟩ := (row_check (T c)).2.2.1 i hi
  refine ⟨?_, ?_, ?_⟩
  · apply List.nodup_append.mpr
    refine ⟨hd.map (by simp [Function.Injective]), ?_, ?_⟩
    · split <;> simp
    · intro x hx y hy hxy
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      subst y
      split at hy
      · rename_i hp
        exact (h c hc i hp).2.1 (congrArg Prod.fst (List.mem_singleton.mp hy).symm)
      · simp at hy
  · by_cases hp : i ∈ ports (T c) <;> simpa [links, hp] using he
  · rintro ⟨d, j⟩ hu
    rcases mem_links.mp hu with ⟨rfl : d = c, hj⟩ | ⟨hp, hm⟩
    · obtain ⟨hj, hne, hj'⟩ := hr _ hj
      exact ⟨mem_nodes.mpr ⟨hc, hj⟩, fun he => hne (congrArg Prod.snd he),
        mem_links.mpr (.inl ⟨rfl, hj'⟩)⟩
    · obtain ⟨hd, hne, hp', hm'⟩ := h c hc i hp
      rw [← hm] at hd hne hp' hm'
      exact ⟨mem_nodes.mpr ⟨hd, (row_check _).2.1 _ hp'⟩,
        fun he => hne (congrArg Prod.fst he.symm), mem_links.mpr (.inr ⟨hp', hm'.symm⟩)⟩

private def wire (a b : Node × ℕ) (T : Tiling) : List (ℕ × ℕ) :=
  if a.2 < b.2 ∧ b.1 ∈ links T a.1 then [(a.2, b.2)] else []

private def wires (v : List Node) (T : Tiling) :=
  v.zipIdx.flatMap fun a => v.zipIdx.flatMap fun b => wire a b T

private theorem mem_wire {a b : Node × ℕ} {T : Tiling} {e : ℕ × ℕ} :
    e ∈ wire a b T ↔ (a.2 < b.2 ∧ b.1 ∈ links T a.1) ∧ e = (a.2, b.2) := by
  unfold wire
  split <;> simp_all

private theorem wires_unique (v : List Node) (T : Tiling) : (wires v T).Nodup := by
  have h : v.zipIdx.Pairwise (fun a b => a.2 ≠ b.2) := by
    simpa only [List.nodup_iff_pairwise_ne, List.pairwise_map] using List.nodup_zipIdx_map_snd v
  apply List.nodup_flatMap.mpr
  constructor
  · intro a _
    apply List.nodup_flatMap.mpr
    refine ⟨fun b _ => by unfold wire; split <;> simp, h.imp ?_⟩
    intro b b' hne x hx hy
    exact hne (Prod.mk.inj ((mem_wire.mp hx).2.symm.trans (mem_wire.mp hy).2)).2
  · apply h.imp
    intro a a' hne x hx hy
    obtain ⟨b, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨b', _, hy⟩ := List.mem_flatMap.mp hy
    exact hne (congrArg Prod.fst ((mem_wire.mp hx).2.symm.trans (mem_wire.mp hy).2))

private theorem mem_wires {v : List Node} {T : Tiling} {i j : ℕ} :
    (i, j) ∈ wires v T ↔ i < j ∧ ∃ (hi : i < v.length) (hj : j < v.length),
      v[j] ∈ links T v[i] := by
  simp only [wires, List.mem_flatMap, List.mem_zipIdx_iff_getElem?, mem_wire,
    List.getElem?_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, i'⟩, ⟨hi, ha⟩, ⟨b, j'⟩, ⟨hj, hb⟩, ⟨hlt, he⟩, hi', hj'⟩
    dsimp only at *
    rw [hi', hj']
    refine ⟨hlt, hi, hj, ?_⟩
    rw [ha, hb]
    exact he
  · rintro ⟨hlt, hi, hj, he⟩
    exact ⟨(v[i], i), ⟨hi, rfl⟩, (v[j], j), ⟨hj, rfl⟩, ⟨hlt, he⟩, rfl, rfl⟩

private abbrev net (v : List Node) (T : Tiling) :=
  Cslib.Complexity.Karp.edgeGraph v.length (wires v T)

private theorem net_adj {l : List Site} {T : Tiling} (h : Joined l T)
    (i j : Fin (nodes l T).length) : (net (nodes l T) T).Adj i j ↔
      (nodes l T).get j ∈ links T ((nodes l T).get i) := by
  let v := nodes l T
  have hi := links_good h _ (v.get_mem i)
  have hj := links_good h _ (v.get_mem j)
  rw [net, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, mem_wires, mem_wires]
  constructor
  · rintro ⟨_, ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩⟩
    · exact he
    · exact (hj.2.2 _ he).2.2
  · intro he
    have hne : i ≠ j := fun hij => (hi.2.2 _ he).2.1 (congrArg v.get hij)
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne hne with hij | hij
    · exact .inl ⟨hij, i.isLt, j.isLt, he⟩
    · exact .inr ⟨hij, j.isLt, i.isLt, (hi.2.2 _ he).2.2⟩

open Classical in
private theorem regular {l : List Site} {T : Tiling} (hl : l.Nodup) (h : Joined l T) :
    (net (nodes l T) T).IsRegularOfDegree 3 := by
  let v := nodes l T
  let G := net v T
  intro i
  obtain ⟨hd, he, hh⟩ := links_good h _ (v.get_mem i)
  have heq : (G.neighborFinset i).image v.get = (links T (v.get i)).toFinset := by
    ext x
    rw [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact (net_adj h i j).mp ((G.mem_neighborFinset i j).mp hj)
    · intro hx
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (hh _ hx).1
      exact ⟨j, (G.mem_neighborFinset i j).mpr ((net_adj h i j).mpr hx), rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ (List.nodup_iff_injective_get.mp (distinct_nodes hl T)),
    heq, List.toFinset_card_of_nodup hd, he]

/-! ## The threshold and the port constraints

`Live` describes permissible port selections, not necessarily exact selections. A local witness
may use fewer ports, which can only remove conflicts across the tile boundaries.
-/
private def goal (l : List Site) (T : Tiling) := (l.map fun c => cost (T c)).sum

private def instanceOf (l : List Site) (T : Tiling) : IndependentSetCubicPlanarInstance :=
  ((nodes l T).length, wires (nodes l T) T, goal l T)

private def Live (l : List Site) (T : Tiling) (s : Site → ℕ → Bool) : Prop :=
  ∀ c ∈ l, ok (T c) (s c 0) (s c 1) (s c 2) (s c 3) ∧
    ∀ i ∈ ports (T c), s c i → s (mate c i).1 (mate c i).2 = false

private def Stable (l : List Site) (T : Tiling) (s : Site → ℕ → Bool) : Prop :=
  ∀ v ∈ nodes l T, s v.1 v.2 → ∀ u ∈ links T v, s u.1 u.2 = false

private def tally (s : Site → ℕ → Bool) (v : List Node) := v.countP fun w => s w.1 w.2

private theorem tally_eq (s : Site → ℕ → Bool) (l : List Site) (T : Tiling) :
    tally s (nodes l T) = (l.map fun c => (ids (T c)).countP (s c)).sum := by
  simp [tally, nodes, List.countP_flatMap, Function.comp_def]

private theorem all_tight {f g : Site → ℕ} {l : List Site} (hf : ∀ c ∈ l, f c ≤ g c)
    (ht : (l.map g).sum ≤ (l.map f).sum) : ∀ c ∈ l, g c ≤ f c := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have ha := hf c (by simp)
    have hb : ∀ d ∈ l, f d ≤ g d := fun d hd => hf d (List.mem_cons_of_mem _ hd)
    have hle := List.sum_le_sum hb
    simp only [List.map_cons, List.sum_cons] at ht
    exact List.forall_mem_cons.mpr ⟨by omega, ih hb (by omega)⟩

private theorem signals_of_stable {l : List Site} {T : Tiling} {s : Site → ℕ → Bool}
    (hs : Stable l T s) (hk : goal l T ≤ tally s (nodes l T)) : Live l T s := by
  have hf : ∀ c ∈ l, Free (s c) (rows (T c)) := by
    intro c hc r hr hsel j hj
    apply hs (c, r.1) (mem_nodes.mpr ⟨hc, List.mem_map.mpr ⟨r, hr, rfl⟩⟩) hsel (c, j)
    exact mem_links.mpr (.inl ⟨rfl, List.mem_flatMap.mpr ⟨r, hr, by simpa using hj⟩⟩)
  rw [tally_eq, goal] at hk
  have ht := all_tight (fun c hc => tile_le (hf c hc)) hk
  intro c hc
  refine ⟨tile_sound (hf c hc) (ht c hc), fun i hi hs' => ?_⟩
  exact hs (c, i) (mem_nodes.mpr ⟨hc, (row_check _).2.1 i hi⟩) hs' _
    (mem_links.mpr (.inr ⟨hi, rfl⟩))

private theorem stable_of_signals {l : List Site} {T : Tiling} {s : Site → ℕ → Bool}
    (h : Joined l T) (hs : Live l T s) :
    ∃ a, Stable l T a ∧ goal l T ≤ tally a (nodes l T) := by
  classical
  choose! a ha hk hp using fun c (hc : c ∈ l) => tile_complete (T c) (s c) (hs c hc).1
  refine ⟨a, ?_, ?_⟩
  · rintro ⟨c, i⟩ hv hsel u hu
    have hc : c ∈ l := (mem_nodes.mp hv).1
    rcases mem_links.mp hu with ⟨hc', hj⟩ | ⟨hi, rfl⟩
    · rw [hc']
      obtain ⟨r, hr, hj⟩ := List.mem_flatMap.mp hj
      split at hj
      · rename_i he
        exact ha c hc r hr (he ▸ hsel) _ hj
      · simp at hj
    · obtain ⟨hd, _, hj, _⟩ := h c hc i hi
      apply Bool.eq_false_iff.mpr
      intro hu'
      exact Bool.noConfusion ((hp _ hd _ hj hu').symm.trans ((hs c hc).2 i hi (hp c hc i hi hsel)))
  · rw [tally_eq, goal, List.map_congr_left hk]

private theorem feasible_iff {l : List Site} {T : Tiling} (hl : l.Nodup) (h : Joined l T) :
    IndependentSetCubicPlanarFeasible (instanceOf l T) ↔ ∃ s, Live l T s := by
  classical
  let v := nodes l T
  have inj : Function.Injective v.get := List.nodup_iff_injective_get.mp (distinct_nodes hl T)
  have card (s : Site → ℕ → Bool) :
      (Finset.univ.filter fun i : Fin v.length => s (v.get i).1 (v.get i).2 = true).card =
        tally s v := by
    have heq : (Finset.univ.filter fun i : Fin v.length => s (v.get i).1 (v.get i).2 = true) =
        ((List.finRange v.length).filter fun i => s (v.get i).1 (v.get i).2).toFinset := by
      ext; simp
    rw [heq, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
      ← List.countP_eq_length_filter]
    simpa [tally, Function.comp_def] using
      (List.countP_map (l := List.finRange v.length) (f := v.get)
        (p := fun x => s x.1 x.2)).symm
  change (∃ z : Finset (Fin v.length), goal l T ≤ z.card ∧ (net v T).IsIndepSet ↑z) ↔ _
  constructor
  · rintro ⟨z, hz, hf⟩
    let a : Site → ℕ → Bool := fun c i => decide ((c, i) ∈ z.image v.get)
    have ha (i : Fin v.length) : a (v.get i).1 (v.get i).2 ↔ i ∈ z := by
      simp only [a, Prod.mk.eta, decide_eq_true_eq, Finset.mem_image, inj.eq_iff, exists_eq_right]
    refine ⟨a, signals_of_stable ?_ ?_⟩
    · intro x hx hs y hy
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ((links_good h _ hx).2.2 y hy).1
      have hadj := (net_adj h i j).mpr hy
      exact Bool.eq_false_iff.mpr fun hb => hf ((ha i).mp hs) ((ha j).mp hb) hadj.ne hadj
    · have heq :
          (Finset.univ.filter fun i : Fin v.length => a (v.get i).1 (v.get i).2 = true) = z := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ha]
      rw [← card, heq]; exact hz
  · rintro ⟨s, hs⟩
    obtain ⟨a, ha, hk⟩ := stable_of_signals h hs
    refine ⟨_, (card a).symm ▸ hk, ?_⟩
    intro i hi j hj _ hadj
    have hn := ha _ (v.get_mem i) (Finset.mem_filter.mp hi).2 _ ((net_adj h i j).mp hadj)
    exact Bool.noConfusion (hn.symm.trans (Finset.mem_filter.mp hj).2)

/-! ## Straight-line drawing

Within a tile, test an open segment against a closed one. The first test allows one endpoint
on the other line. The second requires strict separation of both endpoints of the closed segment.
-/
private def coord (t : Tile) (i : ℕ) : Pt := (pts t).getD i (0, 0)
private def side (i : ℕ) : Pt :=
  if i = 0 then (500, 1000) else if i = 1 then (1000, 500)
  else if i = 2 then (500, 0) else (0, 500)

private def turn (a b c : Pt) : ℤ :=
  (b.1 - (a.1 : ℤ)) * (c.2 - (a.2 : ℤ)) - (b.2 - (a.2 : ℤ)) * (c.1 - (a.1 : ℤ))

private def sep (a b c d : Pt) : Bool :=
  let u := turn c d a
  let v := turn c d b
  decide ((0 ≤ u ∧ 0 ≤ v ∧ 0 < u + v) ∨ (u ≤ 0 ∧ v ≤ 0 ∧ u + v < 0)) ||
    decide (0 < turn a b c * turn a b d)

private def segs (t : Tile) := (rows t).flatMap fun r => r.2.map (r.1, ·)

set_option maxHeartbeats 2000000 in
-- Check injectivity on all pairs of local coordinates and bounds on each segment.
private theorem frame_check (t : Tile) :
    (∀ i ∈ ports t, i < 4 ∧ coord t i = side i) ∧
    (∀ i ∈ ids t, (coord t i).1 ≤ 1000 ∧ (coord t i).2 ≤ 1000 ∧
      ∀ j ∈ ids t, coord t i = coord t j → i = j) ∧
    ∀ e ∈ segs t,
      0 < (coord t e.1).1 + (coord t e.2).1 ∧ (coord t e.1).1 + (coord t e.2).1 < 2000 ∧
      0 < (coord t e.1).2 + (coord t e.2).2 ∧ (coord t e.1).2 + (coord t e.2).2 < 2000 := by
  cases t <;> decide +kernel

set_option maxHeartbeats 10000000 in
-- The separation test compares every ordered pair of directed segments in each tile.
private theorem planar_check (t : Tile) :
    ∀ e ∈ segs t, ∀ f ∈ segs t, e = f ∨ e = f.swap ∨
      sep (coord t e.1) (coord t e.2) (coord t f.1) (coord t f.2) = true := by
  cases t <;> decide +kernel

private abbrev Point := ℝ × ℝ
private def base (i : ℕ) : ℝ := 1002 * (i : ℝ)
private def shift (c : Site) (p : Pt) : Point := (base c.1 + p.1, base c.2 + p.2)
private def draw (T : Tiling) (v : Node) := shift v.1 (coord (T v.1) v.2)
private def atTime (a b : Point) (t : ℝ) : Point :=
  (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))
private def area (a b p : Point) : ℝ :=
  (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)

private theorem area_shift (k : Site) (a b c : Pt) :
    area (shift k a) (shift k b) (shift k c) = (turn a b c : ℝ) := by
  simp only [shift, area, turn]
  push_cast
  ring

private theorem area_line (a b c d : Point) (t : ℝ) :
    area a b (atTime c d t) = (1 - t) * area a b c + t * area a b d := by
  simp only [atTime, area]
  ring

private theorem area_self (a b : Point) (t : ℝ) : area a b (atTime a b t) = 0 := by
  simp only [atTime, area]
  ring

private theorem positive_mix {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a + b)
    (ht : 0 < t) (ht' : t < 1) : 0 < (1 - t) * a + t * b := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, mul_zero, zero_add]
    exact mul_pos ht (by linarith)
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h) (mul_nonneg ht.le hb)

private theorem local_separation {a b c d : Pt} (k : Site) (h : sep a b c d = true)
    {t u : ℝ} (ht : 0 < t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    atTime (shift k a) (shift k b) t ≠ atTime (shift k c) (shift k d) u := by
  intro he
  simp only [sep, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · have hh := area_self (shift k c) (shift k d) u
    rw [← he, area_line, area_shift, area_shift] at hh
    rcases h with ⟨ha, hb, hs⟩ | ⟨ha, hb, hs⟩
    · have : 0 < (1 - t) * (turn c d a : ℝ) + t * turn c d b :=
        positive_mix (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hs) ht ht'
      linarith
    · have : 0 < (1 - t) * -(turn c d a : ℝ) + t * -(turn c d b : ℝ) :=
        positive_mix (by exact_mod_cast neg_nonneg.mpr ha) (by exact_mod_cast neg_nonneg.mpr hb)
          (by exact_mod_cast (show 0 < -turn c d a + -turn c d b by omega)) ht ht'
      linarith
  · have hh := area_self (shift k a) (shift k b) t
    rw [he, area_line, area_shift, area_shift] at hh
    have hp : 0 < (turn a b c : ℝ) * turn a b d := by exact_mod_cast h
    have aux (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < (1 - u) * a + u * b := by
      rcases hu.eq_or_lt with h0 | h0
      · simpa [← h0] using ha
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) ha.le) (mul_pos h0 hb)
    rcases mul_pos_iff.mp hp with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact (aux _ _ hc hd).ne' hh
    · linarith [aux _ _ (neg_pos.mpr hc) (neg_pos.mpr hd)]

-- Even strips hold the drawings and odd strips are the gaps between them.
private def line (i : ℕ) : ℝ := base (i / 2) + if i % 2 = 0 then 0 else 1000

private theorem line_even (i : ℕ) : line (2 * i) = base i := by
  simp [line]

private theorem line_odd (i : ℕ) : line (2 * i + 1) = base i + 1000 := by
  simp [line, show (2 * i + 1) / 2 = i by omega]

private theorem base_next (i : ℕ) : base (i + 1) = base i + 1002 := by
  simp only [base, Nat.cast_add, Nat.cast_one]; ring

private theorem line_mono : StrictMono line := by
  apply strictMono_nat_of_lt_succ
  intro i
  rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, ← two_mul, line_even, line_odd]; linarith
  · rw [hk, line_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, line_even, base_next]
    linarith

private def Strip (i : ℕ) (x y : ℝ) :=
  line i ≤ x ∧ x ≤ line (i + 1) ∧ line i ≤ y ∧ y ≤ line (i + 1) ∧
    2 * line i < x + y ∧ x + y < 2 * line (i + 1)

private theorem strip_closed {i : ℕ} {x y t : ℝ} (h : Strip i x y) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    line i ≤ x + t * (y - x) ∧ x + t * (y - x) ≤ line (i + 1) := by
  obtain ⟨hx, hx', hy, hy', _, _⟩ := h
  constructor
  · nlinarith [mul_nonneg ht (sub_nonneg.mpr hy),
      mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hx)]
  · nlinarith [mul_nonneg ht (sub_nonneg.mpr hy'),
      mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hx')]

private theorem strip_id {i j : ℕ} {x y z w t u : ℝ} (h : Strip i x y) (g : Strip j z w)
    (ht : 0 < t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (he : x + t * (y - x) = z + u * (w - z)) : i = j := by
  obtain ⟨hx, hx', hy, hy', hm, hm'⟩ := h
  obtain ⟨ha, hb⟩ := strip_closed g hu hu'
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hh := positive_mix (sub_nonneg.mpr hx') (sub_nonneg.mpr hy') (by linarith) ht ht'
    linarith [line_mono.monotone (show i + 1 ≤ j from hlt)]
  · rfl
  · have hh := positive_mix (sub_nonneg.mpr hx) (sub_nonneg.mpr hy) (by linarith) ht ht'
    linarith [line_mono.monotone (show j + 1 ≤ i from hgt)]

private theorem strip_cell {x y : ℕ} (i : ℕ) (hx : x ≤ 1000) (hy : y ≤ 1000)
    (hm : 0 < x + y) (hm' : x + y < 2000) : Strip (2 * i) (base i + x) (base i + y) := by
  rw [Strip, line_even, line_odd]
  have hx' : (x : ℝ) ≤ 1000 := by exact_mod_cast hx
  have hy' : (y : ℝ) ≤ 1000 := by exact_mod_cast hy
  have hs : 0 < (x : ℝ) + y := by exact_mod_cast hm
  have hs' : (x : ℝ) + y < 2000 := by exact_mod_cast hm'
  refine ⟨by simp, by linarith, by simp, by linarith, by linarith, by linarith⟩

private def Track (T : Tiling) (a b : Point) : Prop :=
  ∃ k : Site, Strip k.1 a.1 b.1 ∧ Strip k.2 a.2 b.2 ∧
    ((∃ c : Site, ∃ e ∈ segs (T c), k = (2 * c.1, 2 * c.2) ∧
       a = shift c (coord (T c) e.1) ∧ b = shift c (coord (T c) e.2)) ∨
     (k.1 % 2 = 1 ∧ k.2 % 2 = 0 ∧ ({a, b} : Set Point) =
       {(line k.1, line k.2 + 500), (line (k.1 + 1), line k.2 + 500)}) ∨
     (k.1 % 2 = 0 ∧ k.2 % 2 = 1 ∧ ({a, b} : Set Point) =
       {(line k.1 + 500, line k.2), (line k.1 + 500, line (k.2 + 1))}))

private theorem track_eq {T : Tiling} {a b c d : Point} (h : Track T a b) (g : Track T c d)
    {t u : ℝ} (ht : 0 < t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (he : atTime a b t = atTime c d u) : ({a, b} : Set Point) = {c, d} := by
  obtain ⟨k, hx, hy, hk⟩ := h
  obtain ⟨l, gx, gy, hl⟩ := g
  have hkl : k = l := Prod.ext (strip_id hx gx ht ht' hu hu' (congrArg Prod.fst he))
    (strip_id hy gy ht ht' hu hu' (congrArg Prod.snd he))
  subst l
  rcases hk with ⟨v, e, he', rfl, rfl, rfl⟩ | ⟨hp, hq, ha⟩ | ⟨hp, hq, ha⟩ <;>
    rcases hl with ⟨w, f, hf, hw, rfl, rfl⟩ | ⟨hr, hs, hb⟩ | ⟨hr, hs, hb⟩
  · have hvw : v = w := by simp only [Prod.mk.injEq] at hw; ext <;> omega
    subst w
    rcases planar_check _ e he' f hf with rfl | rfl | hh
    · rfl
    · exact Set.pair_comm ..
    · exact absurd he (local_separation _ hh ht ht' hu hu')
  all_goals first | exact ha.trans hb.symm | omega | (subst k; omega)

private theorem seg_mem {t : Tile} {i j : ℕ} (h : j ∈ inside t i) : (i, j) ∈ segs t := by
  obtain ⟨r, hr, hj⟩ := List.mem_flatMap.mp h
  split at hj
  · rename_i he
    exact List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨j, hj, by rw [he]⟩⟩
  · simp at hj

private theorem track_inside (T : Tiling) (c : Site) {i j : ℕ} (hi : i ∈ ids (T c))
    (h : j ∈ inside (T c) i) : Track T (draw T (c, i)) (draw T (c, j)) := by
  have hj := ((row_check _).2.2.1 i hi).2.2 j h |>.1
  have a := (frame_check _).2.1 i hi
  have b := (frame_check _).2.1 j hj
  have he := seg_mem h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (frame_check _).2.2 _ he
  exact ⟨(2 * c.1, 2 * c.2), strip_cell _ a.1 b.1 h₁ h₂,
    strip_cell _ a.2.1 b.2.1 h₃ h₄, .inl ⟨c, _, he, rfl, rfl, rfl⟩⟩

private theorem strip_gap (x : ℕ) : Strip (2 * x + 1) (base x + 1000) (base (x + 1)) := by
  rw [Strip, line_odd, show 2 * x + 1 + 1 = 2 * (x + 1) by omega, line_even, base_next]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem strip_mid (x : ℕ) : Strip (2 * x) (base x + 500) (base x + 500) := by
  rw [Strip, line_even, line_odd]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem rev_strip {i : ℕ} {x y : ℝ} (h : Strip i x y) : Strip i y x := by
  obtain ⟨ha, hb, hc, hd, he, hf⟩ := h
  exact ⟨hc, hd, ha, hb, by linarith, by linarith⟩

private theorem across (T : Tiling) (x y : ℕ) :
    let a : Point := (base x + 1000, base y + 500)
    let b : Point := (base (x + 1), base y + 500)
    Track T a b ∧ Track T b a := by
  dsimp only
  have h := strip_gap x
  have g := strip_mid y
  constructor
  · refine ⟨(2 * x + 1, 2 * y), h, g, .inr (.inl ⟨by simp, by simp, ?_⟩)⟩
    simp only [line_odd, line_even, show 2 * x + 1 + 1 = 2 * (x + 1) by omega]
  · refine ⟨(2 * x + 1, 2 * y), rev_strip h, g, .inr (.inl ⟨by simp, by simp, ?_⟩)⟩
    simp only [line_odd, line_even, show 2 * x + 1 + 1 = 2 * (x + 1) by omega]
    exact Set.pair_comm ..

private theorem upward (T : Tiling) (x y : ℕ) :
    let a : Point := (base x + 500, base y + 1000)
    let b : Point := (base x + 500, base (y + 1))
    Track T a b ∧ Track T b a := by
  dsimp only
  have h := strip_mid x
  have g := strip_gap y
  constructor
  · refine ⟨(2 * x, 2 * y + 1), h, g, .inr (.inr ⟨by simp, by simp, ?_⟩)⟩
    simp only [line_odd, line_even, show 2 * y + 1 + 1 = 2 * (y + 1) by omega]
  · refine ⟨(2 * x, 2 * y + 1), h, rev_strip g, .inr (.inr ⟨by simp, by simp, ?_⟩)⟩
    simp only [line_odd, line_even, show 2 * y + 1 + 1 = 2 * (y + 1) by omega]
    exact Set.pair_comm ..

private theorem track_links {l : List Site} {T : Tiling} (h : Joined l T) {v w : Node}
    (hv : v ∈ nodes l T) (hw : w ∈ links T v) : Track T (draw T v) (draw T w) := by
  obtain ⟨⟨x, y⟩, i⟩ := v
  obtain ⟨hc, hi⟩ := mem_nodes.mp hv
  rcases mem_links.mp hw with ⟨he, hj⟩ | ⟨hp, rfl⟩
  · obtain ⟨d, j⟩ := w
    change d = (x, y) at he
    subst d
    exact track_inside T _ hi hj
  · obtain ⟨_, hne, hp', _⟩ := h _ hc i hp
    obtain ⟨hlt, ha⟩ := (frame_check _).1 i hp
    have hb := ((frame_check _).1 _ hp').2
    unfold draw
    dsimp only at ha ⊢
    rw [ha, hb]
    interval_cases i
    · simpa [mate, side, shift] using (upward T x y).1
    · simpa [mate, side, shift] using (across T x y).1
    · have hy : y - 1 + 1 = y := by simp [mate] at hne; omega
      simpa [mate, side, shift, hy] using (upward T x (y - 1)).2
    · have hx : x - 1 + 1 = x := by simp [mate] at hne; omega
      simpa [mate, side, shift, hx] using (across T (x - 1) y).2

private theorem shift_inj {x y a b : ℕ} (ha : a ≤ 1000) (hb : b ≤ 1000)
    (he : base x + a = base y + b) : x = y ∧ a = b := by
  have : 1002 * x + a = 1002 * y + b := by unfold base at he; exact_mod_cast he
  omega

private theorem draw_inj {T : Tiling} {l : List Site} {v w : Node}
    (hv : v ∈ nodes l T) (hw : w ∈ nodes l T) (he : draw T v = draw T w) : v = w := by
  obtain ⟨c, i⟩ := v
  obtain ⟨d, j⟩ := w
  have ha := (frame_check _).2.1 _ (mem_nodes.mp hv).2
  have hb := (frame_check _).2.1 _ (mem_nodes.mp hw).2
  obtain ⟨hx, hx'⟩ := shift_inj (x := c.1) (y := d.1) ha.1 hb.1 (congrArg Prod.fst he)
  obtain ⟨hy, hy'⟩ := shift_inj (x := c.2) (y := d.2) ha.2.1 hb.2.1 (congrArg Prod.snd he)
  have : c = d := Prod.ext hx hy
  subst d
  exact congrArg (c, ·) (ha.2.2 _ (mem_nodes.mp hw).2 (Prod.ext hx' hy'))

private theorem seg_end {T : Tiling} {a b c d p : Point} (h : Track T a b) (g : Track T c d)
    (hne : ({a, b} : Set Point) ≠ {c, d}) (hp : p ∈ SimpleGraph.Segment a b)
    (hq : p ∈ SimpleGraph.Segment c d) : p ∈ ({a, b} : Set Point) := by
  obtain ⟨t, ht, ht', ha, hb⟩ := hp
  obtain ⟨u, hu, hu', hc, hd⟩ := hq
  have he : p = atTime a b t := Prod.ext ha hb
  rcases ht.eq_or_lt with rfl | ht
  · simp [he, atTime]
  rcases ht'.eq_or_lt with rfl | ht'
  · simp [he, atTime]
  exact False.elim (hne (track_eq h g ht ht' hu hu' (he.symm.trans (Prod.ext hc hd))))

private theorem planar {l : List Site} {T : Tiling} (hl : l.Nodup) (h : Joined l T) :
    (net (nodes l T) T).IsPlanar := by
  let v := nodes l T
  let f := draw T ∘ v.get
  have hf : Function.Injective f := fun i j he => (distinct_nodes hl T).get_inj_iff.mp
    (draw_inj (v.get_mem i) (v.get_mem j) he)
  refine .inr ⟨f, hf, fun _ _ he => hf.ne he.ne, ?_⟩
  intro a b c d hab hcd hne p hp
  have h₁ := track_links h (v.get_mem a) ((net_adj h a b).mp hab)
  have h₂ := track_links h (v.get_mem c) ((net_adj h c d).mp hcd)
  have hn : ({f a, f b} : Set Point) ≠ {f c, f d} := by
    intro he
    apply hne
    ext x
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, hf.eq_iff] using Set.ext_iff.mp he (f x)
  exact ⟨seg_end h₁ h₂ hn hp.1 hp.2, seg_end h₂ h₁ hn.symm hp.2 hp.1⟩

/-! ## From dense clauses to tiles

The outer columns force the horizontal ports at either end of a row. At the bottom, neighboring
bends pair up the two columns of each variable. The top stops impose no additional constraint.
-/
private abbrev Bits := List Bool

private def sites (m n : ℕ) : List Site :=
  (List.range (m + 2)).flatMap fun y => (List.range (2 * n + 2)).map (·, y)

private def grid (m n : ℕ) (b : Bits) (c : Site) : Tile :=
  if c.1 = 0 then
    if c.2 = 0 ∨ c.2 = m + 1 then .corner else .left
  else if c.1 = 2 * n + 1 then
    if c.2 = 0 ∨ c.2 = m + 1 then .corner else .right
  else if c.2 = 0 then
    if (c.1 - 1) % 2 = 0 then .bendR else .bendL
  else if c.2 = m + 1 then .stop
  else if b.getD ((c.2 - 1) * (2 * n) + (c.1 - 1)) false then .tap else .cross

private theorem mem_sites {m n : ℕ} {c : Site} :
    c ∈ sites m n ↔ c.1 ≤ 2 * n + 1 ∧ c.2 ≤ m + 1 := by
  obtain ⟨x, y⟩ := c
  simp [sites, Nat.lt_succ_iff, and_comm, and_left_comm, and_assoc]

private theorem sites_nodup (m n : ℕ) : (sites m n).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun c _ => List.nodup_range.map (by simp [Function.Injective]),
    List.nodup_range.pairwise_of_forall_ne ?_⟩
  intro c _ d _ hne x hx hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, _, he⟩ := List.mem_map.mp hy
  exact hne (congrArg Prod.snd he.symm)

private theorem port_iff {m n : ℕ} {b : Bits} {c : Site} (hc : c ∈ sites m n) (i : ℕ) :
    i ∈ ports (grid m n b c) ↔
      (i = 0 ∧ 0 < c.1 ∧ c.1 ≤ 2 * n ∧ c.2 ≤ m) ∨
      (i = 1 ∧ c.1 ≤ 2 * n ∧ c.2 ≤ m ∧ (0 < c.2 ∨ c.1 % 2 = 1)) ∨
      (i = 2 ∧ 0 < c.1 ∧ c.1 ≤ 2 * n ∧ 0 < c.2) ∨
      (i = 3 ∧ 0 < c.1 ∧ c.2 ≤ m ∧ (0 < c.2 ∨ (c.1 % 2 = 0 ∧ c.1 ≤ 2 * n))) := by
  rw [mem_sites] at hc
  unfold grid
  split_ifs <;> simp [ports] <;> omega

private theorem grid_joined (m n : ℕ) (b : Bits) : Joined (sites m n) (grid m n b) := by
  intro c hc i hi
  rw [port_iff hc] at hi
  have hpos := mem_sites.mp hc
  have hd : (mate c i).1 ∈ sites m n := by
    rw [mem_sites]
    rcases hi with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;> simp [mate] <;> omega
  refine ⟨hd, ?_, (port_iff hd _).mpr ?_, ?_⟩ <;>
    rcases hi with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;>
    simp [mate, Prod.ext_iff] <;> omega

private def Sol (m n : ℕ) (b : Bits) :=
  ∃ a : ℕ → Bool, ∀ i < m, ∃ k < 2 * n,
    b.getD (i * (2 * n) + k) false ∧ a (k / 2) = decide (k % 2 = 0)

private def rail (a : ℕ → Bool) (x : ℕ) :=
  decide (a ((x - 1) / 2) = decide ((x - 1) % 2 = 0))

private def signal (m : ℕ) (a : ℕ → Bool) (k : ℕ → ℕ) (c : Site) (i : ℕ) : Bool :=
  if i = 0 then !(rail a c.1)
  else if i = 2 then decide (c.2 ≤ m) && rail a c.1
  else if c.2 = 0 then rail a c.1
  else if i = 1 then decide (c.1 < k (c.2 - 1) + 1)
  else decide (k (c.2 - 1) + 1 < c.1)

private theorem rail_pair (a : ℕ → Bool) {x : ℕ} (hx : x % 2 = 1) :
    rail a (x + 1) = !rail a x := by
  have e : (x - 1) / 2 = x / 2 := by omega
  have r : (x - 1) % 2 = 0 := by omega
  simp [rail, e, hx, r]

private theorem signal_links {m n : ℕ} {b : Bits} (a : ℕ → Bool) (k : ℕ → ℕ)
    {c : Site} (hc : c ∈ sites m n) (i : ℕ) (hi : i ∈ ports (grid m n b c))
    (hs : signal m a k c i) : signal m a k (mate c i).1 (mate c i).2 = false := by
  obtain ⟨x, y⟩ := c
  rw [port_iff hc] at hi
  dsimp only at hi
  rcases hi with ⟨rfl, _⟩ | ⟨rfl, _, _, h⟩ | ⟨rfl, _, _, h⟩ | ⟨rfl, hx, _, h⟩
  · simp [signal] at hs
    simp [mate, signal, hs]
  · by_cases hy : y = 0
    · have hx : x % 2 = 1 := by omega
      simpa [signal, mate, hy, rail_pair a hx] using hs
    · simp [signal, mate, hy] at hs ⊢
      omega
  · have hv : y ≤ m ∧ rail a x := by simpa [signal] using hs
    simp [signal, mate, hv.2]
  · by_cases hy : y = 0
    · have hx' : (x - 1) % 2 = 1 := by omega
      have he := rail_pair a hx'
      rw [Nat.sub_add_cancel hx] at he
      simpa [signal, mate, hy, he] using hs
    · simp [signal, mate, hy] at hs ⊢
      omega

private theorem live_of_sol {m n : ℕ} {b : Bits} (h : Sol m n b) :
    ∃ s, Live (sites m n) (grid m n b) s := by
  obtain ⟨a, ha⟩ := h
  choose! k hk hb hv using ha
  refine ⟨signal m a k, ?_⟩
  rintro ⟨x, y⟩ hc
  refine ⟨?_, signal_links a k hc⟩
  rw [mem_sites] at hc
  dsimp only at hc
  by_cases hy : y = 0
  · simp [grid, signal, hy]
    split_ifs <;> simp [ok]
  by_cases hy' : y = m + 1
  · simp [grid, signal, hy']
    split_ifs <;> simp [ok]
  have hrow : y - 1 < m := by omega
  have hm : y ≤ m := by omega
  have hcol := hk (y - 1) hrow
  by_cases hx : x = k (y - 1) + 1
  · have hr : rail a x = true := by simp [rail, hx, hv _ hrow]
    have hne : x ≠ 2 * n + 1 := by omega
    have hx' : x ≠ 0 := by omega
    simp [grid, hx', hne, hy, hy', signal, hr, hm, -List.getD_eq_getElem?_getD,
      show x - 1 = k (y - 1) by omega, hb _ hrow, ok]
  · cases hr : rail a x <;> simp [grid, signal, hy, hy', hm, hr] <;>
      split_ifs <;> simp [ok] <;> omega

-- An east port forces the next west port off. Some tap must break this chain before the
-- right boundary. Its south port forces south ports all the way back to the bottom bends.
section Soundness

variable {m n : ℕ} {b : Bits} {s : Site → ℕ → Bool} (h : Live (sites m n) (grid m n b) s)
include h

private theorem cell_ok {x y : ℕ} (hx : 0 < x) (hx' : x ≤ 2 * n)
    (hy : 0 < y) (hy' : y ≤ m) :
    (s (x, y) 0 ∨ s (x, y) 2) ∧
      (s (x, y) 1 ∨ s (x, y) 3 ∨
        (b.getD ((y - 1) * (2 * n) + (x - 1)) false ∧ s (x, y) 2)) := by
  have ht := (h (x, y) (mem_sites.mpr (by dsimp; omega))).1
  simp only [grid, show x ≠ 0 by omega, show x ≠ 2 * n + 1 by omega, show y ≠ 0 by omega,
    show y ≠ m + 1 by omega, ↓reduceIte] at ht
  split at ht <;> simp [ok] at ht <;> grind

private theorem row_hit {y : ℕ} (hy : 0 < y) (hy' : y ≤ m) :
    ∃ x, 0 < x ∧ x ≤ 2 * n ∧ b.getD ((y - 1) * (2 * n) + (x - 1)) false ∧ s (x, y) 2 := by
  by_contra! hno
  have east : ∀ x ≤ 2 * n, s (x, y) 1 = true := by
    intro x hx
    induction x with
    | zero =>
      have ht := (h (0, y) (mem_sites.mpr (by dsimp; omega))).1
      simpa [grid, ok, show y ≠ 0 by omega, show y ≠ m + 1 by omega] using ht
    | succ x ih =>
      have hp : (x, y) ∈ sites m n := mem_sites.mpr (by dsimp; omega)
      have hw : s (x + 1, y) 3 = false :=
        (h _ hp).2 1 ((port_iff hp _).mpr (by dsimp; omega)) (ih (by omega))
      rcases (cell_ok h (Nat.succ_pos _) hx hy hy').2 with he | hs | ⟨hb, hs⟩
      · exact he
      · simp [hw] at hs
      · have := hno _ (Nat.succ_pos _) hx hb
        simp_all
  have hm : (2 * n, y) ∈ sites m n := mem_sites.mpr (by dsimp; omega)
  have hw : s (2 * n + 1, y) 3 = false :=
    (h _ hm).2 1 ((port_iff hm _).mpr (by dsimp; omega)) (east _ le_rfl)
  have ht := (h (2 * n + 1, y) (mem_sites.mpr (by dsimp; omega))).1
  simp [grid, ok, show y ≠ 0 by omega, show y ≠ m + 1 by omega, hw] at ht

private theorem bottom {x y : ℕ} (hx : 0 < x) (hx' : x ≤ 2 * n) (hy : 0 < y)
    (hy' : y ≤ m) (hs : s (x, y) 2) : s (x, 0) 0 = false := by
  induction y with
  | zero => omega
  | succ y ih =>
    have hp : (x, y + 1) ∈ sites m n := mem_sites.mpr (by dsimp; omega)
    have hn : s (x, y) 0 = false :=
      (h _ hp).2 2 ((port_iff hp _).mpr (by dsimp; omega)) hs
    by_cases hy0 : y = 0
    · exact hy0 ▸ hn
    · apply ih (by omega) (by omega)
      exact (cell_ok h hx hx' (by omega : 0 < y) (by omega)).1.resolve_left (by simp [hn])

private theorem both_bottom {j : ℕ} (hj : j < n) (hs : s (2 * j + 2, 0) 0 = false) :
    s (2 * j + 1, 0) 0 = true := by
  have ha : (2 * j + 1, 0) ∈ sites m n := mem_sites.mpr (by dsimp; omega)
  have hb : (2 * j + 2, 0) ∈ sites m n := mem_sites.mpr (by dsimp; omega)
  have hl := (h _ ha).1
  have hr := (h _ hb).1
  have e₁ : grid m n b (2 * j + 1, 0) = .bendR := by
    unfold grid; dsimp; split_ifs <;> first | rfl | omega
  have e₂ : grid m n b (2 * j + 2, 0) = .bendL := by
    unfold grid; dsimp; split_ifs <;> first | rfl | omega
  rw [e₁] at hl
  rw [e₂] at hr
  simp only [ok, hs, Bool.false_or, Bool.or_eq_true] at hl hr
  refine hl.resolve_right fun he => ?_
  have hw : s (2 * j + 2, 0) 3 = false := (h _ ha).2 1 (by rw [e₁]; decide) he
  simp [hw] at hr

private theorem sol_of_live : Sol m n b := by
  refine ⟨fun j => !s (2 * j + 1, 0) 0, fun i hi => ?_⟩
  obtain ⟨x, hx, hx', hb, hs⟩ := row_hit h (Nat.succ_pos i) hi
  have hn := bottom h hx hx' (Nat.succ_pos i) hi hs
  refine ⟨x - 1, by omega, hb, ?_⟩
  dsimp only
  by_cases he : (x - 1) % 2 = 0
  · rw [show 2 * ((x - 1) / 2) + 1 = x by omega, hn]
    simp [he]
  · have ht := both_bottom h (j := (x - 1) / 2) (by omega) (by
      rw [show 2 * ((x - 1) / 2) + 2 = x by omega]; exact hn)
    simp [ht, he]

end Soundness

private theorem dense_iff {φ : DenseSAT.CNF} {n : ℕ} (hl : ∀ c ∈ φ, c.length ≤ n) :
    (∃ a, DenseSAT.cnfSat φ a) ↔ Sol φ.length n (paddedBits n φ) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun j => a.getD j false, fun i hi => ?_⟩
    obtain ⟨j, b, hc, hb⟩ := ha φ[i] (List.getElem_mem hi)
    have hj : j < n :=
      ((List.getElem?_eq_some_iff.mp hc).choose).trans_le (hl _ (List.getElem_mem hi))
    cases b
    · refine ⟨2 * j + 1, by omega, (getD_paddedBits hl hi (by omega)).mpr ?_, ?_⟩ <;>
        simp [List.getD_eq_getElem?_getD, show (2 * j + 1) / 2 = j by omega, hc, hb]
    · refine ⟨2 * j, by omega, (getD_paddedBits hl hi (by omega)).mpr ?_, ?_⟩ <;>
        simp [List.getD_eq_getElem?_getD, hc, hb]
  · rintro ⟨a, ha⟩
    refine ⟨(List.range n).map a, fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨k, hk, he, hv⟩ := ha i hi
    refine ⟨k / 2, _, (getD_paddedBits hl hi hk).mp he, ?_⟩
    simp [show k / 2 < n by omega, hv]

/-! ## Polynomial time on the actual encodings

Two finite-state scans split off each unary header. The enumerations below range over lengths
of lists, including the quadratic scan for edges. Tile tables are fixed constants.
-/
private def front (x : Bits) : Bits :=
  StreamScan.scan (fun (q b : Bool) => (q && b, if q && b then [true] else []))
    (fun _ => []) true x

private def after (x : Bits) : Bits :=
  StreamScan.scan (fun (q b : Bool) => (q && b, if q then [] else [b])) (fun _ => []) true x

private theorem header_eq (i : ℕ) (x : Bits) :
    front (List.replicate i true ++ false :: x) = List.replicate i true ∧
    after (List.replicate i true ++ false :: x) = x := by
  induction i with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, front, after, StreamScan.scan,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    induction x with
    | nil => simp [StreamScan.scan]
    | cons b x ih => simp [StreamScan.scan, -Bool.and_eq_true, ih]
  | succ i ih => simpa [List.replicate_succ, front, after, StreamScan.scan] using ih

private abbrev Input := Bits × Bits × Bits
private def parse (b : Bits) : Input := (front (after b), front b, after (after b))
private def encodeGrid (p : Input) := instanceOf (sites p.1.length p.2.1.length)
  (grid p.1.length p.2.1.length p.2.2)

private def reduce (w : Bits) : Bits := bitEncode (encodeGrid (parse (padDense w)))

section Poly

open PolyRaw
variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem raw_branch {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : PolyRaw (fun a => decide (p a))) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => if p a then f a else g a) := by
  simpa using PolyRaw.ite hp hf hg

private theorem raw_eq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) := (hf.pair hg).comp natEq

private theorem raw_or {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : PolyRaw (fun a => decide (p a))) (hq : PolyRaw (fun a => decide (q a))) :
    PolyRaw (fun a => decide (p a ∨ q a)) := by
  simpa using boolOp (· || ·) hp hq

private theorem raw_and {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : PolyRaw (fun a => decide (p a))) (hq : PolyRaw (fun a => decide (q a))) :
    PolyRaw (fun a => decide (p a ∧ q a)) := by
  simpa using boolOp (· && ·) hp hq

private theorem raw_siteEq {f g : α → Site} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) := by
  simpa [Prod.ext_iff] using raw_and (raw_eq (hf.comp fst) (hg.comp fst))
    (raw_eq (hf.comp snd) (hg.comp snd))

private theorem raw_nodeEq {f g : α → Node} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) := by
  simpa [Prod.ext_iff] using raw_and (raw_siteEq (hf.comp fst) (hg.comp fst))
    (raw_eq (hf.comp snd) (hg.comp snd))

private theorem raw_mem [DecidableEq β] {f : α → β} {g : α → List β}
    (hg : PolyRaw g) (he : PolyRaw (fun p : α × β => decide (f p.1 = p.2))) :
    PolyRaw (fun a => decide (f a ∈ g a)) := by
  have hh := listFlatMap (f := fun a y => if f a = y then [true] else []) hg
    (raw_branch he (const [true]) nil)
  refine (((const 0).pair (hh.comp length)).comp natLt).congr ?_
  intro a
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, List.length_pos_iff,
    ne_eq, List.flatMap_eq_nil_iff]
  simp

private theorem raw_getD {f : α → Bits} {g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => (f a).getD (g a) false) := by
  refine (((hf.pair hg).comp dropTakeOne).comp
    (of_bits (FrameLoop.polyHead polyId))).congr ?_
  intro a
  simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_drop]

private theorem raw_tile (f : Tile → β) {p : α → Input} {c : α → Site}
    (hp : PolyRaw p) (hc : PolyRaw c) :
    PolyRaw (fun a => f (grid (p a).1.length (p a).2.1.length (p a).2.2 (c a))) := by
  have hm := (hp.comp fst).comp length
  have hn := (hp.comp snd_fst).comp length
  have hx := hc.comp fst
  have hy := hc.comp snd
  have hr := (const 2).natMul hn
  have h₀ := raw_eq hy (const 0)
  have h₁ := raw_eq hy (hm.natAdd (const 1))
  have hb := raw_or h₀ h₁
  have hsub := hx.natSub (const 1)
  have hmod : PolyRaw (fun a => ((c a).1 - 1) % 2) := (hsub.pair (const 2)).comp
    BinaryNatArith.natMod_raw
  have hg := raw_getD (hp.comp snd_snd)
    (((hy.natSub (const 1)).natMul hr).natAdd hsub)
  simp only [grid, apply_ite f]
  exact raw_branch (raw_eq hx (const 0)) (raw_branch hb (const _) (const _))
    (raw_branch (raw_eq hx (hr.natAdd (const 1))) (raw_branch hb (const _) (const _))
      (raw_branch h₀ (raw_branch (raw_eq hmod (const 0)) (const _) (const _))
        (raw_branch h₁ (const _) (PolyRaw.ite hg (const _) (const _)))))

private theorem raw_mate {c : α → Site} {i : α → ℕ} (hc : PolyRaw c) (hi : PolyRaw i) :
    PolyRaw (fun a => mate (c a) (i a)) := by
  have hx := hc.comp fst
  have hy := hc.comp snd
  exact raw_branch (raw_eq hi (const 0)) ((hx.pair (hy.natAdd (const 1))).pair (const 2))
    (raw_branch (raw_eq hi (const 1)) (((hx.natAdd (const 1)).pair hy).pair (const 3))
      (raw_branch (raw_eq hi (const 2)) ((hx.pair (hy.natSub (const 1))).pair (const 0))
        (((hx.natSub (const 1)).pair hy).pair (const 1))))

private def pattern (p : Input) := grid p.1.length p.2.1.length p.2.2
private def board (p : Input) := sites p.1.length p.2.1.length

private theorem raw_links {p : α → Input} {v : α → Node} (hp : PolyRaw p) (hv : PolyRaw v) :
    PolyRaw (fun a => links (pattern (p a)) (v a)) := by
  have hc := hv.comp fst
  have hi := hv.comp snd
  have ht := raw_tile rows hp hc
  have hports := raw_tile ports hp hc
  have hinner : PolyRaw (fun a => inside (pattern (p a) (v a).1) (v a).2) :=
    listFlatMap (f := fun a (r : Row) => if (v a).2 = r.1 then r.2 else []) ht
      (raw_branch (raw_eq (fst.comp hi) snd_fst) snd_snd nil)
  exact append (listMap (f := fun a j => ((v a).1, j)) hinner ((fst.comp hc).pair snd))
    (raw_branch (raw_mem hports (raw_eq (fst.comp hi) snd)) (singleton (raw_mate hc hi)) nil)

private theorem raw_wire {p : α → Input} {a b : α → Node × ℕ}
    (hp : PolyRaw p) (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun u => wire (a u) (b u) (pattern (p u))) := by
  have hl := raw_links hp (ha.comp fst)
  have hm := raw_mem (f := fun u => (b u).1) hl (raw_nodeEq (fst.comp (hb.comp fst)) snd)
  exact raw_branch (raw_and (((ha.comp snd).pair (hb.comp snd)).comp natLt) hm)
    (singleton ((ha.comp snd).pair (hb.comp snd))) nil

private theorem raw_board : PolyRaw board := by
  have hY : PolyRaw (fun p : Input => List.range (p.1.length + 2)) := by
    simpa using (append (fst (α := Bits) (β := Bits × Bits))
      (const [true, true])).comp rangeLength
  have hX : PolyRaw (fun p : Input => List.range (2 * p.2.1.length + 2)) := by
    have hh : PolyRaw (fun p : Input => p.2.1) := snd_fst
    simpa [two_mul, Nat.add_assoc] using
      (append (append hh hh) (const [true, true])).comp rangeLength
  exact listFlatMap (f := fun p y => (List.range (2 * p.2.1.length + 2)).map (·, y)) hY
    (listMap (f := fun p x => (x, p.2)) (fst.comp hX) (snd.pair (fst.comp snd)))

private theorem raw_nodes : PolyRaw (fun p => nodes (board p) (pattern p)) := by
  exact listFlatMap (f := fun p c => (ids (pattern p c)).map (c, ·)) raw_board
    (listMap (f := fun p i => (p.2, i)) (raw_tile ids fst snd) ((fst.comp snd).pair snd))

private theorem raw_goal : PolyRaw (fun p => goal (board p) (pattern p)) := by
  have hh := listFlatMap (f := fun p c => List.replicate (cost (pattern p c)) true) raw_board
    (raw_tile (fun t => List.replicate (cost t) true) fst snd)
  exact (hh.comp length).congr (fun p => by simp [List.length_flatMap, goal])

private theorem raw_grid : PolyRaw encodeGrid := by
  have hz := raw_nodes.comp zipIdx
  have he : PolyRaw (fun p => wires (nodes (board p) (pattern p)) (pattern p)) :=
    listFlatMap (f := fun p a => (nodes (board p) (pattern p)).zipIdx.flatMap
      fun b => wire a b (pattern p)) hz
      (listFlatMap (f := fun p b => wire p.2 b (pattern p.1)) (fst.comp hz)
        (raw_wire (fst.comp fst) (fst.comp snd) snd))
  exact (raw_nodes.comp length).pair (he.pair raw_goal)

end Poly

private theorem poly_reduce : IsPolyTime reduce := by
  have hf : PolyRaw front := PolyRaw.of_bits (StreamScan.polyScan _ _ _)
  have ha : PolyRaw after := PolyRaw.of_bits (StreamScan.polyScan _ _ _)
  have hp : PolyRaw parse := (ha.comp hf).pair (hf.pair (ha.comp ha))
  have henc := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
    (α := IndependentSetCubicPlanarInstance)
  have hh := isPolyTime_padDense.comp ((hp.comp raw_grid).isPolyTime.comp henc)
  unfold reduce
  simpa only [Function.comp_def] using hh

/-! ## Correctness on every bit string -/
private theorem formed {l : List Site} {T : Tiling} (hl : l.Nodup) (h : Joined l T) (hn : l ≠ []) :
    WellFormed (instanceOf l T) := by
  refine ⟨⟨wires_unique .., ?_⟩, regular hl h, planar hl h, ?_, ?_⟩
  · rintro ⟨i, j⟩ he
    obtain ⟨hlt, hi, hj, _⟩ := mem_wires.mp he
    exact ⟨hi, hj, hlt.ne, fun hr => (not_lt_of_ge hlt.le) (mem_wires.mp hr).1⟩
  · change 0 < goal l T
    obtain ⟨c, r, rfl⟩ := List.exists_cons_of_ne_nil hn
    simp only [goal, List.map_cons, List.sum_cons]
    exact Nat.add_pos_left (row_check _).2.2.2.1 _
  · change goal l T ≤ (nodes l T).length
    simp only [goal, nodes, List.length_flatMap, List.length_map]
    exact List.sum_le_sum fun c _ => (row_check _).2.2.2.2

private theorem grid_spec (p : Input) : WellFormed (encodeGrid p) ∧
    (independentSetCubicPlanarDec (bitEncode (encodeGrid p)) ↔
      Sol p.1.length p.2.1.length p.2.2) := by
  have hl := sites_nodup p.1.length p.2.1.length
  have h := grid_joined p.1.length p.2.1.length p.2.2
  have hm : (0, 0) ∈ sites p.1.length p.2.1.length := mem_sites.mpr (by simp)
  have hf := formed hl h (List.ne_nil_of_mem hm)
  refine ⟨hf, ?_⟩
  simp only [independentSetCubicPlanarDec, bitDecode_bitEncode, decide_eq_true_eq, encodeGrid,
    hf, true_and, feasible_iff hl h]
  exact ⟨fun ⟨_, hs⟩ => sol_of_live hs, live_of_sol⟩

private theorem correct (w : Bits) :
    DenseSAT.denseSatDec w = independentSetCubicPlanarDec (reduce w) := by
  rw [Bool.eq_iff_iff, reduce, (grid_spec _).2]
  simp only [DenseSAT.denseSatDec, decide_eq_true_eq]
  change (∃ a, DenseSAT.cnfSat (DenseSAT.decodeCNF w) a) ↔ _
  by_cases he : DenseSAT.decodeCNF w = []
  · have hp : parse (padDense w) = ([], [], []) := by simp [padDense, he]; rfl
    rw [hp, he]
    simp [DenseSAT.cnfSat, Sol]
  · have hp : parse (padDense w) = (List.replicate (DenseSAT.decodeCNF w).length true,
        List.replicate (w.length / 2) true, paddedBits (w.length / 2) (DenseSAT.decodeCNF w)) := by
      simp only [parse, padDense, List.isEmpty_iff, he, ↓reduceIte, (header_eq _ _).1,
        (header_eq _ _).2]
    rw [hp]
    simp only [List.length_replicate]
    exact dense_iff (decodeCNF_clause_length_le w)

/-- SAT has a polynomial-time many-one reduction to any decision problem `L` that agrees with
INDEPENDENT SET on the canonical encodings of all well-formed cubic planar instances. There is
no condition on `L` outside these encodings. -/
public theorem satDec_polyManyOneRed_of_agree {L : DecisionProblem}
    (hL : ∀ i, WellFormed i → independentSetCubicPlanarDec (bitEncode i) = L (bitEncode i)) :
    PolyManyOneRed Cslib.CookLevin.satDec L :=
  (CookLevin.Hardness.denseSatDec_npHard Cslib.CookLevin.satDec
    SatVerifier.Machine.cook_levin_SAT_np_complete.1).trans
      ⟨reduce, poly_reduce, fun w => (correct w).trans (hL _ (grid_spec (parse (padDense w))).1)⟩

/-- **SAT reduces to INDEPENDENT SET on cubic planar graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT20], comment; Mohar (2001),
Theorem 4.1(a). -/
public theorem satDec_polyManyOneRed_independentSetCubicPlanar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec independentSetCubicPlanarDec :=
  satDec_polyManyOneRed_of_agree fun _ _ => rfl

end MetaMathlibExt.Complexity.NPComplete.IndependentSetCubicPlanar
