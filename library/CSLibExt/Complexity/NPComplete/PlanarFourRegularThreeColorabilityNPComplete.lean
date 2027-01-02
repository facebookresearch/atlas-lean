/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PlanarFourRegularThreeColorabilityDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Axes
import CSLibExt.Complexity.NPComplete.PlanarDegreeFourThreeColorabilityPlanarDegreeFourThreeColorabilityMemNP
import CSLibExt.Computability.Complexity.NPClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# PLANAR 4-REGULAR GRAPH 3-COLORABILITY is NP-complete

This module proves `planarFourRegularThreeColorability_npComplete`: it is NP-complete to decide
whether a planar graph in which every vertex has degree 4 is 3-colorable.

## Hardness

SAT reduces to 3-colorability of a graph given by an edge list `(u₁, v₁), …, (uₖ, vₖ)`
(`GraphColoring.Hardness`). The *items* are the `m = 2k` numbers `u₁, v₁, …, uₖ, vₖ`. The output
graph is a grid of `(m + 1) × (m + 1)` *tiles*, through which the color of each item travels as a
signal. The signal of item `c` starts in row `0` of column `c`, goes up to row `c + 1`, turns there
and goes to the right until the last column. So the signals of two items `i < c` meet once, in row
`i + 1` of column `c`. The tile there is a `differ` if the two numbers form an edge, and a `cross`
otherwise. For the edges `(0, 1)` and `(2, 3)`, the rows from the top to the bottom are

```
    idle     idle     idle     turn     stop
    idle     idle     turn     differ   stop
    idle     turn     cross    cross    stop
    turn     differ   cross    cross    stop
    start    start    start    start    idle
```

Two items with the same number can get different colors. This does no harm: every pair of items is
compared, so each vertex of the given graph can take the color of the first item with its number.

* **Tiles.** Each tile has 25 vertices of its own, with the labels `2, …, 26`. Vertex `25` is its
  port on the right side, and vertex `26` its port on the upper side. The labels `0` and `1` are no
  new vertices: they are vertex `25` of the tile to the left and vertex `26` of the tile below.
* **Degrees.** Inside its tile an own vertex has degree 4. The exceptions are the ports that send a
  signal to the next tile: they have two edges in each of the two tiles (`inc_spec`).
* **Planarity.** All tiles are drawn in a square of side 12, with their vertices at integer points
  and the ports in the middle of the sides (`spots`). A finite computation compares the edges of one
  tile (`tile_parted`), and the sides of the squares separate those of different tiles.
* **Colors.** A search through all proper 3-colorings of the tiles `cross` and `differ` shows that
  they pass both signals on, and that the two signals in a `differ` have different colors
  (`crossing`). In a `turn`, a strip of triangles passes the signal on (`turn_sound`). Conversely,
  explicit colorings (`paint`) show that the tiles add no other condition.

## Membership in NP

A graph with `n` vertices, all of degree at most 4, is 4-regular exactly when it has `2n` edges
(`regular_iff`). So the problem is the intersection of PLANAR GRAPH 3-COLORABILITY (maximum degree
4), which is in NP, with a problem in P.

Source:
D. P. Dailey, "Uniqueness of colorability and colorability of planar 4-regular graphs are
NP-complete", Discrete Mathematics 30(3) (1980), 289-293, doi:10.1016/0012-365X(80)90236-8.

The theorem is formalized here with the construction above. Its tiles `cross` and `differ` were
found by a computer search. The paper was not consulted, and the formalization makes no claim of
independence or priority.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PlanarFourRegularThreeColorability

open PlanarDegreeFourThreeColorability (PlanarDegreeFourThreeColorabilityInstance Graph)
open Cslib.Complexity.Karp (edgeGraph)

/-! ### The tiles

A tile is a list of edges `(a, b)` with `a < b` between the labels `0, …, 26`. -/

private def shift (l : ℕ) (T : List (ℕ × ℕ)) : List (ℕ × ℕ) := T.map fun e => (l + e.1, l + e.2)

-- The octahedron on the labels `l, …, l + 5`. Only `l + i` and `l + i + 3` are not joined.
private def octa (l : ℕ) : List (ℕ × ℕ) :=
  shift l [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (3, 4), (3, 5),
    (4, 5)]

-- A strip of three triangles on the labels `l, …, l + 4`.
private def strip (l : ℕ) : List (ℕ × ℕ) :=
  shift l [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4)]

-- An octahedron in which a path through the label `26` replaces one edge.
private def cap (l : ℕ) : List (ℕ × ℕ) :=
  (octa l).erase (l + 1, l + 2) ++ [(l + 1, 26), (l + 2, 26)]

private def idle : List (ℕ × ℕ) := cap 2 ++ cap 8 ++ octa 14 ++ octa 20

private def start : List (ℕ × ℕ) := cap 2 ++ octa 8 ++ octa 14 ++ octa 20

private def stop : List (ℕ × ℕ) :=
  cap 2 ++ cap 8 ++ (octa 14).erase (16, 17) ++ [(0, 16), (0, 17)] ++ octa 20

private def turn : List (ℕ × ℕ) :=
  cap 2 ++ cap 8 ++ (octa 14).erase (16, 17) ++ [(1, 20), (1, 21)] ++ strip 20 ++
    [(23, 25), (24, 25), (16, 20), (17, 24)]

private def cross : List (ℕ × ℕ) :=
  [(0, 2), (0, 6)] ++ strip 2 ++ [(5, 9), (6, 9), (2, 7), (3, 11), (9, 14), (9, 18)] ++
  [(1, 7), (1, 8), (7, 8), (7, 10), (8, 10), (10, 11), (10, 12), (11, 12), (11, 13), (12, 13),
    (13, 14), (13, 15), (14, 15), (14, 16), (15, 16), (16, 18), (16, 19), (18, 19), (18, 26),
    (19, 26)] ++
  [(8, 17), (12, 17), (15, 23), (19, 24), (17, 20), (17, 21)] ++ strip 20 ++ [(20, 25), (24, 25)]

private def differ : List (ℕ × ℕ) :=
  [(0, 2), (0, 6)] ++ strip 2 ++ [(2, 7), (3, 7), (5, 8), (6, 8)] ++
  [(1, 7), (1, 9), (7, 9), (9, 10), (9, 12), (8, 10), (8, 11), (10, 11), (10, 12), (11, 13),
    (11, 26), (13, 26)] ++
  [(12, 14), (12, 15), (13, 17), (13, 18)] ++ strip 14 ++ [(14, 25), (18, 25)] ++ octa 19

private def tiles : List (List (ℕ × ℕ)) := [idle, start, stop, turn, cross, differ]

private def tile (k : ℕ) : List (ℕ × ℕ) := tiles.getD k []

-- The kinds of tiles in which a signal enters at port `0`, in which a signal enters at port `1` and
-- one leaves at port `25`, and in which a signal leaves at port `26`.
private abbrev West (k : ℕ) : Prop := k = 2 ∨ 4 ≤ k
private abbrev East (k : ℕ) : Prop := 3 ≤ k
private abbrev North (k : ℕ) : Prop := k = 1 ∨ 4 ≤ k

-- The larger label of an edge is an own vertex. The labels `0` and `1` occur only in the tiles in
-- which a signal enters there.
private theorem tile_spec : ∀ k < 6, ∀ e ∈ tile k,
    e.1 < e.2 ∧ 2 ≤ e.2 ∧ e.2 < 27 ∧ (e.1 = 0 → West k) ∧ (e.1 = 1 → East k) := by
  decide +kernel

-- The labels joined to the label `p`.
private def inc (k p : ℕ) : List ℕ :=
  (tile k).flatMap fun e => if e.1 = p then [e.2] else if e.2 = p then [e.1] else []

-- The degrees inside a tile.
private theorem inc_spec : ∀ k < 6, ∀ p < 27, (inc k p).Nodup ∧ (inc k p).length =
    if p = 0 then if West k then 2 else 0 else if p = 1 then if East k then 2 else 0
    else if p = 25 ∧ East k ∨ p = 26 ∧ North k then 2 else 4 := by
  decide +kernel

private theorem mem_inc {k a b : ℕ} (hk : k < 6) :
    b ∈ inc k a ↔ (a, b) ∈ tile k ∨ (b, a) ∈ tile k := by
  simp only [inc, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, h⟩
    split_ifs at h with h1 h2
    · rw [List.mem_singleton] at h
      exact Or.inl (by rw [← h1, h]; exact he)
    · rw [List.mem_singleton] at h
      exact Or.inr (by rw [← h2, h]; exact he)
    · simp at h
  · rintro (h | h)
    · exact ⟨_, h, by simp⟩
    · exact ⟨_, h, by simp [(tile_spec k hk _ h).1.ne]⟩

-- An edge joins two own vertices, or an own vertex to a port at which a signal enters.
private theorem inc_port {k a b : ℕ} (hk : k < 6) (hb : b ∈ inc k a) :
    b < 27 ∧ (a = 0 → 2 ≤ b ∧ West k) ∧ (a = 1 → 2 ≤ b ∧ East k) ∧ (b = 0 → West k) ∧
      (b = 1 → East k) := by
  rcases (mem_inc hk).1 hb with h | h <;> obtain ⟨h1, h2, h3, h4, h5⟩ := tile_spec _ hk _ h <;>
    dsimp only at * <;> omega

/-! ### The grid -/

-- The kind of the tile in row `r` and column `c` of the grid for `m` items, as a position in
-- `tiles`. For `i < c`, the Boolean `A i c` says whether the items `i` and `c` form an edge.
private def kind (m : ℕ) (A : ℕ → ℕ → Bool) (r c : ℕ) : ℕ :=
  if r = 0 then if c < m then 1 else 0
  else if c + 1 < r then 0
  else if c + 1 = r then 3
  else if c < m then if A (r - 1) c then 5 else 4
  else 2

-- A vertex of the grid, given by its row, its column and its label.
private abbrev Site := ℕ × ℕ × ℕ
private abbrev InGrid (m : ℕ) (s : Site) : Prop :=
  s.1 ≤ m ∧ s.2.1 ≤ m ∧ 2 ≤ s.2.2 ∧ s.2.2 < 27

-- The vertex that the label `p` stands for in the tile of row `r` and column `c`.
private def site (r c p : ℕ) : Site :=
  if p = 0 then (r, c - 1, 25) else if p = 1 then (r - 1, c, 26) else (r, c, p)

-- The number of a vertex in a grid with `w` columns, and the vertex with a given number.
private def num (w : ℕ) (s : Site) : ℕ := 25 * (s.1 * w + s.2.1) + (s.2.2 - 2)
private def ofNum (w v : ℕ) : Site := (v / 25 / w, v / 25 % w, v % 25 + 2)

-- The edges of the grid. By `dedup`, none of them is listed twice.
private def edges (m : ℕ) (A : ℕ → ℕ → Bool) : List (ℕ × ℕ) :=
  ((List.range (m + 1)).flatMap fun r => (List.range (m + 1)).flatMap fun c =>
    (tile (kind m A r c)).map fun e =>
      (num (m + 1) (site r c e.1), num (m + 1) (site r c e.2))).dedup

private def output (m : ℕ) (A : ℕ → ℕ → Bool) : PlanarDegreeFourThreeColorabilityInstance :=
  (25 * ((m + 1) * (m + 1)), edges m A)

variable {m r c p : ℕ} {A : ℕ → ℕ → Bool}

-- The tiles in which a signal enters or leaves. Two tiles with a common port agree on it.
private theorem kind_spec (hr : r ≤ m) (hc : c ≤ m) : kind m A r c < 6 ∧
    (West (kind m A r c) ↔ 1 ≤ r ∧ r ≤ c) ∧
    (East (kind m A r c) ↔ 1 ≤ r ∧ r ≤ c + 1 ∧ c < m) ∧
    (North (kind m A r c) ↔ r ≤ c ∧ c < m) := by
  unfold kind
  split_ifs <;> omega

private theorem num_ofNum (w v : ℕ) : num w (ofNum w v) = v := by
  simp only [num, ofNum, Nat.div_add_mod', Nat.add_sub_cancel]
  exact Nat.div_add_mod v 25

private theorem ofNum_num {s : Site} (h : InGrid m s) : ofNum (m + 1) (num (m + 1) s) = s := by
  obtain ⟨r, c, p⟩ := s
  dsimp only [InGrid] at h
  have h1 : (25 * (r * (m + 1) + c) + (p - 2)) / 25 = r * (m + 1) + c := by omega
  have h2 : (25 * (r * (m + 1) + c) + (p - 2)) % 25 + 2 = p := by omega
  have h3 := (Nat.div_mod_unique (a := r * (m + 1) + c) (d := r) (c := c) m.succ_pos).2
    ⟨by rw [Nat.mul_comm (m + 1), Nat.add_comm], by omega⟩
  simp only [ofNum, num, h1, h2, h3]

private theorem ofNum_spec {v : ℕ} (hv : v < 25 * ((m + 1) * (m + 1))) :
    InGrid m (ofNum (m + 1) v) := by
  refine ⟨Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul hv)),
    Nat.lt_succ_iff.1 (Nat.mod_lt _ (by omega)), ?_, ?_⟩ <;> dsimp only [ofNum] <;> omega

private theorem num_lt {s : Site} (h : InGrid m s) :
    num (m + 1) s < 25 * ((m + 1) * (m + 1)) := by
  have h' : (s.1 + 1) * (m + 1) ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_one_mul] at h'
  unfold num
  omega

private theorem site_spec (hr : r ≤ m) (hc : c ≤ m) (hp : p < 27) : InGrid m (site r c p) := by
  unfold site
  split_ifs <;> dsimp only [InGrid] <;> omega

private theorem site_own (hp : 2 ≤ p) : site r c p = (r, c, p) := by
  rw [site, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem ofNum_site (hr : r ≤ m) (hc : c ≤ m) (hp : p < 27) :
    ofNum (m + 1) (num (m + 1) (site r c p)) = site r c p :=
  ofNum_num (site_spec hr hc hp)

private theorem mem_edges {x y : ℕ} : (x, y) ∈ edges m A ↔
    ∃ r ≤ m, ∃ c ≤ m, ∃ e ∈ tile (kind m A r c),
      num (m + 1) (site r c e.1) = x ∧ num (m + 1) (site r c e.2) = y := by
  simp only [edges, List.mem_dedup, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq,
    Nat.lt_succ_iff]

-- An edge goes from a smaller to a larger number. So there are no loops, and no edge is listed in
-- both directions.
private theorem edge_lt {x y : ℕ} (h : (x, y) ∈ edges m A) :
    x < y ∧ y < 25 * ((m + 1) * (m + 1)) := by
  obtain ⟨r, hr, c, hc, e, he, rfl, rfl⟩ := mem_edges.1 h
  obtain ⟨hk, hW, hE, -⟩ := kind_spec (A := A) hr hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := tile_spec _ hk e he
  refine ⟨?_, num_lt (site_spec hr hc h3)⟩
  rw [site_own h2]
  unfold site num
  split_ifs with h7 h8 <;> dsimp only
  · have := hW.1 (h4 h7)
    omega
  · obtain ⟨r, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by have := hE.1 (h5 h8); omega⟩
    have := Nat.add_one_mul r (m + 1)
    rw [show r + 1 - 1 = r from rfl]
    omega
  · omega

private theorem adj_iff (u v : Fin (output m A).1) : (Graph (output m A)).Adj u v ↔
    (u.val, v.val) ∈ edges m A ∨ (v.val, u.val) ∈ edges m A := by
  refine (SimpleGraph.fromRel_adj _ _ _).trans (and_iff_right_of_imp ?_)
  rintro h rfl
  exact h.elim (fun h => (edge_lt h).1.ne rfl) (fun h => (edge_lt h).1.ne rfl)

/-! ### Degrees -/

private theorem joined_iff {x y : ℕ} : (x, y) ∈ edges m A ∨ (y, x) ∈ edges m A ↔
    ∃ r ≤ m, ∃ c ≤ m, ∃ a < 27, ∃ b ∈ inc (kind m A r c) a,
      num (m + 1) (site r c a) = x ∧ num (m + 1) (site r c b) = y := by
  constructor
  · rintro (h | h) <;> obtain ⟨r, hr, c, hc, e, he, rfl, rfl⟩ := mem_edges.1 h <;>
      have hk := (kind_spec (A := A) hr hc).1 <;> have h' := tile_spec _ hk e he
    · exact ⟨r, hr, c, hc, e.1, by omega, e.2, (mem_inc hk).2 (Or.inl he), rfl, rfl⟩
    · exact ⟨r, hr, c, hc, e.2, by omega, e.1, (mem_inc hk).2 (Or.inr he), rfl, rfl⟩
  · rintro ⟨r, hr, c, hc, a, -, b, hb, rfl, rfl⟩
    have (x y : ℕ) (h : (x, y) ∈ tile (kind m A r c)) :
        (num (m + 1) (site r c x), num (m + 1) (site r c y)) ∈ edges m A :=
      mem_edges.2 ⟨r, hr, c, hc, _, h, rfl, rfl⟩
    exact ((mem_inc (kind_spec hr hc).1).1 hb).imp (this _ _) (this _ _)

-- The neighbors of a vertex, in its own tile and, for a port, in the next tile.
private def around (m : ℕ) (A : ℕ → ℕ → Bool) (r c p : ℕ) : List Site :=
  (inc (kind m A r c) p).map (site r c) ++
  (if p = 25 ∧ c < m then (inc (kind m A r (c + 1)) 0).map (site r (c + 1)) else []) ++
  (if p = 26 ∧ r < m then (inc (kind m A (r + 1) c) 1).map (site (r + 1) c) else [])

private theorem joined_around {y : ℕ} (hr : r ≤ m) (hc : c ≤ m) (h2 : 2 ≤ p) (h27 : p < 27) :
    ((num (m + 1) (r, c, p), y) ∈ edges m A ∨ (y, num (m + 1) (r, c, p)) ∈ edges m A) ↔
      ∃ s ∈ around m A r c p, num (m + 1) s = y := by
  rw [joined_iff]
  constructor
  · rintro ⟨r', hr', c', hc', a, ha, b, hb, hx, rfl⟩
    have h := congrArg (ofNum (m + 1)) hx
    rw [ofNum_site hr' hc' ha, ofNum_num ⟨hr, hc, h2, h27⟩] at h
    refine ⟨_, ?_, rfl⟩
    obtain ⟨hk, hW, hE, -⟩ := kind_spec (A := A) hr' hc'
    obtain ⟨-, i1, i2, -⟩ := inc_port hk hb
    simp only [around, List.mem_append, List.mem_map]
    unfold site at h
    split_ifs at h with h3 h4 <;> obtain ⟨rfl, h5, rfl⟩ := h
    · obtain ⟨c, rfl⟩ : ∃ q, c' = q + 1 := ⟨c' - 1, by have := hW.1 (i1 h3).2; omega⟩
      rw [Nat.add_sub_cancel, ite_eq_left ⟨rfl, by omega⟩]
      exact Or.inl (Or.inr (List.mem_map.2 ⟨b, h3 ▸ hb, rfl⟩))
    · obtain ⟨r, rfl⟩ : ∃ q, r' = q + 1 := ⟨r' - 1, by have := hE.1 (i2 h4).2; omega⟩
      rw [Nat.add_sub_cancel, ite_eq_left (c := 26 = 26 ∧ r < m) ⟨rfl, by omega⟩]
      exact Or.inr (List.mem_map.2 ⟨b, h4 ▸ hb, rfl⟩)
    · exact Or.inl (Or.inl ⟨b, hb, rfl⟩)
  · rintro ⟨s, hs, rfl⟩
    simp only [around, List.mem_append, List.mem_ite_nil_right, List.mem_map] at hs
    rcases hs with (⟨b, hb, rfl⟩ | ⟨h, b, hb, rfl⟩) | ⟨h, b, hb, rfl⟩
    · exact ⟨r, hr, c, hc, p, h27, b, hb, by rw [site_own h2], rfl⟩
    · exact ⟨r, hr, c + 1, h.2, 0, by omega, b, hb, by simp [site, h.1], rfl⟩
    · exact ⟨r + 1, h.2, c, hc, 1, by omega, b, hb, by simp [site, h.1], rfl⟩

-- Every vertex has four different neighbors.
private theorem around_spec (hr : r ≤ m) (hc : c ≤ m) (h2 : 2 ≤ p) (h27 : p < 27) :
    (around m A r c p).Nodup ∧ (around m A r c p).length = 4 := by
  -- The labels of one tile stand for different vertices, all but two of them in this tile.
  have inj {r c p : ℕ} (hr : r ≤ m) (hc : c ≤ m) (hp : p < 27) :
      ((inc (kind m A r c) p).map (site r c)).Nodup ∧ ∀ s ∈ (inc (kind m A r c) p).map (site r c),
        s = (r, c - 1, 25) ∧ 1 ≤ c ∨ s = (r - 1, c, 26) ∧ 1 ≤ r ∨ s.1 = r ∧ s.2.1 = c := by
    obtain ⟨hk, hW, hE, -⟩ := kind_spec (A := A) hr hc
    refine ⟨(inc_spec _ hk p hp).1.map_on fun a ha b hb h => ?_, fun s hs => ?_⟩
    · obtain ⟨-, -, -, a1, a2⟩ := inc_port hk ha
      obtain ⟨-, -, -, b1, b2⟩ := inc_port hk hb
      unfold site at h
      split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hs
      obtain ⟨-, -, -, b1, b2⟩ := inc_port hk hb
      unfold site
      split_ifs <;> simp <;> omega
  obtain ⟨n1, d1⟩ := inj hr hc h27
  obtain ⟨hk, -, hE, hN⟩ := kind_spec (A := A) hr hc
  have l1 := (inc_spec _ hk p h27).2
  rcases (by omega : p = 25 ∧ c < m ∨ p = 26 ∧ r < m ∨ ¬(p = 25 ∧ c < m) ∧ ¬(p = 26 ∧ r < m)) with
    h | h | h
  · obtain ⟨hk', hW', -⟩ := kind_spec (A := A) hr h.2
    have l2 := (inc_spec _ hk' 0 (by omega)).2
    rw [around, ite_eq_left h, ite_eq_right (by omega), List.append_nil]
    refine ⟨n1.append (inj hr h.2 (by omega)).1 fun s h1 h3 => ?_, ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h3
      rw [site_own ((inc_port hk' hb).2.1 rfl).1] at h1
      have := d1 _ h1
      simp only [Prod.mk.injEq] at this
      omega
    · rw [List.length_append, List.length_map, List.length_map, l1, l2]
      split_ifs <;> omega
  · obtain ⟨hk', -, hE', -⟩ := kind_spec (A := A) h.2 hc
    have l2 := (inc_spec _ hk' 1 (by omega)).2
    rw [around, ite_eq_right (by omega), ite_eq_left h, List.append_nil]
    refine ⟨n1.append (inj h.2 hc (by omega)).1 fun s h1 h3 => ?_, ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h3
      rw [site_own ((inc_port hk' hb).2.2.1 rfl).1] at h1
      have := d1 _ h1
      simp only [Prod.mk.injEq] at this
      omega
    · rw [List.length_append, List.length_map, List.length_map, l1, l2]
      split_ifs <;> first | contradiction | omega
  · rw [around, ite_eq_right h.1, ite_eq_right h.2, List.append_nil, List.append_nil,
      List.length_map, l1]
    exact ⟨n1, by split_ifs <;> omega⟩

private theorem degree_output (v : Fin (output m A).1)
    {_ : Fintype ((Graph (output m A)).neighborSet v)} : (Graph (output m A)).degree v = 4 := by
  classical
  obtain ⟨hr, hc, h2, h27⟩ := ofNum_spec (m := m) v.isLt
  obtain ⟨hn, hl⟩ := around_spec (A := A) hr hc h2 h27
  have hj (y) := joined_around (A := A) (y := y) hr hc h2 h27
  simp only [Prod.mk.eta, num_ofNum] at hj
  have hs : ∀ s ∈ around m A (ofNum (m + 1) v).1 (ofNum (m + 1) v).2.1 (ofNum (m + 1) v).2.2,
      ofNum (m + 1) (num (m + 1) s) = s := by
    intro s hs
    simp only [around, List.mem_append, List.mem_ite_nil_right, List.mem_map] at hs
    rcases hs with (⟨b, hb, rfl⟩ | ⟨h, b, hb, rfl⟩) | ⟨h, b, hb, rfl⟩
    · exact ofNum_site hr hc (inc_port (kind_spec hr hc).1 hb).1
    · exact ofNum_site hr h.2 (inc_port (kind_spec hr h.2).1 hb).1
    · exact ofNum_site h.2 hc (inc_port (kind_spec h.2 hc).1 hb).1
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ Fin.val_injective, ← hl,
    ← List.length_map (f := num (m + 1)), ← List.toFinset_card_of_nodup]
  · congr 1
    ext y
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, adj_iff, List.mem_toFinset,
      List.mem_map, ← hj]
    constructor
    · rintro ⟨u, h, rfl⟩
      exact h
    · intro h
      exact ⟨⟨y, h.elim (fun h => (edge_lt h).2) fun h => (edge_lt h).1.trans v.isLt⟩, h, rfl⟩
  · exact hn.map_on fun s h t h' e => by rw [← hs s h, e, hs t h']

/-! ### The drawing -/

section Drawing

open PartitionIntoPerfectMatchingsPlanarCubic.Drawing (Point plot proj gap separates Apart)

-- The points of the labels `0, …, 26` in a tile. The first four kinds use the same points.
private def spots : ℕ → List Point
  | 4 => [(0, 6), (6, 0), (1, 4), (4, 7), (2, 7), (3, 9), (1, 11), (1, 1), (5, 2), (4, 11), (3, 3),
      (4, 5), (6, 4), (6, 6), (6, 8), (8, 7), (9, 9), (8, 1), (7, 10), (11, 11), (11, 1), (9, 3),
      (10, 5), (8, 5), (11, 8), (12, 6), (6, 12)]
  | 5 => [(0, 6), (6, 0), (2, 8), (5, 7), (2, 9), (4, 9), (1, 11), (9, 2), (4, 11), (11, 1), (8, 5),
      (6, 10), (11, 4), (8, 11), (11, 6), (9, 7), (10, 9), (8, 9), (11, 11), (7, 2), (1, 6), (1, 1),
      (2, 3), (3, 2), (4, 3), (12, 6), (6, 12)]
  | _ => [(0, 6), (6, 0), (1, 9), (4, 7), (1, 11), (4, 10), (2, 10), (3, 9), (11, 7), (7, 11),
      (5, 7), (7, 9), (8, 8), (8, 9), (3, 3), (2, 4), (1, 1), (1, 7), (7, 4), (3, 5), (4, 1),
      (11, 1), (8, 2), (10, 2), (10, 4), (12, 6), (6, 12)]

private def spot (k p : ℕ) : Point := (spots k).getD p 0

private theorem spot_port : ∀ k < 6,
    spot k 0 = (0, 6) ∧ spot k 1 = (6, 0) ∧ spot k 25 = (12, 6) ∧ spot k 26 = (6, 12) := by
  decide +kernel

private theorem spot_own : ∀ k < 6, ∀ p < 27, 2 ≤ p →
    0 < (spot k p).1 ∧ (spot k p).1 ≤ 12 ∧ 0 < (spot k p).2 ∧ (spot k p).2 ≤ 12 := by
  decide +kernel

private theorem spots_nodup : ∀ k < 6, (spots k).length = 27 ∧ (spots k).Nodup := by
  decide +kernel

private theorem spot_inj {k p q : ℕ} (hk : k < 6) (hp : p < 27) (hq : q < 27)
    (h : spot k p = spot k q) : p = q := by
  obtain ⟨hl, hn⟩ := spots_nodup k hk
  rw [spot, spot, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
  exact hn.getElem_inj_iff.1 h

-- Every edge lies in the square and not in one of its sides.
private theorem spot_box : ∀ k < 6, ∀ e ∈ tile k,
    (0 ≤ (spot k e.1).1 ∧ (spot k e.1).1 ≤ 12 ∧ 0 ≤ (spot k e.1).2 ∧ (spot k e.1).2 ≤ 12) ∧
    (0 ≤ (spot k e.2).1 ∧ (spot k e.2).1 ≤ 12 ∧ 0 ≤ (spot k e.2).2 ∧ (spot k e.2).2 ≤ 12) ∧
    (0 < (spot k e.1).1 + (spot k e.2).1 ∧ (spot k e.1).1 + (spot k e.2).1 < 24) ∧
    (0 < (spot k e.1).2 + (spot k e.2).2 ∧ (spot k e.1).2 + (spot k e.2).2 < 24) := by
  decide +kernel

-- Try to separate two segments by six projections: to the two axes, along each of the segments, and
-- along the sum and the difference of their directions.
private def parted (a b c d : Point) : Bool :=
  let u := a - b
  let v := c - d
  [(1, 0), (0, 1), (u.2, -u.1), (v.2, -v.1), (u.2 + v.2, -u.1 - v.1), (u.2 - v.2, v.1 - u.1)].any
    fun n => separates n a b c d

private theorem tile_parted : ∀ k < 6, (tile k).Pairwise fun e f =>
    parted (spot k e.1) (spot k e.2) (spot k f.1) (spot k f.2) = true := by
  decide +kernel

-- The point of a vertex in the drawing of the grid.
private def place (m : ℕ) (A : ℕ → ℕ → Bool) (s : Site) : Point :=
  (12 * (s.2.1 : ℤ), 12 * (s.1 : ℤ)) + spot (kind m A s.1 s.2.1) s.2.2

private theorem place_inj {s t : Site} (hs : InGrid m s) (ht : InGrid m t)
    (h : place m A s = place m A t) : s = t := by
  obtain ⟨r, c, p⟩ := s
  obtain ⟨r', c', p'⟩ := t
  dsimp only [InGrid] at hs ht
  have hk := (kind_spec (A := A) hs.1 hs.2.1).1
  have h1 := spot_own _ hk p hs.2.2.2 hs.2.2.1
  have h2 := spot_own _ (kind_spec (A := A) ht.1 ht.2.1).1 p' ht.2.2.2 ht.2.2.1
  simp only [place, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h
  obtain rfl : r = r' := by omega
  obtain rfl : c = c' := by omega
  rw [spot_inj hk hs.2.2.2 ht.2.2.2 (Prod.ext (by omega) (by omega))]

-- The two tiles with a common port draw it at the same point.
private theorem place_site (hr : r ≤ m) (hc : c ≤ m) (h0 : p = 0 → 1 ≤ c) (h1 : p = 1 → 1 ≤ r) :
    place m A (site r c p) = (12 * (c : ℤ), 12 * (r : ℤ)) + spot (kind m A r c) p := by
  have hk := spot_port _ (kind_spec (A := A) hr hc).1
  unfold site
  split_ifs with h2 h3
  · have hk' := spot_port _ (kind_spec (A := A) (c := c - 1) hr (by omega)).1
    have := h0 h2
    simp only [place, hk'.2.2.1, h2, hk.1]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add]
    omega
  · have hk' := spot_port _ (kind_spec (A := A) (r := r - 1) (by omega) hc).1
    have := h1 h3
    simp only [place, hk'.2.2.2, h3, hk.2.1]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add]
    omega
  · rfl

-- Every edge is drawn in the square of its tile.
private theorem place_edge {x y : ℕ} (h : (x, y) ∈ edges m A) : ∃ r ≤ m, ∃ c ≤ m,
    ∃ e ∈ tile (kind m A r c), num (m + 1) (site r c e.1) = x ∧ num (m + 1) (site r c e.2) = y ∧
      place m A (ofNum (m + 1) x) = (12 * (c : ℤ), 12 * (r : ℤ)) + spot (kind m A r c) e.1 ∧
      place m A (ofNum (m + 1) y) = (12 * (c : ℤ), 12 * (r : ℤ)) + spot (kind m A r c) e.2 := by
  obtain ⟨r, hr, c, hc, e, he, rfl, rfl⟩ := mem_edges.1 h
  obtain ⟨hk, hW, hE, -⟩ := kind_spec (A := A) hr hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := tile_spec _ hk e he
  refine ⟨r, hr, c, hc, e, he, rfl, rfl, ?_, ?_⟩
  · rw [ofNum_site hr hc (h1.trans h3), place_site hr hc] <;> omega
  · rw [ofNum_site hr hc h3, place_site hr hc] <;> omega

-- An integer projection separates any two different edges of the grid.
private theorem edges_apart {x y x' y' : ℕ} (h : (x, y) ∈ edges m A) (h' : (x', y') ∈ edges m A)
    (hne : ¬(x = x' ∧ y = y')) :
    Apart (place m A (ofNum (m + 1) x)) (place m A (ofNum (m + 1) y))
      (place m A (ofNum (m + 1) x')) (place m A (ofNum (m + 1) y')) := by
  obtain ⟨r, hr, c, hc, e, he, h1, h2, h3, h4⟩ := place_edge h
  obtain ⟨r', hr', c', hc', e', he', h1', h2', h3', h4'⟩ := place_edge h'
  rw [h3, h4, h3', h4']
  have hk := (kind_spec (A := A) hr hc).1
  by_cases hcell : r = r' ∧ c = c'
  · obtain ⟨rfl, rfl⟩ := hcell
    refine Apart.translate ?_ _
    let R (e f : ℕ × ℕ) := Apart (spot (kind m A r c) e.1) (spot (kind m A r c) e.2)
      (spot (kind m A r c) f.1) (spot (kind m A r c) f.2)
    have : Std.Symm R := ⟨fun _ _ h => h.symm⟩
    have hp : (tile (kind m A r c)).Pairwise R := (tile_parted _ hk).imp fun h => by
      obtain ⟨n, -, hn⟩ := List.any_eq_true.1 h
      exact ⟨n, hn⟩
    refine hp.forall he he' ?_
    rintro rfl
    exact hne ⟨h1.symm.trans h1', h2.symm.trans h2'⟩
  · have b := spot_box _ hk e he
    have b' := spot_box _ (kind_spec (A := A) hr' hc').1 e' he'
    rcases (by omega : c ≠ c' ∨ r ≠ r') with h | h
    · refine ⟨(1, 0), ?_⟩
      simp only [separates, gap, Bool.or_eq_true, decide_eq_true_eq]
      simp only [proj, Prod.fst_add, Prod.snd_add]
      omega
    · refine ⟨(0, 1), ?_⟩
      simp only [separates, gap, Bool.or_eq_true, decide_eq_true_eq]
      simp only [proj, Prod.fst_add, Prod.snd_add]
      omega

private theorem planar_output : (Graph (output m A)).IsPlanar := by
  let P (v : ℕ) := place m A (ofNum (m + 1) v)
  have inj (u v : Fin (output m A).1) (h : plot (P u) = plot (P v)) : u = v := by
    have h : P u = P v := Prod.ext (Int.cast_injective (congrArg Prod.fst h))
      (Int.cast_injective (congrArg Prod.snd h))
    have := congrArg (num (m + 1)) (place_inj (ofNum_spec u.isLt) (ofNum_spec v.isLt) h)
    rw [num_ofNum, num_ofNum] at this
    exact Fin.ext this
  refine Or.inr ⟨fun v => plot (P v), inj, fun u v h e => h.ne (inj u v e), ?_⟩
  intro u v x y h h' hne p hp
  have key : Apart (P u) (P v) (P x) (P y) := by
    rcases (adj_iff u v).1 h with h | h <;> rcases (adj_iff x y).1 h' with h' | h'
    · exact edges_apart h h' fun e => hne (by rw [Fin.ext e.1, Fin.ext e.2])
    · exact (edges_apart h h' fun e =>
        hne (by rw [Fin.ext e.1, Fin.ext e.2, Set.pair_comm])).symm.flip.symm
    · exact (edges_apart h h' fun e =>
        hne (by rw [Fin.ext e.1, Fin.ext e.2, Set.pair_comm])).flip
    · exact (edges_apart h h' fun e => hne (by rw [Fin.ext e.1, Fin.ext e.2])).flip.symm.flip.symm
  exact key.meet hp.1 hp.2

end Drawing

private theorem wellFormed_output : WellFormed (output m A) := by
  refine ⟨⟨⟨List.nodup_dedup _, fun e he => ?_⟩, planar_output, fun v => ?_⟩,
    fun v => degree_output v⟩
  · obtain ⟨h1, h2⟩ := edge_lt he
    exact ⟨h1.trans h2, h2, h1.ne, fun h => (edge_lt h).1.asymm h1⟩
  · classical
    rw [← Set.fintypeCard_eq_ncard, SimpleGraph.card_neighborSet_eq_degree, degree_output]

/-! ### Colors -/

-- A search for the colorings of the labels below `p` that are proper on the edges `T`.
private def grow (T : List (ℕ × ℕ)) : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | p + 1 =>
    let N := (T.filter fun e => e.2 == p).map Prod.fst
    (grow T p).flatMap fun s =>
      ([0, 1, 2].filter fun c => N.all fun j => s.getD j 0 != c).map (s ++ [·])

-- The list `grow T p` contains every proper coloring.
private theorem mem_grow {T : List (ℕ × ℕ)} {s : ℕ → Fin 3}
    (h : ∀ e ∈ T, e.1 < e.2 ∧ s e.1 ≠ s e.2) (p : ℕ) : (List.range p).map s ∈ grow T p := by
  induction p with
  | zero => exact List.mem_singleton_self _
  | succ p ih =>
    rw [List.range_succ, List.map_append, grow]
    refine List.mem_flatMap.2 ⟨_, ih, List.mem_map.2 ⟨s p, List.mem_filter.2 ⟨?_, ?_⟩, rfl⟩⟩
    · generalize s p = c
      revert c
      decide
    · refine List.all_eq_true.2 fun j hj => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hj
      obtain ⟨he, hp⟩ := List.mem_filter.1 he
      have hp : e.2 = p := by simpa using hp
      obtain ⟨h1, h2⟩ := h e he
      rw [hp] at h1 h2
      simpa [List.getD_eq_getElem?_getD, h1] using h2

-- In a proper coloring of `cross` or `differ`, the ports `0` and `25` have the same color, and so
-- do `1` and `26`. In `differ`, these two colors are different.
private theorem crossing : ∀ k ∈ [4, 5], ∀ s ∈ grow (tile k) 27, s.getD 25 0 = s.getD 0 0 ∧
    s.getD 26 0 = s.getD 1 0 ∧ (k = 5 → s.getD 0 0 ≠ s.getD 1 0) := by
  decide +kernel

private theorem cross_sound {k : ℕ} (hk : k ∈ [4, 5]) {s : ℕ → Fin 3}
    (h : ∀ e ∈ tile k, s e.1 ≠ s e.2) : s 25 = s 0 ∧ s 26 = s 1 ∧ (k = 5 → s 0 ≠ s 1) := by
  have hk' : k < 6 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  simpa [List.getD_eq_getElem?_getD] using
    crossing k hk _ (mem_grow (fun e he => ⟨(tile_spec k hk' e he).1, h e he⟩) 27)

-- In the strip `1, 20, …, 25` of the tile `turn`, every third vertex has the same color.
private theorem turn_sound {s : ℕ → Fin 3} (h : ∀ e ∈ tile 3, s e.1 ≠ s e.2) : s 25 = s 1 := by
  have two : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c → b ≠ d → c ≠ d → a = d := by decide
  have g (x y : ℕ) (hx : (x, y) ∈ tile 3) : s x ≠ s y := h _ hx
  have h1 := two (s 1) (s 20) (s 21) (s 22) (g _ _ (by decide)) (g _ _ (by decide))
    (g _ _ (by decide)) (g _ _ (by decide)) (g _ _ (by decide))
  rw [h1, two (s 22) (s 23) (s 24) (s 25) (g _ _ (by decide)) (g _ _ (by decide))
    (g _ _ (by decide)) (g _ _ (by decide)) (g _ _ (by decide))]

-- The colors of the signals, read off at the upper ports of row `0`, differ along the edges.
private theorem signals {C : Site → Fin 3} (h : ∀ r ≤ m, ∀ c ≤ m, ∀ e ∈ tile (kind m A r c),
    C (site r c e.1) ≠ C (site r c e.2)) :
    ∀ i c, i < c → c < m → A i c = true → C (0, i, 26) ≠ C (0, c, 26) := by
  have meet (r c : ℕ) (hr : r < c) (hc : c < m) : C (r + 1, c, 25) = C (r + 1, c - 1, 25) ∧
      C (r + 1, c, 26) = C (r, c, 26) ∧ (A r c = true → C (r + 1, c - 1, 25) ≠ C (r, c, 26)) := by
    have hk : kind m A (r + 1) c = if A r c then 5 else 4 := by
      rw [kind, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left hc, Nat.add_sub_cancel]
    have hs := cross_sound (s := fun p => C (site (r + 1) c p)) (by rw [hk]; split_ifs <;> simp)
      (h (r + 1) (by omega) c hc.le)
    exact ⟨hs.1, hs.2.1, fun hA => hs.2.2 (by rw [hk, ite_eq_left hA])⟩
  have up (r c : ℕ) (hr : r ≤ c) (hc : c < m) : C (r, c, 26) = C (0, c, 26) := by
    induction r with
    | zero => rfl
    | succ r ih => rw [(meet r c hr hc).2.1, ih (by omega)]
  have right (i c : ℕ) (hi : i ≤ c) (hc : c < m) : C (i + 1, c, 25) = C (0, i, 26) := by
    induction c, hi using Nat.le_induction with
    | base =>
      have hs := h (i + 1) hc i hc.le
      rw [show kind m A (i + 1) i = 3 by simp [kind]] at hs
      rw [← up i i le_rfl hc]
      exact turn_sound (s := fun p => C (site (i + 1) i p)) hs
    | succ c hi ih => rw [(meet i (c + 1) (by omega) hc).1, Nat.add_sub_cancel, ih (by omega)]
  intro i c hi hc hA
  have := (meet i c hi hc).2.2 hA
  rwa [right i (c - 1) (by omega) (by omega), up i c hi.le hc] at this

-- Colors for a tile of kind `k` with the color `a` at port `0` and the color `b` at port `1`. In
-- the first four kinds, the color depends only on the label modulo 3.
private def paint (k : ℕ) (a b : Fin 3) (p : ℕ) : Fin 3 :=
  if k < 4 then [0, b + 1, a, b + 2].getD k 0 + [0, 1, 2].getD (p % 3) 0
  else if a = b then
    a + [0, 0, 1, 2, 0, 1, 2, 2, 1, 0, 0, 1, 2, 0, 1, 2, 0, 0, 2, 1, 1, 2, 0, 1, 2, 0, 0].getD p 0
  else a + (b - a) * (if k = 4 then
      [0, 1, 1, 2, 0, 1, 2, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 1, 2, 0, 1]
    else [0, 1, 1, 2, 0, 1, 2, 0, 0, 2, 1, 2, 0, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1]).getD p 0

private theorem paint_proper : ∀ k < 6, ∀ a b : Fin 3, (k = 5 → a ≠ b) →
    ∀ e ∈ tile k, paint k a b e.1 ≠ paint k a b e.2 := by
  decide +kernel

private theorem paint_west : ∀ k < 6, West k → ∀ a b, paint k a b 0 = a := by
  decide +kernel

private theorem paint_east : ∀ k < 6, East k → ∀ a b, (k = 3 → a = b) →
    paint k a b 1 = b ∧ paint k a b 25 = a := by
  decide +kernel

private theorem paint_north : ∀ k < 6, North k → ∀ a b, paint k a b 26 = b := by
  decide +kernel

private theorem kind_turn (h : kind m A r c = 3) : c + 1 = r := by
  unfold kind at h
  split_ifs at h <;> omega

private theorem kind_differ (h : kind m A r c = 5) :
    1 ≤ r ∧ r ≤ c ∧ c < m ∧ A (r - 1) c = true := by
  unfold kind at h
  split_ifs at h <;> simp at h
  exact ⟨by omega, by omega, by assumption, by assumption⟩

-- Colors of the items that differ along the edges extend to the grid.
private theorem exists_colors (x : ℕ → Fin 3)
    (hx : ∀ i c, i < c → c < m → A i c = true → x i ≠ x c) :
    ∃ C : Site → Fin 3, ∀ r ≤ m, ∀ c ≤ m, ∀ e ∈ tile (kind m A r c),
      C (site r c e.1) ≠ C (site r c e.2) := by
  let C : Site → Fin 3 := fun s => paint (kind m A s.1 s.2.1) (x (s.1 - 1)) (x s.2.1) s.2.2
  -- The two tiles at a port give it the same color.
  have hC (r c p : ℕ) (hr : r ≤ m) (hc : c ≤ m) (h0 : p = 0 → West (kind m A r c))
      (h1 : p = 1 → East (kind m A r c)) :
      C (site r c p) = paint (kind m A r c) (x (r - 1)) (x c) p := by
    obtain ⟨hk, hW, hE, -⟩ := kind_spec (A := A) hr hc
    have same {r c : ℕ} (h : kind m A r c = 3) : x (r - 1) = x c := by
      rw [← kind_turn h, Nat.add_sub_cancel]
    unfold site
    split_ifs with h2 h3
    · have h4 := hW.1 (h0 h2)
      obtain ⟨hk', -, hE', -⟩ := kind_spec (A := A) (c := c - 1) hr (by omega)
      rw [h2, paint_west _ hk (h0 h2)]
      exact (paint_east _ hk' (hE'.2 (by omega)) _ _ same).2
    · have h4 := hE.1 (h1 h3)
      obtain ⟨hk', -, -, hN'⟩ := kind_spec (A := A) (r := r - 1) (by omega) hc
      rw [h3, (paint_east _ hk (h1 h3) _ _ same).1]
      exact paint_north _ hk' (hN'.2 (by omega)) _ _
    · rfl
  refine ⟨C, fun r hr c hc e he => ?_⟩
  obtain ⟨h1, h2, -, h4, h5⟩ := tile_spec _ (kind_spec hr hc).1 e he
  rw [hC r c _ hr hc h4 h5, hC r c _ hr hc (by omega) (by omega)]
  refine paint_proper _ (kind_spec hr hc).1 _ _ (fun h => ?_) e he
  obtain ⟨g1, g2, g3, g4⟩ := kind_differ h
  exact hx _ _ (by omega) g3 g4

private theorem colorable_output : (Graph (output m A)).Colorable 3 ↔
    ∃ x : ℕ → Fin 3, ∀ i c, i < c → c < m → A i c = true → x i ≠ x c := by
  refine (Cslib.Complexity.Karp.colorable_iff_exists_colProper fun e he => ?_).trans ⟨?_, ?_⟩
  · obtain ⟨h1, h2⟩ := edge_lt (A := A) he
    exact ⟨h1.trans h2, h2, h1.ne⟩
  · rintro ⟨f, hf⟩
    exact ⟨_, signals (C := fun s => f (num (m + 1) s)) fun r hr c hc e he =>
      hf _ (mem_edges.2 ⟨r, hr, c, hc, e, he, rfl, rfl⟩)⟩
  · rintro ⟨x, hx⟩
    obtain ⟨C, hC⟩ := exists_colors x hx
    refine ⟨fun v => C (ofNum (m + 1) v), fun e he => ?_⟩
    obtain ⟨r, hr, c, hc, e', he', h1, h2⟩ := mem_edges.1 he
    obtain ⟨h3, -, h4, -⟩ := tile_spec _ (kind_spec hr hc).1 e' he'
    simp only [← h1, ← h2]
    rw [ofNum_site hr hc (h3.trans h4), ofNum_site hr hc h4]
    exact hC r hr c hc e' he'

/-! ### The reduction -/

section Reduction

open GraphColoring (GraphColoringInstance)
open Cslib.Complexity.PolynomialEncoding (PolyRaw)

private def items (es : List (ℕ × ℕ)) : List ℕ := es.flatMap fun e => [e.1, e.2]

-- The items with the numbers `i` and `c` form an edge.
private def isEdge (es : List (ℕ × ℕ)) (l : List ℕ) (i c : ℕ) : Bool :=
  decide ((l.getD i 0, l.getD c 0) ∈ es) || decide ((l.getD c 0, l.getD i 0) ∈ es)

private def reduce (i : GraphColoringInstance) : PlanarDegreeFourThreeColorabilityInstance :=
  output (items i.2.1).length (isEdge i.2.1 (items i.2.1))

private theorem colorable_reduce {n k : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (Graph (reduce (n, es, k))).Colorable 3 ↔ (edgeGraph n es).Colorable 3 := by
  rw [Cslib.Complexity.Karp.colorable_iff_exists_colProper hb]
  refine colorable_output.trans ⟨?_, ?_⟩
  · -- A vertex gets the color of its first occurrence among the items.
    rintro ⟨x, hx⟩
    refine ⟨fun v => x ((items es).idxOf v), fun e he => ?_⟩
    have first {v : ℕ} (hv : v ∈ [e.1, e.2]) : (items es).idxOf v < (items es).length ∧
        (items es).getD ((items es).idxOf v) 0 = v := by
      have h := List.idxOf_lt_length_iff.2 (show v ∈ items es from List.mem_flatMap.2 ⟨e, he, hv⟩)
      exact ⟨h, by rw [List.getD_eq_getElem _ _ h, List.getElem_idxOf]⟩
    obtain ⟨h1, e1⟩ := first (v := e.1) (by simp)
    obtain ⟨h2, e2⟩ := first (v := e.2) (by simp)
    have hn : (items es).idxOf e.1 ≠ (items es).idxOf e.2 := fun h =>
      (hb e he).2.2 (by rw [← e1, h, e2])
    rcases lt_or_gt_of_ne hn with h | h
    · exact hx _ _ h h2 (by simp only [isEdge, e1, e2]; simp [he])
    · exact (hx _ _ h h1 (by simp only [isEdge, e1, e2]; simp [he])).symm
  · rintro ⟨f, hf⟩
    refine ⟨fun i => f ((items es).getD i 0), fun i c _ _ h => ?_⟩
    simp only [isEdge, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h.elim (fun h => hf _ h) fun h => (hf _ h).symm

private theorem poly_reduce : PolyRaw reduce := by
  -- `fun_prop` can deal with a range that ends at the length of a list.
  have h (l : List ℕ) : List.range (l.length + 1) = List.range (0 :: l).length := rfl
  unfold reduce output edges items kind isEdge num site tile
  simp only [h]
  fun_prop

private theorem dec_reduce {i : GraphColoringInstance} (h : GraphColoring.WellFormed i) :
    planarFourRegularThreeColorabilityDec (BitstringEncoding.bitEncode (reduce i)) = true ↔
      (GraphColoring.Graph i).Colorable 3 := by
  simp only [planarFourRegularThreeColorabilityDec, BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq]
  exact (and_iff_right wellFormed_output).trans
    (colorable_reduce fun e he => ⟨(h.2 e he).1, (h.2 e he).2.1, (h.2 e he).2.2.1⟩)

private theorem satDec_reduction : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    planarFourRegularThreeColorabilityDec := by
  obtain ⟨F, hF, eF⟩ := poly_reduce
  refine ⟨_, (Cslib.Complexity.Karp.isPolyTime_reduceCol.comp
    GraphColoring.Transducer.isPolyTime_convF).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Function.comp_apply, Function.comp_apply, Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol,
    hx, GraphColoring.Hardness.convF_encodeE, eF, Bool.eq_iff_iff,
    dec_reduce (GraphColoring.Hardness.wellFormed_target hb'),
    GraphColoring.Hardness.colorable_target_iff hb, Cslib.Complexity.Karp.col3Dec_encodeE_eq_true]
  exact and_iff_right hb'

end Reduction

/-! ### Membership in NP -/

section Membership

open BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private theorem card_edges {n : ℕ} {es : List (ℕ × ℕ)} [Fintype (edgeGraph n es).edgeSet]
    (h : es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) :
    (edgeGraph n es).edgeFinset.card = es.length := by
  classical
  rw [← List.toFinset_card_of_nodup h.1,
    ← Finset.card_image_of_injective _ (Sym2.map.injective Fin.val_injective)]
  have hs : (edgeGraph n es).edgeFinset.image (Sym2.map Fin.val) =
      es.toFinset.image fun e => s(e.1, e.2) := by
    ext z
    simp only [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨e, he, rfl⟩
      induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rcases he.2 with h | h
      · exact ⟨(a.val, b.val), h, rfl⟩
      · exact ⟨(b.val, a.val), h, Sym2.eq_swap⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨h1, h2, h3, -⟩ := h.2 e he
      refine ⟨s(⟨e.1, h1⟩, ⟨e.2, h2⟩), ?_, rfl⟩
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨fun e => h3 (congrArg Fin.val e), Or.inl he⟩
  rw [hs]
  refine Finset.card_image_of_injOn fun e he f hf hef => ?_
  rw [Finset.mem_coe, List.mem_toFinset] at he hf
  rcases Sym2.eq_iff.1 hef with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exact absurd (by rw [← h1, ← h2]; exact he) (h.2 f hf).2.2.2

-- The sum of the degrees is at most `4 n`, with equality exactly for a 4-regular graph.
private theorem regular_iff {i : PlanarDegreeFourThreeColorabilityInstance}
    (h : PlanarDegreeFourThreeColorability.WellFormed i) {_ : (Graph i).LocallyFinite} :
    (Graph i).IsRegularOfDegree 4 ↔ i.2.length = 2 * i.1 := by
  classical
  have hr : (Graph i).IsRegularOfDegree 4 ↔ ∀ v, ((Graph i).neighborSet v).ncard = 4 :=
    forall_congr' fun v => by
      rw [← SimpleGraph.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
  have hs : ∑ v, ((Graph i).neighborSet v).ncard = 2 * i.2.length := by
    rw [← card_edges h.1]
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) (Graph i).sum_degrees_eq_twice_card_edges
    rw [← SimpleGraph.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
  have h4 := Finset.sum_eq_sum_iff_of_le fun v (_ : v ∈ Finset.univ) => h.2.2 v
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hs] at h4
  rw [hr]
  exact ⟨fun hr => by have := h4.2 fun v _ => hr v; omega,
    fun hl v => h4.1 (by omega) v (Finset.mem_univ v)⟩

private theorem mem_NP : planarFourRegularThreeColorabilityDec ∈ ComplexityTheory.NP := by
  have test : PolyRaw fun i : PlanarDegreeFourThreeColorabilityInstance =>
      decide (i.2.length = 2 * i.1) := by fun_prop
  have h := ComplexityTheory.inf_mem_NP_of_mem_P
    PlanarDegreeFourThreeColorability.planarDegreeFourThreeColorability_mem_NP
    (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))) (polyDecodable_prod
        polyDecodable_nat (polyDecodable_list (polyDecodable_prod polyDecodable_nat
          polyDecodable_nat))) test false)
  convert h using 1
  funext x
  change _ = (PlanarDegreeFourThreeColorability.planarDegreeFourThreeColorabilityDec x && _)
  rw [Bool.eq_iff_iff, Bool.and_eq_true]
  unfold planarFourRegularThreeColorabilityDec
    PlanarDegreeFourThreeColorability.planarDegreeFourThreeColorabilityDec
  cases hx : bitDecode (α := PlanarDegreeFourThreeColorabilityInstance) x with
  | none => simp
  | some i =>
    simp only [hx, decide_eq_true_eq, Option.elim_some]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, (regular_iff h.1.1).1 h.1.2⟩,
      fun h => ⟨⟨h.1.1, (regular_iff h.1.1).2 h.2⟩, h.1.2⟩⟩

end Membership

/-- **PLANAR 4-REGULAR GRAPH 3-COLORABILITY is NP-complete.** Source: Dailey (1980). -/
public theorem planarFourRegularThreeColorability_npComplete :
    planarFourRegularThreeColorabilityDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L planarFourRegularThreeColorabilityDec :=
  ⟨mem_NP, fun L hL =>
    (Cslib.Complexity.CookLevin.Hardness.satDec_npHard L hL).trans satDec_reduction⟩

end MetaMathlibExt.Complexity.NPComplete.PlanarFourRegularThreeColorability
