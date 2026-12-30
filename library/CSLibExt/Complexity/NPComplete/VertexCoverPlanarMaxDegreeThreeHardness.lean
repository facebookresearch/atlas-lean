/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.VertexCoverPlanarMaxDegreeThreeDefs
public import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reducing vertex cover to planar subcubic vertex cover

Use Cook–Levin to get dense CNF and pad it to a rectangle. In each cell a Boolean wire runs
south, and a second one runs east. Three XORs cross them: for inputs `x, y`, computing
`o = x XOR y` makes `x XOR o = y` and `y XOR o = x`. The last triangle of the cell lets the
eastbound wire become true if the cell's literal holds. Each row starts false and must end true.

Each tile has 162 vertices in 76 disjoint cliques. A cover of at most 86 vertices per tile on
average leaves at least 76 per tile on average. Its complement can take at most one vertex per
clique, so it hits every clique. On each even cycle this forces alternation. For a NAND with
inputs `a, b` and output `c`, the clauses
`a ∨ c` and `b ∨ c` are single edges between false vertices. The triangle represents
`¬a ∨ ¬b ∨ ¬c`: its three vertices see the respective true vertices. The tables below describe
one fixed drawing, with extra edges for the two signs, absence of a literal, and row boundaries.
Only a subset of these extra edges is used in any cell. All finite checks use kernel reduction.
-/

namespace MetaMathlibExt.Complexity.NPComplete.VertexCoverPlanarMaxDegreeThree
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding

private abbrev Edge := ℕ × ℕ

-- The 60 consecutive pairs are the alternating choices on the fourteen cycles.
-- The next thirteen cliques stand for ternary clauses; the three singletons are pins.
private def parts : List (List ℕ) :=
  [[0, 1], [2, 3], [4, 5], [6, 7], [8, 9], [10, 11], [12, 13], [14, 15], [16, 17], [18, 19],
   [20, 21], [22, 23], [24, 25], [26, 27], [28, 29], [30, 31], [32, 33], [34, 35], [36, 37],
   [38, 39], [40, 41], [42, 43], [44, 45], [46, 47], [48, 49], [50, 51], [52, 53], [54, 55],
   [56, 57], [58, 59], [60, 61], [62, 63], [64, 65], [66, 67], [68, 69], [70, 71], [72, 73],
   [74, 75], [76, 77], [78, 79], [80, 81], [82, 83], [84, 85], [86, 87], [88, 89], [90, 91],
   [92, 93], [94, 95], [96, 97], [98, 99], [100, 101], [102, 103], [104, 105], [106, 107],
   [108, 109], [110, 111], [112, 113], [114, 115], [116, 117], [118, 119], [120, 121, 122],
   [123, 124, 125], [126, 127, 128], [129, 130, 131], [132, 133, 134], [135, 136, 137],
   [138, 139, 140], [141, 142, 143], [144, 145, 146], [147, 148, 149], [150, 151, 152],
   [153, 154, 155], [156, 157, 158], [159], [160], [161]]

-- Cycles start at 0 (north), 10 (south), 18 (west), 28 (east), and 34 (XOR).
-- The three groups of auxiliary NAND outputs start at 46, 72, and 98. Vertices 120–155
-- form the twelve NAND triangles. At 156–158 we choose a true literal, a true carry,
-- or a false output. Pins 159–161 respectively enforce the two boundaries and absence.
private def body : List Edge :=
  [(0, 1), (0, 9), (1, 2), (2, 3), (2, 84), (3, 4), (3, 135), (4, 5), (4, 74), (5, 6), (5, 132),
   (6, 7), (6, 58), (7, 8), (7, 123), (8, 9), (8, 48), (9, 120), (10, 11), (10, 17), (10, 112),
   (11, 12), (11, 155), (12, 13), (12, 118), (13, 14), (14, 15), (15, 16), (16, 17), (18, 19),
   (18, 27), (19, 20), (19, 121), (20, 21), (20, 54), (21, 22), (21, 126), (22, 23), (22, 70),
   (23, 24), (23, 144), (24, 25), (24, 100), (25, 26), (25, 147), (26, 27), (26, 108), (28, 29),
   (28, 33), (28, 94), (29, 30), (29, 143), (30, 31), (30, 86), (31, 32), (32, 33), (32, 157),
   (34, 35), (34, 45), (34, 68), (35, 36), (35, 131), (36, 37), (36, 60), (37, 38), (37, 133),
   (38, 39), (38, 80), (39, 40), (39, 138), (40, 41), (40, 96), (41, 42), (42, 43), (42, 116),
   (43, 44), (43, 150), (44, 45), (44, 102), (45, 145), (46, 47), (46, 55), (47, 48), (47, 122),
   (48, 49), (49, 50), (49, 124), (50, 51), (50, 62), (51, 52), (52, 53), (52, 66), (53, 54),
   (53, 127), (54, 55), (56, 57), (56, 63), (57, 58), (57, 125), (58, 59), (59, 60), (60, 61),
   (61, 62), (61, 129), (62, 63), (64, 65), (64, 71), (65, 66), (65, 128), (66, 67), (67, 68),
   (67, 130), (68, 69), (69, 70), (70, 71), (72, 73), (72, 81), (73, 74), (73, 134), (74, 75),
   (75, 76), (75, 136), (76, 77), (76, 88), (77, 78), (78, 79), (78, 92), (79, 80), (79, 139),
   (80, 81), (82, 83), (82, 89), (83, 84), (83, 137), (84, 85), (85, 86), (86, 87), (87, 88),
   (87, 141), (88, 89), (90, 91), (90, 97), (91, 92), (91, 140), (92, 93), (93, 94), (93, 142),
   (94, 95), (95, 96), (96, 97), (98, 99), (98, 107), (99, 100), (99, 148), (100, 101),
   (101, 102), (101, 146), (102, 103), (103, 104), (103, 151), (104, 105), (104, 114),
   (105, 106), (106, 107), (106, 110), (108, 109), (108, 113), (109, 110), (109, 149),
   (110, 111), (111, 112), (111, 153), (112, 113), (114, 115), (114, 119), (115, 116),
   (115, 152), (116, 117), (117, 118), (118, 119), (119, 154), (120, 121), (120, 122),
   (121, 122), (123, 124), (123, 125), (124, 125), (126, 127), (126, 128), (127, 128),
   (129, 130), (129, 131), (130, 131), (132, 133), (132, 134), (133, 134), (135, 136),
   (135, 137), (136, 137), (138, 139), (138, 140), (139, 140), (141, 142), (141, 143),
   (142, 143), (144, 145), (144, 146), (145, 146), (147, 148), (147, 149), (148, 149),
   (150, 151), (150, 152), (151, 152), (153, 154), (153, 155), (154, 155), (156, 157),
   (156, 158), (157, 158)]

private def slot (a b : Bool) : Edge :=
  if a then (14, 156) else if b then (15, 156) else (156, 161)

private def localEdges (a b l r : Bool) : List Edge :=
  body ++ [slot a b] ++ (if l then [(27, 159)] else []) ++ (if r then [(158, 160)] else [])

private def Free (p : ℕ → Prop) (es : List Edge) := ∀ e ∈ es, ¬(p e.1 ∧ p e.2)

private def Hits (p : ℕ → Prop) := ∀ t ∈ parts, ∃ v ∈ t, p v

private def color (v : ℕ) : ℕ :=
  if v < 120 then v / 2 else if v < 159 then 60 + (v - 120) / 3 else v - 86

private theorem color_bounds : ∀ u ∈ List.range 162, color u < 76 := by decide +kernel

set_option maxHeartbeats 4000000 in
-- Check all pairs of local indices, not just the edges in the table.
private theorem color_edges : ∀ u ∈ List.range 162, ∀ v ∈ List.range 162,
    u < v → color u = color v → (u, v) ∈ body := by decide +kernel

private theorem color_parts : ∀ t ∈ parts, ∃ i ∈ List.range 76,
    ∀ u ∈ List.range 162, color u = i ↔ u ∈ t := by decide +kernel

private def internal (a b : Bool) := localEdges a b false false

private theorem body_valid : body.Nodup ∧ ∀ e ∈ body, e.1 < e.2 ∧ e.2 < 162 := by decide +kernel

private theorem extra_valid : ∀ a b l r : Bool,
    let es := [slot a b] ++ (if l then [(27, 159)] else []) ++ (if r then [(158, 160)] else [])
    es.Nodup ∧ ∀ e ∈ es, e.1 < e.2 ∧ e.2 < 162 ∧ e ∉ body := by decide +kernel

private def neighbors (es : List Edge) (v : ℕ) : List ℕ :=
  es.filterMap fun e => if e.1 == v then some e.2 else if e.2 == v then some e.1 else none

private def ports : List ℕ := [0, 1, 16, 17, 27, 158, 159, 160]

set_option maxHeartbeats 4000000 in
-- For every slot type and vertex, scan the entire edge list for its neighbors.
private theorem deg : ∀ a b : Bool, ∀ u ∈ List.range 162,
    (neighbors (internal a b) u).length + (if u ∈ ports then 1 else 0) ≤ 3 := by decide +kernel

-- A choice for each pair of input bits, before choosing the final triangle vertex.
private def choice00 : List ℕ :=
  [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 47, 49,
   51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89, 91, 93, 95,
   97, 99, 101, 103, 105, 107, 109, 111, 113, 115, 117, 119, 120, 123, 126, 131, 132, 135, 138,
   143, 144, 147, 150, 155, 159, 160, 161]

private def choice01 : List ℕ :=
  [0, 2, 4, 6, 8, 10, 12, 14, 16, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49,
   51, 53, 55, 57, 59, 61, 63, 64, 66, 68, 70, 73, 75, 77, 79, 81, 83, 85, 87, 89, 90, 92, 94,
   96, 98, 100, 102, 104, 106, 109, 111, 113, 115, 117, 119, 120, 123, 128, 130, 132, 135, 140,
   142, 146, 148, 151, 155, 159, 160, 161]

private def choice10 : List ℕ :=
  [1, 3, 5, 7, 9, 11, 13, 15, 17, 18, 20, 22, 24, 26, 28, 30, 32, 35, 37, 39, 41, 43, 45, 47, 49,
   51, 53, 55, 56, 58, 60, 62, 65, 67, 69, 71, 72, 74, 76, 78, 80, 83, 85, 87, 89, 91, 93, 95,
   97, 99, 101, 103, 105, 107, 109, 111, 113, 114, 116, 118, 121, 125, 126, 129, 134, 136, 139,
   143, 144, 147, 152, 154, 159, 160, 161]

private def choice11 : List ℕ :=
  [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 34, 36, 38, 40, 42, 44, 46, 48,
   50, 52, 54, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 82, 84, 86, 88, 91, 93, 95,
   97, 99, 101, 103, 105, 107, 108, 110, 112, 115, 117, 119, 122, 124, 127, 131, 133, 137, 138,
   141, 145, 149, 150, 153, 159, 160, 161]

private def win (a b x : Bool) : Bool := if x then a else !a && b

private def pick (a b x y : Bool) : List ℕ :=
  (if y then 157 else if win a b x then 156 else 158) ::
    (if x then if y then choice11 else choice10 else if y then choice01 else choice00)

set_option maxHeartbeats 3000000 in
-- Check independence and all 76 choices for each combination of four input bits.
private theorem pick_ok : ∀ a b x y : Bool,
    let t := pick a b x y
    (∀ e ∈ body ++ [slot a b], ¬(e.1 ∈ t ∧ e.2 ∈ t)) ∧
    (∀ i ∈ List.range 76, ∃ v ∈ t, v < 162 ∧ color v = i) ∧
    (0 ∈ t ↔ x = false) ∧ (1 ∈ t ↔ x = true) ∧ (16 ∈ t ↔ x = false) ∧
    (17 ∈ t ↔ x = true) ∧ (27 ∈ t ↔ y = true) ∧ (158 ∈ t ↔ (y || win a b x) = false) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
-- Grind propagates the two input bits through 220 edge constraints and 76 cliques.
set_option maxRecDepth 8192 in
private theorem signals {p : ℕ → Prop} (hp : Hits p) (hf : Free p body) :
    (p 0 ↔ ¬p 1) ∧ (p 16 ↔ ¬p 1) ∧ (p 17 ↔ p 1) ∧
      (p 14 ↔ ¬p 1) ∧ (p 15 ↔ p 1) ∧ (p 157 → p 27) ∧
      (p 156 ∨ p 157 ∨ p 158) ∧ p 159 ∧ p 160 ∧ p 161 := by
  have cons (i : ℕ) (l : List ℕ) : (∃ v ∈ i :: l, p v) ↔ p i ∨ ∃ v ∈ l, p v := by simp
  simp only [Hits, parts, List.forall_mem_cons, cons, List.not_mem_nil,
    false_implies, forall_const, and_true] at hp
  simp only [Free, body, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
    and_true] at hf
  by_cases hx : p 1 <;> by_cases hy : p 27 <;> grind only

/-! ### Translating the tile to a rectangular array -/

private abbrev Bits := List Bool

private def num (t u : ℕ) := 162 * t + u

private def pos (z : Bits) (t : ℕ) := z.getD (2 * t) false
private def neg (z : Bits) (t : ℕ) := z.getD (2 * t + 1) false

private def block (m n : ℕ) (z : Bits) (t : ℕ) : List Edge :=
  ((localEdges (pos z t) (neg z t) (decide (t % n = 0)) (decide (t % n + 1 = n))).map
    fun e => (num t e.1, num t e.2)) ++
  (if decide (t % n + 1 < n) then [(num t 158, num (t + 1) 27)] else []) ++
  (if decide (t + n < m * n) then [(num t 16, num (t + n) 1), (num t 17, num (t + n) 0)] else [])

private def edges (m n : ℕ) (z : Bits) := (List.range (m * n)).flatMap (block m n z)

private def grid (m n : ℕ) (z : Bits) : VertexCoverPlanarMaxDegreeThreeInstance :=
  (162 * (m * n), edges m n z, 86 * (m * n))

private theorem mem_block {m n t : ℕ} {z : Bits} {x y : ℕ} :
    (x, y) ∈ block m n z t ↔
    (∃ e ∈ localEdges (pos z t) (neg z t) (decide (t % n = 0)) (decide (t % n + 1 = n)),
      num t e.1 = x ∧ num t e.2 = y) ∨
    (t % n + 1 < n ∧ x = num t 158 ∧ y = num (t + 1) 27) ∨
    t + n < m * n ∧ ((x = num t 16 ∧ y = num (t + n) 1) ∨
      (x = num t 17 ∧ y = num (t + n) 0)) := by
  simp only [block, List.mem_append, List.mem_map, Prod.mk.injEq, decide_eq_true_eq, or_assoc]
  split_ifs with h k <;> simp [*]

private theorem mem_edges {m n : ℕ} {z : Bits} {e : Edge} :
    e ∈ edges m n z ↔ ∃ t < m * n, e ∈ block m n z t := by simp [edges]

private theorem local_valid {a b l r : Bool} :
    (localEdges a b l r).Nodup ∧ ∀ e ∈ localEdges a b l r, e.1 < e.2 ∧ e.2 < 162 := by
  have h := extra_valid a b l r
  unfold localEdges
  simp only [List.append_assoc] at h ⊢
  constructor
  · rw [List.nodup_append]
    refine ⟨body_valid.1, h.1, ?_⟩
    rintro v hv _ hv' rfl
    exact (h.2 v hv').2.2 hv
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact body_valid.2 e he
  exact ⟨(h.2 e he).1, (h.2 e he).2.1⟩

private theorem next_tile {m n t : ℕ} (ht : t < m * n) (h : t % n + 1 < n) :
    t + 1 < m * n := by
  have hn : n > 0 := by omega
  have hh := Nat.div_lt_iff_lt_mul hn |>.mpr ht
  have he := Nat.mul_le_mul_right n (show t / n + 1 ≤ m by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (t / n)] at he
  have := Nat.div_add_mod t n
  omega

private theorem bounds {m n t x y : ℕ} {z : Bits} (hn : 0 < n) (ht : t < m * n)
    (h : (x, y) ∈ block m n z t) : x / 162 = t ∧ x < y ∧ y < 162 * (m * n) := by
  rcases mem_block.mp h with ⟨e, he, rfl, rfl⟩ | ⟨hh, rfl, rfl⟩ | ⟨hh, h'⟩
  · obtain ⟨hh, hh'⟩ := local_valid.2 e he
    unfold num; omega
  · have := next_tile ht hh
    unfold num; omega
  · rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold num <;> omega

private theorem nodup_block (m n t : ℕ) (z : Bits) (hn : 0 < n) : (block m n z t).Nodup := by
  unfold block
  rw [List.append_assoc, List.nodup_append]
  refine ⟨(List.nodup_map_iff_inj_on local_valid.1).mpr ?_, ?_, ?_⟩
  · intro e _ f _ h
    simp only [num, Prod.mk.injEq, Nat.add_left_cancel_iff] at h
    exact Prod.ext h.1 h.2
  · split_ifs <;> simp [num]
  · rintro e he _ hf rfl
    obtain ⟨f, h, rfl⟩ := List.mem_map.mp he
    have hh := (local_valid.2 f h).2
    split_ifs at hf <;> simp [num] at hf <;> omega

private theorem simple {m n : ℕ} (hn : 0 < n) (z : Bits) :
    (edges m n z).Nodup ∧ ∀ e ∈ edges m n z,
      e.1 < 162 * (m * n) ∧ e.2 < 162 * (m * n) ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ edges m n z := by
  constructor
  · refine List.nodup_flatMap.mpr ⟨fun t _ => nodup_block _ _ _ _ hn, ?_⟩
    refine List.pairwise_iff_getElem.mpr ?_
    intro i j hi hj hij
    simp only [List.length_range] at hi hj
    simp only [Function.onFun, List.getElem_range]
    rintro ⟨x, y⟩ hx hy
    exact hij.ne ((bounds hn hi hx).1.symm.trans (bounds hn hj hy).1)
  rintro ⟨x, y⟩ h
  obtain ⟨t, ht, he⟩ := mem_edges.mp h
  obtain ⟨-, hxy, hy⟩ := bounds hn ht he
  refine ⟨hxy.trans hy, hy, hxy.ne, fun h' => ?_⟩
  obtain ⟨s, hs, h'⟩ := mem_edges.mp h'
  exact hxy.not_ge (bounds hn hs h').2.1.le

/-! ### A straight-line drawing, checked on pairs of nearby tiles -/

private abbrev Pt := ℕ × ℕ

-- Coordinates in a square of side 1200000. The points of each cycle follow the circular
-- order of its incidences. We only use these integer coordinates to prove planarity.
private def points : List Pt :=
  [(599995, 99002), (600005, 99002), (600242, 100970), (600099, 100995), (600000, 101000),
   (599875, 100992), (599628, 100928), (599485, 100857), (599408, 100806), (599331, 100743),
   (599336, 1099251), (599485, 1099142), (599700, 1099046), (600437, 1099105), (600443, 1099104),
   (600452, 1099109), (600005, 1100999), (599995, 1100999), (100741, 599329), (100744, 599332),
   (100813, 599418), (100874, 599514), (100959, 599717), (100988, 600149), (100933, 600358),
   (100874, 600485), (100784, 600619), (99000, 600000), (799029, 599757), (799292, 599292),
   (799552, 599105), (800005, 600999), (800000, 601000), (799995, 600999), (499022, 599787),
   (499485, 599142), (500066, 599002), (500274, 599038), (500447, 599105), (500624, 599219),
   (500894, 599552), (499939, 600996), (499933, 600997), (499485, 600857), (499186, 600581),
   (499016, 600182), (379482, 399146), (379485, 399142), (380591, 399193), (380668, 399256),
   (380813, 399418), (379414, 400807), (379408, 400806), (379255, 400667), (379186, 400581),
   (379186, 400576), (519482, 299146), (519485, 299142), (520371, 299071), (519939, 300996),
   (519933, 300997), (519559, 300897), (519186, 300581), (519186, 300576), (269482, 549146),
   (269485, 549142), (270591, 549193), (270923, 549615), (270977, 550212), (269044, 550286),
   (269040, 550282), (269041, 550277), (599290, 399296), (599292, 399292), (600000, 399000),
   (600124, 399007), (600447, 399105), (600005, 400999), (600000, 401000), (599725, 400961),
   (599552, 400894), (599549, 400890), (649290, 299296), (649292, 299292), (649757, 299029),
   (650452, 300890), (650447, 300894), (650178, 300983), (649552, 300894), (649549, 300890),
   (599290, 549296), (599292, 549292), (600000, 549000), (600780, 549375), (600970, 550242),
   (599110, 550451), (599105, 550447), (599105, 550442), (359013, 699855), (359011, 699850),
   (359066, 699641), (359485, 699142), (360813, 699418), (360983, 699817), (360933, 700358),
   (359191, 700585), (359186, 700581), (359186, 700576), (289215, 749380), (289485, 749142),
   (290813, 749418), (290824, 750565), (290663, 750748), (290660, 750751), (489066, 749641),
   (489485, 749142), (490066, 749002), (490304, 750950), (490299, 750953), (489750, 750968),
   (384000, 340000), (334000, 390000), (362000, 370000), (510000, 250000), (488000, 280000),
   (502000, 270000), (235000, 525000), (263000, 505000), (252000, 520000), (439000, 465000),
   (414000, 490000), (437000, 495000), (570000, 340000), (560000, 390000), (570000, 370000),
   (615000, 250000), (615000, 280000), (620000, 270000), (560000, 525000), (570000, 505000),
   (570000, 520000), (680000, 465000), (675000, 490000), (695000, 495000), (298000, 630000),
   (338000, 630000), (324000, 640000), (235000, 675000), (261000, 685000), (254000, 690000),
   (455000, 675000), (441000, 685000), (454000, 690000), (443000, 855000), (463000, 855000),
   (474000, 890000), (700000, 900000), (800000, 700000), (1100000, 600000), (50000, 610000),
   (1150000, 590000), (650000, 801000)]

private def point (v : ℕ) : Pt := points.getD v (0, 0)

private abbrev Seg := Pt × Pt

private def move (i j : ℕ) (a : Pt) : Pt := (1200000 * j + a.1, 1200000 * i + a.2)

private def shift (i j : ℕ) (s : Seg) : Seg := (move i j s.1, move i j s.2)

private def stencil : List Seg :=
  ((body ++ [(27, 159), (158, 160), (14, 156), (15, 156), (156, 161)]).map
    fun (e : Edge) => (point e.1, point e.2)) ++
    [(point 158, move 0 1 (point 27)), (point 16, move 1 0 (point 1)),
      (point 17, move 1 0 (point 0))]

private def det (a b c : Pt) : ℤ :=
  ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) - ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)

-- Bounding boxes, strict separation by a supporting line, a common endpoint with
-- distinct supporting lines, or identical oriented edges.
private def test (a b c d : Pt) : Bool :=
  max a.1 b.1 < min c.1 d.1 || max c.1 d.1 < min a.1 b.1 ||
  max a.2 b.2 < min c.2 d.2 || max c.2 d.2 < min a.2 b.2 ||
  0 < det a b c * det a b d || 0 < det c d a * det c d b ||
  ((a == c || b == c) && det a b d != 0) || ((a == d || b == d) && det a b c != 0) ||
  (a == c && b == d)

-- The stencil includes bridges to the next column and row. Up to translation and
-- exchanging the two edges there are only five possible overlapping placements.
private def checked (i j k l : ℕ) : Bool :=
  (stencil.map (shift i j)).all fun e =>
    (stencil.map (shift k l)).all fun f => test e.1 e.2 f.1 f.2


set_option maxHeartbeats 4000000 in
-- Each of the five placements requires testing every pair of segments.
private theorem nearby : checked 0 0 0 0 && checked 0 0 0 1 && checked 0 0 1 0 &&
    checked 0 0 1 1 && checked 0 1 1 0 := by decide +kernel

private theorem inside : ∀ e ∈ stencil, e.1.1 < 2400000 ∧ e.2.1 < 2400000 ∧
    e.1.2 < 2400000 ∧ e.2.2 < 2400000 := by decide +kernel

private theorem unique : ∀ u ∈ List.range 162, (point u).1 < 1200000 ∧ (point u).2 < 1200000 ∧
    ∀ v ∈ List.range 162, point u = point v → u = v := by decide +kernel

private abbrev Plane := ℝ × ℝ

private def cast (a : Pt) : Plane := (a.1, a.2)

private def along (s : Seg) := SimpleGraph.Segment (cast s.1) (cast s.2)

private def Safe (s t : Seg) : Prop :=
  s = t ∨ ∀ p, p ∈ along s → p ∈ along t →
    (p = cast s.1 ∨ p = cast s.2) ∧ (p = cast t.1 ∨ p = cast t.2)

private theorem Safe.symm {s t : Seg} (h : Safe s t) : Safe t s := by
  rcases h with h | h
  · exact Or.inl h.symm
  exact Or.inr fun p hp hq => (h p hq hp).symm

private theorem interval {x y t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    min x y ≤ x + t * (y - x) ∧ x + t * (y - x) ≤ max x y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]
    constructor <;> nlinarith

private theorem box {p : Plane} {s : Seg} (h : p ∈ along s) :
    ((min s.1.1 s.2.1 : ℕ) : ℝ) ≤ p.1 ∧ p.1 ≤ ((max s.1.1 s.2.1 : ℕ) : ℝ) ∧
    ((min s.1.2 s.2.2 : ℕ) : ℝ) ≤ p.2 ∧ p.2 ≤ ((max s.1.2 s.2.2 : ℕ) : ℝ) := by
  obtain ⟨t, ht, hu, hx, hy⟩ := h
  rw [hx, hy, Nat.cast_min, Nat.cast_max, Nat.cast_min, Nat.cast_max]
  exact ⟨(interval ht hu).1, (interval ht hu).2, interval ht hu⟩

private def side (a b : Pt) (p : Plane) : ℝ :=
  ((b.1 : ℝ) - a.1) * (p.2 - a.2) - ((b.2 : ℝ) - a.2) * (p.1 - a.1)

private theorem crosses {a b c d : Pt} {p : Plane} (h : p ∈ along (a, b))
    (h' : p ∈ along (c, d)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) * det a b c + t * det a b d = 0 ∧
      (t = 0 → p = cast c) ∧ (t = 1 → p = cast d) := by
  obtain ⟨u, _, _, hx, hy⟩ := h
  obtain ⟨t, ht, hu, hx', hy'⟩ := h'
  simp only [cast] at hx hy hx' hy'
  have h0 : side a b p = 0 := by unfold side; rw [hx, hy]; ring
  refine ⟨t, ht, hu, ?_, ?_, ?_⟩
  · rw [← h0]
    unfold side det
    rw [hx', hy']
    push_cast
    ring
  · intro he; subst t; exact Prod.ext (by simpa [cast] using hx') (by simpa [cast] using hy')
  · intro he; subst t; exact Prod.ext (by simpa [cast] using hx') (by simpa [cast] using hy')

private theorem same_side {a b c d : Pt} {p : Plane} (h : p ∈ along (a, b))
    (h' : p ∈ along (c, d)) (hd : 0 < det a b c * det a b d) : False := by
  obtain ⟨t, ht, hu, he, -⟩ := crosses h h'
  have hd' : (0 : ℝ) < (det a b c : ℝ) * det a b d := by exact_mod_cast hd
  rcases mul_pos_iff.mp hd' with h | h <;> rcases h with ⟨h₁, h₂⟩ <;>
    rcases ht.eq_or_lt with h | h <;> nlinarith

private theorem touching {a b c d : Pt} {p : Plane} (h : p ∈ along (a, b))
    (h' : p ∈ along (c, d)) (hc : (a = c ∨ b = c) ∧ det a b d ≠ 0 ∨
      (a = d ∨ b = d) ∧ det a b c ≠ 0) :
    (p = cast a ∨ p = cast b) ∧ (p = cast c ∨ p = cast d) := by
  obtain ⟨t, _, _, he, h0, h1⟩ := crosses h h'
  rcases hc with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · have : det a b c = 0 := by rcases hc with rfl | rfl <;> simp [det]; ring
    simp only [this, Int.cast_zero, mul_zero, zero_add, mul_eq_zero, Int.cast_eq_zero, hd,
      or_false] at he
    rw [h0 he]
    rcases hc with rfl | rfl <;> simp
  · have : det a b d = 0 := by rcases hc with rfl | rfl <;> simp [det]; ring
    simp only [this, Int.cast_zero, mul_zero, add_zero, mul_eq_zero, Int.cast_eq_zero, hd,
      or_false] at he
    rw [h1 (sub_eq_zero.mp he).symm]
    rcases hc with rfl | rfl <;> simp

private theorem test_safe {a b c d : Pt} (h : test a b c d) : Safe (a,b) (c,d) := by
  simp only [test, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne] at h
  rcases h with h | ⟨rfl, rfl⟩
  · right
    intro p hp hq
    have hb := box hp
    have hb' := box hq
    dsimp only at hb hb'
    rcases h with ((((((hx | hx) | hy) | hy) | he) | he) | ht) | ht
    · exact ((Nat.cast_lt (α := ℝ)).mpr hx |>.not_ge (hb'.1.trans hb.2.1)).elim
    · exact ((Nat.cast_lt (α := ℝ)).mpr hx |>.not_ge (hb.1.trans hb'.2.1)).elim
    · exact ((Nat.cast_lt (α := ℝ)).mpr hy |>.not_ge (hb'.2.2.1.trans hb.2.2.2)).elim
    · exact ((Nat.cast_lt (α := ℝ)).mpr hy |>.not_ge (hb.2.2.1.trans hb'.2.2.2)).elim
    · exact (same_side hp hq he).elim
    · exact (same_side hq hp he).elim
    · exact touching hp hq (.inl ht)
    · exact touching hp hq (.inr ht)
  · exact Or.inl rfl

private theorem move_add (i j k l : ℕ) (p : Pt) :
    move (i + k) (j + l) p = move i j (move k l p) := by
  simp [move, Nat.mul_add, Nat.add_assoc]

private theorem shift_add (i j k l : ℕ) (s : Seg) :
    shift (i + k) (j + l) s = shift i j (shift k l s) := by simp [shift, move_add]

private def origin (i j : ℕ) (p : Plane) : Plane :=
  (p.1 - (1200000 : ℝ) * j, p.2 - (1200000 : ℝ) * i)

private theorem unshift {s : Seg} {p : Plane} {i j : ℕ} (h : p ∈ along (shift i j s)) :
    origin i j p ∈ along s := by
  obtain ⟨t, ht, hu, he, hf⟩ := h
  refine ⟨t, ht, hu, ?_, ?_⟩ <;> simp only [shift, move, cast, origin] at * <;>
    push_cast at * <;> linarith

private theorem restore {p : Plane} {q : Pt} {i j : ℕ} (h : origin i j p = cast q) :
    p = cast (move i j q) := by
  simp only [Prod.ext_iff, origin, cast, move] at h ⊢
  push_cast
  constructor <;> linarith

private theorem Safe.shifted {s t : Seg} (h : Safe s t) (i j : ℕ) :
    Safe (shift i j s) (shift i j t) := by
  rcases h with rfl | h
  · exact .inl rfl
  right
  intro p hp hq
  obtain ⟨h₁, h₂⟩ := h _ (unshift hp) (unshift hq)
  exact ⟨h₁.imp restore restore, h₂.imp restore restore⟩

private theorem of_check_aux {es : List Seg} {i j k l : ℕ} (h :
    ((es.map (shift i j)).all fun e =>
      (es.map (shift k l)).all fun f => test e.1 e.2 f.1 f.2) = true) {s t : Seg}
    (hs : s ∈ es) (ht : t ∈ es) : Safe (shift i j s) (shift k l t) := by
  simp only [List.all_eq_true, List.forall_mem_map] at h
  have h' := h s hs t ht
  exact test_safe (a := (shift i j s).1) (b := (shift i j s).2)
    (c := (shift k l t).1) (d := (shift k l t).2) h'

private theorem of_check {i j k l : ℕ} (h : checked i j k l) {s t : Seg}
    (hs : s ∈ stencil) (ht : t ∈ stencil) : Safe (shift i j s) (shift k l t) :=
  of_check_aux (es := stencil) (i := i) (j := j) (k := k) (l := l) h hs ht

private theorem tile_safe {s t : Seg} (hs : s ∈ stencil) (ht : t ∈ stencil)
    {i j k l : ℕ} (hi : i ≤ k) : Safe (shift i j s) (shift k l t) := by
  have h := nearby
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩, h₄⟩ := h
  by_cases far : i + 2 ≤ k ∨ j + 2 ≤ l ∨ l + 2 ≤ j
  · right
    intro p hp hq
    have h₅ := box hp
    have h₆ := box hq
    have h₇ := inside s hs
    have h₈ := inside t ht
    have x := Nat.cast_le (α := ℝ) |>.mp (h₆.1.trans h₅.2.1)
    have y := Nat.cast_le (α := ℝ) |>.mp (h₆.2.2.1.trans h₅.2.2.2)
    have z := Nat.cast_le (α := ℝ) |>.mp (h₅.1.trans h₆.2.1)
    simp only [shift, move] at x y z
    omega
  rcases show k = i ∨ k = i + 1 by omega with rfl | rfl <;>
    rcases show l = j ∨ l = j + 1 ∨ j = l + 1 by omega with rfl | rfl | rfl
  · simpa [← shift_add] using (of_check h₀ hs ht).shifted k l
  · simpa [← shift_add] using (of_check h₁ hs ht).shifted k j
  · simpa [← shift_add] using (of_check h₁ ht hs).symm.shifted k l
  · simpa [← shift_add] using (of_check h₂ hs ht).shifted i l
  · simpa [← shift_add] using (of_check h₃ hs ht).shifted i j
  · simpa [← shift_add] using (of_check h₄ hs ht).shifted i l

private def loc (n x : ℕ) : Pt :=
  move (x / 162 / n) (x / 162 % n) (point (x % 162))

private theorem loc_num (n t : ℕ) {u : ℕ} (hu : u < 162) :
    loc n (num t u) = move (t / n) (t % n) (point u) := by
  simp [loc, num, Nat.mul_add_div (by decide : 162 > 0),
    Nat.mod_eq_of_lt hu, Nat.div_eq_of_lt hu]

private theorem loc_inj (n : ℕ) : Function.Injective (loc n) := by
  intro x y he
  obtain ⟨hx, hx', hu⟩ := unique (x % 162) (List.mem_range.mpr (by omega))
  obtain ⟨hy, hy', -⟩ := unique (y % 162) (List.mem_range.mpr (by omega))
  simp only [loc, move, Prod.mk.injEq] at he
  have hi : x / 162 / n = y / 162 / n := by omega
  have hj : x / 162 % n = y / 162 % n := by omega
  rw [hi, hj] at he
  have hv := hu (y % 162) (List.mem_range.mpr (by omega))
    (Prod.ext (Nat.add_left_cancel he.1) (Nat.add_left_cancel he.2))
  have h := Nat.div_add_mod (x / 162) n
  rw [hi, hj, Nat.div_add_mod] at h
  omega

private theorem step_right {n t : ℕ} (hj : t % n + 1 < n) :
    (t + 1) / n = t / n ∧ (t + 1) % n = t % n + 1 := by
  have he : t + 1 = n * (t / n) + (t % n + 1) := by rw [← Nat.add_assoc, Nat.div_add_mod]
  rw [he, Nat.mul_add_div (by omega : n > 0), Nat.mul_add_mod, Nat.div_eq_of_lt hj,
    Nat.mod_eq_of_lt hj, Nat.add_zero]
  exact ⟨rfl, rfl⟩

private theorem drawn {m n t x y : ℕ} {z : Bits} (hn : 0 < n) (h : (x, y) ∈ block m n z t) :
    ∃ s ∈ stencil, (loc n x, loc n y) = shift (t / n) (t % n) s := by
  rcases mem_block.mp h with ⟨e, he, rfl, rfl⟩ | ⟨hj, rfl, rfl⟩ | ⟨-, h'⟩
  · obtain ⟨h₁, h₂⟩ := local_valid.2 e he
    refine ⟨(point e.1, point e.2), ?_, ?_⟩
    · refine List.mem_append_left _ (List.mem_map.mpr ⟨e, ?_, rfl⟩)
      simp only [localEdges, slot, List.mem_append, List.mem_singleton] at he
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil]
      split_ifs at he <;> simp only [List.mem_singleton, List.not_mem_nil] at he <;> tauto
    rw [loc_num _ _ (h₁.trans h₂), loc_num _ _ h₂]
    rfl
  · obtain ⟨hr, hc⟩ := step_right hj
    refine ⟨(point 158, move 0 1 (point 27)), List.mem_append_right _ (by simp), ?_⟩
    rw [loc_num _ _ (by decide), loc_num _ _ (by decide), hr, hc]
    simp only [shift, ← move_add, Nat.add_zero]
  · rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨(point 16, move 1 0 (point 1)), List.mem_append_right _ (by simp), ?_⟩
      rw [loc_num _ _ (by decide), loc_num _ _ (by decide)]
      simp only [shift, ← move_add, Nat.add_zero, Nat.add_div_right _ hn, Nat.add_mod_right]
    · refine ⟨(point 17, move 1 0 (point 0)), List.mem_append_right _ (by simp), ?_⟩
      rw [loc_num _ _ (by decide), loc_num _ _ (by decide)]
      simp only [shift, ← move_add, Nat.add_zero, Nat.add_div_right _ hn, Nat.add_mod_right]

private theorem seg_flip {p a b : Plane} (h : p ∈ SimpleGraph.Segment a b) :
    p ∈ SimpleGraph.Segment b a := by
  obtain ⟨t, ht, hu, hx, hy⟩ := h
  refine ⟨1 - t, by linarith, by linarith, ?_, ?_⟩ <;> linarith

private theorem planar {m n : ℕ} (hn : 0 < n) (z : Bits) : (Graph (grid m n z)).IsPlanar := by
  change (Karp.edgeGraph (162 * (m * n)) (edges m n z)).IsPlanar
  let f : Fin (162 * (m * n)) → Plane := fun v => cast (loc n v.val)
  have hf : Function.Injective f := by
    intro u v he
    simp only [f, cast, Prod.mk.injEq, Nat.cast_inj] at he
    exact Fin.ext (loc_inj n (Prod.ext he.1 he.2))
  refine .inr ⟨f, hf, fun _ _ h => hf.ne h.ne, ?_⟩
  intro v w x y hv hx hd p hp
  have aux {a b c d : Fin (162 * (m * n))} (hab : (a.val, b.val) ∈ edges m n z)
      (hcd : (c.val, d.val) ∈ edges m n z) (hne : ({a,b} : Set _) ≠ {c,d})
      (h₁ : p ∈ SimpleGraph.Segment (f a) (f b)) (h₂ : p ∈ SimpleGraph.Segment (f c) (f d)) :
      (p = f a ∨ p = f b) ∧ (p = f c ∨ p = f d) := by
    obtain ⟨t, -, ht⟩ := mem_edges.mp hab
    obtain ⟨u, -, hu⟩ := mem_edges.mp hcd
    obtain ⟨e, he, he'⟩ := drawn hn ht
    obtain ⟨g, hg, hg'⟩ := drawn hn hu
    have hs : Safe (loc n a, loc n b) (loc n c, loc n d) := by
      rw [he', hg']
      rcases le_total (t / n) (u / n) with h | h
      · exact tile_safe he hg h
      exact (tile_safe hg he h).symm
    rcases hs with heq | hs
    · obtain ⟨h, h'⟩ := Prod.mk.inj heq
      exact (hne (by rw [show a = c from Fin.ext (loc_inj n h),
        show b = d from Fin.ext (loc_inj n h')])).elim
    exact hs p h₁ h₂
  simp only [Karp.edgeGraph, SimpleGraph.fromRel_adj] at hv hx
  obtain ⟨h₁, h₂⟩ := hp
  change (p = f v ∨ p = f w) ∧ (p = f x ∨ p = f y)
  rcases hv.2 with hv | hv <;> rcases hx.2 with hx | hx
  · exact aux hv hx hd h₁ h₂
  · exact (aux hv hx (by rwa [Set.pair_comm y x]) h₁ (seg_flip h₂)).imp id Or.symm
  · exact (aux hv hx (by rwa [Set.pair_comm w v]) (seg_flip h₁) h₂).imp Or.symm id
  · exact (aux hv hx (by rwa [Set.pair_comm w v, Set.pair_comm y x])
      (seg_flip h₁) (seg_flip h₂)).imp Or.symm Or.symm

/-! ### At most one extra neighbor at a port -/

private def mate (n t : ℕ) : ℕ → ℕ
  | 0 => num (t - n) 17
  | 1 => num (t - n) 16
  | 16 => num (t + n) 1
  | 17 => num (t + n) 0
  | 27 => if t % n = 0 then num t 159 else num (t - 1) 158
  | 158 => if t % n + 1 = n then num t 160 else num (t + 1) 27
  | 159 => num t 27
  | _ => num t 158

private def hood (n : ℕ) (z : Bits) (t u : ℕ) :=
  ((neighbors (internal (pos z t) (neg z t)) u).map (num t)) ++
    if u ∈ ports then [mate n t u] else []

private def near (n : ℕ) (z : Bits) (x y : ℕ) := y ∈ hood n z (x / 162) (x % 162)

private theorem near_num {u : ℕ} (hu : u < 162) (n t : ℕ) (z : Bits) (y : ℕ) :
    near n z (num t u) y ↔ y ∈ hood n z t u := by
  simp [near, num, Nat.mul_add_div (by decide : 162 > 0),
    Nat.mod_eq_of_lt hu, Nat.div_eq_of_lt hu]

private theorem near_port {n t u y : ℕ} {z : Bits} (h : u ∈ ports) (hy : y = mate n t u) :
    near n z (num t u) y := by
  have hu : u < 162 := (show ∀ v ∈ ports, v < 162 by decide) _ h
  exact (near_num hu ..).mpr (List.mem_append_right _ (by simp [h, hy]))

private theorem near_edge {m n x y : ℕ} {z : Bits} (h : (x, y) ∈ edges m n z) :
    near n z x y ∧ near n z y x := by
  obtain ⟨t, -, ht⟩ := mem_edges.mp h
  rcases mem_block.mp ht with ⟨e, he, rfl, rfl⟩ | ⟨hj, rfl, rfl⟩ | ⟨-, ht'⟩
  · have h' : e ∈ internal (pos z t) (neg z t) ∨
        (t % n = 0 ∧ e = (27, 159)) ∨ (t % n + 1 = n ∧ e = (158, 160)) := by
      simp only [localEdges, List.mem_append, decide_eq_true_eq] at he
      simp only [internal, localEdges, Bool.false_eq_true, ↓reduceIte, List.append_nil,
        List.mem_append, List.mem_singleton]
      split_ifs at he <;> simp only [List.mem_singleton, List.not_mem_nil] at he <;> tauto
    rcases h' with h' | ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩
    · obtain ⟨h₁, h₂⟩ := local_valid.2 e h'
      rw [near_num (h₁.trans h₂), near_num h₂]
      constructor <;> apply List.mem_append_left <;> apply List.mem_map_of_mem <;>
        refine List.mem_filterMap.mpr ⟨e, h', ?_⟩ <;> simp [h₁.ne]
    · exact ⟨near_port (by decide) (by simp [mate, h₁]), near_port (by decide) rfl⟩
    · exact ⟨near_port (by decide) (by simp [mate, h₁]), near_port (by decide) rfl⟩
  · exact ⟨near_port (by decide) (by simp [mate, hj.ne]),
      near_port (by decide) (by simp [mate, (step_right hj).2])⟩
  rcases ht' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact ⟨near_port (by decide) rfl, near_port (by decide) (by simp [mate])⟩

open Classical in
private theorem degree (m n : ℕ) (z : Bits) (v : Fin (162 * (m * n))) :
    (Graph (grid m n z)).degree v ≤ 3 := by
  let s := (Graph (grid m n z)).neighborFinset v
  let u := v.val % 162
  let t := v.val / 162
  have h : s.image Fin.val ⊆ (hood n z t u).toFinset := by
    intro a ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
    have he := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    simp only [Graph, grid, Karp.edgeGraph] at he
    rw [List.mem_toFinset]
    exact he.2.elim (fun h => (near_edge (m := m) (n := n) (z := z) h).1)
      (fun h => (near_edge (m := m) (n := n) (z := z) h).2)
  have hh := (Finset.card_le_card h).trans (List.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ Fin.val_injective] at hh
  refine hh.trans ?_
  have hu : u < 162 := Nat.mod_lt _ (by decide)
  have hd := deg (pos z t) (neg z t) u (List.mem_range.mpr hu)
  unfold hood
  split_ifs with hp <;> simpa [hp] using hd

/-! ### The cover bound forces one choice per clique -/

private def bucket (v : ℕ) := 76 * (v / 162) + color (v % 162)

private theorem bucket_num (t : ℕ) {u : ℕ} (hu : u < 162) :
    bucket (num t u) = 76 * t + color u := by
  simp [bucket, num, Nat.mul_add_div (by decide : 162 > 0), Nat.mod_eq_of_lt hu,
    Nat.div_eq_of_lt hu]

private theorem same_bucket {m n x y : ℕ} {z : Bits} (hx : x < y) (hy : y < 162 * (m * n))
    (he : bucket x = bucket y) : (x, y) ∈ edges m n z := by
  have hh := color_bounds (x % 162) (List.mem_range.mpr (by omega))
  have hk := color_bounds (y % 162) (List.mem_range.mpr (by omega))
  unfold bucket at he
  have ht : x / 162 = y / 162 := by omega
  have hc : color (x % 162) = color (y % 162) := by omega
  have h₀ := color_edges _ (List.mem_range.mpr (show x % 162 < 162 by omega)) _
    (List.mem_range.mpr (show y % 162 < 162 by omega)) (by omega) hc
  refine mem_edges.mpr ⟨x / 162, by omega,
    mem_block.mpr (.inl ⟨(x % 162, y % 162), ?_, ?_, ?_⟩)⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h₀))
  · exact Nat.div_add_mod x 162
  · rw [ht]; exact Nat.div_add_mod y 162

private def Full (m n : ℕ) (z : Bits) := ∃ p : ℕ → Prop, Free p (edges m n z) ∧
  ∀ t < m * n, ∀ i ∈ List.range 76, ∃ v < 162, color v = i ∧ p (num t v)

private theorem full_iff {m n : ℕ} (hn : 0 < n) (z : Bits) :
    VertexCoverPlanarMaxDegreeThreeFeasible (grid m n z) ↔ Full m n z := by
  classical
  let N := 162 * (m * n)
  let f (v : Fin N) := bucket v
  change (∃ s : Finset (Fin N), s.card ≤ 86 * (m * n) ∧
    (Karp.edgeGraph N (edges m n z)).IsVertexCover ↑s) ↔ _
  constructor
  · rintro ⟨s, hs, hcov⟩
    have hi := SimpleGraph.isIndepSet_compl_iff_isVertexCover.mpr hcov
    have hinj : Set.InjOn f ↑sᶜ := by
      intro a ha b hb he
      simp only [Finset.coe_compl] at ha hb
      by_contra h
      apply hi ha hb h
      rw [Karp.edgeGraph, SimpleGraph.fromRel_adj]
      refine ⟨h, ?_⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with h' | h'
      · exact Or.inl (same_bucket h' b.isLt he)
      · exact Or.inr (same_bucket h' a.isLt he.symm)
    have heq : sᶜ.image f = Finset.range (76 * (m * n)) := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_range]
        have hv : v.val < 162 * (m * n) := v.isLt
        have hh := color_bounds (v.val % 162) (List.mem_range.mpr (by omega))
        unfold f bucket
        omega
      rw [Finset.card_image_of_injOn hinj, Finset.card_compl, Fintype.card_fin, Finset.card_range]
      unfold N; omega
    refine ⟨fun x => ∃ a : Fin N, a ∈ sᶜ ∧ a.val = x, ?_, ?_⟩
    · rintro ⟨x, y⟩ h ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
      have hab : a ≠ b := fun he => (simple hn z).2 _ h |>.2.2.1 (congrArg Fin.val he)
      simp only [Finset.mem_compl] at ha hb
      exact hi ha hb hab ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hab, .inl h⟩)
    intro t ht i hi'
    have hit : 76 * t + i ∈ sᶜ.image f := by
      rw [heq, Finset.mem_range]; have := List.mem_range.mp hi'; omega
    obtain ⟨a, ha, hh⟩ := Finset.mem_image.mp hit
    have hc := color_bounds (a.val % 162) (List.mem_range.mpr (by omega))
    have := List.mem_range.mp hi'
    unfold f bucket at hh
    exact ⟨a.val % 162, by omega, by omega, a, ha, by unfold num; omega⟩
  rintro ⟨p, hp, hh⟩
  let s := Finset.univ.filter fun a : Fin N => p a
  have hsize : Finset.range (76 * (m * n)) ⊆ s.image f := by
    intro x hx
    rw [Finset.mem_range] at hx
    obtain ⟨v, hv, hc, h⟩ := hh (x / 76) (by omega) (x % 76) (List.mem_range.mpr (by omega))
    let a : Fin N := ⟨num (x / 76) v, by unfold num N; omega⟩
    refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
    exact (bucket_num _ hv).trans (by rw [hc, Nat.div_add_mod])
  refine ⟨sᶜ, ?_, ?_⟩
  · have hc := (Finset.card_le_card hsize).trans Finset.card_image_le
    rw [Finset.card_range] at hc
    rw [Finset.card_compl, Fintype.card_fin]
    unfold N; omega
  rw [Finset.coe_compl, SimpleGraph.isVertexCover_compl]
  intro a ha b hb _ he
  have h₁ := (Finset.mem_filter.mp ha).2
  have h₂ := (Finset.mem_filter.mp hb).2
  rw [Karp.edgeGraph, SimpleGraph.fromRel_adj] at he
  exact he.2.elim (fun h => hp _ h ⟨h₁, h₂⟩) (fun h => hp _ h ⟨h₂, h₁⟩)

/-! ### Reading an assignment down the columns -/

private def lit (z : Bits) (t : ℕ) (x : Bool) := win (pos z t) (neg z t) x

private def Rows (m n : ℕ) (z : Bits) : Prop :=
  ∃ x : ℕ → Bool, ∀ i < m, ∃ j < n, lit z (i * n + j) (x j) = true

private theorem cell_lt {i j m n : ℕ} (hi : i < m) (hj : j < n) : i * n + j < m * n := by
  have h := Nat.mul_le_mul_right n (show i + 1 ≤ m from hi)
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

private theorem cell_div {j n : ℕ} (i : ℕ) (hj : j < n) :
    (i * n + j) / n = i ∧ (i * n + j) % n = j := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega : n > 0), Nat.mul_add_mod,
    Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj, Nat.add_zero]
  exact ⟨rfl, rfl⟩

private theorem local_sound {p : ℕ → Prop} {a b l r : Bool} (hp : Hits p)
    (hf : Free p (localEdges a b l r)) (x : Bool) (hx : x = true ↔ p 1) :
    (p 0 ↔ ¬p 1) ∧ (p 16 ↔ ¬p 1) ∧ (p 17 ↔ p 1) ∧
    (l = true → ¬p 27) ∧ (r = true → ¬p 158) ∧ (¬p 158 → p 27 ∨ win a b x) := by
  simp only [Free, localEdges, List.forall_mem_append, List.forall_mem_singleton] at hf
  obtain ⟨⟨⟨he, hs⟩, hl⟩, hr⟩ := hf
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := signals hp he
  refine ⟨h₀, h₁, h₂, ?_, ?_, ?_⟩
  · intro h h'
    exact hl (27, 159) (by simp [h]) ⟨h', h₇⟩
  · intro h h'
    exact hr (158, 160) (by simp [h]) ⟨h', h₈⟩
  cases a <;> cases b <;> cases x <;> simp [win, slot] at hs hx ⊢ <;> tauto

private theorem rows_of_full {m n : ℕ} {z : Bits} (hn : 0 < n) (h : Full m n z) : Rows m n z := by
  classical
  obtain ⟨p, hp, hc⟩ := h
  let val (t : ℕ) := decide (p (num t 1))
  have cell (t : ℕ) (ht : t < m * n) :
      (p (num t 0) ↔ ¬p (num t 1)) ∧ (p (num t 16) ↔ ¬p (num t 1)) ∧
      (p (num t 17) ↔ p (num t 1)) ∧ (t % n = 0 → ¬p (num t 27)) ∧
      (t % n + 1 = n → ¬p (num t 158)) ∧
      (¬p (num t 158) → p (num t 27) ∨ lit z t (val t)) := by
    have hhit : Hits (fun u => p (num t u)) := by
      intro b hb
      obtain ⟨i, hi, hu⟩ := color_parts b hb
      obtain ⟨v, hv, he, hv'⟩ := hc t ht i hi
      exact ⟨v, (hu v (List.mem_range.mpr hv)).mp he, hv'⟩
    have hf : Free (fun u => p (num t u))
        (localEdges (pos z t) (neg z t) (decide (t % n = 0)) (decide (t % n + 1 = n))) := by
      intro e he
      exact hp (num t e.1, num t e.2)
        (mem_edges.mpr ⟨t, ht, mem_block.mpr (.inl ⟨e, he, rfl, rfl⟩)⟩)
    simpa only [decide_eq_true_eq, lit] using local_sound hhit hf (val t) (by simp [val])
  have vert (t : ℕ) (ht : t + n < m * n) : val (t + n) = val t := by
    have ht' : t < m * n := by omega
    have h₁ := hp (num t 16, num (t + n) 1) (mem_edges.mpr
      ⟨t, ht', mem_block.mpr (.inr (.inr ⟨ht, .inl ⟨rfl, rfl⟩⟩))⟩)
    have h₂ := hp (num t 17, num (t + n) 0) (mem_edges.mpr
      ⟨t, ht', mem_block.mpr (.inr (.inr ⟨ht, .inr ⟨rfl, rfl⟩⟩))⟩)
    have h₃ := (cell t ht').2.1
    have h₄ := (cell t ht').2.2.1
    have h₅ := (cell _ ht).1
    rw [Bool.eq_iff_iff]
    simp only [val, decide_eq_true_eq]
    tauto
  have col (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < n) : val (i * n + j) = val j := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := cell_lt hi hj
      rw [Nat.succ_mul, Nat.add_right_comm] at h ⊢
      exact (vert _ h).trans (ih (by omega))
  refine ⟨val, fun i hi => ?_⟩
  by_contra h
  have prop (j : ℕ) (hj : j < n) : p (num (i * n + j) 158) := by
    induction j with
    | zero =>
      have hc' := cell _ (cell_lt hi hj)
      by_contra hn'
      rcases hc'.2.2.2.2.2 hn' with hw | hw
      · exact hc'.2.2.2.1 (cell_div i hj).2 hw
      exact h ⟨0, hj, by rwa [col i hi 0 hj] at hw⟩
    | succ j ih =>
      have hc' := cell _ (cell_lt hi hj)
      by_contra hn'
      rcases hc'.2.2.2.2.2 hn' with hw | hw
      · have hj' : j < n := by omega
        have hprev : (i * n + j) % n + 1 < n := by rw [(cell_div i hj').2]; exact hj
        exact hp (num (i * n + j) 158, num (i * n + j + 1) 27) (mem_edges.mpr
          ⟨_, cell_lt hi hj', mem_block.mpr (.inr (.inl ⟨hprev, rfl, rfl⟩))⟩) ⟨ih hj', hw⟩
      exact h ⟨j + 1, hj, by rwa [col i hi (j + 1) hj] at hw⟩
  have hl : n - 1 < n := by omega
  exact (cell _ (cell_lt hi hl)).2.2.2.2.1 (by rw [(cell_div i hl).2]; omega) (prop _ hl)

private theorem full_of_rows {m n : ℕ} {z : Bits} (hn : 0 < n) (h : Rows m n z) : Full m n z := by
  classical
  obtain ⟨x, hx⟩ := h
  let seen (i j : ℕ) := ∃ k < j, lit z (i * n + k) (x k) = true
  let y (t : ℕ) := decide (seen (t / n) (t % n))
  let take (t : ℕ) := pick (pos z t) (neg z t) (x (t % n)) (y t)
  let p (u : ℕ) := u % 162 ∈ take (u / 162)
  have at_num (t : ℕ) (u : ℕ) (hu : u < 162) : p (num t u) ↔ u ∈ take t := by
    simp [p, num, Nat.mul_add_div (by decide : 162 > 0), Nat.mod_eq_of_lt hu, Nat.div_eq_of_lt hu]
  have out (t : ℕ) (ht : 158 ∈ take t) : ¬seen (t / n) (t % n + 1) := by
    have hr := (pick_ok (pos z t) (neg z t) (x (t % n)) (y t)).2.2.2.2.2.2.2.mp ht
    simp only [Bool.or_eq_false_iff, y, decide_eq_false_iff_not] at hr
    rintro ⟨k, hk, hw⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk' | rfl
    · exact hr.1 ⟨k, hk', hw⟩
    rw [Nat.mul_comm (t / n), Nat.div_add_mod] at hw
    exact Bool.false_ne_true (hr.2.symm.trans hw)
  refine ⟨p, ?_, ?_⟩
  · rintro ⟨u, v⟩ h' ⟨hu, hv⟩
    obtain ⟨t, ht, he⟩ := mem_edges.mp h'
    have hm : t / n < m := (Nat.div_lt_iff_lt_mul hn).mpr ht
    have ho := pick_ok (pos z t) (neg z t) (x (t % n)) (y t)
    rcases mem_block.mp he with ⟨e, he', rfl, rfl⟩ | ⟨hj, rfl, rfl⟩ | ⟨-, hd⟩
    · obtain ⟨ha, hb⟩ := local_valid.2 e he'
      have h₁ := (at_num _ _ (ha.trans hb)).mp hu
      have h₂ := (at_num _ _ hb).mp hv
      simp only [localEdges, List.mem_append, decide_eq_true_eq] at he'
      rcases he' with (he' | he') | he'
      · exact ho.1 e (List.mem_append.mpr he') ⟨h₁, h₂⟩
      · split_ifs at he' with hj <;> simp only [List.mem_singleton, List.not_mem_nil] at he'
        subst e
        have h₃ := ho.2.2.2.2.2.2.1.mp h₁
        simp [y, hj, seen] at h₃
      · split_ifs at he' with hj <;> simp only [List.mem_singleton, List.not_mem_nil] at he'
        subst e
        have h₃ := out t h₁
        rw [hj] at h₃
        exact h₃ (hx _ hm)
    · have hw := (pick_ok (pos z (t + 1)) (neg z (t + 1)) (x ((t + 1) % n))
        (y (t + 1))).2.2.2.2.2.2.1.mp ((at_num _ _ (by decide)).mp hv)
      simp only [y, decide_eq_true_eq, (step_right hj).1, (step_right hj).2] at hw
      exact out t ((at_num _ _ (by decide)).mp hu) hw
    · have hd' := pick_ok (pos z (t + n)) (neg z (t + n)) (x ((t + n) % n)) (y (t + n))
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h₁ := ho.2.2.2.2.1.mp ((at_num _ _ (by decide)).mp hu)
        have h₂ := hd'.2.2.2.1.mp ((at_num _ _ (by decide)).mp hv)
        simp [Nat.add_mod_right, h₁] at h₂
      · have h₁ := ho.2.2.2.2.2.1.mp ((at_num _ _ (by decide)).mp hu)
        have h₂ := hd'.2.2.1.mp ((at_num _ _ (by decide)).mp hv)
        simp [Nat.add_mod_right, h₁] at h₂
  intro t _ i hi
  obtain ⟨v, hv, hv', he⟩ := (pick_ok (pos z t) (neg z t) (x (t % n)) (y t)).2.1 i hi
  exact ⟨v, hv', he, (at_num t v hv').mpr hv⟩

open DominatingSetPartialGrid DenseSAT

private theorem lit_iff {φ : CNF} {n i j : ℕ} (hφ : ∀ c ∈ φ, c.length ≤ n)
    (hi : i < φ.length) (hj : j < n) (b : Bool) :
    lit (Construction.paddedBits n φ) (i * n + j) b = true ↔ φ[i][j]? = some (some b) := by
  have hp := Construction.getD_paddedBits hφ hi (show 2 * j < 2 * n by omega)
  have hq := Construction.getD_paddedBits hφ hi (show 2 * j + 1 < 2 * n by omega)
  rw [show i * (2 * n) + 2 * j = 2 * (i * n + j) by ring,
    show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega] at hp
  rw [show i * (2 * n) + (2 * j + 1) = 2 * (i * n + j) + 1 by ring,
    show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega] at hq
  cases b
  · simp only [lit, win, pos, neg, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      Bool.not_eq_true', hq, ← Bool.not_eq_true, hp]
    simp only [decide_true, one_ne_zero, decide_false, and_iff_right_iff_imp]
    intro h
    simp [h]
  exact hp

private theorem rows_iff {φ : CNF} {n : ℕ} (hφ : ∀ c ∈ φ, c.length ≤ n) :
    Rows φ.length n (Construction.paddedBits n φ) ↔ ∃ a, cnfSat φ a := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(List.range n).map x, ?_⟩
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨j, hj, hh⟩ := hx i hi
    exact ⟨j, x j, (lit_iff hφ hi hj _).mp hh, by simp [List.getElem?_range hj]⟩
  rintro ⟨a, ha⟩
  refine ⟨fun j => a.getD j false, fun i hi => ?_⟩
  obtain ⟨j, b, hj, hb⟩ := ha φ[i] (List.getElem_mem hi)
  have hj' : j < n := by
    by_contra! h
    rw [List.getElem?_eq_none ((hφ _ (List.getElem_mem hi)).trans h)] at hj
    contradiction
  refine ⟨j, hj', (lit_iff hφ hi hj' _).mpr ?_⟩
  simp [List.getD_eq_getElem?_getD, hb, hj]

/-! ### Polynomial-time emission from the two unary headers -/

-- With `keep` true we copy the initial run of ones, otherwise everything after its terminator.
private def readRun (keep : Bool) (w : Bits) : Bits :=
  scan (fun q b => (q && b, if q && b && keep || !q && !keep then [b] else []))
    (fun _ => []) true w

private theorem run_header (keep : Bool) (n : ℕ) (w : Bits) :
    readRun keep (List.replicate n true ++ false :: w) =
      if keep then List.replicate n true else w := by
  have rest (v : Bits) :
      scan (fun (q b : Bool) => (q && b, if q && b && keep || !q && !keep then [b] else []))
        (fun _ => []) false v = if keep then [] else v := by
    induction v with
    | nil => simp [scan]
    | cons b v ih => cases keep <;> simp_all [scan]
  unfold readRun
  induction n with
  | zero => simpa [scan] using rest w
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, scan]
    cases keep <;> simp_all

private def emit (w : Bits) : VertexCoverPlanarMaxDegreeThreeInstance :=
  let n := (readRun true w).length
  let m := (readRun true (readRun false w)).length
  let z := readRun false (readRun false w)
  if decide (m = 0) then (1, [], 1) else grid m n z

private theorem raw_at : PolyRaw (fun p : Bits × ℕ => p.1.getD p.2 false) := by
  have hh := PolyRaw.of_bits (polyHead (PolyRaw.id (α := Bits)).isPolyTime)
  refine (PolyRaw.dropTakeOne.comp hh).congr fun ⟨w, i⟩ => ?_
  induction w generalizing i with
  | nil => simp
  | cons b w ih => cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem raw_block {α : Type} [BitstringEncoding α] {m n t : α → ℕ} {z : α → Bits}
    (hm : PolyRaw m) (hn : PolyRaw n) (hz : PolyRaw z) (ht : PolyRaw t) :
    PolyRaw (fun x => block (m x) (n x) (z x) (t x)) := by
  have hnum {s : α → ℕ} (hs : PolyRaw s) (u : ℕ) : PolyRaw (fun x => num (s x) u) :=
    ((PolyRaw.const 162).natMul hs).natAdd (.const _)
  have hmod : PolyRaw (fun x => t x % n x) := (ht.pair hn).comp BinaryNatArith.natMod_raw
  have hpos : PolyRaw (fun x => pos (z x) (t x)) :=
    (hz.pair ((PolyRaw.const 2).natMul ht)).comp raw_at
  have hneg : PolyRaw (fun x => neg (z x) (t x)) :=
    (hz.pair (((PolyRaw.const 2).natMul ht).natAdd (.const 1))).comp raw_at
  have hs : PolyRaw (fun x => slot (pos (z x) (t x)) (neg (z x) (t x))) :=
    hpos.ite (.const _) (hneg.ite (.const _) (.const _))
  have he : PolyRaw (fun x => localEdges (pos (z x) (t x)) (neg (z x) (t x))
      (decide (t x % n x = 0)) (decide (t x % n x + 1 = n x))) :=
    (((PolyRaw.const body).append hs.singleton).append
      (((hmod.pair (.const 0)).comp .natEq).ite (.const _) .nil)).append
      ((((hmod.natAdd (.const 1)).pair hn).comp .natEq).ite (.const _) .nil)
  unfold block
  apply PolyRaw.append
  · apply PolyRaw.append
    · apply PolyRaw.listMap he
      have h := (PolyRaw.const 162).natMul (PolyRaw.fst (β := Edge) |>.comp ht)
      exact (h.natAdd (PolyRaw.snd.comp .fst)).pair (h.natAdd (PolyRaw.snd.comp .snd))
    exact (((hmod.natAdd (.const 1)).pair hn).comp .natLt).ite
      (((hnum ht 158).pair (hnum (ht.natAdd (.const 1)) 27)).singleton) .nil
  exact (((ht.natAdd hn).pair (hm.natMul hn)).comp .natLt).ite
    (((hnum ht 16).pair (hnum (ht.natAdd hn) 1)).cons
      ((hnum ht 17).pair (hnum (ht.natAdd hn) 0)).singleton) .nil

private theorem raw_emit : PolyRaw emit := by
  have hrun (keep : Bool) : PolyRaw (readRun keep) := PolyRaw.of_bits (polyScan _ _ _)
  let w (x : Bits) := readRun true x
  let h (x : Bits) := readRun true (readRun false x)
  have hw : PolyRaw w := hrun true
  have hh : PolyRaw h := (hrun false).comp (hrun true)
  have hz := (hrun false).comp (hrun false)
  have hm := hh.comp PolyRaw.length
  have hn := hw.comp PolyRaw.length
  have hs := hm.natMul hn
  have hr : PolyRaw (fun x => List.range ((h x).length * (w x).length)) := by
    have hlist : PolyRaw (fun x => (h x).flatMap fun _ => w x) :=
      PolyRaw.listFlatMap hh (PolyRaw.fst.comp hw)
    exact (hlist.comp PolyRaw.rangeLength).congr fun x => by
      simp [List.length_flatMap, List.sum_replicate]
  unfold emit grid edges
  apply PolyRaw.ite ((hm.pair (.const 0)).comp .natEq) (.const (1, [], 1))
  apply PolyRaw.pair ((PolyRaw.const 162).natMul hs)
  apply PolyRaw.pair _ ((PolyRaw.const 86).natMul hs)
  apply PolyRaw.listFlatMap hr
  exact raw_block (PolyRaw.fst.comp hm) (PolyRaw.fst.comp hn) (PolyRaw.fst.comp hz) PolyRaw.snd

private theorem empty_yes : WellFormed (1, [], 1) ∧
    VertexCoverPlanarMaxDegreeThreeFeasible (1, [], 1) := by
  classical
  have no (u v : Fin 1) : ¬(Graph (1, [], 1)).Adj u v :=
    fun h => h.ne (Subsingleton.elim u v)
  refine ⟨⟨by simp, .inr ⟨fun _ => (0, 0), Function.injective_of_subsingleton _,
    fun _ _ h => (no _ _ h).elim, fun _ _ _ _ h => (no _ _ h).elim⟩, ?_, by decide, by decide⟩,
    ∅, by simp, fun _ _ h => (no _ _ h).elim⟩
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (Finset.card_le_univ _).trans (by simp)

private theorem grid_ok {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (z : Bits) :
    WellFormed (grid m n z) :=
  ⟨simple hn z, planar hn z, degree m n z, Nat.mul_pos (by decide) (Nat.mul_pos hm hn),
    Nat.mul_le_mul_right _ (by decide : 86 ≤ 162)⟩

private theorem dense_correct (w : Bits) : denseSatDec w =
    vertexCoverPlanarMaxDegreeThreeDec (bitEncode (emit (PadDense.padDense w))) := by
  classical
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, decide_eq_true_eq, vertexCoverPlanarMaxDegreeThreeDec,
    bitDecode_bitEncode]
  by_cases he : (decodeCNF w).isEmpty = true
  · have hφ := List.isEmpty_iff.mp he
    have hem : emit (PadDense.padDense w) = (1, [], 1) := by
      unfold PadDense.padDense
      simp only [he, ↓reduceIte]
      rfl
    rw [hem]
    exact iff_of_true ⟨[], by simp [cnfSat, hφ]⟩ empty_yes
  obtain ⟨hm, hn⟩ := PadDense.decodeCNF_nonempty_length (Bool.eq_false_iff.mpr he)
  have hem : emit (PadDense.padDense w) = grid (decodeCNF w).length (w.length / 2)
      (Construction.paddedBits (w.length / 2) (decodeCNF w)) := by
    simp only [emit, PadDense.padDense, he, ↓reduceIte, run_header, Bool.false_eq_true,
      List.length_replicate, decide_eq_true_eq, hm.ne']
  rw [hem, and_iff_right (grid_ok hm hn _), full_iff hn]
  exact (rows_iff (PadDense.decodeCNF_clause_length_le w)).symm.trans
    ⟨full_of_rows hn, rows_of_full hn⟩

/-- **VERTEX COVER reduces to VERTEX COVER on planar graphs of maximum degree 3.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT1] and [GT20], comments;
Garey, Johnson and Stockmeyer (1976); Mohar (2001), Theorem 4.1(a). -/
public theorem vertexCoverDec_polyManyOneRed_vertexCoverPlanarMaxDegreeThree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.vertexCoverDec vertexCoverPlanarMaxDegreeThreeDec := by
  refine PolyManyOneRed.trans
    (CookLevin.Hardness.denseSatDec_npHard _ Karp.vertexCoverDec_mem_NP) ?_
  exact ⟨fun w => bitEncode (emit (PadDense.padDense w)),
    (PadDense.isPolyTime_padDense.comp raw_emit.isPolyTime).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, dense_correct⟩

end MetaMathlibExt.Complexity.NPComplete.VertexCoverPlanarMaxDegreeThree
