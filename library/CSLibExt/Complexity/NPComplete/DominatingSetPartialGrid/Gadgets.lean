/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.List.Nodup

/-!
# Partial-grid dominating-set gadgets

Constant-size partial-grid gadgets for the polynomial-time reduction from dense CNF-SAT to
DOMINATING SET on partial grid graphs:

* A 41-vertex variable gadget (`varV = 41`, `varK = 14`) embedded in `[0, 32) × [-6, 0)` that
  exposes mutually exclusive positive and negative outputs at `(4, -1)` and `(20, -1)`.
* An 87-vertex crossover/OR-gate tile (`tileV = 87`, `tileK = 29`) embedded in `[0, 16) × [0, 12)`
  with vertical ports at `(4, 0)` and `(4, 11)` and horizontal ports at `(0, 4)` and `(15, 4)`.
  All witnesses have pairwise disjoint closed neighborhoods, so a dominating set of size equal to
  the total witness count selects exactly one vertex per witness neighborhood and no constraint
  vertex.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Gadgets

/- Grid width of a single tile. -/
abbrev tileW : ℕ := 16

/- Grid height of a single tile. -/
abbrev tileH : ℕ := 12

/- Number of vertices in a single tile. -/
abbrev tileV : ℕ := 87

/- Witness budget of a single tile. -/
abbrev tileK : ℕ := 29

/- Number of vertices in a single variable gadget. -/
abbrev varV : ℕ := 41

/- Witness budget of a single variable gadget. -/
abbrev varK : ℕ := 14

/- Horizontal entry port of a tile (`u_inH`, at `(0, 4)`). -/
abbrev tInH : ℕ := 22

/- Horizontal exit port of a tile (`H4_t`, at `(15, 4)`). -/
abbrev tOutH : ℕ := 55

/- Vertical entry port of a tile (`u_inV`, at `(4, 0)`). -/
abbrev tInV : ℕ := 57

/- Vertical exit port of a tile (`outV_t`, at `(4, 11)`). -/
abbrev tOutV : ℕ := 20

/- Optional OR-gate edge (`u_inH` -- `L1_t`), oriented `u < v`. -/
abbrev tileOrEdge : ℕ × ℕ := (22, 67)

/- Optional non-rightmost horizontal exit edge (`NE` -- `H1_f`), oriented `u < v`. -/
abbrev tileRightEdge : ℕ × ℕ := (15, 34)

/- Positive rail output of a variable gadget (`VL3_t`, at `(4, -1)`). -/
abbrev vPosOut : ℕ := 21

/- Negative rail output of a variable gadget (`VR3_t`, at `(20, -1)`). -/
abbrev vNegOut : ℕ := 39

/- Integer grid coordinates of the 87 tile vertices inside `[0, 16) × [0, 12)`. -/
def tileCoordsList : List (ℤ × ℤ) := [
  (6, 8), (6, 7), (6, 6), (5, 6), (7, 8), (8, 8), (9, 8),
  (6, 9), (6, 10), (7, 10), (5, 8), (4, 8), (4, 9), (5, 7),
  (7, 7), (7, 9), (5, 9), (5, 10), (5, 11), (4, 10), (4, 11),
  (6, 11), (0, 4), (0, 5), (0, 6), (1, 5), (1, 6), (0, 7),
  (2, 6), (3, 6), (3, 7), (4, 6), (4, 7), (2, 7), (8, 9),
  (8, 10), (9, 9), (9, 10), (8, 11), (10, 10), (10, 9), (10, 8),
  (11, 9), (11, 8), (10, 7), (11, 7), (12, 7), (12, 6), (13, 7),
  (13, 6), (12, 5), (13, 5), (14, 5), (14, 4), (15, 5), (15, 4),
  (14, 3), (4, 0), (4, 1), (4, 2), (3, 1), (3, 2), (5, 2),
  (2, 2), (2, 3), (1, 3), (2, 4), (1, 4), (0, 3), (3, 3),
  (4, 3), (5, 3), (4, 4), (5, 4), (6, 3), (6, 4), (7, 4),
  (8, 4), (7, 5), (8, 5), (9, 4), (9, 5), (9, 6), (8, 6),
  (9, 7), (8, 7), (7, 6)
]

/- Integer grid coordinates of the 41 variable-gadget vertices inside `[0, 32) × [-6, 0)`. -/
def varCoordsList : List (ℤ × ℤ) := [
  (13, -2), (12, -2), (13, -3), (12, -3), (12, -1), (11, -3), (10, -3),
  (10, -2), (9, -3), (9, -2), (10, -1), (8, -2), (7, -2), (7, -3),
  (6, -2), (6, -3), (7, -4), (5, -3), (5, -2), (5, -1), (4, -2),
  (4, -1), (6, -1), (14, -2), (15, -2), (15, -3), (16, -2), (16, -3),
  (15, -4), (16, -4), (17, -4), (18, -4), (17, -3), (18, -3), (19, -4),
  (19, -3), (19, -2), (20, -2), (19, -1), (20, -1), (21, -2)
]

/- Coordinate of local tile vertex `r`. -/
def tileCoord (r : ℕ) : ℤ × ℤ := tileCoordsList.getD r (0, 0)

/- Coordinate of local variable-gadget vertex `r`. -/
def varCoord (r : ℕ) : ℤ × ℤ := varCoordsList.getD r (0, 0)

/- The 101 base edges of a tile, all oriented with `e.1 < e.2 < tileV`. -/
def tileBaseEdges : List (ℕ × ℕ) := [
  (0, 1), (1, 2), (2, 3), (0, 4), (4, 5), (5, 6), (0, 7),
  (7, 8), (8, 9), (0, 10), (10, 11), (11, 12), (1, 13), (10, 13),
  (1, 14), (4, 14), (4, 15), (7, 15), (7, 16), (10, 16), (18, 21),
  (17, 18), (18, 20), (17, 19), (19, 20), (16, 17), (24, 27), (23, 24),
  (24, 26), (23, 25), (25, 26), (22, 23), (26, 28), (30, 33), (29, 30),
  (30, 32), (29, 31), (31, 32), (28, 29), (13, 32), (35, 38), (34, 35),
  (35, 37), (34, 36), (36, 37), (37, 39), (41, 44), (40, 41), (41, 43),
  (40, 42), (42, 43), (39, 40), (43, 45), (47, 50), (46, 47), (47, 49),
  (46, 48), (48, 49), (45, 46), (49, 51), (53, 56), (52, 53), (53, 55),
  (52, 54), (54, 55), (51, 52), (59, 62), (58, 59), (59, 61), (58, 60),
  (60, 61), (57, 58), (61, 63), (65, 68), (64, 65), (65, 67), (64, 66),
  (66, 67), (63, 64), (61, 69), (71, 74), (70, 71), (71, 73), (70, 72),
  (72, 73), (69, 70), (73, 75), (77, 80), (76, 77), (77, 79), (76, 78),
  (78, 79), (75, 76), (79, 81), (83, 86), (82, 83), (83, 85), (82, 84),
  (84, 85), (81, 82), (14, 85)
]

/- The 47 internal edges of a variable gadget, all oriented with `e.1 < e.2 < varV`. -/
def varEdges : List (ℕ × ℕ) := [
  (1, 4), (0, 1), (1, 3), (0, 2), (2, 3), (3, 5), (7, 10),
  (6, 7), (7, 9), (6, 8), (8, 9), (5, 6), (9, 11), (13, 16),
  (12, 13), (13, 15), (12, 14), (14, 15), (11, 12), (15, 17), (19, 22),
  (18, 19), (19, 21), (18, 20), (20, 21), (17, 18), (0, 23), (25, 28),
  (24, 25), (25, 27), (24, 26), (26, 27), (23, 24), (27, 29), (31, 34),
  (30, 31), (31, 33), (30, 32), (32, 33), (29, 30), (33, 35), (37, 40),
  (36, 37), (37, 39), (36, 38), (38, 39), (35, 36)
]

/- All 29 witness vertices of a tile together with their closed neighborhoods. -/
def tileWitnesses : List (ℕ × List ℕ) := [
  (3, [2, 3]), (6, [5, 6]), (9, [8, 9]),
  (12, [11, 12]), (0, [0, 1, 4, 7, 10]), (21, [18, 21]),
  (19, [17, 19, 20]), (27, [24, 27]), (25, [23, 25, 26]),
  (33, [30, 33]), (31, [29, 31, 32]), (38, [35, 38]),
  (36, [34, 36, 37]), (44, [41, 44]), (42, [40, 42, 43]),
  (50, [47, 50]), (48, [46, 48, 49]), (56, [53, 56]),
  (54, [52, 54, 55]), (62, [59, 62]), (60, [58, 60, 61]),
  (68, [65, 68]), (66, [64, 66, 67]), (74, [71, 74]),
  (72, [70, 72, 73]), (80, [77, 80]), (78, [76, 78, 79]),
  (86, [83, 86]), (84, [82, 84, 85])
]

/- All 14 witness vertices of a variable gadget together with their closed neighborhoods. -/
def varWitnesses : List (ℕ × List ℕ) := [
  (4, [1, 4]), (2, [0, 2, 3]), (10, [7, 10]),
  (8, [6, 8, 9]), (16, [13, 16]), (14, [12, 14, 15]),
  (22, [19, 22]), (20, [18, 20, 21]), (28, [25, 28]),
  (26, [24, 26, 27]), (34, [31, 34]), (32, [30, 32, 33]),
  (40, [37, 40]), (38, [36, 38, 39])
]

/- Manhattan distance 1 on `ℤ × ℤ`, as a Boolean predicate. -/
def isGridEdge (p q : ℤ × ℤ) : Bool :=
  decide ((p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1)

private theorem hasse_int_adj_of_natAbs_eq_one {a b : ℤ} (h : (a - b).natAbs = 1) :
    (SimpleGraph.hasse ℤ).Adj a b := by
  rw [SimpleGraph.hasse_adj]
  have hab : a + 1 = b ∨ b + 1 = a := by omega
  rcases hab with hab | hab
  · left
    exact ⟨by omega, fun c h1 h2 => by omega⟩
  · right
    exact ⟨by omega, fun c h1 h2 => by omega⟩

/- Adjacency in the infinite grid graph `hasse ℤ □ hasse ℤ` is Manhattan distance 1. -/
theorem gridAdj_of_isGridEdge {p q : ℤ × ℤ} (h : isGridEdge p q = true) :
    (SimpleGraph.hasse ℤ □ SimpleGraph.hasse ℤ).Adj p q := by
  have h1 : (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1 := by simpa [isGridEdge] using h
  rw [SimpleGraph.boxProd_adj]
  by_cases hx : (p.1 - q.1).natAbs = 1
  · left
    exact ⟨hasse_int_adj_of_natAbs_eq_one hx, by omega⟩
  · right
    exact ⟨hasse_int_adj_of_natAbs_eq_one (by omega), by omega⟩

/- All tile edges, including both optional edges. -/
def tileAllEdges : List (ℕ × ℕ) := tileBaseEdges ++ [tileOrEdge, tileRightEdge]

/- Tile edges for a specific `(isOr, hasRight)` configuration. -/
def tileConfigEdges (isOr hasRight : Bool) : List (ℕ × ℕ) :=
  tileBaseEdges ++ (if isOr then [tileOrEdge] else []) ++ (if hasRight then [tileRightEdge] else [])

/- Neighbor list of `v` in an undirected edge list `es`, computed in one pass over `es`. -/
def nbhdOf (es : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  es.flatMap fun e => (if e.1 = v then [e.2] else []) ++ (if e.2 = v then [e.1] else [])

/- Local adjacency in an edge list `es`. -/
def listAdj (es : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  es.any fun e => decide ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u))

theorem mem_nbhdOf_iff {es : List (ℕ × ℕ)} {u v : ℕ} :
    u ∈ nbhdOf es v ↔ listAdj es v u = true := by
  simp only [nbhdOf, listAdj, List.mem_flatMap, List.any_eq_true, decide_eq_true_eq,
    List.mem_append]
  constructor
  · rintro ⟨e, he, h⟩
    refine ⟨e, he, ?_⟩
    rcases h with h | h <;> split_ifs at h <;> simp_all
  · rintro ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨e, he, Or.inl (by simp)⟩
    · exact ⟨e, he, Or.inr (by simp)⟩

/- All vertices dominated by a subset `S` in an edge list `es`, computed in one pass over `es`. -/
def domOf (es : List (ℕ × ℕ)) (S : List ℕ) : List ℕ :=
  S ++ es.flatMap fun e =>
    (if e.1 ∈ S then [e.2] else []) ++ (if e.2 ∈ S then [e.1] else [])

theorem mem_domOf_iff {es : List (ℕ × ℕ)} {S : List ℕ} {r : ℕ} :
    r ∈ domOf es S ↔ r ∈ S ∨ ∃ u ∈ S, listAdj es u r = true := by
  simp only [domOf, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (hr | ⟨e, he, h⟩)
    · exact Or.inl hr
    · right
      rcases h with h | h <;> split_ifs at h with hs <;>
        simp only [List.mem_singleton, List.not_mem_nil] at h
      · subst h
        exact ⟨e.1, hs, by
          simp only [listAdj, List.any_eq_true, decide_eq_true_eq]
          exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩⟩
      · subst h
        exact ⟨e.2, hs, by
          simp only [listAdj, List.any_eq_true, decide_eq_true_eq]
          exact ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩⟩
  · rintro (hr | ⟨u, hu, ha⟩)
    · exact Or.inl hr
    · right
      simp only [listAdj, List.any_eq_true, decide_eq_true_eq] at ha
      obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := ha
      · exact ⟨e, he, Or.inl (by simp [hu])⟩
      · exact ⟨e, he, Or.inr (by simp [hu])⟩

theorem tileCoordsList_length : tileCoordsList.length = tileV := by decide

theorem varCoordsList_length : varCoordsList.length = varV := by decide

theorem tileWitnesses_length : tileWitnesses.length = tileK := by decide

theorem varWitnesses_length : varWitnesses.length = varK := by decide

theorem tileCoordsList_nodup : tileCoordsList.Nodup := by decide +kernel

theorem varCoordsList_nodup : varCoordsList.Nodup := by decide +kernel

theorem tileCoord_eq_getElem (r : Fin tileV) :
    tileCoord r.1 = tileCoordsList[r.1]'(by rw [tileCoordsList_length]; exact r.2) := by
  simp [tileCoord, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [tileCoordsList_length]; exact r.2)]

theorem varCoord_eq_getElem (r : Fin varV) :
    varCoord r.1 = varCoordsList[r.1]'(by rw [varCoordsList_length]; exact r.2) := by
  simp [varCoord, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [varCoordsList_length]; exact r.2)]

theorem tileCoord_bounds (r : Fin tileV) :
    0 ≤ (tileCoord r.1).1 ∧ (tileCoord r.1).1 < tileW ∧
    0 ≤ (tileCoord r.1).2 ∧ (tileCoord r.1).2 < tileH := by
  have hall : ∀ p ∈ tileCoordsList, 0 ≤ p.1 ∧ p.1 < tileW ∧ 0 ≤ p.2 ∧ p.2 < tileH := by
    decide +kernel
  rw [tileCoord_eq_getElem]
  exact hall _ (List.getElem_mem _)

theorem varCoord_bounds (r : Fin varV) :
    0 ≤ (varCoord r.1).1 ∧ (varCoord r.1).1 < 2 * tileW ∧
    -6 ≤ (varCoord r.1).2 ∧ (varCoord r.1).2 < 0 := by
  have hall : ∀ p ∈ varCoordsList, 0 ≤ p.1 ∧ p.1 < 2 * tileW ∧ -6 ≤ p.2 ∧ p.2 < 0 := by
    decide +kernel
  rw [varCoord_eq_getElem]
  exact hall _ (List.getElem_mem _)

theorem tileCoord_inj {r₁ r₂ : Fin tileV} (h : tileCoord r₁.1 = tileCoord r₂.1) : r₁ = r₂ := by
  rw [tileCoord_eq_getElem, tileCoord_eq_getElem] at h
  exact Fin.ext ((List.Nodup.getElem_inj_iff tileCoordsList_nodup).mp h)

theorem varCoord_inj {r₁ r₂ : Fin varV} (h : varCoord r₁.1 = varCoord r₂.1) : r₁ = r₂ := by
  rw [varCoord_eq_getElem, varCoord_eq_getElem] at h
  exact Fin.ext ((List.Nodup.getElem_inj_iff varCoordsList_nodup).mp h)

theorem tileAllEdges_nodup : tileAllEdges.Nodup := by decide +kernel

theorem tileAllEdges_valid :
    ∀ e ∈ tileAllEdges, e.1 < e.2 ∧ e.2 < tileV ∧
      isGridEdge (tileCoord e.1) (tileCoord e.2) = true := by
  decide +kernel

theorem varEdges_nodup : varEdges.Nodup := by decide +kernel

theorem varEdges_valid :
    ∀ e ∈ varEdges, e.1 < e.2 ∧ e.2 < varV ∧
      isGridEdge (varCoord e.1) (varCoord e.2) = true := by
  decide +kernel

theorem tileCoord_ports :
    tileCoord tInH = (0, 4) ∧ tileCoord tOutH = (15, 4) ∧
    tileCoord tInV = (4, 0) ∧ tileCoord tOutV = (4, 11) := by
  decide

theorem varCoord_ports :
    varCoord vPosOut = (4, -1) ∧ varCoord vNegOut = (20, -1) := by
  decide

private theorem tileWitnesses_fast :
    (tileWitnesses.flatMap Prod.snd).Nodup ∧
    (∀ w ∈ tileWitnesses, w.1 < tileV ∧
      w.1 ≠ tInH ∧ w.1 ≠ tOutH ∧ w.1 ≠ tInV ∧ w.1 ≠ tOutV ∧
      (∀ u ∈ w.2, u < tileV) ∧
      (∀ u ∈ w.2, u = w.1 ∨ u ∈ nbhdOf tileBaseEdges w.1) ∧
      (w.1 ∈ w.2) ∧
      (∀ u ∈ nbhdOf tileAllEdges w.1, u ∈ w.2)) := by
  decide +kernel

/- Static check that the 29 tile witness groups are pairwise disjoint, lie in `< tileV`,
avoid all 4 port vertices as witnesses, and contain every local closed neighbor of each witness. -/
theorem tileWitnesses_disjoint_and_exact :
    (tileWitnesses.flatMap Prod.snd).Nodup ∧
    (∀ w ∈ tileWitnesses, w.1 < tileV ∧
      w.1 ≠ tInH ∧ w.1 ≠ tOutH ∧ w.1 ≠ tInV ∧ w.1 ≠ tOutV ∧
      (∀ u ∈ w.2, u < tileV) ∧
      (∀ u : Fin tileV, u.1 ∈ w.2 ↔ u.1 = w.1 ∨ listAdj tileAllEdges w.1 u.1 = true) ∧
      (∀ u : Fin tileV, u.1 ∈ w.2 ↔ u.1 = w.1 ∨ listAdj tileBaseEdges w.1 u.1 = true)) := by
  refine ⟨tileWitnesses_fast.1, fun w hw => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := tileWitnesses_fast.2 w hw
  have hsub : ∀ u, listAdj tileBaseEdges w.1 u = true → listAdj tileAllEdges w.1 u = true := by
    intro u hu
    simp only [listAdj, tileAllEdges, List.any_append, Bool.or_eq_true]
    exact Or.inl hu
  refine ⟨h1, h2, h3, h4, h5, h6, fun u => ⟨?_, ?_⟩, fun u => ⟨?_, ?_⟩⟩
  · intro hu
    rcases h7 u.1 hu with heq | hnb
    · exact Or.inl heq
    · exact Or.inr (hsub _ (mem_nbhdOf_iff.mp hnb))
  · rintro (heq | ha)
    · exact heq ▸ h8
    · exact h9 _ (mem_nbhdOf_iff.mpr ha)
  · intro hu
    rcases h7 u.1 hu with heq | hnb
    · exact Or.inl heq
    · exact Or.inr (mem_nbhdOf_iff.mp hnb)
  · rintro (heq | ha)
    · exact heq ▸ h8
    · exact h9 _ (mem_nbhdOf_iff.mpr (hsub _ ha))

private theorem varWitnesses_fast :
    (varWitnesses.flatMap Prod.snd).Nodup ∧
    (∀ w ∈ varWitnesses, w.1 < varV ∧
      w.1 ≠ vPosOut ∧ w.1 ≠ vNegOut ∧
      (∀ u ∈ w.2, u < varV) ∧
      (∀ u ∈ w.2, u = w.1 ∨ u ∈ nbhdOf varEdges w.1) ∧
      (w.1 ∈ w.2) ∧
      (∀ u ∈ nbhdOf varEdges w.1, u ∈ w.2)) := by
  decide +kernel

/- Static check that the 14 variable-gadget witness groups are pairwise disjoint, lie in `< varV`,
avoid both output ports as witnesses, and equal the exact closed neighborhood of each witness. -/
theorem varWitnesses_disjoint_and_exact :
    (varWitnesses.flatMap Prod.snd).Nodup ∧
    (∀ w ∈ varWitnesses, w.1 < varV ∧
      w.1 ≠ vPosOut ∧ w.1 ≠ vNegOut ∧
      (∀ u ∈ w.2, u < varV) ∧
      (∀ u : Fin varV, u.1 ∈ w.2 ↔ u.1 = w.1 ∨ listAdj varEdges w.1 u.1 = true)) := by
  refine ⟨varWitnesses_fast.1, fun w hw => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := varWitnesses_fast.2 w hw
  refine ⟨h1, h2, h3, h4, fun u => ⟨?_, ?_⟩⟩
  · intro hu
    rcases h5 u.1 hu with heq | hnb
    · exact Or.inl heq
    · exact Or.inr (mem_nbhdOf_iff.mp hnb)
  · rintro (heq | ha)
    · exact heq ▸ h6
    · exact h7 _ (mem_nbhdOf_iff.mpr ha)

/- Forward dominating-set witness for one variable gadget with truth value `val`. -/
def varPick (val : Bool) : List ℕ :=
  let sw (b : ℕ) (t : Bool) : List ℕ := [b + 1, if t then b + 3 else b]
  sw 0 val ++ sw 6 val ++ sw 12 val ++ sw 18 val ++
    sw 24 (!val) ++ sw 30 (!val) ++ sw 36 (!val)

private theorem varPick_fast (val : Bool) :
    (varPick val).length = varK ∧ (varPick val).Nodup ∧
    (∀ u ∈ varPick val, u < varV) ∧
    (∀ r ∈ List.range varV, r ∈ domOf varEdges (varPick val)) ∧
    (vPosOut ∈ varPick val ↔ val = true) ∧
    (vNegOut ∈ varPick val ↔ val = false) := by
  cases val <;> decide +kernel

theorem varPick_spec (val : Bool) :
    (varPick val).length = varK ∧ (varPick val).Nodup ∧
    (∀ u ∈ varPick val, u < varV) ∧
    (∀ r : Fin varV, r.1 ∈ varPick val ∨ ∃ u ∈ varPick val, listAdj varEdges u r.1 = true) ∧
    (vPosOut ∈ varPick val ↔ val = true) ∧
    (vNegOut ∈ varPick val ↔ val = false) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := varPick_fast val
  exact ⟨h1, h2, h3, fun r => mem_domOf_iff.mp (h4 r.1 (List.mem_range.mpr r.2)), h5, h6⟩

/- Forward dominating-set witness for one tile with boundary signals
`(vin, vout, hin, hout)` and configuration `(isOr, hasRight)`. -/
def tilePick (vin vout hin hout isOr hasRight : Bool) : List ℕ :=
  let sw (b : ℕ) (t : Bool) : List ℕ := [b + 1, if t then b + 3 else b]
  let hEff := hin || (isOr && vin)
  let hOut := if hasRight then hout else false
  let coreW :=
    match !vin, !hEff with
    | true, true => 1
    | true, false => 4
    | false, false => 7
    | false, true => 10
  [2, 5, 8, 11, coreW] ++
    sw 17 vout ++ sw 23 hEff ++ sw 29 hEff ++
    sw 34 hOut ++ sw 40 hOut ++ sw 46 hOut ++ sw 52 hOut ++
    sw 58 vin ++ sw 64 vin ++ sw 70 vin ++ sw 76 vin ++ sw 82 vin

private def checkOneTilePick (vin vout hin hout isOr hasRight : Bool) : Bool :=
  let valid := (!vout || vin) &&
    (!(if hasRight then hout else true) || hin || (isOr && vin))
  if !valid then true
  else
    let S := tilePick vin vout hin hout isOr hasRight
    let es := tileConfigEdges isOr hasRight
    let D := domOf es S
    (S.length == tileK) && S.Nodup && S.all (· < tileV) &&
      (List.range tileV).all (fun r =>
        decide (r ∈ D) || (decide (r = tInV) && vin) || (decide (r = tInH) && hin)) &&
      (decide (tOutV ∈ S) == vout) &&
      (!hasRight || (decide (tOutH ∈ S) == hout))

private theorem checkAllTilePick :
    ∀ vin vout hin hout isOr hasRight : Bool,
      checkOneTilePick vin vout hin hout isOr hasRight = true := by
  decide +kernel

theorem tilePick_spec (vin vout hin hout isOr hasRight : Bool)
    (hv : vout = true → vin = true)
    (hh : (if hasRight then hout else true) = true → hin = true ∨ (isOr = true ∧ vin = true)) :
    (tilePick vin vout hin hout isOr hasRight).length = tileK ∧
    (tilePick vin vout hin hout isOr hasRight).Nodup ∧
    (∀ u ∈ tilePick vin vout hin hout isOr hasRight, u < tileV) ∧
    (∀ r : Fin tileV,
      r.1 ∈ tilePick vin vout hin hout isOr hasRight ∨
      (∃ u ∈ tilePick vin vout hin hout isOr hasRight,
        listAdj (tileConfigEdges isOr hasRight) u r.1 = true) ∨
      (r.1 = tInV ∧ vin = true) ∨
      (r.1 = tInH ∧ hin = true)) ∧
    (tOutV ∈ tilePick vin vout hin hout isOr hasRight ↔ vout = true) ∧
    (hasRight = true → (tOutH ∈ tilePick vin vout hin hout isOr hasRight ↔ hout = true)) := by
  have hchk := checkAllTilePick vin vout hin hout isOr hasRight
  have hvalid : ((!vout || vin) &&
      (!(if hasRight then hout else true) || hin || (isOr && vin))) = true := by
    cases vin <;> cases vout <;> cases hin <;> cases hout <;> cases isOr <;> cases hasRight <;>
      simp_all
  simp only [checkOneTilePick, hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨hlen, hnd⟩, hlt⟩, hdom⟩, houtV⟩, houtH⟩ := hchk
  refine ⟨hlen, hnd, fun u hu => by simpa using hlt u hu, fun r => ?_, ?_, ?_⟩
  · have hr := hdom r.1 (List.mem_range.mpr r.2)
    rcases hr with (hd | hv') | hh'
    · rcases mem_domOf_iff.mp hd with hs | hnb
      · exact Or.inl hs
      · exact Or.inr (Or.inl hnb)
    · exact Or.inr (Or.inr (Or.inl hv'))
    · exact Or.inr (Or.inr (Or.inr hh'))
  · exact ⟨fun h => houtV ▸ decide_eq_true h, fun h => of_decide_eq_true (houtV.trans h)⟩
  · intro hr
    rcases houtH with hnr | hh'
    · rw [hr] at hnr; simp at hnr
    · exact ⟨fun h => hh' ▸ decide_eq_true h, fun h => of_decide_eq_true (hh'.trans h)⟩

/- Expected local neighbors of each constraint vertex in a tile, used in the backward proof. -/
def tileConstraintExpected (isOr hasRight : Bool) : List (ℕ × List ℕ) :=
  [(57, [58]), (63, [61, 64]), (69, [61, 70]), (75, [73, 76]), (81, [79, 82]),
   (14, [1, 4, 85]), (16, [7, 10, 17]),
   (22, if isOr then [23, 67] else [23]),
   (28, [26, 29]), (13, [1, 10, 32]),
   (15, if hasRight then [4, 7, 34] else [4, 7]),
   (39, [37, 40]), (45, [43, 46]), (51, [49, 52])]

private theorem tile_constraint_fast (isOr hasRight : Bool) :
    ∀ p ∈ tileConstraintExpected isOr hasRight,
      ∀ u ∈ nbhdOf (tileConfigEdges isOr hasRight) p.1, u ∈ p.2 := by
  cases isOr <;> cases hasRight <;> decide +kernel

theorem tile_constraint_nbhds (isOr hasRight : Bool) :
    ∀ p ∈ tileConstraintExpected isOr hasRight,
      ∀ u : Fin tileV, listAdj (tileConfigEdges isOr hasRight) p.1 u.1 = true → u.1 ∈ p.2 :=
  fun p hp u hu => tile_constraint_fast isOr hasRight p hp u.1 (mem_nbhdOf_iff.mpr hu)

/- Expected local neighbors of each constraint vertex in a variable gadget. -/
def varConstraintExpected : List (ℕ × List ℕ) :=
  [(5, [3, 6]), (11, [9, 12]), (17, [15, 18]),
   (23, [0, 24]), (29, [27, 30]), (35, [33, 36])]

private theorem var_constraint_fast :
    ∀ p ∈ varConstraintExpected, ∀ u ∈ nbhdOf varEdges p.1, u ∈ p.2 := by
  decide +kernel

theorem var_constraint_nbhds :
    ∀ p ∈ varConstraintExpected,
      ∀ u : Fin varV, listAdj varEdges p.1 u.1 = true → u.1 ∈ p.2 :=
  fun p hp u hu => var_constraint_fast p hp u.1 (mem_nbhdOf_iff.mpr hu)

/- The 14 tile constraint vertices lie outside every tile witness neighborhood. -/
theorem tile_constraints_not_in_witnesses :
    ∀ u ∈ [13, 14, 15, 16, 22, 28, 39, 45, 51, 57, 63, 69, 75, 81],
      u ∉ tileWitnesses.flatMap Prod.snd := by
  decide +kernel

/- The 6 variable-gadget constraint vertices lie outside every variable witness neighborhood. -/
theorem var_constraints_not_in_witnesses :
    ∀ u ∈ [5, 11, 17, 23, 29, 35], u ∉ varWitnesses.flatMap Prod.snd := by
  decide +kernel

/- Each tile switch pair `(f, t)` and core witness belongs to `tileWitnesses`. -/
theorem tile_switch_witnesses :
    ∀ w ∈ [(19, [17, 19, 20]), (25, [23, 25, 26]), (31, [29, 31, 32]),
      (36, [34, 36, 37]), (42, [40, 42, 43]), (48, [46, 48, 49]),
      (54, [52, 54, 55]), (60, [58, 60, 61]), (66, [64, 66, 67]),
      (72, [70, 72, 73]), (78, [76, 78, 79]), (84, [82, 84, 85]),
      (0, [0, 1, 4, 7, 10])], w ∈ tileWitnesses := by
  decide +kernel

/- Each variable-gadget switch pair `(f, t)` belongs to `varWitnesses`. -/
theorem var_switch_witnesses :
    ∀ w ∈ [(2, [0, 2, 3]), (8, [6, 8, 9]), (14, [12, 14, 15]),
      (20, [18, 20, 21]), (26, [24, 26, 27]), (32, [30, 32, 33]),
      (38, [36, 38, 39])], w ∈ varWitnesses := by
  decide +kernel

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Gadgets
