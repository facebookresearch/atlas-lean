/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IndependentDominatingSetGirthNineHX85K14FreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolyTimeKit.ListSlices
import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith
import Mathlib.Tactic.IntervalCases

/-!
# SAT reduces to INDEPENDENT DOMINATING SET on the graph class gc_529

The construction is derived here. It starts from dense CNF-SAT
(`Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard`), padded to a full array by
`DominatingSetPartialGrid.PadDense.padDense`. A formula with `m` clauses over `n` variables
becomes an `n × m` array of cells of `27` vertices, one root per clause and one separate path of
three vertices, which keeps the budget positive when there is no clause. Every vertex except the
roots lies on a path `x - y - z` whose middle vertex has no other neighbour. The budget is the
number of these paths, so an independent dominating set within the budget picks exactly one vertex
of each path and no root.

* Offsets `0, …, 8` of the cells of column `i` form the cycle of variable `i`. Along the cycle the
  position of the pick on consecutive paths never increases, so it is the same on every path.
  The variable is true when offset `0` is picked, and false when offset `5` is.
* Offsets `9, …, 20` of the cells of row `j` form the path of clause `j`, which starts next to the
  root of the clause. The root forces the first vertex of the path to be picked, and the last
  vertex is dominated only if the picks leave the first vertices of the paths.
* Offsets `21, 22, 23` (`24, 25, 26`) form one more path. When the variable occurs positively
  (negatively) in the clause, this path is a wire: its first vertex is joined to offset `14`
  (`17`) and its last vertex to offset `0` (`5`). The pick on the clause path moves off the first
  vertex of its paths only after a wire whose first vertex is picked, and that wire needs the pick
  of its variable at its other end.

Degrees are at most `3`, the vertices of degree `3` are pairwise at distance at least `3`, and
mapping every vertex to its offset is a homomorphism to a fixed graph of girth `9` that is
injective on neighbourhoods, so there is no cycle of length at most `8`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetGirthNineHX85K14Free

/-! ### The construction -/

/-- The data of a construction: `n` columns (variables), `m` rows (clauses), and whether
variable `i` occurs positively (`pos i j`) or negatively (`neg i j`) in clause `j`. -/
private structure Shape where
  n : ℕ
  m : ℕ
  pos : ℕ → ℕ → Bool
  neg : ℕ → ℕ → Bool

/-- Vertices: offset `r` of the cell in column `i` and row `j`, the root of clause `j`, and
the three vertices of a separate path. -/
private inductive Pt
  | grid (i j r : ℕ)
  | root (j : ℕ)
  | extra (r : ℕ)
  deriving DecidableEq

private def Ok (s : Shape) : Pt → Prop
  | .grid i j r => i < s.n ∧ j < s.m ∧ r < 27
  | .root j => j < s.m
  | .extra r => r < 3

-- Edges inside a cell, from offset `a` to a larger offset `b`.
private def inCell (p q : Bool) (a b : ℕ) : Bool :=
  (b == a + 1 && a != 8 && a != 20 && a != 23) ||
    (p && ((a == 14 && b == 21) || (a == 0 && b == 23))) ||
      (q && ((a == 17 && b == 24) || (a == 5 && b == 26)))

private def nextRow (s : Shape) (j : ℕ) : ℕ := if j + 1 = s.m then 0 else j + 1

private def prevRow (s : Shape) (j : ℕ) : ℕ := if j = 0 then s.m - 1 else j - 1

-- One direction of each edge.
private def arc (s : Shape) : Pt → Pt → Bool
  | .grid i j a, .grid i' j' b =>
      (i == i' && j == j' && inCell (s.pos i j) (s.neg i j) a b) ||
        (j == j' && i' == i + 1 && a == 20 && b == 9) ||
          (i == i' && a == 8 && b == 0 && j' == nextRow s j)
  | .root j, .grid i' j' b => i' == 0 && j' == j && b == 9
  | .extra a, .extra b => b == a + 1
  | _, _ => false

private def link (s : Shape) (p q : Pt) : Bool := arc s p q || arc s q p

/-- The neighbours of each vertex. -/
private def nbrs (s : Shape) : Pt → List Pt
  | .grid i j r =>
    match r with
    | 0 => [.grid i j 1, .grid i (prevRow s j) 8] ++ (if s.pos i j then [.grid i j 23] else [])
    | 8 => [.grid i j 7, .grid i (nextRow s j) 0]
    | 9 => [.grid i j 10, if i = 0 then .root j else .grid (i - 1) j 20]
    | 20 => [.grid i j 19] ++ (if i + 1 < s.n then [.grid (i + 1) j 9] else [])
    | 5 => [.grid i j 4, .grid i j 6] ++ (if s.neg i j then [.grid i j 26] else [])
    | 14 => [.grid i j 13, .grid i j 15] ++ (if s.pos i j then [.grid i j 21] else [])
    | 17 => [.grid i j 16, .grid i j 18] ++ (if s.neg i j then [.grid i j 24] else [])
    | 21 => [.grid i j 22] ++ (if s.pos i j then [.grid i j 14] else [])
    | 23 => [.grid i j 22] ++ (if s.pos i j then [.grid i j 0] else [])
    | 24 => [.grid i j 25] ++ (if s.neg i j then [.grid i j 17] else [])
    | 26 => [.grid i j 25] ++ (if s.neg i j then [.grid i j 5] else [])
    | r => [.grid i j (r - 1), .grid i j (r + 1)]
  | .root j => [.grid 0 j 9]
  | .extra r => if r = 1 then [.extra 0, .extra 2] else [.extra 1]

private theorem nextRow_eq_iff {s : Shape} {j j' : ℕ} (hj : j < s.m) (hj' : j' < s.m) :
    nextRow s j' = j ↔ j' = prevRow s j := by
  unfold nextRow prevRow
  split_ifs <;> omega

private theorem link_comm (s : Shape) (p q : Pt) : link s p q = link s q p := by
  simp [link, Bool.or_comm]

private theorem link_grid_grid {s : Shape} {i j r i' j' b : ℕ} (hi : i < s.n) (hi' : i' < s.n)
    (hj : j < s.m) (hj' : j' < s.m) (hr : r < 27) (hb : b < 27) :
    link s (.grid i' j' b) (.grid i j r) = true ↔ Pt.grid i' j' b ∈ nbrs s (.grid i j r) := by
  have hn : j = nextRow s j' ↔ j' = prevRow s j := eq_comm.trans (nextRow_eq_iff hj hj')
  have hn' : j' = nextRow s j ↔ j = prevRow s j' := eq_comm.trans (nextRow_eq_iff hj' hj)
  simp only [link, arc, inCell, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq]
  rcases em (i' = i ∧ j' = j) with ⟨rfl, rfl⟩ | hc
  · interval_cases r <;> cases hP : s.pos i' j' <;> cases hQ : s.neg i' j' <;>
      simp [nbrs, hP, hQ, hn, eq_ite_iff] <;> omega
  · have hc' : ¬ (i = i' ∧ j = j') := fun h => hc ⟨h.1.symm, h.2.symm⟩
    interval_cases r <;> simp [nbrs, hn, hn', eq_ite_iff] <;> omega

/-- The neighbours of a vertex are exactly the vertices listed by `nbrs`. -/
private theorem link_iff {s : Shape} {p q : Pt} (hp : Ok s p) (hq : Ok s q) :
    link s q p = true ↔ q ∈ nbrs s p := by
  cases p with
  | grid i j r =>
    obtain ⟨hi, hj, hr⟩ := hp
    cases q with
    | grid i' j' b => exact link_grid_grid hi hq.1 hj hq.2.1 hr hq.2.2
    | root j' =>
      simp only [link, arc, Bool.or_false, Bool.and_eq_true, beq_iff_eq]
      by_cases h9 : r = 9
      · subst h9
        by_cases h0 : i = 0
        · simp [nbrs, h0]
          omega
        · simp [nbrs, h0]
      · interval_cases r <;> simp [nbrs] at h9 ⊢
    | extra a =>
      by_cases h9 : r = 9
      · subst h9
        by_cases h0 : i = 0 <;> simp [link, arc, nbrs, h0]
      · interval_cases r <;> simp [link, arc, nbrs] at h9 ⊢
  | root j =>
    cases q with
    | grid i' j' b => simp [link, arc, nbrs]; omega
    | root j' => simp [link, arc, nbrs]
    | extra a => simp [link, arc, nbrs]
  | extra r =>
    have hr : r < 3 := hp
    cases q with
    | grid i' j' b => simp [link, arc, nbrs]; split_ifs <;> simp
    | root j' => simp [link, arc, nbrs]; split_ifs <;> simp
    | extra a =>
      have : a < 3 := hq
      simp [link, arc, nbrs]; split_ifs <;> simp <;> omega

private theorem link_self (s : Shape) (p : Pt) : link s p p = false := by
  cases p with
  | grid i j r => simp [link, arc, inCell]; omega
  | root j => simp [link, arc]
  | extra r => simp [link, arc]

/-! ### Numbering the vertices -/

private def gridSize (s : Shape) : ℕ := 27 * (s.n * s.m)

private def size (s : Shape) : ℕ := gridSize s + s.m + 3

/-- The budget: one vertex for each path of three vertices. -/
private def budget (s : Shape) : ℕ := 9 * (s.n * s.m) + 1

private def num (s : Shape) : Pt → ℕ
  | .grid i j r => 27 * (j * s.n + i) + r
  | .root j => gridSize s + j
  | .extra r => gridSize s + s.m + r

private def pt (s : Shape) (u : ℕ) : Pt :=
  if u < gridSize s then .grid (u / 27 % s.n) (u / 27 / s.n) (u % 27)
  else if u < gridSize s + s.m then .root (u - gridSize s)
  else .extra (u - gridSize s - s.m)

private theorem cell_lt {s : Shape} {i j : ℕ} (hi : i < s.n) (hj : j < s.m) :
    j * s.n + i < s.n * s.m := by
  have := Nat.mul_le_mul_right s.n (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at this
  rw [Nat.mul_comm s.n]
  omega

private theorem num_lt {s : Shape} {p : Pt} (hp : Ok s p) : num s p < size s := by
  unfold size gridSize
  cases p with
  | grid i j r =>
    obtain ⟨hi, hj, hr⟩ := hp
    have := cell_lt hi hj
    simp only [num]
    omega
  | root j => simp only [num, gridSize]; have : j < s.m := hp; omega
  | extra r => simp only [num, gridSize]; have : r < 3 := hp; omega

private theorem pt_num {s : Shape} {p : Pt} (hp : Ok s p) : pt s (num s p) = p := by
  cases p with
  | grid i j r =>
    obtain ⟨hi, hj, hr⟩ := hp
    have hc := cell_lt hi hj
    have h1 : (27 * (j * s.n + i) + r) / 27 = j * s.n + i := by omega
    have h2 : (27 * (j * s.n + i) + r) % 27 = r := by omega
    have h3 : (j * s.n + i) % s.n = i := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    have h4 : (j * s.n + i) / s.n = j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi,
        Nat.zero_add]
    simp only [pt, num, gridSize, h1, h2, h3, h4]
    rw [ite_eq_left (by omega)]
  | root j =>
    have : j < s.m := hp
    change pt s (gridSize s + j) = _
    unfold pt
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1
    omega
  | extra r =>
    change pt s (gridSize s + s.m + r) = _
    unfold pt
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1
    omega

private theorem ok_num_pt {s : Shape} {u : ℕ} (hu : u < size s) :
    Ok s (pt s u) ∧ num s (pt s u) = u := by
  unfold size at hu
  unfold pt
  split_ifs with h1 h2
  · have hn : 0 < s.n := by
      rcases Nat.eq_zero_or_pos s.n with h | h
      · simp [gridSize, h] at h1
      · exact h
    have hc : u / 27 < s.n * s.m := by unfold gridSize at h1; omega
    refine ⟨⟨Nat.mod_lt _ hn, ?_, Nat.mod_lt _ (by decide)⟩, ?_⟩
    · exact Nat.div_lt_of_lt_mul hc
    · have h1 := Nat.div_add_mod' (u / 27) s.n
      have h2 := Nat.div_add_mod u 27
      simp only [num]
      omega
  · exact ⟨show u - gridSize s < s.m by omega, by simp only [num]; omega⟩
  · exact ⟨show u - gridSize s - s.m < 3 by omega, by simp only [num]; omega⟩

private theorem pt_inj {s : Shape} {u v : ℕ} (hu : u < size s) (hv : v < size s)
    (h : pt s u = pt s v) : u = v := by
  rw [← (ok_num_pt hu).2, ← (ok_num_pt hv).2, h]

private theorem link_symm {s : Shape} {p q : Pt} (h : link s p q = true) : link s q p = true := by
  rwa [link_comm]

/-! ### The instance -/

private def edge (s : Shape) (u v : ℕ) : Bool :=
  decide (u < v) && decide (v < size s) && link s (pt s u) (pt s v)

private def edges (s : Shape) : List (ℕ × ℕ) :=
  ((List.range (size s)) ×ˢ (List.range (size s))).filter fun e => edge s e.1 e.2

private def inst (s : Shape) : IndependentDominatingSet.IndependentDominatingSetInstance :=
  (size s, edges s, budget s)

private abbrev graph (s : Shape) : SimpleGraph (Fin (size s)) :=
  IndependentDominatingSet.Graph (inst s)

private theorem mem_edges {s : Shape} {u v : ℕ} :
    (u, v) ∈ edges s ↔ u < v ∧ v < size s ∧ link s (pt s u) (pt s v) = true := by
  rw [edges, List.mem_filter, List.mem_product, List.mem_range, List.mem_range]
  simp only [edge, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨-, ⟨huv, hv⟩, h⟩
    exact ⟨huv, hv, h⟩
  · rintro ⟨huv, hv, h⟩
    exact ⟨⟨huv.trans hv, hv⟩, ⟨huv, hv⟩, h⟩

private theorem adj_iff {s : Shape} {a b : Fin (size s)} :
    (graph s).Adj a b ↔ link s (pt s a) (pt s b) = true := by
  change (Cslib.Complexity.Karp.edgeGraph (size s) (edges s)).Adj a b ↔ _
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, mem_edges, mem_edges]
  refine ⟨fun h => h.2.elim (fun h' => h'.2.2) (fun h' => link_symm h'.2.2), fun h => ?_⟩
  have hne : a.val ≠ b.val := fun he => by
    rw [he, link_self] at h
    exact Bool.false_ne_true h
  refine ⟨fun he => hne (congrArg Fin.val he), ?_⟩
  rcases Nat.lt_or_gt_of_ne hne with hab | hab
  · exact Or.inl ⟨hab, b.isLt, h⟩
  · exact Or.inr ⟨hab, a.isLt, link_symm h⟩

private theorem simple (s : Shape) : DominatingSet.WellFormed (inst s) := by
  constructor
  · exact List.Nodup.filter _ (List.Nodup.product List.nodup_range List.nodup_range)
  · intro e he
    have h := mem_edges.mp he
    have hr : (e.2, e.1) ∉ edges s := fun h' => absurd (mem_edges.mp h').1 (Nat.lt_asymm h.1)
    exact ⟨h.1.trans h.2.1, h.2.1, Nat.ne_of_lt h.1, hr⟩

/-! ### The graph class -/

private theorem length_nbrs (s : Shape) (p : Pt) : (nbrs s p).length ≤ 3 := by
  cases p with
  | grid i j r =>
    rcases Nat.lt_or_ge r 27 with hr | hr
    · interval_cases r <;> simp [nbrs] <;> split_ifs <;> simp
    · match r, hr with
      | r + 27, _ => simp [nbrs]
  | root j => simp [nbrs]
  | extra r => simp only [nbrs]; split_ifs <;> simp

/-- The vertices that can have three neighbours. -/
private def Branch : Pt → Prop
  | .grid _ _ r => r = 0 ∨ r = 5 ∨ r = 14 ∨ r = 17
  | _ => False

private theorem branch_of_length {s : Shape} {p : Pt} (h : 3 ≤ (nbrs s p).length) :
    Branch p := by
  cases p with
  | grid i j r =>
    simp only [Branch]
    rcases Nat.lt_or_ge r 27 with hr | hr
    · interval_cases r <;> simp [nbrs] at h ⊢ <;> split_ifs at h <;> simp at h
    · match r, hr with
      | r + 27, _ => simp [nbrs] at h
  | root j => simp [nbrs] at h
  | extra r => simp only [nbrs] at h; split_ifs at h <;> simp at h

private theorem branch_of_three {s : Shape} {p a b c : Pt} (ha : a ∈ nbrs s p)
    (hb : b ∈ nbrs s p) (hc : c ∈ nbrs s p) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Branch p := by
  apply branch_of_length (s := s)
  have hsub : ({a, b, c} : Finset Pt) ⊆ (nbrs s p).toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simpa
  have := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  rwa [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_pair hbc] at this

private theorem link_branch {s : Shape} {p q : Pt} (hp : Branch p) (hq : Branch q) :
    link s p q = false := by
  cases p with
  | grid i j a =>
    cases q with
    | grid i' j' b =>
      simp only [Branch] at hp hq
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
        simp [link, arc, inCell]
    | _ => simp [Branch] at hq
  | _ => simp [Branch] at hp

private theorem branch_unique {s : Shape} {p a b : Pt} (hp : Ok s p) (ha : a ∈ nbrs s p)
    (hb : b ∈ nbrs s p) (hA : Branch a) (hB : Branch b) : a = b := by
  cases p with
  | grid i j r =>
    obtain ⟨-, -, hr⟩ := hp
    interval_cases r <;> simp only [nbrs] at ha hb <;> (try split_ifs at ha hb) <;>
      simp only [List.cons_append, List.nil_append, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at ha hb <;>
      (repeat' rcases ha with rfl | ha) <;> (repeat' rcases hb with rfl | hb) <;>
      simp_all [Branch]
  | root j =>
    simp only [nbrs, List.mem_singleton] at ha hb
    rw [ha, hb]
  | extra r =>
    simp only [nbrs] at ha hb
    split_ifs at ha hb <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb <;>
      (repeat' rcases ha with rfl | ha) <;> simp_all [Branch]

/-- The offset of a vertex in its cell, with `27` for roots and `28, 29, 30` for the separate
path. -/
private def off : Pt → ℕ
  | .grid _ _ r => r
  | .root _ => 27
  | .extra r => 28 + r

/-- The quotient graph on offsets. -/
private def qnbrs : ℕ → List ℕ
  | 0 => [1, 8, 23] | 1 => [0, 2] | 2 => [1, 3] | 3 => [2, 4] | 4 => [3, 5]
  | 5 => [4, 6, 26] | 6 => [5, 7] | 7 => [6, 8] | 8 => [7, 0] | 9 => [10, 20, 27]
  | 10 => [9, 11] | 11 => [10, 12] | 12 => [11, 13] | 13 => [12, 14] | 14 => [13, 15, 21]
  | 15 => [14, 16] | 16 => [15, 17] | 17 => [16, 18, 24] | 18 => [17, 19] | 19 => [18, 20]
  | 20 => [19, 9] | 21 => [22, 14] | 22 => [21, 23] | 23 => [22, 0] | 24 => [25, 17]
  | 25 => [24, 26] | 26 => [25, 5] | 27 => [9] | 28 => [29] | 29 => [28, 30] | 30 => [29]
  | _ => []

private theorem off_mem {s : Shape} {p q : Pt} (hp : Ok s p) (hq : q ∈ nbrs s p) :
    off q ∈ qnbrs (off p) := by
  cases p with
  | grid i j r =>
    obtain ⟨-, -, hr⟩ := hp
    interval_cases r <;> simp only [nbrs] at hq <;> (try split_ifs at hq) <;>
      simp only [List.cons_append, List.nil_append, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hq <;>
      (repeat' rcases hq with rfl | hq) <;> simp_all [off, qnbrs]
  | root j =>
    simp only [nbrs, List.mem_singleton] at hq
    simp [hq, off, qnbrs]
  | extra r =>
    have hr : r < 3 := hp
    simp only [nbrs] at hq
    split_ifs at hq <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hq <;>
      (repeat' rcases hq with rfl | hq) <;> interval_cases r <;> simp_all [off, qnbrs]

private theorem off_inj {s : Shape} {p a b : Pt} (hp : Ok s p) (ha : a ∈ nbrs s p)
    (hb : b ∈ nbrs s p) (h : off a = off b) : a = b := by
  cases p with
  | grid i j r =>
    obtain ⟨-, -, hr⟩ := hp
    interval_cases r <;> simp only [nbrs] at ha hb <;> (try split_ifs at ha hb) <;>
      simp only [List.cons_append, List.nil_append, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at ha hb <;>
      (repeat' rcases ha with rfl | ha) <;> (repeat' rcases hb with rfl | hb) <;>
      simp_all [off]
  | root j =>
    simp only [nbrs, List.mem_singleton] at ha hb
    rw [ha, hb]
  | extra r =>
    simp only [nbrs] at ha hb
    split_ifs at ha hb <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb <;>
      (repeat' rcases ha with rfl | ha) <;> (repeat' rcases hb with rfl | hb) <;> simp_all [off]

-- Non-backtracking steps along directed edges of the quotient graph.
private def qstep (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  ((qnbrs e.2).filter (· != e.1)).map fun c => (e.2, c)

private def qwalks : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, l => l
  | k + 1, l => qwalks k (l.flatMap qstep)

-- No directed edge of the quotient graph returns to itself in `3` to `8` non-backtracking steps.
private def qcheck : Bool :=
  (List.range 31).all fun a => (qnbrs a).all fun b =>
    [3, 4, 5, 6, 7, 8].all fun k => !((qwalks k [(a, b)]).contains (a, b))

private theorem qcheck_eq : qcheck = true := by decide

private theorem mem_qwalks {t : ℕ} {l : List (ℕ × ℕ)} {e e' : ℕ × ℕ} (he : e ∈ qwalks t l)
    (he' : e' ∈ qstep e) : e' ∈ qwalks (t + 1) l := by
  induction t generalizing l with
  | zero => exact List.mem_flatMap.mpr ⟨e, he, he'⟩
  | succ t ih => exact ih he

private theorem off_lt {s : Shape} {p : Pt} (hp : Ok s p) : off p < 31 := by
  cases p with
  | grid i j r => exact hp.2.2.trans (by decide)
  | root j => simp [off]
  | extra r => have : r < 3 := hp; simp only [off]; omega

/-- A closed walk of length `P ≤ 8` that never returns to the vertex two steps back. -/
private theorem no_cycle {s : Shape} (P : ℕ) (hP : 3 ≤ P ∧ P ≤ 8) (u : ℕ → Pt)
    (hok : ∀ t, Ok s (u t)) (hper : ∀ t, u (t + P) = u t)
    (hadj : ∀ t, link s (u t) (u (t + 1)) = true) (hne : ∀ t, u t ≠ u (t + 2)) : False := by
  have hnb (t : ℕ) : u (t + 1) ∈ nbrs s (u t) :=
    (link_iff (hok _) (hok _)).mp (link_symm (hadj t))
  have hnb' (t : ℕ) : u t ∈ nbrs s (u (t + 1)) := (link_iff (hok _) (hok _)).mp (hadj t)
  let e : ℕ → ℕ × ℕ := fun t => (off (u t), off (u (t + 1)))
  have hstep (t : ℕ) : e (t + 1) ∈ qstep (e t) := by
    refine List.mem_map.mpr ⟨off (u (t + 1 + 1)), List.mem_filter.mpr
      ⟨off_mem (hok _) (hnb _), ?_⟩, rfl⟩
    simp only [bne_iff_ne, ne_eq]
    intro h
    exact hne t (off_inj (hok _) (hnb (t + 1)) (hnb' t) h).symm
  have hwalk (t : ℕ) : e t ∈ qwalks t [e 0] := by
    induction t with
    | zero => simp [qwalks]
    | succ t ih => exact mem_qwalks ih (hstep t)
  have hcyc : e P = e 0 := by
    have h0 := hper 0
    have h1 := hper 1
    rw [Nat.zero_add] at h0
    rw [Nat.add_comm] at h1
    simp only [e, h0, h1]
  have hq := qcheck_eq
  simp only [qcheck, List.all_eq_true, List.mem_range, List.mem_cons, List.not_mem_nil] at hq
  have h1 := hq (off (u 0)) (off_lt (hok _)) (off (u 1)) (by simpa using off_mem (hok _) (hnb 0))
    P (by omega)
  have h2 : (qwalks P [e 0]).contains (e 0) = true := by
    have := hwalk P
    rw [hcyc] at this
    simpa using this
  simp only [e] at h2
  rw [h2] at h1
  exact absurd h1 (by decide)

private theorem cycle_adj {k : ℕ} (hk : 3 ≤ k) (hk8 : k ≤ 8) (a : ℕ) :
    (SimpleGraph.cycleGraph k).Adj ⟨a % k, Nat.mod_lt _ (by omega)⟩
      ⟨(a + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
  rw [SimpleGraph.cycleGraph_adj']
  interval_cases k <;> simp [Fin.sub_def] <;> omega

private theorem mem_nbrs_of_adj {s : Shape} {a b : Fin (size s)} (h : (graph s).Adj a b) :
    pt s a ∈ nbrs s (pt s b) :=
  (link_iff (ok_num_pt b.isLt).1 (ok_num_pt a.isLt).1).mp (adj_iff.mp h)

private theorem pt_ne {s : Shape} {a b : Fin (size s)} (h : a ≠ b) : pt s a ≠ pt s b :=
  fun he => h (Fin.ext (pt_inj a.isLt b.isLt he))

private theorem gc529 (s : Shape) : DominatingSetGirthNineHX85K14Free.WellFormed (inst s) := by
  refine ⟨simple s, by simp [inst, budget], by simp [inst, budget, size, gridSize]; omega,
    ?_, ?_, ?_, ?_⟩
  · intro k hk hk8 ⟨g⟩
    let x : ℕ → Fin k := fun t => ⟨t % k, Nat.mod_lt _ (by omega)⟩
    refine no_cycle (s := s) k ⟨hk, hk8⟩ (fun t => pt s (g (x t)))
      (fun t => (ok_num_pt (g (x t)).isLt).1) (fun t => ?_)
      (fun t => adj_iff.mp (g.map_rel_iff.mpr (cycle_adj hk hk8 t)))
      (fun t => pt_ne (g.injective.ne ?_))
    · simp only [x, Nat.add_mod_right]
    · simp only [x, ne_eq, Fin.mk.injEq]
      interval_cases k <;> omega
  · rintro ⟨g⟩
    have hadj : ∀ a b : Fin 6, DominatingSetGirthNineHX85K14Free.graphH.Adj a b →
        (graph s).Adj (g a) (g b) := fun a b h => g.map_rel_iff.mpr h
    have e (a b : Fin 6) (h : DominatingSetGirthNineHX85K14Free.graphH.Adj a b) :
        pt s (g a) ∈ nbrs s (pt s (g b)) := mem_nbrs_of_adj (hadj a b h)
    have hd (a b : Fin 6) (h : a ≠ b) : pt s (g a) ≠ pt s (g b) := pt_ne (g.injective.ne h)
    have adj : ∀ a b : Fin 6, (a.val, b.val) ∈ [(0, 1), (1, 2), (1, 4), (3, 4), (4, 5), (1, 0),
        (2, 1), (4, 1), (4, 3), (5, 4)] → DominatingSetGirthNineHX85K14Free.graphH.Adj a b := by
      simp only [DominatingSetGirthNineHX85K14Free.graphH, Cslib.Complexity.Karp.edgeGraph,
        SimpleGraph.fromRel_adj]
      decide
    have b1 := branch_of_three (e 0 1 (adj _ _ (by decide))) (e 2 1 (adj _ _ (by decide)))
      (e 4 1 (adj _ _ (by decide))) (hd _ _ (by decide)) (hd _ _ (by decide)) (hd _ _ (by decide))
    have b4 := branch_of_three (e 1 4 (adj _ _ (by decide))) (e 3 4 (adj _ _ (by decide)))
      (e 5 4 (adj _ _ (by decide))) (hd _ _ (by decide)) (hd _ _ (by decide)) (hd _ _ (by decide))
    have := adj_iff.mp (hadj 1 4 (adj _ _ (by decide)))
    rw [link_branch b1 b4] at this
    exact absurd this (by decide)
  · rintro ⟨g⟩
    have hadj : ∀ a b : Fin 7, DominatingSetGirthNineHX85K14Free.graphX85.Adj a b →
        (graph s).Adj (g a) (g b) := fun a b h => g.map_rel_iff.mpr h
    have e (a b : Fin 7) (h : DominatingSetGirthNineHX85K14Free.graphX85.Adj a b) :
        pt s (g a) ∈ nbrs s (pt s (g b)) := mem_nbrs_of_adj (hadj a b h)
    have hd (a b : Fin 7) (h : a ≠ b) : pt s (g a) ≠ pt s (g b) := pt_ne (g.injective.ne h)
    have adj : ∀ a b : Fin 7, (a.val, b.val) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (1, 5), (3, 6),
        (1, 0), (2, 1), (3, 2), (4, 3), (5, 1), (6, 3)] →
        DominatingSetGirthNineHX85K14Free.graphX85.Adj a b := by
      simp only [DominatingSetGirthNineHX85K14Free.graphX85, Cslib.Complexity.Karp.edgeGraph,
        SimpleGraph.fromRel_adj]
      decide
    have b1 := branch_of_three (e 0 1 (adj _ _ (by decide))) (e 2 1 (adj _ _ (by decide)))
      (e 5 1 (adj _ _ (by decide))) (hd _ _ (by decide)) (hd _ _ (by decide)) (hd _ _ (by decide))
    have b3 := branch_of_three (e 2 3 (adj _ _ (by decide))) (e 4 3 (adj _ _ (by decide)))
      (e 6 3 (adj _ _ (by decide))) (hd _ _ (by decide)) (hd _ _ (by decide)) (hd _ _ (by decide))
    have := branch_unique (ok_num_pt (g 2).isLt).1 (e 1 2 (adj _ _ (by decide)))
      (e 3 2 (adj _ _ (by decide))) b1 b3
    exact hd 1 3 (by decide) this
  · rintro ⟨g⟩
    let c : Fin 1 ⊕ Fin 4 := .inl 0
    have e (k : Fin 4) : pt s (g (.inr k)) ∈ nbrs s (pt s (g c)) :=
      mem_nbrs_of_adj (g.map_rel_iff.mpr (by simp [c]))
    have hd (a b : Fin 4) (h : a ≠ b) : pt s (g (.inr a)) ≠ pt s (g (.inr b)) :=
      pt_ne (g.injective.ne (by simpa using h))
    have hsub : ({pt s (g (.inr 0)), pt s (g (.inr 1)), pt s (g (.inr 2)), pt s (g (.inr 3))} :
        Finset Pt) ⊆ (nbrs s (pt s (g c))).toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simpa using e _
    have h4 := (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans
      (length_nbrs s _))
    rw [Finset.card_insert_of_notMem (by simp [hd]), Finset.card_insert_of_notMem (by simp [hd]),
      Finset.card_pair (hd _ _ (by decide))] at h4
    omega

/-! ### From a small independent dominating set to a satisfying assignment -/

/-- A dominating set meeting every path of three vertices once and no root: `pk i j t` is the
position (`0`, `1` or `2`) of its vertex on the path of offsets `3 t, 3 t + 1, 3 t + 2` of a
cell. -/
private structure Sol (s : Shape) where
  In : Pt → Prop
  pk : ℕ → ℕ → ℕ → ℕ
  dom : ∀ p, Ok s p → In p ∨ ∃ q ∈ nbrs s p, In q
  noRoot : ∀ j, ¬ In (.root j)
  hpk : ∀ i j r, i < s.n → j < s.m → r < 27 → (In (.grid i j r) ↔ pk i j (r / 3) = r % 3)
  pk_lt : ∀ i j t, pk i j t < 3

section Sol

variable {s : Shape} (σ : Sol s)

private theorem Sol.domG {i j : ℕ} (hi : i < s.n) (hj : j < s.m) (r : ℕ) (hr : r < 27) :
    σ.In (.grid i j r) ∨ ∃ q ∈ nbrs s (.grid i j r), σ.In q :=
  σ.dom _ ⟨hi, hj, hr⟩

/-- Along the path of a clause, picks never reach `2`. -/
private theorem Sol.chain_le {j : ℕ} (hj : j < s.m) :
    ∀ k, k < 4 * s.n → σ.pk (k / 4) j (3 + k % 4) ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro hk
    rcases σ.dom _ (show Ok s (.root j) from hj) with h | ⟨q, hq, h⟩
    · exact absurd h (σ.noRoot j)
    · simp only [nbrs, List.mem_singleton] at hq
      subst hq
      have := (σ.hpk 0 j 9 (by omega) hj (by decide)).mp h
      simp only [Nat.reduceDiv, Nat.reduceMod] at this
      simp only [Nat.zero_div, Nat.zero_mod, Nat.add_zero, this, zero_le]
  | succ k ih =>
    intro hk
    have hA := ih (by omega)
    have hpk := σ.hpk
    have hlt := σ.pk_lt
    set i := k / 4 with hi
    have hi' : i < s.n := by omega
    rcases Nat.lt_or_ge (k % 4) 3 with ht | ht
    · have h1 : (k + 1) / 4 = i := by omega
      have h2 : (k + 1) % 4 = k % 4 + 1 := by omega
      rw [h1, h2]
      have hb := σ.domG hi' hj (12 + 3 * (k % 4)) (by omega)
      have hr : nbrs s (.grid i j (12 + 3 * (k % 4))) =
          [.grid i j (11 + 3 * (k % 4)), .grid i j (13 + 3 * (k % 4))] := by
        interval_cases (k % 4) <;> rfl
      rw [hr] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left] at hb
      rw [hpk _ _ _ hi' hj (by omega), hpk _ _ _ hi' hj (by omega),
        hpk _ _ _ hi' hj (by omega)] at hb
      have := hlt i j (3 + (k % 4 + 1))
      interval_cases (k % 4) <;> simp at hb hA ⊢ <;> omega
    · have h1 : (k + 1) / 4 = i + 1 := by omega
      have h2 : (k + 1) % 4 = 0 := by omega
      have hk4 : k % 4 = 3 := by omega
      rw [h1, h2]
      rw [hk4] at hA
      have hi1 : i + 1 < s.n := by omega
      have hb := σ.domG hi1 hj 9 (by decide)
      simp only [nbrs, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at hb
      rw [hpk _ _ _ hi1 hj (by decide), hpk _ _ _ hi1 hj (by decide),
        hpk _ _ _ hi' hj (by decide)] at hb
      have := hlt (i + 1) j 3
      simp at hb hA ⊢
      omega

private theorem Sol.chain_le' {i j t : ℕ} (hi : i < s.n) (hj : j < s.m) (ht : 3 ≤ t)
    (ht' : t ≤ 6) : σ.pk i j t ≤ 1 := by
  have := σ.chain_le hj (4 * i + (t - 3)) (by omega)
  rwa [show (4 * i + (t - 3)) / 4 = i by omega, show 3 + (4 * i + (t - 3)) % 4 = t by omega]
    at this

/-- The ends of the wires at the variable paths are never picked. -/
private theorem Sol.wire_ends {i j : ℕ} (hi : i < s.n) (hj : j < s.m) :
    ¬ σ.In (.grid i j 23) ∧ ¬ σ.In (.grid i j 26) := by
  have hpk := fun r hr => σ.hpk i j r hi hj hr
  have c4 := σ.chain_le' hi hj (t := 4) (by decide) (by decide)
  have c5 := σ.chain_le' hi hj (t := 5) (by decide) (by decide)
  constructor
  · intro h
    rw [hpk 23 (by decide)] at h
    rcases σ.domG hi hj 21 (by decide) with h' | ⟨q, hq, h'⟩
    · rw [hpk 21 (by decide)] at h'
      simp at h h'
      omega
    · simp only [nbrs] at hq
      split_ifs at hq <;>
        simp only [List.cons_append, List.nil_append, List.append_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hq <;>
        rcases hq with rfl | rfl <;>
        rw [hpk _ (by decide)] at h' <;> simp at h h' <;> omega
  · intro h
    rw [hpk 26 (by decide)] at h
    rcases σ.domG hi hj 24 (by decide) with h' | ⟨q, hq, h'⟩
    · rw [hpk 24 (by decide)] at h'
      simp at h h'
      omega
    · simp only [nbrs] at hq
      split_ifs at hq <;>
        simp only [List.cons_append, List.nil_append, List.append_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hq <;>
        rcases hq with rfl | rfl <;>
        rw [hpk _ (by decide)] at h' <;> simp at h h' <;> omega

private theorem nextRow_lt {s : Shape} {j : ℕ} (hj : j < s.m) : nextRow s j < s.m := by
  unfold nextRow; split_ifs <;> omega

private theorem prevRow_nextRow {s : Shape} (j : ℕ) :
    prevRow s (nextRow s j) = j := by
  by_cases h : j + 1 = s.m
  · simp [nextRow, prevRow, h]
    omega
  · simp [nextRow, prevRow, h]

/-- Along the cycle of a variable, picks never move forward. -/
private theorem Sol.var_steps {i j : ℕ} (hi : i < s.n) (hj : j < s.m) :
    σ.pk i j 1 ≤ σ.pk i j 0 ∧ σ.pk i j 2 ≤ σ.pk i j 1 ∧
      σ.pk i (nextRow s j) 0 ≤ σ.pk i j 2 := by
  have hpk := fun r hr => σ.hpk i j r hi hj hr
  have hlt := σ.pk_lt i j
  have hj' := nextRow_lt hj
  have hpk' := fun r hr => σ.hpk i (nextRow s j) r hi hj' hr
  have hw := (σ.wire_ends hi hj).2
  have hw' := (σ.wire_ends hi hj').1
  have hlt' := σ.pk_lt i (nextRow s j) 0
  refine ⟨?_, ?_, ?_⟩
  · have d2 := σ.domG hi hj 2 (by decide)
    have d3 := σ.domG hi hj 3 (by decide)
    simp only [nbrs, Nat.reduceSub, Nat.reduceAdd, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left] at d2 d3
    rw [hpk 1 (by decide), hpk 2 (by decide), hpk 3 (by decide)] at d2
    rw [hpk 2 (by decide), hpk 3 (by decide), hpk 4 (by decide)] at d3
    have := hlt 0
    have := hlt 1
    simp at d2 d3
    omega
  · have d5 := σ.domG hi hj 5 (by decide)
    have d6 := σ.domG hi hj 6 (by decide)
    simp only [nbrs] at d5 d6
    split_ifs at d5 <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append,
      List.append_nil, exists_eq_or_imp, exists_eq_left, Nat.reduceSub, Nat.reduceAdd,
      hw] at d5 d6 <;>
    rw [hpk 4 (by decide), hpk 5 (by decide), hpk 6 (by decide)] at d5 <;>
    rw [hpk 5 (by decide), hpk 6 (by decide), hpk 7 (by decide)] at d6 <;>
    have := hlt 1 <;> have := hlt 2 <;> simp at d5 d6 <;> omega
  · have d8 := σ.domG hi hj 8 (by decide)
    have d0 := σ.domG hi hj' 0 (by decide)
    simp only [nbrs, prevRow_nextRow] at d8 d0
    split_ifs at d0 <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append,
      List.append_nil, exists_eq_or_imp, exists_eq_left, hw'] at d8 d0 <;>
    rw [hpk 7 (by decide), hpk 8 (by decide), hpk' 0 (by decide)] at d8 <;>
    rw [hpk' 0 (by decide), hpk' 1 (by decide), hpk 8 (by decide)] at d0 <;>
    have := hlt 2 <;> simp at d8 d0 <;> omega

/-- Every cycle of a variable has one phase. -/
private theorem Sol.phase {i : ℕ} (hi : i < s.n) {j t : ℕ} (hj : j < s.m) (ht : t < 3) :
    σ.pk i j t = σ.pk i 0 0 := by
  let o : ℕ → ℕ := fun k => σ.pk i (k / 3) (k % 3)
  have step (k : ℕ) (hk : k + 1 < 3 * s.m) : o (k + 1) ≤ o k := by
    have hj : k / 3 < s.m := by omega
    obtain ⟨h1, h2, h3⟩ := σ.var_steps hi hj
    simp only [o]
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h
    · rw [show (k + 1) / 3 = k / 3 by omega, show (k + 1) % 3 = 1 by omega, h]; exact h1
    · rw [show (k + 1) / 3 = k / 3 by omega, show (k + 1) % 3 = 2 by omega, h]; exact h2
    · have hn : nextRow s (k / 3) = (k + 1) / 3 := by unfold nextRow; split_ifs <;> omega
      rw [show (k + 1) % 3 = 0 by omega, h, ← hn]; exact h3
  have mono (k : ℕ) : ∀ k', k ≤ k' → k' < 3 * s.m → o k' ≤ o k := by
    intro k' hkk'
    induction k', hkk' using Nat.le_induction with
    | base => intro; exact le_rfl
    | succ k' _ ih => intro hk; exact (step k' hk).trans (ih (by omega))
  have hm : 0 < s.m := by omega
  have wrap : o 0 ≤ o (3 * s.m - 1) := by
    have h3 := (σ.var_steps hi (show s.m - 1 < s.m by omega)).2.2
    have hn : nextRow s (s.m - 1) = 0 := by unfold nextRow; split_ifs <;> omega
    simp only [o, hn] at h3 ⊢
    rwa [show (3 * s.m - 1) / 3 = s.m - 1 by omega, show (3 * s.m - 1) % 3 = 2 by omega]
  have hk : 3 * j + t < 3 * s.m := by omega
  have h1 := mono 0 (3 * j + t) (by omega) hk
  have h2 := mono (3 * j + t) (3 * s.m - 1) (by omega) (by omega)
  have : o (3 * j + t) = o 0 := by omega
  simpa [o, show (3 * j + t) / 3 = j by omega, show (3 * j + t) % 3 = t by omega] using this

/-- Every clause has a literal whose wire takes over its path, and that literal is true. -/
private theorem Sol.witness (hn : 0 < s.n) {j : ℕ} (hj : j < s.m) :
    ∃ i < s.n, (s.pos i j = true ∧ σ.pk i 0 0 = 0) ∨ (s.neg i j = true ∧ σ.pk i 0 0 = 2) := by
  have hle := σ.chain_le hj
  have h0 : σ.pk (0 / 4) j (3 + 0 % 4) = 0 := by
    rcases σ.dom _ (show Ok s (.root j) from hj) with h | ⟨q, hq, h⟩
    · exact absurd h (σ.noRoot j)
    · simp only [nbrs, List.mem_singleton] at hq
      subst hq
      have := (σ.hpk 0 j 9 hn hj (by decide)).mp h
      simpa using this
  have hend : σ.pk ((4 * s.n - 1) / 4) j (3 + (4 * s.n - 1) % 4) ≠ 0 := by
    have hi : s.n - 1 < s.n := by omega
    have d := σ.domG hi hj 20 (by decide)
    simp only [nbrs, show ¬ (s.n - 1 + 1 < s.n) by omega, ↓reduceIte, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_left] at d
    rw [σ.hpk _ _ _ hi hj (by decide), σ.hpk _ _ _ hi hj (by decide)] at d
    rw [show (4 * s.n - 1) / 4 = s.n - 1 by omega, show 3 + (4 * s.n - 1) % 4 = 6 by omega]
    simp at d
    omega
  obtain ⟨k, hk, hok, hok'⟩ : ∃ k, k + 1 < 4 * s.n ∧ σ.pk (k / 4) j (3 + k % 4) = 0 ∧
      σ.pk ((k + 1) / 4) j (3 + (k + 1) % 4) ≠ 0 := by
    by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    have : ∀ k, k < 4 * s.n → σ.pk (k / 4) j (3 + k % 4) = 0 := by
      intro k
      induction k with
      | zero => intro; exact h0
      | succ k ih => intro hk; exact hno k hk (ih (by omega))
    exact hend (this _ (by omega))
  have hB := hle (k + 1) hk
  have hi' : k / 4 < s.n := by omega
  have hpk := fun r hr => σ.hpk (k / 4) j r hi' hj hr
  have hph := fun t (ht : t < 3) => σ.phase hi' hj ht
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h
  · exfalso
    rw [show (k + 1) / 4 = k / 4 by omega, show (k + 1) % 4 = 1 by omega] at hok' hB
    rw [h] at hok
    have d := σ.domG hi' hj 11 (by decide)
    simp only [nbrs, Nat.reduceSub, Nat.reduceAdd, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left] at d
    rw [hpk 10 (by decide), hpk 11 (by decide), hpk 12 (by decide)] at d
    simp at d hok hok' hB
    omega
  · rw [show (k + 1) / 4 = k / 4 by omega, show (k + 1) % 4 = 2 by omega] at hok' hB
    rw [h] at hok
    have d := σ.domG hi' hj 14 (by decide)
    simp only [nbrs] at d
    split_ifs at d with hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append,
        exists_eq_or_imp, exists_eq_left] at d
      rw [hpk 13 (by decide), hpk 14 (by decide), hpk 15 (by decide)] at d
      simp only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd] at d hok hok' hB
      refine ⟨k / 4, hi', Or.inl ⟨hp, ?_⟩⟩
      have h21 : σ.In (.grid (k / 4) j 21) := by
        rcases d with d | d | d | d
        · omega
        · omega
        · omega
        · exact d
      rw [hpk 21 (by decide)] at h21
      have d23 := σ.domG hi' hj 23 (by decide)
      simp only [nbrs, hp, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
        List.cons_append, List.nil_append, exists_eq_or_imp, exists_eq_left] at d23
      rw [hpk 22 (by decide), hpk 23 (by decide), hpk 0 (by decide)] at d23
      simp at d23 h21
      rw [← hph 0 (by decide)]
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, List.append_nil,
        exists_eq_or_imp, exists_eq_left] at d
      rw [hpk 13 (by decide), hpk 14 (by decide), hpk 15 (by decide)] at d
      simp at d hok hok' hB
      omega
  · rw [show (k + 1) / 4 = k / 4 by omega, show (k + 1) % 4 = 3 by omega] at hok' hB
    rw [h] at hok
    have d := σ.domG hi' hj 17 (by decide)
    simp only [nbrs] at d
    split_ifs at d with hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append,
        exists_eq_or_imp, exists_eq_left] at d
      rw [hpk 16 (by decide), hpk 17 (by decide), hpk 18 (by decide)] at d
      simp only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd] at d hok hok' hB
      refine ⟨k / 4, hi', Or.inr ⟨hq, ?_⟩⟩
      have h24 : σ.In (.grid (k / 4) j 24) := by
        rcases d with d | d | d | d
        · omega
        · omega
        · omega
        · exact d
      rw [hpk 24 (by decide)] at h24
      have d26 := σ.domG hi' hj 26 (by decide)
      simp only [nbrs, hq, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
        List.cons_append, List.nil_append, exists_eq_or_imp, exists_eq_left] at d26
      rw [hpk 25 (by decide), hpk 26 (by decide), hpk 5 (by decide)] at d26
      simp at d26 h24
      rw [← hph 1 (by decide)]
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, List.append_nil,
        exists_eq_or_imp, exists_eq_left] at d
      rw [hpk 16 (by decide), hpk 17 (by decide), hpk 18 (by decide)] at d
      simp at d hok hok' hB
      omega
  · exfalso
    have hi1 : k / 4 + 1 < s.n := by omega
    rw [show (k + 1) / 4 = k / 4 + 1 by omega, show (k + 1) % 4 = 0 by omega] at hok' hB
    rw [h] at hok
    have d := σ.domG hi' hj 20 (by decide)
    simp only [nbrs, hi1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
      List.cons_append, List.nil_append, exists_eq_or_imp, exists_eq_left] at d
    rw [hpk 19 (by decide), hpk 20 (by decide), σ.hpk _ _ 9 hi1 hj (by decide)] at d
    simp at d hok hok' hB
    omega

end Sol

-- The number of the path of three vertices through a vertex; the roots get the next number.
private def blk (s : Shape) : Pt → ℕ
  | .grid i j r => 9 * (j * s.n + i) + r / 3
  | .root _ => 9 * (s.n * s.m) + 1
  | .extra _ => 9 * (s.n * s.m)

private theorem center_nbrs {s : Shape} {i j t : ℕ} {q : Pt} (ht : t < 9)
    (hq : q ∈ nbrs s (.grid i j (3 * t + 1))) :
    q = .grid i j (3 * t) ∨ q = .grid i j (3 * t + 2) := by
  interval_cases t <;> simpa [nbrs] using hq

/-- The budget forces one vertex on each path of three vertices and none at the roots. -/
private theorem exists_sol {s : Shape} {S : Finset (Fin (size s))}
    (hcard : S.card ≤ budget s) (hdom : ∀ v, v ∈ S ∨ ∃ u ∈ S, (graph s).Adj u v) :
    Nonempty (Sol s) := by
  classical
  let In : Pt → Prop := fun p => ∃ a ∈ S, pt s a = p
  have dom : ∀ p, Ok s p → In p ∨ ∃ q ∈ nbrs s p, In q := by
    intro p hp
    let a : Fin (size s) := ⟨num s p, num_lt hp⟩
    have ha : pt s a = p := pt_num hp
    rcases hdom a with h | ⟨b, hb, hab⟩
    · exact Or.inl ⟨a, h, ha⟩
    · refine Or.inr ⟨pt s b, ?_, b, hb, rfl⟩
      rw [← ha]
      exact mem_nbrs_of_adj hab
  let f : Fin (size s) → ℕ := fun a => blk s (pt s a)
  have triple : ∀ i j t, i < s.n → j < s.m → t < 9 → In (.grid i j (3 * t)) ∨
      In (.grid i j (3 * t + 1)) ∨ In (.grid i j (3 * t + 2)) := by
    intro i j t hi hj ht
    rcases dom (.grid i j (3 * t + 1)) ⟨hi, hj, by omega⟩ with h | ⟨q, hq, h⟩
    · exact Or.inr (Or.inl h)
    · rcases center_nbrs ht hq with rfl | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  have hit : ∀ b < budget s, ∃ a ∈ S, f a = b := by
    intro b hb
    rcases Nat.lt_or_ge b (9 * (s.n * s.m)) with hb' | hb'
    · have hc : b / 9 < s.n * s.m := by omega
      have hn : 0 < s.n := Nat.pos_of_ne_zero (by rintro h; simp [h] at hc)
      have hi : b / 9 % s.n < s.n := Nat.mod_lt _ hn
      have hj : b / 9 / s.n < s.m := Nat.div_lt_of_lt_mul hc
      have hcij : b / 9 / s.n * s.n + b / 9 % s.n = b / 9 := Nat.div_add_mod' _ _
      rcases triple _ _ (b % 9) hi hj (Nat.mod_lt _ (by decide)) with
        ⟨a, ha, hpa⟩ | ⟨a, ha, hpa⟩ | ⟨a, ha, hpa⟩ <;>
        exact ⟨a, ha, by simp only [f, hpa, blk, hcij]; omega⟩
    · have hb9 : b = 9 * (s.n * s.m) := by unfold budget at hb; omega
      rcases dom (.extra 1) (show 1 < 3 by decide) with ⟨a, ha, hpa⟩ | ⟨q, hq, a, ha, hpa⟩
      · exact ⟨a, ha, by simp [f, hpa, blk, hb9]⟩
      · refine ⟨a, ha, ?_⟩
        simp only [nbrs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simp [f, hpa, blk, hb9]
  have himg : Finset.range (budget s) ⊆ S.image f := by
    intro b hb
    obtain ⟨a, ha, hfa⟩ := hit b (Finset.mem_range.mp hb)
    exact Finset.mem_image.mpr ⟨a, ha, hfa⟩
  have h1 := Finset.card_le_card himg
  have h2 := Finset.card_image_le (s := S) (f := f)
  rw [Finset.card_range] at h1
  have hinj : Set.InjOn f S := Finset.card_image_iff.mp (by omega)
  have heq : S.image f = Finset.range (budget s) :=
    (Finset.eq_of_subset_of_card_le himg (by rw [Finset.card_range]; omega)).symm
  have uniq : ∀ p q, In p → In q → blk s p = blk s q → p = q := by
    rintro p q ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ h
    rw [hinj ha hb h]
  have noRoot : ∀ j, ¬ In (.root j) := by
    rintro j ⟨a, ha, hpa⟩
    have := Finset.mem_range.mp (heq ▸ Finset.mem_image_of_mem f ha)
    simp only [f, hpa, blk, budget] at this
    omega
  let pk : ℕ → ℕ → ℕ → ℕ := fun i j t =>
    if In (.grid i j (3 * t)) then 0 else if In (.grid i j (3 * t + 1)) then 1 else 2
  have pk_lt : ∀ i j t, pk i j t < 3 := by
    intro i j t
    simp only [pk]
    split_ifs <;> omega
  refine ⟨⟨In, pk, dom, noRoot, ?_, pk_lt⟩⟩
  intro i j r hi hj hr
  have ht : r / 3 < 9 := by omega
  have u : ∀ k k', k < 3 → k' < 3 → In (.grid i j (3 * (r / 3) + k)) →
      In (.grid i j (3 * (r / 3) + k')) → k = k' := by
    intro k k' hk hk' h h'
    have := uniq _ _ h h' (by simp only [blk]; omega)
    simp only [Pt.grid.injEq] at this
    omega
  have hr3 : r = 3 * (r / 3) + r % 3 := (Nat.div_add_mod r 3).symm
  have e0 := u 0
  have e1 := u 1
  have e2 := u 2
  simp only [Nat.add_zero] at e0 e1 e2
  rcases triple i j (r / 3) hi hj ht with h | h | h <;> simp only [pk]
  · rw [ite_eq_left h]
    constructor
    · intro hr'
      rw [hr3] at hr'
      exact (u 0 (r % 3) (by decide) (Nat.mod_lt _ (by decide)) (by simpa using h) hr')
    · intro hk
      rw [hr3, ← hk]
      simpa using h
  · rw [ite_eq_right (fun h' => absurd (e0 1 (by decide) (by decide) h' h) (by decide)),
      ite_eq_left h]
    constructor
    · intro hr'
      rw [hr3] at hr'
      exact u 1 (r % 3) (by decide) (Nat.mod_lt _ (by decide)) h hr'
    · intro hk
      rw [hr3, ← hk]
      exact h
  · rw [ite_eq_right (fun h' => absurd (e0 2 (by decide) (by decide) h' h) (by decide)),
      ite_eq_right (fun h' => absurd (e1 2 (by decide) (by decide) h' h) (by decide))]
    constructor
    · intro hr'
      rw [hr3] at hr'
      exact u 2 (r % 3) (by decide) (Nat.mod_lt _ (by decide)) h hr'
    · intro hk
      rw [hr3, ← hk]
      exact h

private theorem sat_of_feasible {s : Shape} (hn : 0 < s.n)
    (h : IndependentDominatingSet.IndependentDominatingSetFeasible (inst s)) :
    ∃ ph : ℕ → ℕ, ∀ j < s.m, ∃ i < s.n,
      (s.pos i j = true ∧ ph i = 0) ∨ (s.neg i j = true ∧ ph i = 2) := by
  obtain ⟨S, hcard, hdom, -⟩ := h
  obtain ⟨σ⟩ := exists_sol hcard hdom
  exact ⟨fun i => σ.pk i 0 0, fun j hj => σ.witness hn hj⟩

/-! ### From a satisfying assignment to a small independent dominating set -/

/-- Positions of the picks on all paths of three vertices: `T i j t` for offsets `3 t` to
`3 t + 2` of a cell, one phase per variable cycle, and four states for a cell of a clause path:
before the satisfied literal, at a positive or a negative one, and after it. -/
private structure Plan (s : Shape) where
  T : ℕ → ℕ → ℕ → ℕ
  var : ∀ i j t, i < s.n → j < s.m → t < 3 → T i j t = T i 0 0
  phase : ∀ i, i < s.n → T i 0 0 = 0 ∨ T i 0 0 = 2
  root : ∀ j, j < s.m → T 0 j 3 = 0
  cell : ∀ i j, i < s.n → j < s.m →
    (T i j 3 = 0 ∧ T i j 4 = 0 ∧ T i j 5 = 0 ∧ T i j 6 = 0 ∧ T i j 7 = 1 ∧ T i j 8 = 1 ∧
        i + 1 < s.n ∧ T (i + 1) j 3 = 0) ∨
      (T i j 3 = 0 ∧ T i j 4 = 0 ∧ T i j 5 = 1 ∧ T i j 6 = 1 ∧ T i j 7 = 0 ∧ T i j 8 = 1 ∧
        s.pos i j = true ∧ T i 0 0 = 0) ∨
      (T i j 3 = 0 ∧ T i j 4 = 0 ∧ T i j 5 = 0 ∧ T i j 6 = 1 ∧ T i j 7 = 1 ∧ T i j 8 = 0 ∧
        s.neg i j = true ∧ T i 0 0 = 2) ∨
      (T i j 3 = 1 ∧ T i j 4 = 1 ∧ T i j 5 = 1 ∧ T i j 6 = 1 ∧ T i j 7 = 1 ∧ T i j 8 = 1)

private def Plan.Mem {s : Shape} (π : Plan s) : Pt → Prop
  | .grid i j r => r % 3 = π.T i j (r / 3)
  | .root _ => False
  | .extra r => r = 1

section Plan

variable {s : Shape} (π : Plan s)

private theorem Plan.dom_grid {i j r : ℕ} (hi : i < s.n) (hj : j < s.m) (hr : r < 27) :
    π.Mem (.grid i j r) ∨ ∃ q ∈ nbrs s (.grid i j r), Ok s q ∧ π.Mem q := by
  have hv := fun t (ht : t < 3) => π.var i j t hi hj ht
  have hp := π.phase i hi
  have hc := π.cell i j hi hj
  have hn := nextRow_lt hj
  have hpr : prevRow s j < s.m := by unfold prevRow; split_ifs <;> omega
  have hvn := π.var i (nextRow s j) 0 hi hn (by decide)
  have hvp := π.var i (prevRow s j) 2 hi hpr (by decide)
  have h0 := hv 0 (by decide)
  have h1 := hv 1 (by decide)
  have h2 := hv 2 (by decide)
  cases hP : s.pos i j <;> cases hQ : s.neg i j <;>
    simp only [hP, hQ, Bool.false_eq_true, false_and, and_false, false_or] at hc <;>
    interval_cases r <;> simp [nbrs, hP, hQ, Plan.Mem, Ok, hi, hj, hn, hpr] <;> omega

private theorem Plan.ind_grid {i j r : ℕ} (hi : i < s.n) (hj : j < s.m) (hr : r < 27)
    {q : Pt} (hq : q ∈ nbrs s (.grid i j r)) (h1 : π.Mem (.grid i j r)) (h2 : π.Mem q) :
    False := by
  have hv := fun t (ht : t < 3) => π.var i j t hi hj ht
  have hc := π.cell i j hi hj
  have hc6 : ∀ i', i' < s.n → π.T i' j 6 ≤ 1 := by
    intro i' hi'
    rcases π.cell i' j hi' hj with h | h | h | h <;> omega
  have hn := nextRow_lt hj
  have hpr : prevRow s j < s.m := by unfold prevRow; split_ifs <;> omega
  have hvn := π.var i (nextRow s j) 0 hi hn (by decide)
  have hvp := π.var i (prevRow s j) 2 hi hpr (by decide)
  have h0 := hv 0 (by decide)
  have h1' := hv 1 (by decide)
  have h2' := hv 2 (by decide)
  have hp := π.phase i hi
  have hc6' : 0 < i → π.T (i - 1) j 6 ≤ 1 := fun h => hc6 (i - 1) (by omega)
  cases hP : s.pos i j <;> cases hQ : s.neg i j <;>
    simp only [hP, hQ, Bool.false_eq_true, false_and, and_false, false_or] at hc <;>
    interval_cases r <;> simp only [nbrs, hP, hQ, Bool.false_eq_true, ↓reduceIte] at hq <;>
    (try split_ifs at hq) <;>
    simp only [List.cons_append, List.nil_append, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hq <;>
    (repeat' rcases hq with rfl | hq) <;> simp [Plan.Mem] at h1 h2 <;> omega

private theorem Plan.blk_inj {p q : Pt} (hp : Ok s p) (hq : Ok s q) (h1 : π.Mem p)
    (h2 : π.Mem q) (h : blk s p = blk s q) : p = q := by
  cases p with
  | grid i j r =>
    obtain ⟨hi, hj, hr⟩ := hp
    cases q with
    | grid i' j' r' =>
      obtain ⟨hi', hj', hr'⟩ := hq
      simp only [blk] at h
      have hc : j * s.n + i = j' * s.n + i' := by omega
      have hii : i = i' := by
        have := congrArg (· % s.n) hc
        simp only [Nat.add_comm (j * s.n), Nat.add_comm (j' * s.n), Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at this
        exact this
      subst hii
      have hjj : j = j' := by
        have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < s.n) (by omega : j * s.n = j' * s.n)
        exact this
      subst hjj
      simp only [Plan.Mem] at h1 h2
      have : r / 3 = r' / 3 := by omega
      rw [this] at h1
      congr 1
      omega
    | root j' => simp [Plan.Mem] at h2
    | extra a =>
      simp only [blk] at h
      have := cell_lt hi hj
      omega
  | root j => simp [Plan.Mem] at h1
  | extra a =>
    cases q with
    | grid i' j' r' =>
      obtain ⟨hi', hj', hr'⟩ := hq
      simp only [blk] at h
      have := cell_lt hi' hj'
      omega
    | root j' => simp [Plan.Mem] at h2
    | extra b => simp only [Plan.Mem] at h1 h2; rw [h1, h2]

private theorem Plan.blk_lt {p : Pt} (hp : Ok s p) (h : π.Mem p) : blk s p < budget s := by
  cases p with
  | grid i j r =>
    obtain ⟨hi, hj, hr⟩ := hp
    have := cell_lt hi hj
    simp only [blk, budget]
    omega
  | root j => simp [Plan.Mem] at h
  | extra a => simp [blk, budget]

include π in
/-- A plan gives an independent dominating set of the budget's size. -/
private theorem Plan.feasible (hn : 0 < s.n ∨ s.m = 0) :
    IndependentDominatingSet.IndependentDominatingSetFeasible (inst s) := by
  classical
  change ∃ S : Finset (Fin (size s)), S.card ≤ budget s ∧
    (∀ v : Fin (size s), v ∈ S ∨ ∃ u ∈ S, (graph s).Adj u v) ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ (graph s).Adj u v
  let S : Finset (Fin (size s)) := Finset.univ.filter fun a => π.Mem (pt s a)
  have hmem (a : Fin (size s)) : a ∈ S ↔ π.Mem (pt s a) := by simp [S]
  refine ⟨S, ?_, ?_, ?_⟩
  · have hinj : Set.InjOn (fun a : Fin (size s) => blk s (pt s a)) (S : Set (Fin (size s))) := by
      intro a ha b hb h
      exact Fin.ext (pt_inj a.isLt b.isLt (π.blk_inj (ok_num_pt a.isLt).1 (ok_num_pt b.isLt).1
        ((hmem a).mp ha) ((hmem b).mp hb) h))
    rw [← Finset.card_image_of_injOn hinj]
    calc (S.image fun a : Fin (size s) => blk s (pt s a)).card ≤
          (Finset.range (budget s)).card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_range.mpr (π.blk_lt (ok_num_pt a.isLt).1 ((hmem a).mp ha))
      _ = budget s := Finset.card_range _
  · intro v
    obtain ⟨hv, -⟩ := ok_num_pt v.isLt
    have key : π.Mem (pt s v) ∨ ∃ q ∈ nbrs s (pt s v), Ok s q ∧ π.Mem q := by
      generalize pt s v = p at hv
      cases p with
      | grid i j r => exact π.dom_grid hv.1 hv.2.1 hv.2.2
      | root j =>
        have hj : j < s.m := hv
        refine Or.inr ⟨.grid 0 j 9, by simp [nbrs], ⟨by omega, hj, by decide⟩, ?_⟩
        change 0 = π.T 0 j 3
        rw [π.root j hj]
      | extra r =>
        have hr : r < 3 := hv
        by_cases h1 : r = 1
        · exact Or.inl h1
        · refine Or.inr ⟨.extra 1, by simp [nbrs, h1], show 1 < 3 by decide, rfl⟩
    rcases key with h | ⟨q, hq, hq', h⟩
    · exact Or.inl ((hmem v).mpr h)
    · refine Or.inr ⟨⟨num s q, num_lt hq'⟩, (hmem _).mpr (by rwa [pt_num hq']), ?_⟩
      rw [adj_iff, pt_num hq']
      exact (link_iff hv hq').mpr hq
  · intro u hu v hv hne hadj
    have h := mem_nbrs_of_adj hadj
    have hu' := (hmem u).mp hu
    have hv' := (hmem v).mp hv
    obtain ⟨hok, -⟩ := ok_num_pt v.isLt
    generalize pt s v = p at hok h hv'
    cases p with
    | grid i j r => exact π.ind_grid hok.1 hok.2.1 hok.2.2 h hv' hu'
    | root j => simp [Plan.Mem] at hv'
    | extra r =>
      simp only [Plan.Mem] at hv'
      subst hv'
      simp only [nbrs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> rw [h] at hu' <;> simp [Plan.Mem] at hu'

end Plan

/-- A plan from a phase per variable that satisfies every clause. -/
private theorem exists_plan {s : Shape}
    (hex : ∀ i j, i < s.n → j < s.m → s.pos i j = true → s.neg i j = false)
    (ph : ℕ → ℕ) (hph : ∀ i, ph i = 0 ∨ ph i = 2)
    (hsat : ∀ j < s.m, ∃ i < s.n,
      (s.pos i j = true ∧ ph i = 0) ∨ (s.neg i j = true ∧ ph i = 2)) :
    Nonempty (Plan s) := by
  classical
  let star : ℕ → ℕ := fun j => if h : j < s.m then Classical.choose (hsat j h) else 0
  have hstar (j : ℕ) (hj : j < s.m) : star j < s.n ∧ ((s.pos (star j) j = true ∧
      ph (star j) = 0) ∨ (s.neg (star j) j = true ∧ ph (star j) = 2)) := by
    simp only [star, hj, ↓reduceDIte]
    exact Classical.choose_spec (hsat j hj)
  let T : ℕ → ℕ → ℕ → ℕ := fun i j t =>
    if t < 3 then ph i
    else if t < 7 then
      (if i < star j then 0
        else if i = star j then
          (if s.pos i j = true then (if t ≤ 4 then 0 else 1) else (if t ≤ 5 then 0 else 1))
        else 1)
    else if t = 7 then (if i = star j ∧ s.pos i j = true then 0 else 1)
    else (if i = star j ∧ s.pos i j = false then 0 else 1)
  refine ⟨⟨T, ?_, ?_, ?_, ?_⟩⟩
  · intro i j t _ _ ht
    simp [T, ht]
  · intro i _
    simpa [T] using hph i
  · intro j hj
    simp only [T]
    split_ifs <;> omega
  · intro i j hi hj
    obtain ⟨hs, hsp⟩ := hstar j hj
    rcases Nat.lt_trichotomy i (star j) with h | h | h
    · left
      have h' : ¬ i = star j := by omega
      simp only [T, h, h', ↓reduceIte, false_and]
      refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by omega, ?_⟩
      split_ifs <;> omega
    · have h' : star j = i := h.symm
      rw [h'] at hsp
      cases hp : s.pos i j
      · have hq : s.neg i j = true ∧ ph i = 2 := by simpa [hp] using hsp
        right; right; left
        simp [T, hp, hq.1, hq.2, h']
      · have hq : ph i = 0 := by
          rcases hsp with h | h
          · exact h.2
          · have := hex i j hi hj hp
            simp [this] at h
        right; left
        simp [T, hp, hq, h']
    · right; right; right
      have h1 : ¬ i < star j := by omega
      have h2 : ¬ i = star j := by omega
      simp [T, h1, h2]

/-! ### Reading the padded formula -/

open Cslib.Complexity.PolynomialEncoding.StreamScan in
-- The number of leading `true` bits, in unary.
private def nScan : List Bool → List Bool :=
  scan (fun (q : Bool) b => if q then (true, []) else if b then (false, [false]) else (true, []))
    (fun _ => []) false

open Cslib.Complexity.PolynomialEncoding.StreamScan in
-- The number of `true` bits after the first `false` and before the second, in unary.
private def mScan : List Bool → List Bool :=
  scan (fun (q : Fin 3) b => if q = 1 ∧ b then (1, [false])
    else if b then (q, []) else (if q = 0 then 1 else 2, [])) (fun _ => []) 0

open Cslib.Complexity.PolynomialEncoding.StreamScan in
-- Every bit after the second `false`, repeated `27` times if it is in an even (`p`) or odd
-- (`!p`) position among those bits: the flag of each cell, at each of its vertex numbers.
private def flagStep (p : Bool) (q : Fin 3 × Bool) (b : Bool) : (Fin 3 × Bool) × List Bool :=
  if q.1 = 2 then ((2, !q.2), if q.2 = p then List.replicate 27 b else [])
  else if b then (q, []) else ((if q.1 = 0 then 1 else 2, true), [])

open Cslib.Complexity.PolynomialEncoding.StreamScan in
private def flagScan (p : Bool) : List Bool → List Bool := scan (flagStep p) (fun _ => []) (0, true)

/-- The construction read from `1^n 0 1^m 0` followed by two flag bits per cell, row by row. -/
private def shapeOf (x : List Bool) : Shape where
  n := (nScan x).length
  m := (mScan x).length
  pos i j := (flagScan true x).getD (27 * (j * (nScan x).length + i)) false
  neg i j := (flagScan false x).getD (27 * (j * (nScan x).length + i)) false

open Cslib.Complexity.PolynomialEncoding.StreamScan

private theorem flag_tail (p q : Bool) (l : List Bool) (u : ℕ) :
    (scan (flagStep p) (fun _ => []) (2, q) l).getD u false =
      l.getD (2 * (u / 27) + if q = p then 0 else 1) false := by
  induction l generalizing q u with
  | nil => simp [scan]
  | cons b l ih =>
    change ((flagStep p (2, q) b).2 ++ scan (flagStep p) _ (flagStep p (2, q) b).1 l).getD u
      false = _
    by_cases hq : q = p
    · subst hq
      rw [show flagStep q (2, q) b = ((2, !q), List.replicate 27 b) by simp [flagStep]]
      simp only [↓reduceIte, Nat.add_zero]
      rcases Nat.lt_or_ge u 27 with hu | hu
      · rw [List.getD_append _ _ _ _ (by simpa using hu), Nat.div_eq_of_lt hu]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hu, ↓reduceIte,
          Nat.mul_zero, List.getElem?_cons_zero, Option.getD_some]
      · rw [List.getD_append_right _ _ _ _ (by simpa using hu), ih]
        simp only [List.length_replicate, Bool.not_eq_self, ↓reduceIte]
        rw [show 2 * (u / 27) = 2 * ((u - 27) / 27) + 1 + 1 by omega]
        simp [List.getD_eq_getElem?_getD]
    · rw [show flagStep p (2, q) b = ((2, !q), []) by simp [flagStep, hq]]
      simp only [hq, ↓reduceIte, List.nil_append, ih]
      have : (!q) = p := by cases q <;> cases p <;> simp_all
      simp only [this, ↓reduceIte, Nat.add_zero]
      simp [List.getD_eq_getElem?_getD]

private theorem nScan_eq (n : ℕ) (r : List Bool) :
    nScan (List.replicate n true ++ false :: r) = List.replicate n false := by
  have tail (l : List Bool) : scan (fun (q : Bool) b => if q then (true, []) else if b then
      (false, [false]) else (true, [])) (fun _ => []) true l = [] := by
    induction l with
    | nil => rfl
    | cons b l ih => simpa [scan] using ih
  induction n with
  | zero => simp [nScan, scan, tail]
  | succ n ih => simpa [nScan, scan, List.replicate_succ] using ih

private theorem mScan_eq (n k : ℕ) (r : List Bool) :
    mScan (List.replicate n true ++ false :: (List.replicate k true ++ false :: r)) =
      List.replicate k false := by
  let step := fun (q : Fin 3) (b : Bool) => if q = 1 ∧ b then ((1 : Fin 3), [false])
    else if b then (q, []) else ((if q = 0 then 1 else 2 : Fin 3), ([] : List Bool))
  have tail (l : List Bool) : scan step (fun _ => []) 2 l = [] := by
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simpa [scan, step] using ih
  have mid : ∀ k, scan step (fun _ => []) 1 (List.replicate k true ++ false :: r) =
      List.replicate k false := by
    intro k
    induction k with
    | zero => simpa [scan, step] using tail r
    | succ k ih => simpa [scan, step, List.replicate_succ] using ih
  change scan step (fun _ => []) 0 _ = _
  induction n with
  | zero => simpa [scan, step] using mid k
  | succ n ih => simpa [scan, step, List.replicate_succ] using ih

private theorem flagScan_eq (p : Bool) (n k : ℕ) (r : List Bool) (u : ℕ) :
    (flagScan p (List.replicate n true ++ false :: (List.replicate k true ++ false :: r))).getD
      u false = r.getD (2 * (u / 27) + if p then 0 else 1) false := by
  have mid : ∀ k, scan (flagStep p) (fun _ => []) (1, true) (List.replicate k true ++ false :: r) =
      scan (flagStep p) (fun _ => []) (2, true) r := by
    intro k
    induction k with
    | zero => simp [scan, flagStep]
    | succ k ih => simpa [scan, flagStep, List.replicate_succ] using ih
  have h : flagScan p (List.replicate n true ++ false :: (List.replicate k true ++ false :: r)) =
      scan (flagStep p) (fun _ => []) (2, true) r := by
    unfold flagScan
    induction n with
    | zero => simpa [scan, flagStep] using mid k
    | succ n ih => simpa [scan, flagStep, List.replicate_succ] using ih
  rw [h, flag_tail]
  cases p <;> rfl

private theorem getD_flatMap_replicate (L : List Bool) (u : ℕ) :
    (L.flatMap fun b => List.replicate 27 b).getD u false = L.getD (u / 27) false := by
  induction L generalizing u with
  | nil => simp
  | cons b L ih =>
    rw [List.flatMap_cons]
    rcases Nat.lt_or_ge u 27 with hu | hu
    · rw [List.getD_append _ _ _ _ (by simpa using hu), Nat.div_eq_of_lt hu]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hu, ↓reduceIte,
        List.getElem?_cons_zero, Option.getD_some]
    · rw [List.getD_append_right _ _ _ _ (by simpa using hu), ih, List.length_replicate,
        show u / 27 = (u - 27) / 27 + 1 by omega]
      simp [List.getD_eq_getElem?_getD]

/-- The flags come in blocks of `27` equal bits. -/
private theorem flagScan_block (p : Bool) (x : List Bool) (u : ℕ) :
    (flagScan p x).getD u false = (flagScan p x).getD (27 * (u / 27)) false := by
  have key : ∀ q l, ∃ L : List Bool, scan (flagStep p) (fun _ => []) q l =
      L.flatMap fun b => List.replicate 27 b := by
    intro q l
    induction l generalizing q with
    | nil => exact ⟨[], rfl⟩
    | cons b l ih =>
      change ∃ L, (flagStep p q b).2 ++ scan (flagStep p) _ (flagStep p q b).1 l = _
      by_cases h1 : q.1 = 2
      · obtain ⟨L, hL⟩ := ih (2, !q.2)
        by_cases h2 : q.2 = p
        · rw [show flagStep p q b = ((2, !q.2), List.replicate 27 b) by simp [flagStep, h1, h2]]
          exact ⟨b :: L, by rw [hL]; rfl⟩
        · rw [show flagStep p q b = ((2, !q.2), []) by simp [flagStep, h1, h2]]
          exact ⟨L, hL⟩
      · by_cases hb : b = true
        · rw [show flagStep p q b = (q, []) by simp [flagStep, h1, hb]]
          exact ih q
        · rw [show flagStep p q b = ((if q.1 = 0 then 1 else 2, true), []) by
            simp [flagStep, h1, hb]]
          exact ih _
  obtain ⟨L, hL⟩ := key (0, true) x
  unfold flagScan
  rw [hL, getD_flatMap_replicate, getD_flatMap_replicate]
  congr 1
  omega

private def flagAt (p : Bool) (x : List Bool) (u : ℕ) : Bool := (flagScan p x).getD u false

/-- The edges of the construction, as arithmetic on vertex numbers, with flags `P` and `Q` given
at each vertex number of a cell. -/
private def arcNum (n m : ℕ) (P Q : ℕ → Bool) (u v : ℕ) : Bool :=
  (decide (u < 27 * (n * m)) && decide (v < 27 * (n * m)) &&
    ((decide (u / 27 = v / 27) && inCell (P u) (Q u) (u % 27) (v % 27)) ||
      (decide (u / 27 / n = v / 27 / n) && decide (v / 27 % n = u / 27 % n + 1) &&
        decide (u % 27 = 20) && decide (v % 27 = 9)) ||
      (decide (u / 27 % n = v / 27 % n) && decide (u % 27 = 8) && decide (v % 27 = 0) &&
        ((decide (u / 27 / n + 1 = m) && decide (v / 27 / n = 0)) ||
          (!decide (u / 27 / n + 1 = m) && decide (v / 27 / n = u / 27 / n + 1)))))) ||
  (decide (27 * (n * m) ≤ u) && decide (u < 27 * (n * m) + m) && decide (v < 27 * (n * m)) &&
    decide (v / 27 % n = 0) && decide (v / 27 / n = u - 27 * (n * m)) && decide (v % 27 = 9)) ||
  (decide (27 * (n * m) + m ≤ u) && decide (27 * (n * m) + m ≤ v) && decide (v = u + 1))

private theorem arc_pt (x : List Bool) (u v : ℕ) :
    arc (shapeOf x) (pt (shapeOf x) u) (pt (shapeOf x) v) =
      arcNum (nScan x).length (mScan x).length (flagAt true x) (flagAt false x) u v := by
  have hb (a b : ℕ) := Bool.beq_eq_decide_eq a b
  generalize hn : (nScan x).length = n
  generalize hm : (mScan x).length = m
  have hG : gridSize (shapeOf x) = 27 * (n * m) := by simp [gridSize, shapeOf, hn, hm]
  have hM : (shapeOf x).m = m := by simp [shapeOf, hm]
  have hN : (shapeOf x).n = n := by simp [shapeOf, hn]
  unfold arcNum
  by_cases hu : u < 27 * (n * m)
  · have hpu : pt (shapeOf x) u = .grid (u / 27 % n) (u / 27 / n) (u % 27) := by
      simp only [pt, hG, hN, ite_eq_left hu]
    have h1 : ¬ 27 * (n * m) ≤ u := by omega
    have h2 : ¬ 27 * (n * m) + m ≤ u := by omega
    simp only [hu, h1, h2, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.or_false, hpu]
    by_cases hv : v < 27 * (n * m)
    · have hpv : pt (shapeOf x) v = .grid (v / 27 % n) (v / 27 / n) (v % 27) := by
        simp only [pt, hG, hN, ite_eq_left hv]
      have hflag (p : Bool) : (flagScan p x).getD (27 * (u / 27 / n * n + u / 27 % n)) false =
          flagAt p x u := by
        rw [Nat.div_add_mod', flagAt, flagScan_block p x u]
      have key : ((u / 27 % n == v / 27 % n) && (u / 27 / n == v / 27 / n)) =
          decide (u / 27 = v / 27) := by
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        constructor
        · rintro ⟨h1, h2⟩
          rw [← Nat.div_add_mod' (u / 27) n, ← Nat.div_add_mod' (v / 27) n, h1, h2]
        · intro h
          rw [h]
          exact ⟨rfl, rfl⟩
      rw [hpv]
      simp only [arc, key, hv, decide_true, Bool.true_and]
      have hpos : (shapeOf x).pos (u / 27 % n) (u / 27 / n) = flagAt true x u := by
        simp only [shapeOf, hn]; exact hflag true
      have hneg : (shapeOf x).neg (u / 27 % n) (u / 27 / n) = flagAt false x u := by
        simp only [shapeOf, hn]; exact hflag false
      rw [hpos, hneg]
      simp only [nextRow, hM, hb]
      by_cases hj : u / 27 / n + 1 = m <;>
        simp only [hj, ↓reduceIte, decide_true, decide_false, Bool.true_and, Bool.not_true,
          Bool.false_and, Bool.or_false, Bool.not_false, Bool.false_or]
    · have hv' : ¬ v < 27 * (n * m) := hv
      simp only [hv', decide_false, Bool.false_and]
      simp only [pt, hG, hN, hM, ite_eq_right hv']
      split_ifs <;> simp [arc]
  · have hu' : 27 * (n * m) ≤ u := by omega
    simp only [hu, hu', decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.false_or]
    by_cases hu2 : u < 27 * (n * m) + m
    · have hpu : pt (shapeOf x) u = .root (u - 27 * (n * m)) := by
        simp only [pt, hG, hN, hM, ite_eq_right hu, ite_eq_left hu2]
      have h3 : ¬ 27 * (n * m) + m ≤ u := by omega
      simp only [hpu, hu2, h3, decide_true, decide_false, Bool.true_and, Bool.false_and,
        Bool.or_false]
      by_cases hv : v < 27 * (n * m)
      · have hpv : pt (shapeOf x) v = .grid (v / 27 % n) (v / 27 / n) (v % 27) := by
          simp only [pt, hG, hN, ite_eq_left hv]
        simp only [hpv, arc, hv, decide_true, Bool.true_and, hb, Bool.and_assoc]
      · simp only [hv, decide_false, Bool.false_and]
        simp only [pt, hG, hN, hM, ite_eq_right hv]
        split_ifs <;> simp [arc]
    · have hpu : pt (shapeOf x) u = .extra (u - 27 * (n * m) - m) := by
        simp only [pt, hG, hN, hM, ite_eq_right hu, ite_eq_right hu2]
      have h3 : 27 * (n * m) + m ≤ u := by omega
      simp only [hpu, hu2, h3, decide_true, decide_false, Bool.true_and, Bool.false_and,
        Bool.false_or]
      by_cases hv : v < 27 * (n * m) + m
      · have h4 : ¬ 27 * (n * m) + m ≤ v := by omega
        simp only [h4, decide_false, Bool.false_and]
        simp only [pt, hG, hN, hM]
        split_ifs <;> simp [arc]
      · have h4 : 27 * (n * m) + m ≤ v := by omega
        have hpv : pt (shapeOf x) v = .extra (v - 27 * (n * m) - m) := by
          simp only [pt, hG, hN, hM, ite_eq_right (show ¬ v < 27 * (n * m) by omega),
            ite_eq_right hv]
        simp only [hpv, h4, arc, hb, decide_true, Bool.true_and]
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq]
        omega

/-! ### Polynomial time -/

section PolyTime

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyDecode)
open Cslib.Complexity Cslib.Complexity.PolyTimeKit Cslib.Complexity.PolynomialEncoding

private theorem polyModNat {f g : List Bool → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => f s % g s) := (polyProd hf hg).comp BinaryNatArith.isPolyTime_natMod

private theorem polyInCell {p q : List Bool → Bool} {f g : List Bool → ℕ} (hp : IsPolyTime p)
    (hq : IsPolyTime q) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => inCell (p s) (q s) (f s) (g s)) := by
  simp only [inCell, bne_eq, Bool.beq_eq_decide_eq]
  apply_rules (maxDepth := 200) [polyAnd, polyOr, polyNot, polyEqNat, polyAddNat, isPolyTime_const]

private theorem polyUnary {u : List Bool → ℕ} (hu : PolyCount u) : IsPolyTime u :=
  polyDecode hu.binary

private theorem polyFlag (p : Bool) {X : List Bool → List Bool} (hX : IsPolyTime X)
    {u : List Bool → ℕ} (hu : IsPolyTime u) : IsPolyTime (fun s => flagAt p (X s) (u s)) :=
  polyListGetD (hX.comp (polyScan (flagStep p) (fun _ => []) (0, true))) hu (isPolyTime_const false)

private theorem polyArcNum {X : List Bool → List Bool} (hX : IsPolyTime X)
    {u v : List Bool → ℕ} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime (fun s => arcNum (nScan (X s)).length (mScan (X s)).length (flagAt true (X s))
      (flagAt false (X s)) (u s) (v s)) := by
  have hn : IsPolyTime fun s => (nScan (X s)).length := polyListLength (hX.comp (polyScan _ _ _))
  have hm : IsPolyTime fun s => (mScan (X s)).length := polyListLength (hX.comp (polyScan _ _ _))
  have hP := polyFlag true hX hu
  have hQ := polyFlag false hX hu
  unfold arcNum
  apply_rules (maxDepth := 400) [polyAnd, polyOr, polyNot, polyEqNat, polyLtNat, polyLeNat,
    polyAddNat, polySubNat, polyMulNat, polyDivNat, polyModNat, isPolyTime_const, polyInCell]

end PolyTime

private theorem edge_eq (x : List Bool) (u v : ℕ) :
    edge (shapeOf x) u v = (decide (u < v) && decide (v < size (shapeOf x)) &&
      (arcNum (nScan x).length (mScan x).length (flagAt true x) (flagAt false x) u v ||
        arcNum (nScan x).length (mScan x).length (flagAt true x) (flagAt false x) v u)) := by
  simp only [edge, link, arc_pt]

section Encode

open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

private theorem encode_list {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = l.flatMap fun a => delimit (bitEncode a) := congrArg List.flatten List.map_map

private theorem flatMap_filter {α β : Type} (l : List α) (p : α → Bool) (g : α → List β) :
    (l.filter p).flatMap g = l.flatMap fun a => if p a then g a else [] := by
  induction l <;> grind

private theorem encode_edges (s : Shape) : bitEncode (edges s) =
    (List.range (size s)).flatMap fun u => (List.range (size s)).flatMap fun v =>
      if edge s u v then delimit (delimit (Computability.encodeNat u) ++
        Computability.encodeNat v) else [] := by
  rw [edges, encode_list, flatMap_filter]
  change ((List.range (size s)).flatMap fun a => (List.range (size s)).map (Prod.mk a)).flatMap _ =
    _
  rw [List.flatMap_assoc]
  simp only [List.flatMap_map]
  rfl

private theorem poly_nScan : IsPolyTime nScan := by unfold nScan; exact StreamScan.polyScan _ _ _

private theorem poly_mScan : IsPolyTime mScan := by unfold mScan; exact StreamScan.polyScan _ _ _

private theorem countSize {X : List Bool → List Bool} (hX : IsPolyTime X) :
    PolyCount (fun s => size (shapeOf (X s))) := by
  have hn := PolyCount.length (hX.comp poly_nScan)
  have hm := PolyCount.length (hX.comp poly_mScan)
  have h := (((PolyCount.const 27).mul (hn.mul hm)).add hm).add (PolyCount.const 3)
  simpa [size, gridSize, shapeOf, Function.comp_def, Nat.add_assoc] using h

private theorem target_poly : IsPolyTime (fun x => bitEncode (inst (shapeOf x))) := by
  have hid : IsPolyTime (fun x : List Bool => x) := isPolyTime_id
  have he : IsPolyTime (fun x => bitEncode (edges (shapeOf x))) := by
    simp only [encode_edges]
    apply polyFlatMapRange (countSize hid)
    apply polyFlatMapRange (countSize polyAfterFrame)
    have hX : IsPolyTime fun s => afterFrame (afterFrame s) := polyAfterFrame.comp polyAfterFrame
    have hu : PolyCount fun s => (firstFrame (afterFrame s)).length :=
      PolyCount.length (polyAfterFrame.comp polyFirstFrame)
    have hv : PolyCount fun s => (firstFrame s).length := PolyCount.length polyFirstFrame
    refine polyIte ?_ ((polyPack hu.binary hv.binary).comp polyDelimit) (polyConst [])
    simp only [edge_eq]
    have hu' := polyUnary hu
    have hv' := polyUnary hv
    exact polyAnd (polyAnd (polyLtNat hu' hv') (polyLtNat hv' (polyUnary (countSize hX))))
      (polyOr (polyArcNum hX hu' hv') (polyArcNum hX hv' hu'))
  have hK : PolyCount fun x => budget (shapeOf x) := by
    have h := ((PolyCount.const 9).mul ((PolyCount.length poly_nScan).mul
      (PolyCount.length poly_mScan))).add (PolyCount.const 1)
    simpa [budget, shapeOf] using h
  exact polyPack (countSize hid).binary (polyPack he hK.binary)

end Encode

/-! ### The reduction -/

open Cslib.Complexity.DenseSAT DominatingSetPartialGrid.PadDense
  DominatingSetPartialGrid.Construction in
/-- The construction read from the padded formula has a small independent dominating set exactly
when the formula is satisfiable. -/
private theorem feasible_iff (w : List Bool) :
    IndependentDominatingSet.IndependentDominatingSetFeasible (inst (shapeOf (padDense w))) ↔
      SAT w := by
  by_cases hφ : (decodeCNF w).isEmpty = true
  · have hpad : padDense w = [] := by simp [padDense, hφ]
    have hnil : decodeCNF w = [] := List.isEmpty_iff.mp hφ
    rw [hpad]
    constructor
    · intro _
      exact ⟨[], by simp [cnfSat, hnil]⟩
    · intro _
      obtain ⟨π⟩ := exists_plan (s := shapeOf []) (fun _ _ _ hj => by simp [shapeOf, mScan,
        scan] at hj) (fun _ => 0) (fun _ => Or.inl rfl) (fun _ hj => by
          simp [shapeOf, mScan, scan] at hj)
      exact π.feasible (Or.inr (by simp [shapeOf, mScan, scan]))
  · have hne : (decodeCNF w).isEmpty = false := by simpa using hφ
    obtain ⟨hm0, hn0⟩ := decodeCNF_nonempty_length hne
    have hlen := decodeCNF_clause_length_le w
    set φ := decodeCNF w with hφdef
    set n := w.length / 2 with hndef
    have hne' : decodeCNF w ≠ [] := by
      rw [← hφdef]
      intro h
      simp [h] at hne
    have hpad : padDense w = List.replicate n true ++ false ::
        (List.replicate φ.length true ++ false :: paddedBits n φ) := by
      simp [padDense, hne', hndef, hφdef]
    rw [hpad]
    have hN : (shapeOf (List.replicate n true ++ false :: (List.replicate φ.length true ++
        false :: paddedBits n φ))).n = n := by simp [shapeOf, nScan_eq]
    have hM : (shapeOf (List.replicate n true ++ false :: (List.replicate φ.length true ++
        false :: paddedBits n φ))).m = φ.length := by simp [shapeOf, mScan_eq]
    set s := shapeOf (List.replicate n true ++ false :: (List.replicate φ.length true ++
        false :: paddedBits n φ)) with hs
    have flag (b : Bool) {i j : ℕ} (hi : i < n) (hj : j < φ.length) :
        (flagScan b (List.replicate n true ++ false :: (List.replicate φ.length true ++
          false :: paddedBits n φ))).getD (27 * (j * n + i)) false = true ↔
          φ[j][i]? = some (some b) := by
      rw [flagScan_eq]
      have h27 : 27 * (j * n + i) / 27 = j * n + i := by generalize j * n = c; omega
      have hk : 2 * i + (if b then 0 else 1) < 2 * n := by cases b <;> simp <;> omega
      have hidx : 2 * (j * n + i) + (if b then 0 else 1) =
          j * (2 * n) + (2 * i + if b then 0 else 1) := by
        rw [Nat.mul_left_comm j 2 n]
        generalize j * n = c
        omega
      rw [h27, hidx, getD_paddedBits hlen hj hk]
      cases b
      · rw [show (2 * i + if false = true then 0 else 1) / 2 = i by simp; omega]
        simp
      · rw [show (2 * i + if true = true then 0 else 1) / 2 = i by simp]
        simp
    have hpos {i j : ℕ} (hi : i < n) (hj : j < φ.length) :
        s.pos i j = true ↔ φ[j][i]? = some (some true) := by
      simp only [hs, shapeOf, nScan_eq, List.length_replicate]
      exact flag true hi hj
    have hneg {i j : ℕ} (hi : i < n) (hj : j < φ.length) :
        s.neg i j = true ↔ φ[j][i]? = some (some false) := by
      simp only [hs, shapeOf, nScan_eq, List.length_replicate]
      exact flag false hi hj
    constructor
    · intro h
      obtain ⟨ph, hph⟩ := sat_of_feasible (by rw [hN]; omega) h
      refine ⟨List.ofFn (fun i : Fin n => decide (ph i = 0)), ?_⟩
      intro c hc
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      obtain ⟨i, hi, hlit⟩ := hph j (by rw [hM]; exact hj)
      rw [hN] at hi
      rcases hlit with ⟨hp, h0⟩ | ⟨hq, h2⟩
      · exact ⟨i, true, (hpos hi hj).mp hp, by simp [hi, h0]⟩
      · exact ⟨i, false, (hneg hi hj).mp hq, by simp [hi, h2]⟩
    · rintro ⟨a, ha⟩
      have hsat : ∀ j < s.m, ∃ i < s.n, (s.pos i j = true ∧
          (if a.getD i false then 0 else 2) = 0) ∨ (s.neg i j = true ∧
          (if a.getD i false then 0 else 2) = 2) := by
        intro j hj
        rw [hM] at hj
        obtain ⟨k, b, hk, hb⟩ := ha _ (List.getElem_mem hj)
        have hkn : k < n := by
          have := (List.getElem?_eq_some_iff.mp hk).1
          have := hlen _ (List.getElem_mem hj)
          omega
        refine ⟨k, by rw [hN]; exact hkn, ?_⟩
        have hab : a.getD k false = b := by
          simp [List.getD_eq_getElem?_getD, hb]
        cases b
        · exact Or.inr ⟨(hneg hkn hj).mpr hk, by rw [hab]; rfl⟩
        · exact Or.inl ⟨(hpos hkn hj).mpr hk, by rw [hab]; rfl⟩
      have hex : ∀ i j, i < s.n → j < s.m → s.pos i j = true → s.neg i j = false := by
        intro i j hi hj hp
        rw [hN] at hi
        rw [hM] at hj
        have h1 := (hpos hi hj).mp hp
        by_contra hq
        have h2 := (hneg hi hj).mp (by simpa using hq)
        rw [h1] at h2
        simp at h2
      obtain ⟨π⟩ := exists_plan hex _ (fun i => by split_ifs <;> simp) hsat
      exact π.feasible (Or.inl (by rw [hN]; omega))

/-- **SAT reduces to INDEPENDENT DOMINATING SET on the graph class gc_529.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: per ISGCI (graphclasses.org, class gc_529), Independent
dominating set is NP-complete, citing Zverovich and Zverovich, Independent domination in hereditary
classes (2006). -/
public theorem satDec_polyManyOneRed_independentDominatingSetGirthNineHX85K14Free :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec independentDominatingSetGirthNineHX85K14FreeDec := by
  apply (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    MetaMathlibExt.cook_levin_SAT_np_complete.1).trans
  refine ⟨fun w => MetaMathlibExt.BitstringEncoding.bitEncode
    (inst (shapeOf (DominatingSetPartialGrid.PadDense.padDense w))),
    DominatingSetPartialGrid.PadDense.isPolyTime_padDense.comp target_poly, fun w => ?_⟩
  rw [Bool.eq_iff_iff]
  simp only [Cslib.Complexity.DenseSAT.denseSatDec, independentDominatingSetGirthNineHX85K14FreeDec,
    MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode, decide_eq_true_eq]
  exact (feasible_iff w).symm.trans ⟨fun h => ⟨gc529 _, h⟩, fun h => h.2⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetGirthNineHX85K14Free
