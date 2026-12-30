/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BOneCPGRecognition.Construction
import CSLibExt.Complexity.NPComplete.BOneCPGRecognition.Anchor

/-!
# `B₁`-CPG graphs come from satisfiable formulas

`exists_choice_of_feasible`: if the graph of the reduction is a `B₁`-CPG graph, then some truth
assignment has a true literal in every clause.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition.Reduction

/-! ### The arithmetic of a tile -/

/- The consequences of the end counts in a tile. For a vertex `a`, `k a` is the number of ends of
`a` in its clique, and `l a b` the number of ends that `a` spends on `b`; `oN`, `oS`, `oE`, `oW`
count the ends that the ports spend on the neighbours. -/
private theorem tile_arith (k : ℕ → ℕ) (l : ℕ → ℕ → ℕ) (oN oS oE oW : ℕ) (hk : ∀ a, k a ≤ 2)
    (h4 : k 4 = 0 → 5 ≤ k 6 + k 8 + k 14) (h5 : k 5 = 0 → 5 ≤ k 10 + k 12 + k 0)
    (h7 : k 7 = 0 → 5 ≤ k 11 + k 15 + k 2) (h11 : k 11 = 0 → 5 ≤ k 7 + k 15 + k 2)
    (h9 : k 9 = 0 → 5 ≤ k 13 + k 16 + k 3) (h13 : k 13 = 0 → 5 ≤ k 9 + k 16 + k 3)
    (e45 : 1 ≤ l 4 5 + l 5 4) (e67 : 1 ≤ l 6 7 + l 7 6) (e89 : 1 ≤ l 8 9 + l 9 8)
    (e10 : 1 ≤ l 10 11 + l 11 10) (e12 : 1 ≤ l 12 13 + l 13 12) (e14 : 1 ≤ l 1 14 + l 14 1)
    (e16 : 1 ≤ l 1 16 + l 16 1)
    (b4 : k 4 + l 4 5 ≤ 1) (b5 : k 5 + l 5 4 ≤ 1) (b6 : k 6 + l 6 7 ≤ 2) (b7 : k 7 + l 7 6 ≤ 1)
    (b8 : k 8 + l 8 9 ≤ 2) (b9 : k 9 + l 9 8 ≤ 1) (b10 : k 10 + l 10 11 ≤ 2)
    (b11 : k 11 + l 11 10 ≤ 1) (b12 : k 12 + l 12 13 ≤ 2) (b13 : k 13 + l 13 12 ≤ 1)
    (b14 : k 14 + l 14 1 ≤ 2) (b15 : k 15 + l 15 1 ≤ 2) (b16 : k 16 + l 16 1 ≤ 2)
    (b1 : l 1 14 + l 1 15 + l 1 16 + oS ≤ 2) (b0 : k 0 + oN ≤ 2) (b2 : k 2 + oE ≤ 2)
    (b3 : k 3 + oW ≤ 2) :
    ¬(1 ≤ oE ∧ 1 ≤ oW) ∧ (1 ≤ oE → ¬(1 ≤ oN ∧ 1 ≤ oS)) ∧
      (1 ≤ l 1 15 + l 15 1 → ¬(1 ≤ oN ∧ 1 ≤ oS)) := by
  have k0 := hk 0
  have k2 := hk 2
  have k3 := hk 3
  have k6 := hk 6
  have k8 := hk 8
  have k10 := hk 10
  have k12 := hk 12
  have k14 := hk 14
  have k15 := hk 15
  have k16 := hk 16
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ### End counts in a cell -/

/- The graph of the reduction. -/
private def cellGraph (m n : ℕ) (bit : ℕ → ℕ → Bool) : SimpleGraph (Fin (vertexCount m n)) :=
  Graph (cellInstance m n bit)

private theorem vertexCount_pos (m n : ℕ) : 0 < vertexCount m n :=
  Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (by decide)

/- The vertex `a` of the cell in column `X` and row `Y`, as an element of the vertex type. -/
private def pt (m n X Y a : ℕ) : Fin (vertexCount m n) :=
  if h : vtx n X Y a < vertexCount m n then ⟨vtx n X Y a, h⟩ else ⟨0, vertexCount_pos m n⟩

variable {m n : ℕ} {bit : ℕ → ℕ → Bool}

private theorem pt_val {X Y a : ℕ} (hX : X ≤ m) (hY : Y < 2 * n + 2) (ha : a < 77) :
    (pt m n X Y a : ℕ) = vtx n X Y a := by
  rw [pt, dite_eq_left (vtx_lt hX hY ha)]

private theorem pt_inj {X Y a X' Y' a' : ℕ} (hX : X ≤ m) (hY : Y < 2 * n + 2) (ha : a < 77)
    (hX' : X' ≤ m) (hY' : Y' < 2 * n + 2) (ha' : a' < 77) (h : pt m n X Y a = pt m n X' Y' a') :
    X = X' ∧ Y = Y' ∧ a = a' := by
  have := congrArg Fin.val h
  rw [pt_val hX hY ha, pt_val hX' hY' ha'] at this
  exact vtx_inj hY hY' ha ha' this

private theorem adj_pt {X Y a X' Y' a' : ℕ} (hX : X ≤ m) (hY : Y < 2 * n + 2) (ha : a < 77)
    (hX' : X' ≤ m) (hY' : Y' < 2 * n + 2) (ha' : a' < 77) :
    (cellGraph m n bit).Adj (pt m n X Y a) (pt m n X' Y' a') ↔
      Linked m n bit X Y a X' Y' a' ∨ Linked m n bit X' Y' a' X Y a := by
  rw [← mem_edgeList_iff hX hY ha hY' ha', ← mem_edgeList_iff hX' hY' ha' hY ha,
    ← pt_val hX hY ha, ← pt_val hX' hY' ha']
  simp only [cellGraph, Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨fun h => h.2, fun h => ⟨fun he => ?_, h⟩⟩
  rw [he, or_self] at h
  exact lt_irrefl _ (lt_of_mem_edgeList h).1

private theorem adj_pt_same {X Y a a' : ℕ} (hX : X ≤ m) (hY : Y < 2 * n + 2) (ha : a < 77)
    (ha' : a' < 77) :
    (cellGraph m n bit).Adj (pt m n X Y a) (pt m n X Y a') ↔
      (a, a') ∈ (cellAt m n bit X Y).edges ∨ (a', a) ∈ (cellAt m n bit X Y).edges := by
  rw [adj_pt hX hY ha hX hY ha']
  unfold Linked
  constructor
  · rintro ((h | ⟨h, -⟩ | ⟨-, h, -⟩) | h | ⟨h, -⟩ | ⟨-, h, -⟩) <;>
      first | omega | exact Or.inl h.2.2 | exact Or.inr h.2.2
  · exact fun h => h.imp (fun h => Or.inl ⟨rfl, rfl, h⟩) fun h => Or.inl ⟨rfl, rfl, h⟩

variable (S : ContactSystem (cellGraph m n bit))

/- The number of ends of the vertex `a` of a cell on the vertices of the cell listed in `l`. -/
private noncomputable def cnt (X Y : ℕ) (l : List ℕ) (a : ℕ) : ℕ :=
  S.endCount (pt m n X Y '' {i | i ∈ l}) (pt m n X Y a)

/- The number of ends of the vertex `a` of a cell on the vertex `a'` of another cell. -/
private noncomputable def ext (X Y a X' Y' a' : ℕ) : ℕ :=
  S.endCount {pt m n X' Y' a'} (pt m n X Y a)

/- The lists in `L` consist of vertices of a cell, and different lists contain no equal or adjacent
vertices other than `a`. -/
private def apart (E : List (ℕ × ℕ)) (a : ℕ) : List (List ℕ) → Bool
  | [] => true
  | l :: L => (l.all fun i => Nat.blt i 77 && L.all fun l' => l'.all fun j =>
      Nat.beq i a || Nat.beq j a || !Nat.beq i j && !E.contains (i, j) && !E.contains (j, i)) &&
        apart E a L

private theorem lt_of_apart {E : List (ℕ × ℕ)} {a : ℕ} {L : List (List ℕ)}
    (h : apart E a L = true) : ∀ l ∈ L, ∀ i ∈ l, i < 77 := by
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [apart, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
    intro l' hl' i hi
    rcases List.mem_cons.mp hl' with rfl | hl'
    · exact (h.1 i hi).1
    · exact ih h.2 l' hl' i hi

private theorem pairwise_of_apart {X Y a : ℕ} (hX : X ≤ m) (hY : Y < 2 * n + 2)
    {L : List (List ℕ)} (h : apart (cellAt m n bit X Y).edges a L = true) :
    (L.map fun l => pt m n X Y '' {i | i ∈ l}).Pairwise fun A B => ∀ x ∈ A, ∀ y ∈ B,
      x ≠ pt m n X Y a → y ≠ pt m n X Y a → x ≠ y ∧ ¬(cellGraph m n bit).Adj x y := by
  induction L with
  | nil => simp
  | cons l L ih =>
    have hlt := lt_of_apart h
    simp only [apart, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Bool.or_eq_true, Nat.beq_eq,
      Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at h
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih h.2⟩
    intro B hB
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hB
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hia hja
    have hi' := hlt l List.mem_cons_self i hi
    have hj' := hlt l' (List.mem_cons_of_mem _ hl') j hj
    rcases (h.1 i hi).2 l' hl' j hj with (h1 | h1) | h1
    · exact absurd (h1 ▸ rfl) hia
    · exact absurd (h1 ▸ rfl) hja
    · refine ⟨fun h2 => h1.1.1 (pt_inj hX hY hi' hX hY hj' h2).2.2, fun h2 => ?_⟩
      rcases (adj_pt_same hX hY hi' hj').mp h2 with h2 | h2
      · exact h1.1.2 h2
      · exact h1.2 h2

/- A vertex spends at most two ends on separate lists of vertices of its cell. -/
private theorem sum_cnt_le_two {X Y a : ℕ} (hX : X ≤ m) (hY : Y < 2 * n + 2)
    {L : List (List ℕ)} (h : apart (cellAt m n bit X Y).edges a L = true) :
    (L.map fun l => cnt S X Y l a).sum ≤ 2 := by
  have := S.sum_endCount_le_two (pairwise_of_apart hX hY h)
  rwa [List.map_map] at this

/- As `sum_cnt_le_two`, together with the ends on a vertex of another cell. -/
private theorem sum_cnt_add_ext_le_two {X Y a X' Y' a' : ℕ} (hX : X ≤ m) (hY : Y < 2 * n + 2)
    {L : List (List ℕ)} (h : apart (cellAt m n bit X Y).edges a L = true) (hX' : X' ≤ m)
    (hY' : Y' < 2 * n + 2) (ha' : a' < 77) (hne : ¬(X = X' ∧ Y = Y'))
    (hL : ∀ l ∈ L, ∀ i ∈ l, i ≠ a →
      ¬Linked m n bit X Y i X' Y' a' ∧ ¬Linked m n bit X' Y' a' X Y i) :
    ext S X Y a X' Y' a' + (L.map fun l => cnt S X Y l a).sum ≤ 2 := by
  have hlt := lt_of_apart h
  have := S.sum_endCount_le_two (v := pt m n X Y a)
    (L := {pt m n X' Y' a'} :: L.map fun l => pt m n X Y '' {i | i ∈ l}) (by
      rw [List.pairwise_cons]
      refine ⟨?_, pairwise_of_apart hX hY h⟩
      intro B hB
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hB
      rintro _ rfl _ ⟨i, hi, rfl⟩ - hia
      have hi' := hlt l hl i hi
      refine ⟨fun h2 => ?_, fun h2 => ?_⟩
      · obtain ⟨h3, h4, -⟩ := pt_inj hX' hY' ha' hX hY hi' h2
        exact hne ⟨h3.symm, h4.symm⟩
      · have h3 := hL l hl i hi fun h => hia (h ▸ rfl)
        exact ((adj_pt hX' hY' ha' hX hY hi').mp h2).elim h3.2 h3.1)
  rwa [List.map_cons, List.sum_cons, List.map_map] at this

private theorem cnt_le_two (X Y : ℕ) (l : List ℕ) (a : ℕ) : cnt S X Y l a ≤ 2 :=
  S.endCount_le_two _ _

/- Adjacent vertices of a cell spend an end on each other. -/
private theorem one_le_cnt {X Y a b : ℕ} (hX : X ≤ m) (hY : Y < 2 * n + 2) (ha : a < 77)
    (hb : b < 77) (h : (a, b) ∈ (cellAt m n bit X Y).edges) :
    1 ≤ cnt S X Y [b] a + cnt S X Y [a] b :=
  S.one_le_endCount_add_endCount ((adj_pt_same hX hY ha hb).mpr (Or.inl h))
    ⟨b, by simp, rfl⟩ ⟨a, by simp, rfl⟩

/- The pairs of entries of a list are edges, in one of the two orders. -/
private def isClique (E : List (ℕ × ℕ)) (Q : List ℕ) : Bool :=
  Q.all fun i => Nat.blt i 77 && Q.all fun j =>
    Nat.beq i j || E.contains (i, j) || E.contains (j, i)

/- `ContactSystem.five_le_endCount` for a clique of size four in a cell. -/
private theorem five_le_cnt {X Y : ℕ} (hX : X ≤ m) (hY : Y < 2 * n + 2) {Q : List ℕ}
    (hQ : isClique (cellAt m n bit X Y).edges Q = true) {a b c d : ℕ} (hn : [a, b, c, d].Nodup)
    (hs : ∀ i ∈ [a, b, c, d], i ∈ Q) (h0 : cnt S X Y Q a = 0) :
    5 ≤ cnt S X Y Q b + cnt S X Y Q c + cnt S X Y Q d := by
  simp only [isClique, List.all_eq_true, Bool.and_eq_true, Nat.blt_eq, Bool.or_eq_true, Nat.beq_eq,
    List.contains_iff_mem] at hQ
  have hadj : ∀ i ∈ [a, b, c, d], ∀ j ∈ [a, b, c, d], i ≠ j →
      (cellGraph m n bit).Adj (pt m n X Y i) (pt m n X Y j) := by
    intro i hi j hj hij
    refine (adj_pt_same hX hY (hQ i (hs i hi)).1 (hQ j (hs j hj)).1).mpr ?_
    exact ((hQ i (hs i hi)).2 j (hs j hj)).elim (fun h => h.elim (absurd · hij) Or.inl) Or.inr
  have hmem : ∀ i ∈ [a, b, c, d], pt m n X Y i ∈ pt m n X Y '' {i | i ∈ Q} :=
    fun i hi => ⟨i, hs i hi, rfl⟩
  have hn' : [pt m n X Y a, pt m n X Y b, pt m n X Y c, pt m n X Y d].Nodup := by
    have := List.Nodup.map_on (f := pt m n X Y) (l := [a, b, c, d]) (fun i hi j hj h =>
      (pt_inj hX hY (hQ i (hs i hi)).1 hX hY (hQ j (hs j hj)).1 h).2.2) hn
    simpa using this
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6, -⟩ := hn
  exact S.five_le_endCount hn' (hadj a (by simp) b (by simp) n1) (hadj a (by simp) c (by simp) n2)
    (hadj a (by simp) d (by simp) n3) (hadj b (by simp) c (by simp) n4)
    (hadj b (by simp) d (by simp) n5) (hadj c (by simp) d (by simp) n6) (hmem a (by simp))
    (hmem b (by simp)) (hmem c (by simp)) (hmem d (by simp)) h0

/- The vertices of an anchor with first vertex `s`. -/
private def anchorList (s : ℕ) : List ℕ := (List.range 10).map (s + ·)

/- The host of an anchor of a cell spends an end on it. -/
private theorem one_le_cnt_anchor {X Y : ℕ} (hX : X ≤ m) (hY : Y < 2 * n + 2) {h j : ℕ}
    (hj : (h, j) ∈ (cellAt m n bit X Y).hosts.zipIdx) :
    1 ≤ cnt S X Y (anchorList (17 + 10 * j)) h := by
  have hf := anchorsFine_cell (cellAt m n bit X Y)
  simp only [anchorsFine, List.all_eq_true, Bool.and_eq_true, Nat.blt_eq, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at hf
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hf _ hj
  dsimp only at h1 h2 h3 h4
  have hv : ∀ i < 11, anchorVertex h (17 + 10 * j) i < 77 := by
    intro i hi
    unfold anchorVertex
    split_ifs <;> omega
  have hlt : ∀ e ∈ anchorOrder, e.1 < 11 ∧ e.2 < 11 := by decide
  have key := S.one_le_endCount_anchor
    (fun i => pt m n X Y (anchorVertex h (17 + 10 * j) i)) ?_ ?_ ?_
  · refine key.trans ?_
    have : anchorVertex h (17 + 10 * j) 10 = h := by simp [anchorVertex]
    simp only [this]
    refine S.endCount_mono ?_
    rintro _ ⟨i, hi, rfl⟩ -
    simp only [Set.mem_Iio] at hi
    refine ⟨17 + 10 * j + i, ?_, ?_⟩
    · simpa [anchorList] using hi
    · simp only [anchorVertex]
      rw [ite_eq_right (by omega)]
  · intro i hi i' hi' he
    have := (pt_inj hX hY (hv i hi) hX hY (hv i' hi') he).2.2
    unfold anchorVertex at this
    split_ifs at this <;> omega
  · intro i hi i' hi' he
    rcases (adj_pt_same hX hY (hv i hi) (hv i' hi')).mp he with he | he
    · exact (h3 i hi i' hi').resolve_left (fun h => h he)
    · have := (h3 i' hi' i hi).resolve_left (fun h => h he)
      unfold anchorAdj at this ⊢
      rwa [Bool.or_comm]
  · intro e he
    exact (adj_pt_same hX hY (hv _ (hlt e he).1) (hv _ (hlt e he).2)).mpr (h4 e he)

/-! ### Tiles -/

/- The clique of a tile that contains the vertex `a`. -/
private def cliqueOf (a : ℕ) : List ℕ :=
  if a ∈ [4, 6, 8, 14] then [4, 6, 8, 14]
  else if a ∈ [5, 10, 12, 0] then [5, 10, 12, 0]
  else if a ∈ [7, 11, 15, 2] then [7, 11, 15, 2]
  else [9, 13, 16, 3]

/- For the vertices of a tile, lists of neighbours on which they spend separate ends. -/
private def tileBudgets : List (ℕ × List (List ℕ)) :=
  [(4, [cliqueOf 4, [5], anchorList 17]), (5, [cliqueOf 5, [4], anchorList 27]),
    (6, [cliqueOf 6, [7]]), (7, [cliqueOf 7, [6], anchorList 37]), (8, [cliqueOf 8, [9]]),
    (9, [cliqueOf 9, [8], anchorList 47]), (10, [cliqueOf 10, [11]]),
    (11, [cliqueOf 11, [10], anchorList 57]), (12, [cliqueOf 12, [13]]),
    (13, [cliqueOf 13, [12], anchorList 67]), (14, [cliqueOf 14, [1]]), (15, [cliqueOf 15, [1]]),
    (16, [cliqueOf 16, [1]]), (1, [[14], [15], [16]]), (0, [cliqueOf 0]), (2, [cliqueOf 2]),
    (3, [cliqueOf 3])]

private theorem apart_tile (b : Bool) :
    ∀ p ∈ tileBudgets, apart (Cell.tile b).edges p.1 p.2 = true := by
  cases b <;> decide +kernel

private theorem isClique_tile (b : Bool) :
    ∀ a ∈ [4, 5, 7, 9], isClique (Cell.tile b).edges (cliqueOf a) = true := by
  cases b <;> decide +kernel

private theorem cellAt_tile {X Y : ℕ} (hX : X < m) (h1 : 1 ≤ Y) (h2 : Y ≤ 2 * n) :
    cellAt m n bit X Y = .tile (bit X (Y - 1)) := by
  rw [cellAt, ite_eq_left hX, ite_eq_right (by omega), ite_eq_right (by omega)]

/- The ports of a tile do not spend ends on both horizontal neighbours, and they spend ends on both
vertical neighbours only if the literal belongs to the clause and the east port spends no end on its
neighbour. The number `oW` stands for the ends that the west port spends on its neighbour; a tile in
the first column has no such neighbour. -/
private theorem tile_ports {X Y : ℕ} (hX : X < m) (h1 : 1 ≤ Y) (h2 : Y ≤ 2 * n) {oW : ℕ}
    (hW : cnt S X Y (cliqueOf 3) 3 + oW ≤ 2) :
    ¬(1 ≤ ext S X Y 2 (X + 1) Y 3 ∧ 1 ≤ oW) ∧
      (1 ≤ ext S X Y 2 (X + 1) Y 3 →
        ¬(1 ≤ ext S X Y 0 X (Y + 1) 1 ∧ 1 ≤ ext S X Y 1 X (Y - 1) 0)) ∧
      (bit X (Y - 1) = false →
        ¬(1 ≤ ext S X Y 0 X (Y + 1) 1 ∧ 1 ≤ ext S X Y 1 X (Y - 1) 0)) := by
  have hc := cellAt_tile (bit := bit) hX h1 h2
  have hX' : X ≤ m := hX.le
  have hY : Y < 2 * n + 2 := by omega
  have hb : ∀ a L, (a, L) ∈ tileBudgets → (L.map fun l => cnt S X Y l a).sum ≤ 2 := fun a L h =>
    sum_cnt_le_two S hX' hY (hc ▸ apart_tile _ _ h)
  have hanchor : ∀ h j, (h, j) ∈ [4, 5, 7, 9, 11, 13].zipIdx →
      1 ≤ cnt S X Y (anchorList (17 + 10 * j)) h := fun h j hj =>
    one_le_cnt_anchor S hX' hY (by rw [hc]; exact hj)
  have hedge : ∀ a b, (a, b) ∈ tileEdges → 1 ≤ cnt S X Y [b] a + cnt S X Y [a] b := by
    intro a b h
    have h' : (a, b) ∈ (cellAt m n bit X Y).edges := by
      rw [hc, Cell.edges, Cell.core]
      refine List.mem_append_left _ ?_
      split_ifs
      · exact h
      · exact List.mem_cons_of_mem _ h
    have := Cell.edges_lt _ _ h'
    exact one_le_cnt S hX' hY (by dsimp only at this; omega) this.2 h'
  have hfive : ∀ a ∈ [4, 5, 7, 9], ∀ x y z w, [x, y, z, w].Nodup →
      (∀ i ∈ [x, y, z, w], i ∈ cliqueOf a) → cnt S X Y (cliqueOf a) x = 0 →
        5 ≤ cnt S X Y (cliqueOf a) y + cnt S X Y (cliqueOf a) z + cnt S X Y (cliqueOf a) w :=
    fun a ha x y z w hn hs h0 =>
      five_le_cnt S hX' hY (by rw [hc]; exact isClique_tile _ a ha) hn hs h0
  have hport : ∀ a L X' Y' a', (a, L) ∈ tileBudgets → X' ≤ m → Y' < 2 * n + 2 → a' < 77 →
      ¬(X = X' ∧ Y = Y') → (∀ l ∈ L, ∀ i ∈ l, i ≠ a →
        ¬Linked m n bit X Y i X' Y' a' ∧ ¬Linked m n bit X' Y' a' X Y i) →
      ext S X Y a X' Y' a' + (L.map fun l => cnt S X Y l a).sum ≤ 2 :=
    fun a L X' Y' a' h hX'' hY' ha' hne hL =>
      sum_cnt_add_ext_le_two S hX' hY (hc ▸ apart_tile _ _ h) hX'' hY' ha' hne hL
  have hN := hport 0 [cliqueOf 0] X (Y + 1) 1 (by decide) hX' (by omega) (by omega) (by omega) (by
    intro l _ i _ hi
    unfold Linked
    omega)
  have hS := hport 1 [[14], [15], [16]] X (Y - 1) 0 (by decide) hX' (by omega) (by omega)
    (by omega) (by
      intro l _ i _ hi
      unfold Linked
      omega)
  have hE := hport 2 [cliqueOf 2] (X + 1) Y 3 (by decide) hX (by omega) (by omega) (by omega) (by
    intro l _ i _ hi
    unfold Linked
    omega)
  have b4 := hb 4 [cliqueOf 4, [5], anchorList 17] (by decide)
  have b5 := hb 5 [cliqueOf 5, [4], anchorList 27] (by decide)
  have b6 := hb 6 [cliqueOf 6, [7]] (by decide)
  have b7 := hb 7 [cliqueOf 7, [6], anchorList 37] (by decide)
  have b8 := hb 8 [cliqueOf 8, [9]] (by decide)
  have b9 := hb 9 [cliqueOf 9, [8], anchorList 47] (by decide)
  have b10 := hb 10 [cliqueOf 10, [11]] (by decide)
  have b11 := hb 11 [cliqueOf 11, [10], anchorList 57] (by decide)
  have b12 := hb 12 [cliqueOf 12, [13]] (by decide)
  have b13 := hb 13 [cliqueOf 13, [12], anchorList 67] (by decide)
  have b14 := hb 14 [cliqueOf 14, [1]] (by decide)
  have b15 := hb 15 [cliqueOf 15, [1]] (by decide)
  have b16 := hb 16 [cliqueOf 16, [1]] (by decide)
  have a4 := hanchor 4 0 (by decide)
  have a5 := hanchor 5 1 (by decide)
  have a7 := hanchor 7 2 (by decide)
  have a9 := hanchor 9 3 (by decide)
  have a11 := hanchor 11 4 (by decide)
  have a13 := hanchor 13 5 (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    at b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 hN hS hE
  simp only [Nat.mul_zero, Nat.reduceMul, Nat.reduceAdd] at a4 a5 a7 a9 a11 a13
  have := tile_arith (fun a => cnt S X Y (cliqueOf a) a) (fun a b => cnt S X Y [b] a)
    (ext S X Y 0 X (Y + 1) 1) (ext S X Y 1 X (Y - 1) 0) (ext S X Y 2 (X + 1) Y 3) oW
    (fun a => cnt_le_two S _ _ _ _)
    (hfive 4 (by decide) 4 6 8 14 (by decide) (by decide))
    (hfive 5 (by decide) 5 10 12 0 (by decide) (by decide))
    (hfive 7 (by decide) 7 11 15 2 (by decide) (by decide))
    (hfive 7 (by decide) 11 7 15 2 (by decide) (by decide))
    (hfive 9 (by decide) 9 13 16 3 (by decide) (by decide))
    (hfive 9 (by decide) 13 9 16 3 (by decide) (by decide))
    (hedge 4 5 (by decide)) (hedge 6 7 (by decide)) (hedge 8 9 (by decide))
    (hedge 10 11 (by decide)) (hedge 12 13 (by decide)) (hedge 1 14 (by decide))
    (hedge 1 16 (by decide))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hW
  refine ⟨this.1, this.2.1, fun hbit => this.2.2 ?_⟩
  refine one_le_cnt S hX' hY (by omega) (by omega) ?_
  rw [hc, hbit]
  decide

/-! ### Rows and columns -/

/- The linked ports of two cells in a column spend an end on each other. -/
private theorem one_le_ext_north {X Y : ℕ} (hX : X ≤ m) (hY : Y + 1 < 2 * n + 2)
    (h : NorthLink m n X Y) :
    1 ≤ ext S X Y 0 X (Y + 1) 1 + ext S X (Y + 1) 1 X Y 0 :=
  S.one_le_endCount_add_endCount ((adj_pt hX (by omega) (by omega) hX hY (by omega)).mpr
    (Or.inl (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, h⟩)))) rfl rfl

/- The linked ports of two cells in a row spend an end on each other. -/
private theorem one_le_ext_east {X Y : ℕ} (hX : X < m) (h1 : 1 ≤ Y) (h2 : Y ≤ 2 * n) :
    1 ≤ ext S X Y 2 (X + 1) Y 3 + ext S (X + 1) Y 3 X Y 2 :=
  S.one_le_endCount_add_endCount ((adj_pt hX.le (by omega) (by omega) hX (by omega)
    (by omega)).mpr (Or.inl (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, hX, h1, h2⟩)))) rfl rfl

/- If the east port of a tile spends no end on its neighbour, neither does that of the next
tile. -/
private theorem ext_east_step {X Y : ℕ} (hX : X + 1 < m) (h1 : 1 ≤ Y) (h2 : Y ≤ 2 * n)
    (h : ext S X Y 2 (X + 1) Y 3 = 0) : ext S (X + 1) Y 2 (X + 1 + 1) Y 3 = 0 := by
  have hlink := one_le_ext_east S (by omega : X < m) h1 h2
  have hW := sum_cnt_add_ext_le_two S (X := X + 1) (Y := Y) (a := 3) (X' := X) (Y' := Y) (a' := 2)
    (L := [cliqueOf 3]) hX.le (by omega)
    (cellAt_tile (bit := bit) hX h1 h2 ▸ apart_tile _ (3, [cliqueOf 3]) (by decide)) (by omega)
    (by omega) (by omega) (by omega) (by
      intro l _ i _ hi
      unfold Linked
      omega)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hW
  have := (tile_ports S hX h1 h2 (oW := ext S (X + 1) Y 3 X Y 2) (by omega)).1
  omega

private theorem ext_east_last {X Y : ℕ} (h1 : 1 ≤ Y) (h2 : Y ≤ 2 * n) (k : ℕ) (hX : X + k < m)
    (h : ext S X Y 2 (X + 1) Y 3 = 0) : ext S (X + k) Y 2 (X + k + 1) Y 3 = 0 := by
  induction k with
  | zero => exact h
  | succ k ih => exact ext_east_step S (by omega) h1 h2 (ih (by omega))

private theorem apart_top : apart Cell.top.edges 1 [anchorList 17, anchorList 27] = true := by
  decide +kernel

private theorem apart_bottom : apart Cell.bottom.edges 0 [anchorList 17, anchorList 27] = true := by
  decide +kernel

private theorem apart_lower : apart Cell.lower.edges 3 [[0], anchorList 17] = true ∧
    apart Cell.lower.edges 0 [[3], anchorList 27] = true := by
  constructor <;> decide +kernel

private theorem apart_upper : apart Cell.upper.edges 3 [[1], anchorList 17] = true ∧
    apart Cell.upper.edges 1 [[3], anchorList 27] = true := by
  constructor <;> decide +kernel

/- The upper end of a clause column spends no end on the tile below. -/
private theorem ext_top {X : ℕ} (hX : X < m) : ext S X (2 * n + 1) 1 X (2 * n) 0 = 0 := by
  have hc : cellAt m n bit X (2 * n + 1) = .top := by simp [cellAt, hX]
  have h := sum_cnt_add_ext_le_two S (X := X) (Y := 2 * n + 1) (a := 1) (X' := X) (Y' := 2 * n)
    (a' := 0) hX.le (by omega) (hc ▸ apart_top) hX.le (by omega) (by omega) (by omega) (by
      intro l _ i _ hi
      unfold Linked
      omega)
  have h1 := one_le_cnt_anchor S (X := X) (Y := 2 * n + 1) (h := 1) (j := 0) hX.le (by omega)
    (by rw [hc]; decide)
  have h2 := one_le_cnt_anchor S (X := X) (Y := 2 * n + 1) (h := 1) (j := 1) hX.le (by omega)
    (by rw [hc]; decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.mul_zero, Nat.mul_one,
    Nat.add_zero, Nat.reduceAdd] at h h1 h2
  omega

/- The lower end of a clause column spends no end on the tile above. -/
private theorem ext_bottom {X : ℕ} (hX : X < m) : ext S X 0 0 X 1 1 = 0 := by
  have hc : cellAt m n bit X 0 = .bottom := by simp [cellAt, hX]
  have h := sum_cnt_add_ext_le_two S (X := X) (Y := 0) (a := 0) (X' := X) (Y' := 1)
    (a' := 1) hX.le (by omega) (hc ▸ apart_bottom) hX.le (by omega) (by omega) (by omega) (by
      intro l _ i _ hi
      unfold Linked
      omega)
  have h1 := one_le_cnt_anchor S (X := X) (Y := 0) (h := 0) (j := 0) hX.le (by omega)
    (by rw [hc]; decide)
  have h2 := one_le_cnt_anchor S (X := X) (Y := 0) (h := 0) (j := 1) hX.le (by omega)
    (by rw [hc]; decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.mul_zero, Nat.mul_one,
    Nat.add_zero, Nat.reduceAdd] at h h1 h2
  omega

/- The rows of the two literals of a variable are not both served from the last column. -/
private theorem not_both_ext_west {M Y : ℕ} (hM : m = M + 1) (h1 : Y % 2 = 1) (h2 : Y < 2 * n) :
    ¬(1 ≤ ext S (M + 1) Y 3 M Y 2 ∧ 1 ≤ ext S (M + 1) (Y + 1) 3 M (Y + 1) 2) := by
  subst hM
  have hc : cellAt (M + 1) n bit (M + 1) Y = .lower := by
    rw [cellAt, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h1]
  have hc' : cellAt (M + 1) n bit (M + 1) (Y + 1) = .upper := by
    rw [cellAt, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hfar : ∀ {Y a a' : ℕ}, a ≠ 3 → ¬Linked (M + 1) n bit (M + 1) Y a M Y a' ∧
      ¬Linked (M + 1) n bit M Y a' (M + 1) Y a := by
    intro Y a a' h
    unfold Linked
    omega
  have b1 := sum_cnt_add_ext_le_two S (X := M + 1) (Y := Y) (a := 3) (X' := M) (Y' := Y) (a' := 2)
    le_rfl (by omega) (hc ▸ apart_lower.1) (by omega) (by omega) (by omega) (by omega)
    fun l _ i _ hi => hfar hi
  have b2 := sum_cnt_add_ext_le_two S (X := M + 1) (Y := Y) (a := 0) (X' := M + 1) (Y' := Y + 1)
    (a' := 1) le_rfl (by omega) (hc ▸ apart_lower.2) le_rfl (by omega) (by omega) (by omega) (by
      intro l _ i _ hi
      unfold Linked
      omega)
  have b3 := sum_cnt_add_ext_le_two S (X := M + 1) (Y := Y + 1) (a := 3) (X' := M) (Y' := Y + 1)
    (a' := 2) le_rfl (by omega) (hc' ▸ apart_upper.1) (by omega) (by omega) (by omega) (by omega)
    fun l _ i _ hi => hfar hi
  have b4 := sum_cnt_add_ext_le_two S (X := M + 1) (Y := Y + 1) (a := 1) (X' := M + 1) (Y' := Y)
    (a' := 0) le_rfl (by omega) (hc' ▸ apart_upper.2) le_rfl (by omega) (by omega) (by omega) (by
      intro l _ i _ hi
      unfold Linked
      omega)
  have a1 := one_le_cnt_anchor S (X := M + 1) (Y := Y) (h := 3) (j := 0) le_rfl (by omega)
    (by rw [hc]; decide)
  have a2 := one_le_cnt_anchor S (X := M + 1) (Y := Y) (h := 0) (j := 1) le_rfl (by omega)
    (by rw [hc]; decide)
  have a3 := one_le_cnt_anchor S (X := M + 1) (Y := Y + 1) (h := 3) (j := 0) le_rfl (by omega)
    (by rw [hc']; decide)
  have a4 := one_le_cnt_anchor S (X := M + 1) (Y := Y + 1) (h := 1) (j := 1) le_rfl (by omega)
    (by rw [hc']; decide)
  have e1 := one_le_cnt S (X := M + 1) (Y := Y) (a := 0) (b := 3) le_rfl (by omega) (by omega)
    (by omega) (by rw [hc]; decide)
  have e2 := one_le_cnt S (X := M + 1) (Y := Y + 1) (a := 1) (b := 3) le_rfl (by omega) (by omega)
    (by omega) (by rw [hc']; decide)
  have e3 := one_le_ext_north S (X := M + 1) (Y := Y) le_rfl (by omega) (Or.inr ⟨rfl, h1, h2⟩)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.mul_zero,
    Nat.mul_one, Nat.reduceAdd] at b1 b2 b3 b4 a1 a2 a3 a4
  omega

/- In every clause column some tile belongs to the clause and spends no end on its eastern
neighbour. -/
private theorem exists_tile {X : ℕ} (hX : X < m) :
    ∃ c < 2 * n, bit X c = true ∧ ext S X (c + 1) 2 (X + 1) (c + 1) 3 = 0 := by
  by_contra! hno
  have key : ∀ Y ≤ 2 * n, 1 ≤ ext S X (Y + 1) 1 X Y 0 := by
    intro Y
    induction Y with
    | zero =>
      intro _
      have h1 := one_le_ext_north S (X := X) (Y := 0) hX.le (by omega) (Or.inl ⟨hX, by omega⟩)
      have h2 := ext_bottom S hX
      simp only [Nat.zero_add] at h1 ⊢
      omega
    | succ Y ih =>
      intro hY
      have h1 := ih (by omega)
      have h2 := one_le_ext_north S (X := X) (Y := Y + 1) hX.le (by omega) (Or.inl ⟨hX, hY⟩)
      by_contra h3
      have h4 : 1 ≤ ext S X (Y + 1) 0 X (Y + 1 + 1) 1 := by omega
      obtain ⟨-, h5, h6⟩ := tile_ports S (Y := Y + 1) hX (by omega) hY (oW := 0)
        (cnt_le_two S _ _ _ _)
      rw [Nat.add_sub_cancel] at h5 h6
      have h7 : bit X Y = true := by
        by_contra h7
        exact h6 (by simpa using h7) ⟨h4, h1⟩
      have h8 := hno Y (by omega) h7
      exact h5 (by omega) ⟨h4, h1⟩
  have h1 := key (2 * n) le_rfl
  have h2 := ext_top S hX
  omega

/- A contact system of the graph gives a truth assignment with a true literal in every clause. -/
private theorem exists_choice_of_contactSystem (S : ContactSystem (cellGraph m n bit)) :
    ∃ v : ℕ → Bool, ∀ i < m, ∃ c < 2 * n, bit i c = true ∧ litTrue v c = true := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun _ => false, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  refine ⟨fun j => decide (ext S M (2 * j + 1) 2 (M + 1) (2 * j + 1) 3 = 0), fun i hi => ?_⟩
  obtain ⟨c, hc, hbit, h0⟩ := exists_tile S hi
  refine ⟨c, hc, hbit, ?_⟩
  have h1 := ext_east_last S (X := i) (Y := c + 1) (by omega) (by omega) (M - i) (by omega) h0
  rw [show i + (M - i) = M by omega] at h1
  unfold litTrue
  split_ifs with h2
  · dsimp only
    rw [show 2 * (c / 2) + 1 = c + 1 by omega]
    exact decide_eq_true h1
  · have h3 : 2 * (c / 2) + 1 = c := by omega
    have h4 := one_le_ext_east S (X := M) (Y := c + 1) (by omega) (by omega) (by omega)
    have h5 := one_le_ext_east S (X := M) (Y := c) (by omega) (by omega) (by omega)
    have h6 := not_both_ext_west S rfl (Y := c) (by omega) (by omega)
    simp only [h3, Bool.not_eq_true', decide_eq_false_iff_not]
    omega

/- If the graph is a `B₁`-CPG graph, some truth assignment has a true literal in every clause. -/
public theorem exists_choice_of_feasible (h : BOneCPGRecognitionFeasible (cellInstance m n bit)) :
    ∃ v : ℕ → Bool, ∀ i < m, ∃ c < 2 * n, bit i c = true ∧ litTrue v c = true := by
  obtain ⟨P, h1, h2, h3⟩ := h
  exact exists_choice_of_contactSystem (ContactSystem.ofPaths (G := cellGraph m n bit) P h1 h2 h3)

end MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition.Reduction
