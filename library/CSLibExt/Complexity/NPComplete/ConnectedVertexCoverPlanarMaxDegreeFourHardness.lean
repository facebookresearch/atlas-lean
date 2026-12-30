/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConnectedVertexCoverPlanarMaxDegreeFourDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to CONNECTED VERTEX COVER on planar graphs of maximum degree 4

This module proves `satDec_polyManyOneRed_connectedVertexCoverPlanarMaxDegreeFour`: SAT reduces to
CONNECTED VERTEX COVER on planar graphs of maximum degree 4. The reduction is derived here.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedVertexCoverPlanarMaxDegreeFour

open DominatingSetPartialGrid.Construction (paddedBits getD_paddedBits length_padClause)
open DominatingSetPartialGrid.PadDense (padDense isPolyTime_padDense decodeCNF_clause_length_le)
open Cslib.Complexity Cslib.Complexity.DenseSAT Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding

-- The reduction starts from dense CNF-SAT. The literals `2 j` and `2 j + 1` are the variable `j`
-- and its negation. For a formula with `m` clauses and `L` literals, the graph consists of tiles in
-- `m + 2` rows and `L` columns. The vertices `0, ..., 15` of a tile are points of the triangular
-- lattice, and `0'` and `6'` belong to the tiles below and on the right:
--
--         0
--         | \
--     5   1---8---9
--     |   |   |
--     4---2  10--11
--     | \ | \   \
--     6   3--12--14---6'
--     | \ |   |   |
--     7   0' 13  15
--
-- Some of these edges are missing in some tiles:
-- * `0 8` is only present in the first row, in the last row, and in the row `i + 1` if the clause
--   `i` contains the literal of the column;
-- * `1 2`, `1 8`, `3 4`, `3 12` and `3 0'` are missing in the last row;
-- * `6 0'` is missing when `0'` lies in the last row;
-- * `14 6'` is missing in the last row, except between the two literals of a variable.
--
-- The edges `2 k`, `2 k + 1` form a perfect matching, and their number is the bound. So a connected
-- vertex cover within the bound contains exactly one end of each of these edges. It contains no
-- leaf, but the neighbour of every leaf: the even vertices from `4` on, and all even vertices of
-- the last row. In the other rows it contains `2` or `3`, so the even vertices from `4` on of a row
-- are joined to each other.
--
-- Above the last row, the vertices `0, 1, 2, 3` of the tiles in a column form a path. If the cover
-- contains the vertex `0` of a tile, then it does not contain `1`, so it contains `2` and not `3`,
-- and it contains the vertex `0` of the tile below. A literal is true when the cover contains the
-- vertex `2` in the row `m`, at the end of its path.
-- * The row of a clause is joined to the rows above only by edges `0 8` with a chosen vertex `0`.
--   So every clause contains a literal whose vertex `0` is chosen, and this literal is true.
-- * The two tiles of a variable in the last row are joined to the rest only by the edges `3 0'`. So
--   the vertex `3` above one of them is chosen, and this literal is false.
--
-- Conversely, the vertices `0` and `2` of the true literals, `1` and `3` of the false literals, and
-- the neighbours of all leaves form a connected vertex cover.

/-! ### Graphs on the triangular lattice are planar -/

-- `q` is `p`, or the next lattice point on the right, below, or diagonally on the right and below.
private def Near (p q : ℤ × ℤ) : Prop := (p.1 ≤ q.1 ∧ q.1 ≤ p.1 + 1) ∧ p.2 ≤ q.2 ∧ q.2 ≤ p.2 + 1

private def toPlane (p : ℤ × ℤ) : ℝ × ℝ := (p.1, p.2)

private theorem toPlane_inj {p q : ℤ × ℤ} : toPlane p = toPlane q ↔ p = q := by
  simp [toPlane, Prod.ext_iff]

-- The lattice points obtained by rounding both coordinates down, and by rounding them up.
private noncomputable def corners (z : ℝ × ℝ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((⌊z.1⌋, ⌊z.2⌋), (⌈z.1⌉, ⌈z.2⌉))

private theorem corners_toPlane (p : ℤ × ℤ) : corners (toPlane p) = (p, p) := by
  simp [corners, toPlane]

private theorem round_eq {a b : ℤ} {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1) (hab : a ≤ b ∧ b ≤ a + 1) :
    (⌊a + t * (b - a)⌋ = a ∧ ⌈a + t * (b - a)⌉ = b) ∧
      ⌊b + t * (a - b)⌋ = a ∧ ⌈b + t * (a - b)⌉ = b := by
  obtain rfl | rfl : b = a ∨ b = a + 1 := by omega
  · simp
  · push_cast
    refine ⟨⟨Int.floor_eq_iff.2 ⟨?_, ?_⟩, Int.ceil_eq_iff.2 ⟨?_, ?_⟩⟩,
      Int.floor_eq_iff.2 ⟨?_, ?_⟩, Int.ceil_eq_iff.2 ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith

-- A point of the segment between two lattice neighbours is one of them, or it determines both.
private theorem mem_segment {p q : ℤ × ℤ} (h : Near p q ∨ Near q p) {z : ℝ × ℝ}
    (hz : z ∈ SimpleGraph.Segment (toPlane p) (toPlane q)) :
    (z = toPlane p ∨ z = toPlane q) ∨ corners z = (p, q) ∨ corners z = (q, p) := by
  obtain ⟨t, h₀, h₁, hx, hy⟩ := hz
  rcases h₀.eq_or_lt with rfl | h₀
  · exact .inl (.inl (Prod.ext (by simpa using hx) (by simpa using hy)))
  rcases h₁.eq_or_lt with rfl | h₁
  · exact .inl (.inr (Prod.ext (by simpa using hx) (by simpa using hy)))
  right
  simp only [corners, hx, hy, toPlane]
  refine h.imp (fun h => ?_) fun h => ?_
  · rw [(round_eq h₀ h₁ h.1).1.1, (round_eq h₀ h₁ h.1).1.2, (round_eq h₀ h₁ h.2).1.1,
      (round_eq h₀ h₁ h.2).1.2]
  · rw [(round_eq h₀ h₁ h.1).2.1, (round_eq h₀ h₁ h.1).2.2, (round_eq h₀ h₁ h.2).2.1,
      (round_eq h₀ h₁ h.2).2.2]

private theorem isPlanar_of_triangular {V : Type*} {G : SimpleGraph V} {f : V → ℤ × ℤ}
    (hf : Function.Injective f) (h : ∀ ⦃v w⦄, G.Adj v w → Near (f v) (f w) ∨ Near (f w) (f v)) :
    G.IsPlanar := by
  refine .inr ⟨fun v => toPlane (f v), fun v w hvw => hf (toPlane_inj.1 hvw),
    fun v w hvw he => hvw.ne (hf (toPlane_inj.1 he)), ?_⟩
  -- A lattice point on an edge is one of its ends.
  have hend : ∀ {v w : V} {p : ℤ × ℤ}, G.Adj v w →
      toPlane p ∈ SimpleGraph.Segment (toPlane (f v)) (toPlane (f w)) → p = f v ∨ p = f w := by
    intro v w p hvw hp
    have hne : f v ≠ f w := hf.ne hvw.ne
    rcases mem_segment (h hvw) hp with hp | hp
    · exact hp.imp toPlane_inj.1 toPlane_inj.1
    · rw [corners_toPlane] at hp
      simp only [Prod.mk.injEq] at hp
      grind
  rintro v w x y hvw hxy hne z ⟨hz, hz'⟩
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases mem_segment (h hvw) hz with he | he
  · refine ⟨he, ?_⟩
    rcases he with rfl | rfl <;> simpa [toPlane_inj] using hend hxy hz'
  · rcases mem_segment (h hxy) hz' with he' | he'
    · refine ⟨?_, he'⟩
      rcases he' with rfl | rfl <;> simpa [toPlane_inj] using hend hvw hz
    · refine absurd ?_ hne
      rw [Set.pair_eq_pair_iff]
      rcases he with he | he <;> rw [he] at he' <;> simp only [Prod.mk.injEq, hf.eq_iff] at he' <;>
        tauto

/-! ### Connected vertex covers as sets of numbers -/

-- `T` is a connected vertex cover with at most `K` elements of the graph with the vertices
-- `0, ..., N - 1` and the edges `E`: every property that spreads along the edges inside of `T`
-- holds for all elements of `T` or for none.
private structure Solves (E : List (ℕ × ℕ)) (N K : ℕ) (T : Finset ℕ) : Prop where
  lt : ∀ v ∈ T, v < N
  card_le : T.card ≤ K
  cover : ∀ e ∈ E, e.1 ∈ T ∨ e.2 ∈ T
  nonempty : T.Nonempty
  spread : ∀ C : ℕ → Prop, (∀ e ∈ E, e.1 ∈ T → e.2 ∈ T → (C e.1 ↔ C e.2)) →
    ∀ u ∈ T, ∀ v ∈ T, C u → C v

variable {E : List (ℕ × ℕ)} {N K : ℕ}

private theorem adj_iff (hE : ∀ e ∈ E, e.1 < e.2) {u v : Fin N} :
    (Graph (N, E, K)).Adj u v ↔ (u.1, v.1) ∈ E ∨ (v.1, u.1) ∈ E := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  refine and_iff_right_of_imp fun h huv => ?_
  subst huv
  exact h.elim (fun h => lt_irrefl _ (hE _ h)) fun h => lt_irrefl _ (hE _ h)

private theorem feasible_iff (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < N) :
    ConnectedVertexCoverPlanarMaxDegreeFourFeasible (N, E, K) ↔ ∃ T, Solves E N K T := by
  have hadj := fun u v => adj_iff (N := N) (K := K) (fun e he => (hE e he).1) (u := u) (v := v)
  constructor
  · rintro ⟨S, hK, hcov, hcon⟩
    have hmem : ∀ v : Fin N, v.1 ∈ S.map Fin.valEmbedding ↔ v ∈ S := fun v =>
      Finset.mem_map' Fin.valEmbedding
    obtain ⟨a⟩ := hcon.nonempty
    refine ⟨S.map Fin.valEmbedding, fun v hv => ?_, by rwa [Finset.card_map], fun e he => ?_,
      ⟨a.1, (hmem _).2 a.2⟩, fun C hC u hu v hv => ?_⟩
    · obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hv
      exact w.2
    · obtain ⟨h₁, h₂⟩ := hE e he
      exact (hcov ((hadj ⟨e.1, h₁.trans h₂⟩ ⟨e.2, h₂⟩).2 (.inl he))).imp (hmem _).2 (hmem _).2
    · obtain ⟨u, hu', rfl⟩ := Finset.mem_map.1 hu
      obtain ⟨v, hv', rfl⟩ := Finset.mem_map.1 hv
      obtain ⟨p⟩ := hcon.preconnected ⟨u, hu'⟩ ⟨v, hv'⟩
      have key : ∀ {x y : (S : Set (Fin N))}, ((Graph (N, E, K)).induce S).Walk x y →
          (C x.1 ↔ C y.1) := by
        intro x y p
        induction p with
        | nil => rfl
        | @cons x w y h _ ih =>
          refine Iff.trans ?_ ih
          have hx := (hmem _).2 x.2
          have hw := (hmem _).2 w.2
          exact ((hadj _ _).1 h).elim (fun h => hC _ h hx hw) fun h => (hC _ h hw hx).symm
      exact (key p).1
  · rintro ⟨T, hT⟩
    refine ⟨T.preimage Fin.val Fin.val_injective.injOn, ?_, fun u v huv => ?_, ?_⟩
    · exact (Finset.card_le_card_of_injOn Fin.val (fun v hv => by simpa using hv)
        Fin.val_injective.injOn).trans hT.card_le
    · simpa using ((hadj u v).1 huv).elim (hT.cover _) fun h => (hT.cover _ h).symm
    · obtain ⟨a, ha⟩ := hT.nonempty
      set S : Finset (Fin N) := T.preimage Fin.val Fin.val_injective.injOn
      have hS : ∀ {v : ℕ} (h : v < N), v ∈ T → (⟨v, h⟩ : Fin N) ∈ (S : Set (Fin N)) :=
        fun h hv => by simpa [S] using hv
      -- The vertices that can be reached from `a`.
      let C : ℕ → Prop := fun w => ∃ (h : w < N) (h' : w ∈ T),
        ((Graph (N, E, K)).induce S).Reachable ⟨_, hS (hT.lt a ha) ha⟩ ⟨_, hS h h'⟩
      have hC : ∀ e ∈ E, e.1 ∈ T → e.2 ∈ T → (C e.1 ↔ C e.2) := fun e he h₁ h₂ => by
        obtain ⟨h, h'⟩ := hE e he
        have hadj := (hadj ⟨e.1, h.trans h'⟩ ⟨e.2, h'⟩).2 (.inl he)
        exact ⟨fun ⟨_, _, hr⟩ => ⟨h', h₂, hr.trans (SimpleGraph.Adj.reachable hadj)⟩,
          fun ⟨_, _, hr⟩ => ⟨h.trans h', h₁, hr.trans (SimpleGraph.Adj.reachable hadj.symm)⟩⟩
      refine (SimpleGraph.connected_iff_exists_forall_reachable _).2
        ⟨⟨_, hS (hT.lt a ha) ha⟩, fun v => ?_⟩
      obtain ⟨_, _, h⟩ := hT.spread C hC a ha v.1.1 (by simpa [S] using v.2)
        ⟨hT.lt a ha, ha, .refl _⟩
      exact h

-- If the edges join `2 k` to `2 k + 1` for all `k < K`, then a vertex cover with at most `K`
-- elements does not contain both of these vertices.
private theorem Solves.not_both {T : Finset ℕ} (hT : Solves E (2 * K) K T)
    (hE : ∀ k < K, (2 * k, 2 * k + 1) ∈ E) {k : ℕ} (h₁ : 2 * k ∈ T) : 2 * k + 1 ∉ T := fun h₂ => by
  have hsub : Finset.range K ⊆ T.image (· / 2) := fun j hj => by
    refine (hT.cover _ (hE j (Finset.mem_range.1 hj))).elim (fun h => ?_) fun h => ?_ <;>
      exact Finset.mem_image.2 ⟨_, h, by omega⟩
  have hcard : (T.image (· / 2)).card = T.card :=
    Finset.card_image_le.antisymm (hT.card_le.trans (by simpa using Finset.card_le_card hsub))
  have := Finset.card_image_iff.1 hcard h₁ h₂ (by omega)
  omega

/-! ### The graph -/

-- The vertex `r < 16` of the tile in row `i` and column `s`, where every row has `L` tiles.
private def vtx (L i s r : ℕ) : ℕ := 16 * (L * i + s) + r

-- The edges inside of every tile, and those that are missing in the last row.
private def tileEdges : List (ℕ × ℕ) :=
  [(0, 1), (2, 3), (2, 4), (2, 12), (4, 5), (4, 6), (6, 7), (8, 9), (8, 10), (10, 11), (10, 14),
    (12, 13), (12, 14), (14, 15)]

private def strandEdges : List (ℕ × ℕ) := [(1, 2), (1, 8), (3, 4), (3, 12)]

-- The edges that start in the tile in row `i < m + 2` and column `s < L`, where `β i s` says
-- whether this tile has the edge `0 8`.
private def edgesFrom (L m : ℕ) (β : ℕ → ℕ → Bool) (i s : ℕ) : List (ℕ × ℕ) :=
  tileEdges.map (fun e => (vtx L i s e.1, vtx L i s e.2)) ++
    ((if i < m + 1 then strandEdges.map (fun e => (vtx L i s e.1, vtx L i s e.2)) ++
      [(vtx L i s 3, vtx L (i + 1) s 0)] else []) ++
    ((if i < m then [(vtx L i s 6, vtx L (i + 1) s 0)] else []) ++
    ((if β i s then [(vtx L i s 0, vtx L i s 8)] else []) ++
    if s + 1 < L ∧ (i < m + 1 ∨ s % 2 = 0) then [(vtx L i s 14, vtx L i (s + 1) 6)] else [])))

private def edges (L m : ℕ) (β : ℕ → ℕ → Bool) : List (ℕ × ℕ) :=
  (List.range (m + 2)).flatMap fun i => (List.range L).flatMap (edgesFrom L m β i)

variable {L m : ℕ} {β : ℕ → ℕ → Bool}

private theorem forall_mem_ite_nil {α : Type*} {c : Prop} [Decidable c] {l : List α}
    {P : α → Prop} : (∀ a ∈ if c then l else [], P a) ↔ (c → ∀ a ∈ l, P a) := by
  split_ifs <;> simp_all

-- What it means that `P` holds for all edges.
private theorem forall_edges {P : ℕ × ℕ → Prop} : (∀ e ∈ edges L m β, P e) ↔
    ∀ i < m + 2, ∀ s < L, (∀ e ∈ tileEdges, P (vtx L i s e.1, vtx L i s e.2)) ∧
      (i < m + 1 → (∀ e ∈ strandEdges, P (vtx L i s e.1, vtx L i s e.2)) ∧
        P (vtx L i s 3, vtx L (i + 1) s 0)) ∧
      (i < m → P (vtx L i s 6, vtx L (i + 1) s 0)) ∧
      (β i s = true → P (vtx L i s 0, vtx L i s 8)) ∧
      (s + 1 < L → i < m + 1 ∨ s % 2 = 0 → P (vtx L i s 14, vtx L i (s + 1) 6)) := by
  simp only [edges, edgesFrom, List.forall_mem_flatMap, List.mem_range, List.forall_mem_append,
    List.forall_mem_map, forall_mem_ite_nil, List.forall_mem_singleton, and_imp]

private theorem vtx_mod {i s r : ℕ} (hr : r < 16) : vtx L i s r % 16 = r := by
  simp only [vtx]; omega

private theorem vtx_div {i s r : ℕ} (hr : r < 16) : vtx L i s r / 16 = L * i + s := by
  simp only [vtx]; omega

private theorem vtx_col {i s r : ℕ} (hs : s < L) (hr : r < 16) : vtx L i s r / 16 % L = s := by
  rw [vtx_div hr, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]

private theorem vtx_lt {M i s r : ℕ} (hi : i < M) (hs : s < L) (hr : r < 16) :
    vtx L i s r < 16 * (L * M) := by
  have := Nat.mul_le_mul_left L (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ] at this
  simp only [vtx]; omega

private theorem vtx_lt_iff {M i s r : ℕ} (hs : s < L) (hr : r < 16) :
    vtx L i s r < 16 * (L * M) ↔ i < M := by
  refine ⟨fun h => ?_, fun hi => vtx_lt hi hs hr⟩
  by_contra hi
  have := Nat.mul_le_mul_left L (Nat.le_of_not_lt hi)
  simp only [vtx] at h
  omega

private theorem exists_vtx {M v : ℕ} (hv : v < 16 * (L * M)) :
    ∃ i < M, ∃ s < L, ∃ r < 16, v = vtx L i s r := by
  have hL : 0 < L := by
    by_contra h
    simp [show L = 0 by omega] at hv
  refine ⟨v / 16 / L, ?_, v / 16 % L, Nat.mod_lt _ hL, v % 16, Nat.mod_lt _ (by decide), ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hL, Nat.mul_comm M]
    omega
  · rw [vtx, Nat.div_add_mod, Nat.div_add_mod]

/-! ### The instance is well formed -/

private theorem edges_lt : ∀ e ∈ edges L m β, e.1 < e.2 ∧ e.2 < 2 * (8 * (L * (m + 2))) := by
  have hlt : ∀ {i s r}, i < m + 2 → s < L → r < 16 → vtx L i s r < 2 * (8 * (L * (m + 2))) :=
    fun hi hs hr => (vtx_lt hi hs hr).trans_eq (by omega)
  have key : ∀ e ∈ tileEdges ++ strandEdges, e.1 < e.2 ∧ e.2 < 16 := by decide
  refine forall_edges.2 fun i hi s hs => ⟨fun e he => ?_, fun hi' => ⟨fun e he => ?_, ?_⟩,
    fun hi' => ?_, fun _ => ?_, fun hs' _ => ?_⟩
  · have h := key e (List.mem_append_left _ he)
    exact ⟨Nat.add_lt_add_left h.1 _, hlt hi hs h.2⟩
  · have h := key e (List.mem_append_right _ he)
    exact ⟨Nat.add_lt_add_left h.1 _, hlt hi hs h.2⟩
  · exact ⟨by simp only [vtx, Nat.mul_succ]; omega, hlt (by omega) hs (by decide)⟩
  · exact ⟨by simp only [vtx, Nat.mul_succ]; omega, hlt (by omega) hs (by decide)⟩
  · exact ⟨by simp only [vtx]; omega, hlt hi hs (by decide)⟩
  · exact ⟨by simp only [vtx]; omega, hlt hi hs' (by decide)⟩

private theorem nodup_edges : (edges L m β).Nodup := by
  -- The first end of an edge determines the tile, and both ends modulo 16 determine the edge.
  have htile : ∀ i s, (edgesFrom L m β i s).Nodup := fun i s => by
    refine List.Nodup.of_map (fun e => (e.1 % 16, e.2 % 16)) ?_
    unfold edgesFrom
    split_ifs <;> simp [tileEdges, strandEdges, vtx_mod]
  have hfst : ∀ i s, ∀ e ∈ edgesFrom L m β i s, e.1 / 16 = L * i + s := fun i s => by
    simp only [edgesFrom, List.forall_mem_append, List.forall_mem_map, forall_mem_ite_nil,
      List.forall_mem_singleton]
    simp [tileEdges, strandEdges, vtx_div]
  refine List.nodup_flatMap.2 ⟨fun i _ => List.nodup_flatMap.2 ⟨fun s _ => htile i s, ?_⟩, ?_⟩
  · refine List.nodup_range.imp fun {s s'} hne e he he' => hne ?_
    have := (hfst i s e he).symm.trans (hfst i s' e he')
    omega
  · refine List.nodup_range.imp fun {i i'} hne e he he' => hne ?_
    obtain ⟨s, hs, he⟩ := List.mem_flatMap.1 he
    obtain ⟨s', hs', he'⟩ := List.mem_flatMap.1 he'
    rw [List.mem_range] at hs hs'
    have h := congrArg (· / L) ((hfst i s e he).symm.trans (hfst i' s' e he'))
    simpa [Nat.mul_add_div (by omega : 0 < L), Nat.div_eq_of_lt hs, Nat.div_eq_of_lt hs'] using h

-- The column and the row of the vertex `r` in the picture of its tile, and the position of a vertex
-- in the picture of the graph, where every tile has four rows and four columns.
private def cell (r : ℕ) : ℕ × ℕ :=
  [(1, 0), (1, 1), (1, 2), (1, 3), (0, 2), (0, 1), (0, 3), (0, 4), (2, 1), (3, 1), (2, 2), (3, 2),
    (2, 3), (2, 4), (3, 3), (3, 4)].getD r (0, 0)

private def pos (L v : ℕ) : ℤ × ℤ :=
  (4 * (v / 16 % L : ℕ) + (cell (v % 16)).1, 4 * (v / 16 / L : ℕ) + (cell (v % 16)).2)

private theorem pos_vtx {i s r : ℕ} (hs : s < L) (hr : r < 16) :
    pos L (vtx L i s r) = (4 * (s : ℤ) + (cell r).1, 4 * (i : ℤ) + (cell r).2) := by
  rw [pos, vtx_mod hr, vtx_col hs hr, vtx_div hr, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs,
    Nat.add_zero]

private theorem pos_inj {M u v : ℕ} (hu : u < 16 * (L * M)) (hv : v < 16 * (L * M))
    (h : pos L u = pos L v) : u = v := by
  obtain ⟨i, -, s, hs, r, hr, rfl⟩ := exists_vtx hu
  obtain ⟨i', -, s', hs', r', hr', rfl⟩ := exists_vtx hv
  have key : ∀ r < 16, (cell r).1 < 4 ∧ ∀ r' < 16, (cell r).1 = (cell r').1 →
      (cell r).2 % 4 = (cell r').2 % 4 → r = r' := by decide
  rw [pos_vtx hs hr, pos_vtx hs' hr', Prod.mk.injEq] at h
  have h₁ := (key r hr).1
  have h₂ := (key r' hr').1
  obtain rfl : r = r' := (key r hr).2 r' hr' (by omega) (by omega)
  obtain rfl : s = s' := by omega
  obtain rfl : i = i' := by omega
  rfl

private theorem near_of_mem : ∀ e ∈ edges L m β,
    Near (pos L e.1) (pos L e.2) ∨ Near (pos L e.2) (pos L e.1) := by
  have key : ∀ e ∈ tileEdges ++ strandEdges, e.1 < 16 ∧ e.2 < 16 ∧
      ((((cell e.1).1 ≤ (cell e.2).1 ∧ (cell e.2).1 ≤ (cell e.1).1 + 1) ∧
        (cell e.1).2 ≤ (cell e.2).2 ∧ (cell e.2).2 ≤ (cell e.1).2 + 1) ∨
      ((cell e.2).1 ≤ (cell e.1).1 ∧ (cell e.1).1 ≤ (cell e.2).1 + 1) ∧
        (cell e.2).2 ≤ (cell e.1).2 ∧ (cell e.1).2 ≤ (cell e.2).2 + 1) := by decide
  have htile : ∀ i s, s < L → ∀ e ∈ tileEdges ++ strandEdges,
      Near (pos L (vtx L i s e.1)) (pos L (vtx L i s e.2)) ∨
        Near (pos L (vtx L i s e.2)) (pos L (vtx L i s e.1)) := fun i s hs e he => by
    obtain ⟨h₁, h₂, h⟩ := key e he
    simp only [pos_vtx hs h₁, pos_vtx hs h₂, Near]
    omega
  refine forall_edges.2 fun i hi s hs => ⟨fun e he => htile i s hs e (List.mem_append_left _ he),
    fun hi' => ⟨fun e he => htile i s hs e (List.mem_append_right _ he), ?_⟩, fun hi' => ?_,
    fun _ => ?_, fun hs' _ => ?_⟩
  · simp [pos_vtx, hs, cell, Near]
    omega
  · simp [pos_vtx, hs, cell, Near]
    omega
  · simp [pos_vtx, hs, cell, Near]
    omega
  · simp [pos_vtx, hs, hs', cell, Near]
    omega

-- The differences between the neighbours of a vertex `r` of a tile and this vertex.
private def offsets (L r : ℕ) : List ℤ :=
  ([[1, 8, 3 - 16 * L, 6 - 16 * L], [-1, 1, 7], [-1, 1, 2, 10], [-1, 1, 9, 16 * L - 3],
    [-2, -1, 1, 2], [-1], [-8, -2, 1, 16 * L - 6], [-1], [-8, -7, 1, 2], [-1], [-2, 1, 4], [-1],
    [-10, -9, 1, 2], [-1], [-4, -2, 1, 8], [-1]] : List (List ℤ)).getD r []

private theorem offsets_of_mem : ∀ e ∈ edges L m β, (e.2 : ℤ) - e.1 ∈ offsets L (e.1 % 16) ∧
    (e.1 : ℤ) - e.2 ∈ offsets L (e.2 % 16) := by
  have key : ∀ e ∈ tileEdges ++ strandEdges, (e.1 < 16 ∧ e.2 < 16) ∧
      (e.2 : ℤ) - e.1 ∈ offsets L e.1 ∧ (e.1 : ℤ) - e.2 ∈ offsets L e.2 := by
    simp [tileEdges, strandEdges, offsets]
  have htile : ∀ i s, ∀ e ∈ tileEdges ++ strandEdges,
      ((vtx L i s e.2 : ℕ) : ℤ) - (vtx L i s e.1 : ℕ) ∈ offsets L (vtx L i s e.1 % 16) ∧
        ((vtx L i s e.1 : ℕ) : ℤ) - (vtx L i s e.2 : ℕ) ∈ offsets L (vtx L i s e.2 % 16) := by
    intro i s e he
    obtain ⟨⟨h₁, h₂⟩, h⟩ := key e he
    rw [vtx_mod h₁, vtx_mod h₂]
    simpa [vtx] using h
  refine forall_edges.2 fun i hi s hs => ⟨fun e he => htile i s e (List.mem_append_left _ he),
    fun hi' => ⟨fun e he => htile i s e (List.mem_append_right _ he), ?_⟩, fun hi' => ?_,
    fun _ => ?_, fun hs' _ => ?_⟩ <;> dsimp only <;> rw [vtx_mod (by decide), vtx_mod (by decide)]
  · simp only [offsets, vtx, Nat.mul_succ]
    simp
    omega
  · simp only [offsets, vtx, Nat.mul_succ]
    simp
    omega
  · simp [offsets, vtx]
  · simp only [offsets, vtx]
    simp
    omega

-- The instance for `m` clauses and `L` literals.
private def inst (L m : ℕ) (β : ℕ → ℕ → Bool) : ConnectedVertexCoverPlanarMaxDegreeFourInstance :=
  (2 * (8 * (L * (m + 2))), edges L m β, 8 * (L * (m + 2)))

private theorem wellFormed_inst (hL : 0 < L) : WellFormed (inst L m β) := by
  have hE := edges_lt (L := L) (m := m) (β := β)
  have hadj := fun u v => adj_iff (N := 2 * (8 * (L * (m + 2)))) (K := 8 * (L * (m + 2)))
    (fun e he => (hE e he).1) (u := u) (v := v)
  refine ⟨⟨nodup_edges, fun e he => ⟨(hE e he).1.trans (hE e he).2, (hE e he).2, (hE e he).1.ne,
    fun h => lt_asymm (hE e he).1 (hE _ h).1⟩⟩, ?_, fun v => ?_, by simp [inst, hL], by
      simp only [inst]; omega⟩
  · refine isPlanar_of_triangular (f := fun v => pos L v.1) (fun u v h => Fin.ext ?_)
      fun u v h => ?_
    · exact pos_inj (M := m + 2) (by have := u.2; simp only [inst] at this; omega)
        (by have := v.2; simp only [inst] at this; omega) h
    · exact ((hadj u v).1 h).elim (near_of_mem _) fun h => (near_of_mem _ h).symm
  · have hlen : ∀ r < 16, (offsets L r).length ≤ 4 := fun r hr => by
      interval_cases r <;> simp [offsets]
    refine (Finset.card_le_card_of_injOn (t := (offsets L (v.1 % 16)).toFinset)
      (fun w => (w.1 : ℤ) - v.1) (fun w hw => ?_) fun w _ w' _ h => Fin.ext ?_).trans
        ((List.toFinset_card_le _).trans (hlen _ (Nat.mod_lt _ (by decide))))
    · rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw
      rw [Finset.mem_coe, List.mem_toFinset]
      exact ((hadj v w).1 hw).elim (fun h => (offsets_of_mem _ h).1) fun h => (offsets_of_mem _ h).2
    · dsimp only at h
      omega

/-! ### From a connected vertex cover to an assignment -/

private theorem pair_mem : ∀ k < 8 * (L * (m + 2)), (2 * k, 2 * k + 1) ∈ edges L m β := by
  intro k hk
  obtain ⟨i, hi, s, hs, r, hr, h⟩ := exists_vtx (L := L) (M := m + 2) (v := 2 * k) (by omega)
  have key : ∀ r < 16, r % 2 = 0 → (r, r + 1) ∈ tileEdges := by decide
  rw [h]
  exact (forall_edges.1 (fun e he => he) i hi s hs).1 (r, r + 1)
    (key r hr (by simp only [vtx] at h; omega))

-- An edge that starts at an odd vertex starts at a vertex `1` or `3` above the last row, and an
-- edge that ends at an odd vertex belongs to the perfect matching.
private theorem odd_edge : ∀ e ∈ edges L m β,
    (e.1 % 2 = 1 → e.1 % 16 < 4 ∧ e.1 < 16 * (L * (m + 1))) ∧ (e.2 % 2 = 1 → e.2 = e.1 + 1) := by
  have h₁ : ∀ e ∈ tileEdges, e.1 % 2 = 0 ∧ (e.2 % 2 = 1 → e.2 = e.1 + 1) := by decide
  have h₂ : ∀ e ∈ strandEdges, e.1 < 4 ∧ e.2 % 2 = 0 := by decide
  refine forall_edges.2 fun i hi s hs => ⟨fun e he => ?_, fun hi' => ⟨fun e he => ?_, ?_⟩,
    fun hi' => ?_, fun _ => ?_, fun hs' _ => ?_⟩
  · have := h₁ e he
    simp only [vtx]
    omega
  · have := h₂ e he
    refine ⟨fun _ => ⟨by rw [vtx_mod (by omega)]; exact this.1, vtx_lt hi' hs (by omega)⟩, ?_⟩
    simp only [vtx]
    omega
  · refine ⟨fun _ => ⟨by rw [vtx_mod (by decide)]; decide, vtx_lt hi' hs (by decide)⟩, ?_⟩
    simp only [vtx]
    omega
  all_goals simp only [vtx]; omega

-- `T` is a connected vertex cover of the instance within the bound.
private abbrev Tight (L m : ℕ) (β : ℕ → ℕ → Bool) (T : Finset ℕ) : Prop :=
  Solves (edges L m β) (2 * (8 * (L * (m + 2)))) (8 * (L * (m + 2))) T

variable {T : Finset ℕ}

private theorem mem_iff (hT : Tight L m β T) {i s k : ℕ} (hi : i < m + 2) (hs : s < L)
    (hk : k < 8) : vtx L i s (2 * k) ∈ T ↔ vtx L i s (2 * k + 1) ∉ T := by
  have h : vtx L i s (2 * k) = 2 * (8 * (L * i + s) + k) := by simp only [vtx]; omega
  have hlt := vtx_lt hi hs (show 2 * k < 16 by omega)
  have hsucc : vtx L i s (2 * k + 1) = 2 * (8 * (L * i + s) + k) + 1 := by
    simp only [vtx]; omega
  rw [h, hsucc]
  exact ⟨hT.not_both pair_mem, fun h' => (hT.cover _ (pair_mem _ (by omega))).resolve_right h'⟩

-- The neighbour of a leaf belongs to `T`.
private theorem mem_of_leaf (hT : Tight L m β T) {i s k : ℕ} (hi : i < m + 2) (hs : s < L)
    (hk : k < 8) (h : 2 ≤ k ∨ i = m + 1) : vtx L i s (2 * k) ∈ T := by
  by_contra hmem
  have hleaf := not_not.1 (fun h' => hmem ((mem_iff hT hi hs hk).2 h'))
  have hmod := vtx_mod (L := L) (i := i) (s := s) (show 2 * k + 1 < 16 by omega)
  have hlast : i = m + 1 → 16 * (L * (m + 1)) ≤ vtx L i s (2 * k + 1) := fun h' =>
    Nat.le_of_not_lt fun h'' => by
      have := (vtx_lt_iff hs (by omega)).1 h''
      omega
  have hpos : ∀ M, 0 < L * (M + 1) := fun M => Nat.mul_pos (by omega) (Nat.succ_pos M)
  have h₀ := hpos m
  -- Otherwise the leaf would be the only element of `T`.
  have key := hT.spread (· = vtx L i s (2 * k + 1)) (fun e he h₁ h₂ => ?_) _ hleaf
  · rcases hT.cover _ (pair_mem 0 (Nat.mul_pos (by decide) (hpos (m + 1)))) with h' | h' <;>
      have := key _ h' rfl <;> omega
  · obtain ⟨h₃, h₄⟩ := odd_edge e he
    constructor
    · intro h'
      rw [h'] at h₃
      omega
    · intro h'
      have := h₄ (by omega)
      have : e.1 = vtx L i s (2 * k) := by simp only [vtx] at h' ⊢; omega
      exact absurd (this ▸ h₁) hmem

-- With the vertex `0` of a tile, `T` contains the vertex `2` in the row `m` of the same column.
private theorem mem_down (hT : Tight L m β T) {i s : ℕ} (hi : i < m + 1) (hs : s < L)
    (h : vtx L i s 0 ∈ T) : vtx L m s 2 ∈ T := by
  have key : ∀ i < m + 1, vtx L i s 0 ∈ T → vtx L i s 2 ∈ T := fun i hi h =>
    (hT.cover _ (((forall_edges.1 (fun e he => he) i (by omega) s hs).2.1 hi).1 (1, 2)
      (by decide))).resolve_left ((mem_iff hT (k := 0) (by omega) hs (by decide)).1 h)
  induction Nat.le_of_lt_succ hi using Nat.decreasingInduction with
  | self => exact key m (by omega) h
  | of_succ i him ih =>
    refine ih (by omega) ((hT.cover _ ((forall_edges.1 (fun e he => he) i (by omega) s hs).2.1
      (by omega)).2).resolve_left ?_)
    exact (mem_iff hT (k := 1) (by omega) hs (by decide)).1 (key i (by omega) h)

-- For every clause, `T` contains the vertex `0` of the tile of one of its literals.
private theorem exists_literal (hT : Tight L m β T) {i : ℕ} (hi : i < m) (hL : 0 < L) :
    ∃ s < L, β (i + 1) s = true ∧ vtx L (i + 1) s 0 ∈ T := by
  by_contra! hcon
  -- The vertices in the rows above, and the vertices `0` in the row of the clause.
  let C : ℕ → Prop := fun v => v < 16 * (L * (i + 1)) ∨ v < 16 * (L * (i + 2)) ∧ v % 16 = 0
  have hC : ∀ {i' s r}, s < L → r < 16 → (C (vtx L i' s r) ↔ i' < i + 1 ∨ i' < i + 2 ∧ r = 0) :=
    fun hs hr => by simp only [C, vtx_lt_iff hs hr, vtx_mod hr]
  have h := hT.spread C (forall_edges.2 fun i' hi' s hs => ⟨fun e he h₁ h₂ => ?_, fun hi' =>
    ⟨fun e he _ _ => ?_, fun _ _ => ?_⟩, fun hi' _ _ => ?_, fun hβ h₁ _ => ?_, fun hs' _ _ _ => ?_⟩)
    _ (mem_of_leaf hT (i := 0) (k := 3) (by omega) hL (by decide) (by omega)) _
    (mem_of_leaf hT (i := i + 1) (k := 3) (by omega) hL (by decide) (by omega))
  · rw [hC hL (by decide), hC hL (by decide)] at h
    omega
  · have key : ∀ e ∈ tileEdges, e.1 < 16 ∧ e.2 < 16 ∧ e.2 ≠ 0 ∧ (e.1 = 0 → e.2 = 1) := by decide
    obtain ⟨h₃, h₄, h₅, h₆⟩ := key e he
    have h₇ := mem_iff hT (k := 0) hi' hs (by decide)
    rw [hC hs h₃, hC hs h₄]
    have : e.1 ≠ 0 := fun h => by
      rw [h] at h₁
      rw [h₆ h] at h₂
      exact h₇.1 h₁ h₂
    omega
  · have key : ∀ e ∈ strandEdges, e.1 < 16 ∧ e.2 < 16 ∧ e.1 ≠ 0 ∧ e.2 ≠ 0 := by decide
    obtain ⟨h₃, h₄, h₅, h₆⟩ := key e he
    rw [hC hs h₃, hC hs h₄]
    omega
  · rw [hC hs (by decide), hC hs (by decide)]
    omega
  · rw [hC hs (by decide), hC hs (by decide)]
    omega
  · rw [hC hs (by decide), hC hs (by decide)]
    have : i' ≠ i + 1 := by
      rintro rfl
      exact hcon s hs hβ h₁
    omega
  · rw [hC hs (by decide), hC hs' (by decide)]
    omega

-- For every variable `j`, `T` contains the vertex `3` in the row `m` of one of its literals.
private theorem exists_false (hT : Tight L m β T) {j : ℕ} (hj : 2 * j + 1 < L) :
    ∃ s, s / 2 = j ∧ vtx L m s 3 ∈ T := by
  by_contra! hcon
  -- The vertices of the two tiles of the variable in the last row.
  let C : ℕ → Prop := fun v => ¬ v < 16 * (L * (m + 1)) ∧ v / 16 % L / 2 = j
  have hC : ∀ {i s r}, s < L → r < 16 → (C (vtx L i s r) ↔ ¬ i < m + 1 ∧ s / 2 = j) :=
    fun hs hr => by simp only [C, vtx_lt_iff hs hr, vtx_col hs hr]
  have h := hT.spread C (forall_edges.2 fun i hi s hs => ⟨fun e he _ _ => ?_, fun hi' =>
    ⟨fun e he _ _ => ?_, fun h₁ _ => ?_⟩, fun hi' _ _ => ?_, fun _ _ _ => ?_, fun hs' _ _ _ => ?_⟩)
    _ (mem_of_leaf hT (i := m + 1) (s := 2 * j) (k := 3) (by omega) (by omega) (by decide)
      (by omega)) _ (mem_of_leaf hT (i := 0) (s := 2 * j) (k := 3) (by omega) (by omega) (by decide)
        (by omega))
  · rw [hC (by omega) (by decide), hC (by omega) (by decide)] at h
    omega
  · have key : ∀ e ∈ tileEdges, e.1 < 16 ∧ e.2 < 16 := by decide
    rw [hC hs (key e he).1, hC hs (key e he).2]
  · have key : ∀ e ∈ strandEdges, e.1 < 16 ∧ e.2 < 16 := by decide
    rw [hC hs (key e he).1, hC hs (key e he).2]
  · rw [hC hs (by decide), hC hs (by decide)]
    have : i = m → s / 2 ≠ j := by
      rintro rfl h
      exact hcon s h h₁
    omega
  · rw [hC hs (by decide), hC hs (by decide)]
    omega
  · rw [hC hs (by decide), hC hs (by decide)]
  · rw [hC hs (by decide), hC hs' (by decide)]
    omega

-- The truth value of the literal `s` under the assignment `α`.
private def truth (α : ℕ → Bool) (s : ℕ) : Bool := α (s / 2) == decide (s % 2 = 0)

private theorem exists_assignment {n : ℕ} (hT : Tight (2 * n) m β T) (hn : 0 < n) :
    ∃ α : ℕ → Bool, ∀ i < m, ∃ s < 2 * n, β (i + 1) s = true ∧ truth α s = true := by
  classical
  refine ⟨fun j => decide (vtx (2 * n) m (2 * j) 2 ∈ T), fun i hi => ?_⟩
  obtain ⟨s, hs, hβ, h⟩ := exists_literal hT hi (by omega)
  refine ⟨s, hs, hβ, ?_⟩
  have h := mem_down hT (by omega) hs h
  rcases Nat.even_or_odd' s with ⟨j, rfl | rfl⟩
  · simp [truth, h]
  · obtain ⟨s, rfl, h'⟩ := exists_false hT hs
    have h₃ := fun s hs => mem_iff hT (i := m) (s := s) (k := 1) (by omega) hs (by decide)
    obtain h₄ | h₄ : s = 2 * (s / 2) + 1 ∨ s = 2 * (s / 2) := by omega
    · rw [← h₄] at h hs
      exact absurd h' ((h₃ _ hs).1 h)
    · rw [h₄] at h'
      have : vtx (2 * n) m (2 * (s / 2)) 2 ∉ T := fun h => (h₃ _ (by omega)).1 h h'
      simp [truth, this, show (2 * (s / 2) + 1) / 2 = s / 2 by omega]

/-! ### From an assignment to a connected vertex cover -/

-- Whether the vertex `r` of a tile is chosen, where `p` says whether the tile lies above the last
-- row, and `b` is the truth value of its literal.
private def pick (p b : Bool) (r : ℕ) : Bool := (r % 2 == 0) == (b || !(p && decide (r < 4)))

-- The vertices that the assignment `α` chooses.
private def chosen (L m : ℕ) (α : ℕ → Bool) : Finset ℕ :=
  (Finset.range (2 * (8 * (L * (m + 2))))).filter fun v =>
    pick (decide (v < 16 * (L * (m + 1)))) (truth α (v / 16 % L)) (v % 16) = true

variable {α : ℕ → Bool}

private theorem mem_chosen {i s r : ℕ} (hi : i < m + 2) (hs : s < L) (hr : r < 16) :
    vtx L i s r ∈ chosen L m α ↔ pick (decide (i < m + 1)) (truth α s) r = true := by
  have := vtx_lt hi hs hr
  rw [chosen, Finset.mem_filter, Finset.mem_range, vtx_mod hr, vtx_col hs hr,
    decide_eq_decide.2 (vtx_lt_iff hs hr)]
  exact and_iff_right (by omega)

private theorem card_chosen_le : (chosen L m α).card ≤ 8 * (L * (m + 2)) := by
  -- Only one of the vertices `2 k` and `2 k + 1` is chosen.
  have hpick : ∀ p b, ∀ r < 16, r % 2 = 0 → pick p b (r + 1) = !pick p b r := by decide
  have key : ∀ k, 2 * k ∈ chosen L m α → 2 * k + 1 ∉ chosen L m α := fun k h h' => by
    have h := (Finset.mem_filter.1 h).2
    have h' := (Finset.mem_filter.1 h').2
    rw [show (2 * k + 1) / 16 = 2 * k / 16 by omega,
      show (2 * k + 1) % 16 = 2 * k % 16 + 1 by omega, hpick _ _ _ (by omega) (by omega),
      decide_eq_decide.2 (show 2 * k + 1 < 16 * (L * (m + 1)) ↔ 2 * k < 16 * (L * (m + 1)) by
        omega), h] at h'
    cases h'
  refine (Finset.card_le_card_of_injOn (t := Finset.range (8 * (L * (m + 2)))) (· / 2)
    (fun v hv => ?_) fun v hv w hw h => ?_).trans (Finset.card_range _).le
  · have := Finset.mem_range.1 (Finset.mem_filter.1 hv).1
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  · dsimp only at h
    rw [Finset.mem_coe] at hv hw
    rcases Nat.even_or_odd' v with ⟨k, rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' w with ⟨l, rfl | rfl⟩ <;> obtain rfl : k = l := by omega
    · rfl
    · exact absurd hw (key k hv)
    · exact absurd hv (key k hw)
    · rfl

-- The property `C` spreads along the edges between chosen vertices.
private def Spreads (L m : ℕ) (β : ℕ → ℕ → Bool) (α : ℕ → Bool) (C : ℕ → Prop) : Prop :=
  ∀ e ∈ edges L m β, e.1 ∈ chosen L m α → e.2 ∈ chosen L m α → (C e.1 ↔ C e.2)

variable {C : ℕ → Prop}

-- The chosen vertices of a tile except possibly its vertex `0` are joined inside of the tile.
private theorem Spreads.tile (hC : Spreads L m β α C) {i s r : ℕ} (hi : i < m + 2) (hs : s < L)
    (hr : r < 16) (hr₀ : r ≠ 0) (h : pick (decide (i < m + 1)) (truth α s) r = true) :
    C (vtx L i s r) ↔ C (vtx L i s 6) := by
  have htile := (forall_edges.1 hC i hi s hs).1
  have hstrand := (forall_edges.1 hC i hi s hs).2.1
  simp only [tileEdges, strandEdges, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true, mem_chosen hi hs, Nat.reduceLT] at htile hstrand
  by_cases hp : i < m + 1 <;> cases hb : truth α s <;>
    simp [pick, hp, hb] at htile hstrand h <;> interval_cases r <;> grind

private theorem Spreads.link (hC : Spreads L m β α C) {i s : ℕ} (hi : i < m + 2) (hs : s < L)
    (hβ : β i s = true) (h : pick (decide (i < m + 1)) (truth α s) 0 = true) :
    C (vtx L i s 0) ↔ C (vtx L i s 6) := by
  have h₈ : ∀ p b, pick p b 8 = true := by decide
  exact ((forall_edges.1 hC i hi s hs).2.2.2.1 hβ ((mem_chosen hi hs (by decide)).2 h)
    ((mem_chosen hi hs (by decide)).2 (h₈ _ _))).trans
      (hC.tile hi hs (by decide) (by decide) (h₈ _ _))

private theorem Spreads.next (hC : Spreads L m β α C) {i s : ℕ} (hi : i < m + 2) (hs : s + 1 < L)
    (h : i < m + 1 ∨ s % 2 = 0) : C (vtx L i s 6) ↔ C (vtx L i (s + 1) 6) := by
  have h₆ : ∀ p b, pick p b 6 = true ∧ pick p b 14 = true := by decide
  exact (hC.tile hi (by omega) (by decide) (by decide) (h₆ _ _).2).symm.trans
    ((forall_edges.1 hC i hi s (by omega)).2.2.2.2 hs h
      ((mem_chosen hi (by omega) (by decide)).2 (h₆ _ _).2)
        ((mem_chosen hi hs (by decide)).2 (h₆ _ _).1))

private theorem Spreads.row (hC : Spreads L m β α C) {i s : ℕ} (hi : i < m + 1) (hs : s < L) :
    C (vtx L i s 6) ↔ C (vtx L i 0 6) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [← hC.next (by omega) hs (.inl hi), ih (by omega)]

-- The vertex `0` of a true literal is joined to the tile above.
private theorem Spreads.up (hC : Spreads L m β α C) {i s : ℕ} (hi : i < m) (hs : s < L)
    (h : truth α s = true) : C (vtx L (i + 1) s 0) ↔ C (vtx L i s 6) := by
  have h₆ : ∀ p b, pick p b 6 = true ∧ pick p true 0 = true := by decide
  exact ((forall_edges.1 hC i (by omega) s hs).2.2.1 hi
    ((mem_chosen (by omega) hs (by decide)).2 (h₆ _ _).1)
      ((mem_chosen (by omega) hs (by decide)).2 (by rw [h]; exact (h₆ _ true).2))).symm

-- If every clause has a true literal, then all rows but the last are joined.
private theorem Spreads.rows (hC : Spreads L m β α C)
    (hα : ∀ i < m, ∃ s < L, β (i + 1) s = true ∧ truth α s = true) {i s : ℕ} (hi : i < m + 1)
    (hs : s < L) : C (vtx L i s 6) ↔ C (vtx L 0 0 6) := by
  induction i generalizing s with
  | zero => exact hC.row hi hs
  | succ i ih =>
    obtain ⟨s', hs', hβ, h⟩ := hα i (by omega)
    have h₀ : ∀ p, pick p true 0 = true := by decide
    rw [hC.row hi hs, ← hC.row hi hs', ← hC.link (by omega) hs' hβ (by rw [h]; exact h₀ _),
      hC.up (by omega) hs' h, ih (by omega) hs']

-- The false literal of a variable joins its two tiles in the last row to the row above.
private theorem Spreads.last {n : ℕ} (hC : Spreads (2 * n) m β α C)
    (hβ : ∀ s < 2 * n, β (m + 1) s = true) {s : ℕ} (hs : s < 2 * n) :
    ∃ s' < 2 * n, C (vtx (2 * n) (m + 1) s 6) ↔ C (vtx (2 * n) m s' 6) := by
  have h₀ : ∀ b, pick false b 0 = true ∧ pick true false 3 = true := by decide
  have key : ∀ s < 2 * n, truth α s = false →
      (C (vtx (2 * n) (m + 1) s 6) ↔ C (vtx (2 * n) m s 6)) := fun s hs hb => by
    have h₁ : pick (decide (m < m + 1)) (truth α s) 3 = true := by
      rw [hb, decide_eq_true (Nat.lt_succ_self m)]
      exact (h₀ true).2
    have h₂ : pick (decide (m + 1 < m + 1)) (truth α s) 0 = true := by
      rw [decide_eq_false (Nat.lt_irrefl _)]
      exact (h₀ _).1
    rw [← hC.link (by omega) hs (hβ s hs) h₂, ← hC.tile (by omega) hs (by decide) (by decide) h₁]
    exact (((forall_edges.1 hC m (by omega) s hs).2.1 (by omega)).2
      ((mem_chosen (by omega) hs (by decide)).2 h₁)
        ((mem_chosen (by omega) hs (by decide)).2 h₂)).symm
  cases hb : truth α s with
  | false => exact ⟨s, hs, key s hs hb⟩
  | true =>
    rcases Nat.even_or_odd' s with ⟨j, rfl | rfl⟩
    · refine ⟨2 * j + 1, by omega, ?_⟩
      rw [hC.next (by omega) (by omega) (.inr (by omega))]
      refine key _ (by omega) ?_
      simpa [truth, show (2 * j + 1) / 2 = j by omega] using hb
    · refine ⟨2 * j, by omega, ?_⟩
      rw [← hC.next (by omega) (by omega) (.inr (by omega))]
      refine key _ (by omega) ?_
      simpa [truth, show (2 * j + 1) / 2 = j by omega] using hb

private theorem solves_chosen {n : ℕ} (hn : 0 < n)
    (hβ : ∀ s < 2 * n, β 0 s = true ∧ β (m + 1) s = true)
    (hα : ∀ i < m, ∃ s < 2 * n, β (i + 1) s = true ∧ truth α s = true) :
    Tight (2 * n) m β (chosen (2 * n) m α) := by
  have h₀ : ∀ p b, ∀ r < 16, r % 2 = 0 → 4 ≤ r → pick p b r = true := by decide
  refine ⟨fun v hv => Finset.mem_range.1 (Finset.mem_filter.1 hv).1, card_chosen_le,
    forall_edges.2 fun i hi s hs => ?_, ⟨_, (mem_chosen (i := 0) (s := 0) (r := 6) (by omega)
      (by omega) (by decide)).2 (h₀ _ _ _ (by decide) (by decide) (by decide))⟩,
    fun C hC u hu v hv => ?_⟩
  · -- Every edge has a chosen end.
    have h₁ : ∀ p b, ∀ e ∈ tileEdges, (e.1 < 16 ∧ e.2 < 16) ∧ (pick p b e.1 = true ∨
      pick p b e.2 = true) := by decide
    have h₂ : ∀ p b, p = true → ∀ e ∈ strandEdges, (e.1 < 16 ∧ e.2 < 16) ∧
      (pick p b e.1 = true ∨ pick p b e.2 = true) := by decide
    have h₃ : ∀ p p' b, p = true → pick p b 3 = true ∨ pick p' b 0 = true := by decide
    refine ⟨fun e he => ?_, fun hi' => ⟨fun e he => ?_, ?_⟩, fun hi' => .inl ?_, fun _ => .inr ?_,
      fun hs' _ => .inl ?_⟩
    · obtain ⟨⟨h, h'⟩, h''⟩ := h₁ (decide (i < m + 1)) (truth α s) e he
      exact h''.imp (mem_chosen hi hs h).2 (mem_chosen hi hs h').2
    · obtain ⟨⟨h, h'⟩, h''⟩ := h₂ _ (truth α s) (decide_eq_true hi') e he
      exact h''.imp (mem_chosen hi hs h).2 (mem_chosen hi hs h').2
    · exact (h₃ _ _ _ (decide_eq_true hi')).imp (mem_chosen hi hs (by decide)).2
        (mem_chosen (by omega) hs (by decide)).2
    all_goals exact (mem_chosen hi hs (by decide)).2 (h₀ _ _ _ (by decide) (by decide) (by decide))
  · have hC : Spreads (2 * n) m β α C := hC
    have h₆ : ∀ i < m + 2, ∀ s < 2 * n,
        (C (vtx (2 * n) i s 6) ↔ C (vtx (2 * n) 0 0 6)) := fun i hi s hs => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hC.rows hα hi hs
      · obtain ⟨s', hs', h⟩ := hC.last (fun s hs => (hβ s hs).2) hs
        exact h.trans (hC.rows hα (Nat.lt_succ_self m) hs')
    have key : ∀ v ∈ chosen (2 * n) m α, C v ↔ C (vtx (2 * n) 0 0 6) := fun v hv => by
      obtain ⟨i, hi, s, hs, r, hr, rfl⟩ := exists_vtx (L := 2 * n) (M := m + 2) (v := v)
        (by have := Finset.mem_range.1 (Finset.mem_filter.1 hv).1; omega)
      have hv := (mem_chosen hi hs hr).1 hv
      by_cases hr₀ : r = 0
      · subst hr₀
        by_cases hβ' : β i s = true
        · rw [hC.link hi hs hβ' hv, h₆ i hi s hs]
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := i) fun h => hβ' (h ▸ (hβ s hs).1)
          have hi' : i < m := by
            by_contra h
            exact hβ' (show i = m by omega ▸ (hβ s hs).2)
          have hb : ∀ b, pick true b 0 = true → b = true := by decide
          rw [decide_eq_true (by omega)] at hv
          exact (hC.up hi' hs (hb _ hv)).trans (h₆ i (by omega) s hs)
      · rw [hC.tile hi hs hr hr₀ hv, h₆ i hi s hs]
    rw [key u hu, key v hv]
    exact id

private theorem feasible_inst_iff {n : ℕ} (hn : 0 < n)
    (hβ : ∀ s < 2 * n, β 0 s = true ∧ β (m + 1) s = true) :
    ConnectedVertexCoverPlanarMaxDegreeFourFeasible (inst (2 * n) m β) ↔
      ∃ α : ℕ → Bool, ∀ i < m, ∃ s < 2 * n, β (i + 1) s = true ∧ truth α s = true :=
  (feasible_iff edges_lt).trans
    ⟨fun ⟨_, hT⟩ => exists_assignment hT hn, fun ⟨_, hα⟩ => ⟨_, solves_chosen hn hβ hα⟩⟩

/-! ### The reduction -/

-- The formula `w` has `w.length / 2` variables. This is the number of literals of these variables
-- and of one more variable, so that there is always a tile.
private def literals (w : List Bool) : ℕ := 2 * (w.length / 2 + 1)

-- The number of clauses of the formula `w`. If there are `n` variables and `m > 0` clauses, then
-- `padDense w` is the bit string `1ⁿ 0 1ᵐ 0 v`, where the bit `2 n i + s` of `v` says whether the
-- clause `i` contains the literal `s`. If there is no clause, it is empty.
private def clauses (w : List Bool) : ℕ :=
  ((padDense w).length - (w.length / 2 + 2)) / (2 * (w.length / 2) + 1)

-- Whether the tile in row `i` and column `s` has the edge `0 8`.
private def occurs (w : List Bool) (i s : ℕ) : Bool :=
  decide (i = 0) || decide (clauses w < i) || decide (s < 2 * (w.length / 2)) &&
    (padDense w).getD (w.length / 2 + clauses w + 2 + ((i - 1) * (2 * (w.length / 2)) + s)) false

private def reduce (w : List Bool) : ConnectedVertexCoverPlanarMaxDegreeFourInstance :=
  inst (literals w) (clauses w) (occurs w)

section Raw

variable {γ δ : Type} [BitstringEncoding γ] [BitstringEncoding δ]

private theorem raw_if {c : γ → Prop} [DecidablePred c] {f g : γ → δ}
    (hc : PolyRaw fun a => decide (c a)) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => if c a then f a else g a :=
  (hc.ite hf hg).congr fun a => by simp

private theorem raw_vtx {L i s r : γ → ℕ} (hL : PolyRaw L) (hi : PolyRaw i) (hs : PolyRaw s)
    (hr : PolyRaw r) : PolyRaw fun a => vtx (L a) (i a) (s a) (r a) :=
  ((PolyRaw.const 16).natMul ((hL.natMul hi).natAdd hs)).natAdd hr

end Raw

private theorem raw_reduce : PolyRaw reduce := by
  have hvars : PolyRaw fun w : List Bool => w.length / 2 := PolyRaw.length.natDiv (.const 2)
  have hpad : PolyRaw padDense := .of_bits isPolyTime_padDense
  have hL : PolyRaw literals := (PolyRaw.const 2).natMul (hvars.natAdd (.const 1))
  have hm : PolyRaw clauses := ((hpad.comp .length).natSub (hvars.natAdd (.const 2))).natDiv
    (((PolyRaw.const 2).natMul hvars).natAdd (.const 1))
  -- The tile in row `q.1.2` and column `q.2` for the formula `q.1.1`.
  have hw : PolyRaw fun q : (List Bool × ℕ) × ℕ => q.1.1 := PolyRaw.fst.comp .fst
  have hi : PolyRaw fun q : (List Bool × ℕ) × ℕ => q.1.2 := PolyRaw.fst.comp .snd
  have hs : PolyRaw fun q : (List Bool × ℕ) × ℕ => q.2 := .snd
  have hocc : PolyRaw fun q : (List Bool × ℕ) × ℕ => occurs q.1.1 q.1.2 q.2 := by
    have hget : PolyRaw fun p : List Bool × ℕ => p.1.getD p.2 false :=
      (PolyRaw.dropTakeOne.comp (.of_bits (FrameLoop.polyHead polyId))).congr fun p => by
        simp [List.headD_eq_head?_getD, List.head?_eq_getElem?]
    have hbits := (PolyRaw.const (α := (List Bool × ℕ) × ℕ) 2).natMul (hw.comp hvars)
    have hpos := (((hw.comp hvars).natAdd (hw.comp hm)).natAdd (.const 2)).natAdd
      (((hi.natSub (.const 1)).natMul hbits).natAdd hs)
    exact (((hi.pair (.const 0)).comp .natEq).boolOp (· || ·)
      (((hw.comp hm).pair hi).comp .natLt)).boolOp (· || ·)
        (((hs.pair hbits).comp .natLt).boolOp (· && ·) (((hw.comp hpad).pair hpos).comp hget))
  have htile : PolyRaw fun q : (List Bool × ℕ) × ℕ =>
      edgesFrom (literals q.1.1) (clauses q.1.1) (occurs q.1.1) q.1.2 q.2 := by
    have hL := hw.comp hL
    have hm := hw.comp hm
    have hv : ∀ r, PolyRaw fun q : (List Bool × ℕ) × ℕ => vtx (literals q.1.1) q.1.2 q.2 r :=
      fun r => raw_vtx hL hi hs (.const r)
    have hdown := raw_vtx hL (hi.natAdd (.const 1)) hs (.const 0)
    have hmap : ∀ l : List (ℕ × ℕ), PolyRaw fun q : (List Bool × ℕ) × ℕ => l.map fun e =>
        (vtx (literals q.1.1) q.1.2 q.2 e.1, vtx (literals q.1.1) q.1.2 q.2 e.2) := fun l => by
      have hfst : ∀ {f : (List Bool × ℕ) × ℕ → ℕ}, PolyRaw f →
          PolyRaw fun a : ((List Bool × ℕ) × ℕ) × (ℕ × ℕ) => f a.1 := fun hf => PolyRaw.fst.comp hf
      exact (PolyRaw.const l).listMap (f := fun q e => _)
        ((raw_vtx (hfst hL) (hfst hi) (hfst hs) (PolyRaw.snd.comp .fst)).pair
          (raw_vtx (hfst hL) (hfst hi) (hfst hs) (PolyRaw.snd.comp .snd)))
    have hrow := (hi.pair (hm.natAdd (.const 1))).comp .natLt
    have heven : PolyRaw fun q : (List Bool × ℕ) × ℕ => decide (q.2 % 2 = 0) :=
      (((hs.pair (.const 2)).comp BinaryNatArith.natMod_raw).pair (.const 0)).comp .natEq
    refine (hmap tileEdges).append (.append (raw_if hrow ((hmap strandEdges).append
      (.singleton ((hv 3).pair hdown))) .nil) (.append (raw_if ((hi.pair hm).comp .natLt)
        (.singleton ((hv 6).pair hdown)) .nil) (.append (hocc.ite
          (.singleton ((hv 0).pair (hv 8))) .nil) (raw_if ?_ (.singleton ((hv 14).pair
            (raw_vtx hL hi (hs.natAdd (.const 1)) (.const 6)))) .nil))))
    exact ((((hs.natAdd (.const 1)).pair hL).comp .natLt).boolOp (· && ·)
      (hrow.boolOp (· || ·) heven)).congr fun q => by simp
  -- The numbers of rows and columns are bounded by polynomials in the length of the formula.
  have hrows : PolyRaw fun w => List.range (clauses w + 2) := by
    obtain ⟨p, hp⟩ := ComplexityTheory.IsPolyTime.length_bound isPolyTime_padDense
    refine .range (hm.natAdd (.const 2)) (p + 2) fun w => ?_
    have h₁ : clauses w ≤ (padDense w).length := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    have h₂ := TM2Composition.eval_mono p (PolyRaw.length_le_encode_list w)
    have h₃ := hp w
    simp only [Polynomial.eval_add, Polynomial.eval_ofNat]
    omega
  have hcols : PolyRaw fun w => List.range (literals w) := by
    refine .range hL (Polynomial.X + 2) fun w => ?_
    have := PolyRaw.length_le_encode_list w
    simp only [literals, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  have hedges : PolyRaw fun w => edges (literals w) (clauses w) (occurs w) :=
    hrows.listFlatMap (f := fun w i => (List.range (literals w)).flatMap
      (edgesFrom (literals w) (clauses w) (occurs w) i))
        ((PolyRaw.fst.comp hcols).listFlatMap (f := fun p s => _) htile)
  have hK := (PolyRaw.const 8).natMul (hL.natMul (hm.natAdd (.const 2)))
  exact ((PolyRaw.const 2).natMul hK).pair (hedges.pair hK)

private theorem length_paddedBits {n : ℕ} {φ : CNF} (h : ∀ c ∈ φ, c.length ≤ n) :
    (paddedBits n φ).length = φ.length * (2 * n) := by
  induction φ with
  | nil => simp [paddedBits]
  | cons c φ ih =>
    rw [paddedBits, List.flatMap_cons, List.length_append,
      length_padClause (h c List.mem_cons_self), ← paddedBits,
      ih fun c hc => h c (List.mem_cons_of_mem _ hc), List.length_cons, Nat.add_mul, Nat.one_mul,
      Nat.add_comm]

-- The bits of the clauses follow a prefix of `padDense w`.
private theorem exists_prefix {w : List Bool} (h : decodeCNF w ≠ []) :
    ∃ u : List Bool, u.length = w.length / 2 + (decodeCNF w).length + 2 ∧
      padDense w = u ++ paddedBits (w.length / 2) (decodeCNF w) :=
  ⟨List.replicate (w.length / 2) true ++ false :: List.replicate (decodeCNF w).length true ++
    [false], by simp; omega, by simp [padDense, h]⟩

private theorem clauses_eq (w : List Bool) : clauses w = (decodeCNF w).length := by
  by_cases h : decodeCNF w = []
  · simp [clauses, padDense, h]
  · obtain ⟨u, hu, h⟩ := exists_prefix h
    rw [clauses, h, List.length_append, hu, length_paddedBits (decodeCNF_clause_length_le w)]
    refine Nat.div_eq_of_eq_mul_left (Nat.succ_pos _) ?_
    rw [Nat.mul_succ]
    omega

private theorem occurs_iff {w : List Bool} {i s : ℕ} (hi : i < (decodeCNF w).length) :
    occurs w (i + 1) s = true ↔ s < 2 * (w.length / 2) ∧
      (decodeCNF w)[i][s / 2]? = some (some (decide (s % 2 = 0))) := by
  obtain ⟨u, hu, h⟩ := exists_prefix (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hi))
  simp only [occurs, clauses_eq, Nat.add_sub_cancel, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Nat.succ_ne_zero, false_or, show ¬ (decodeCNF w).length < i + 1 by omega]
  refine and_congr_right fun hs => ?_
  rw [← getD_paddedBits (decodeCNF_clause_length_le w) hi hs, h, ← hu,
    List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem feasible_reduce_iff (w : List Bool) :
    ConnectedVertexCoverPlanarMaxDegreeFourFeasible (reduce w) ↔ SAT w := by
  rw [reduce, literals, feasible_inst_iff (Nat.succ_pos _) fun s _ => by simp [occurs], clauses_eq]
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨(List.range (w.length / 2)).map α, fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    obtain ⟨s, -, h, hs⟩ := hα i hi
    obtain ⟨h₁, h₂⟩ := (occurs_iff hi).1 h
    refine ⟨s / 2, _, h₂, ?_⟩
    simp only [truth, beq_iff_eq] at hs
    simp [show s / 2 < w.length / 2 by omega, hs]
  · rintro ⟨a, ha⟩
    refine ⟨fun j => a.getD j false, fun i hi => ?_⟩
    obtain ⟨j, b, h₁, h₂⟩ := ha _ (List.getElem_mem hi)
    have hj : j < w.length / 2 := (List.getElem?_eq_some_iff.1 h₁).1.trans_le
      (decodeCNF_clause_length_le w _ (List.getElem_mem hi))
    refine ⟨2 * j + if b then 0 else 1, ?_, (occurs_iff hi).2 ⟨?_, ?_⟩, ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · cases b <;> simp [h₁, show (2 * j + 1) / 2 = j by omega]
    · cases b <;> simp [truth, h₂, show (2 * j + 1) / 2 = j by omega]

/-- **Reduction to nontrivial planar connected vertex cover instances.** A polynomial-time
map sends every bit string to a well-formed connected vertex cover instance on a planar graph
of maximum degree at most four with at least two edges. Its output is feasible exactly when
SAT accepts the string. -/
public theorem exists_reduction_two_le_length :
    ∃ f : List Bool → ConnectedVertexCoverPlanarMaxDegreeFourInstance, IsPolyTime f ∧
      ∀ w, WellFormed (f w) ∧ 2 ≤ (f w).2.1.length ∧
        (Cslib.CookLevin.satDec w = true ↔
          ConnectedVertexCoverPlanarMaxDegreeFourFeasible (f w)) := by
  classical
  obtain ⟨g, hg, h⟩ := CookLevin.Hardness.denseSatDec_npHard _ SatVerifier.Machine.satDec_mem_NP
  refine ⟨fun w => reduce (g w), hg.comp raw_reduce.isPolyTime, fun w =>
    ⟨wellFormed_inst (by simp [literals]), ?_, ?_⟩⟩
  · have hL : 0 < literals (g w) * (clauses (g w) + 2) :=
      Nat.mul_pos (by simp [literals]) (by omega)
    have pairs : ∀ j < 2, (2 * j, 2 * j + 1) ∈ (reduce (g w)).2.1 :=
      fun j hj => pair_mem j (by omega)
    obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp (pairs 0 (by decide))
    obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp (pairs 1 (by decide))
    have : i ≠ j := by
      rintro rfl
      exact absurd (ei.symm.trans ej) (by decide)
    change 2 ≤ (reduce (g w)).2.1.length
    omega
  · rw [h, denseSatDec, decide_eq_true_eq, feasible_reduce_iff]

/-- **SAT reduces to CONNECTED VERTEX COVER on planar graphs of maximum degree 4.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT1], comment; Garey and Johnson
(1977). -/
public theorem satDec_polyManyOneRed_connectedVertexCoverPlanarMaxDegreeFour :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec connectedVertexCoverPlanarMaxDegreeFourDec := by
  obtain ⟨f, hf, h⟩ := exists_reduction_two_le_length
  refine ⟨fun w => bitEncode (f w), hf.comp KeyTheorems.PHCollapse.polyEncode, fun w => ?_⟩
  rw [Bool.eq_iff_iff, connectedVertexCoverPlanarMaxDegreeFourDec, bitDecode_bitEncode]
  simp [(h w).1, (h w).2.2]

end MetaMathlibExt.Complexity.NPComplete.ConnectedVertexCoverPlanarMaxDegreeFour
