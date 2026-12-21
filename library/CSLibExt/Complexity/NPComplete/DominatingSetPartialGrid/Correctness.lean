/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correctness of the dense CNF-SAT to partial-grid DOMINATING SET construction

Proves `gridInstance_feasible_iff`: for every nonempty dense CNF formula `φ` whose clauses all have
length at most `n` (with `n ≥ 1`), the partial-grid DOMINATING SET instance
`gridInstance φ.length n (paddedBits n φ)` is feasible if and only if `φ` is satisfiable.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Correctness

open MetaMathlibExt.Complexity.NPComplete.DominatingSet
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Gadgets
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction
open Cslib.Complexity.DenseSAT

/-! ### Block bounds and graph adjacency helpers -/

private theorem varVert_lt {m n j r : ℕ} (hj : j < n) (hr : r < varV) :
    varBase j + r < totalVerts m n := by
  have h1 : (j + 1) * varV ≤ n * varV := Nat.mul_le_mul_right _ hj
  dsimp only [varBase, totalVerts, varV] at h1 hr ⊢
  omega

private theorem tileVert_lt {m n i c r : ℕ} (hi : i < m) (hc : c < 2 * n) (hr : r < tileV) :
    tileBase n i c + r < totalVerts m n := by
  have hidx : i * (2 * n) + c + 1 ≤ m * (2 * n) := by
    have : (i + 1) * (2 * n) ≤ m * (2 * n) := Nat.mul_le_mul_right _ hi
    nlinarith
  have hmul : (i * (2 * n) + c + 1) * tileV ≤ m * (2 * n) * tileV := Nat.mul_le_mul_right _ hidx
  dsimp only [tileBase, totalVerts, tileV] at hmul hr ⊢
  omega

private theorem graph_adj_iff {m n : ℕ} (hm : 0 < m) (bits : List Bool)
    (u v : Fin (totalVerts m n)) :
    (Graph (gridInstance m n bits)).Adj u v ↔
      (u.1, v.1) ∈ gridEdges m n bits ∨ (v.1, u.1) ∈ gridEdges m n bits := by
  simp only [gridInstance, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    intro heq
    subst heq
    rcases h with h | h <;> (have := (gridEdges_bounds hm bits h).1; dsimp only at this; omega)

private theorem adj_of_var_listAdj {m n j r₁ r₂ : ℕ} (hm : 0 < m) (bits : List Bool)
    (hj : j < n) (hr₁ : r₁ < varV) (hr₂ : r₂ < varV)
    (ha : listAdj varEdges r₁ r₂ = true) :
    (Graph (gridInstance m n bits)).Adj
      ⟨varBase j + r₁, varVert_lt hj hr₁⟩ ⟨varBase j + r₂, varVert_lt hj hr₂⟩ := by
  rw [graph_adj_iff hm bits]
  simp only [listAdj, List.any_eq_true, decide_eq_true_eq] at ha
  obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := ha
  · left
    rw [mem_gridEdges_iff]
    left
    refine ⟨j, hj, ?_⟩
    simp only [varBlockEdges, List.mem_cons, List.mem_reverse, shiftEdges, List.mem_map]
    exact Or.inr (Or.inr ⟨e, he, rfl⟩)
  · right
    rw [mem_gridEdges_iff]
    left
    refine ⟨j, hj, ?_⟩
    simp only [varBlockEdges, List.mem_cons, List.mem_reverse, shiftEdges, List.mem_map]
    exact Or.inr (Or.inr ⟨e, he, rfl⟩)

private theorem adj_of_tile_listAdj {m n i c r₁ r₂ : ℕ} (hm : 0 < m) (bits : List Bool)
    (hi : i < m) (hc : c < 2 * n) (hr₁ : r₁ < tileV) (hr₂ : r₂ < tileV)
    (ha : listAdj (tileConfigEdges (bits.getD (i * (2 * n) + c) false)
      (decide (c + 1 < 2 * n))) r₁ r₂ = true) :
    (Graph (gridInstance m n bits)).Adj
      ⟨tileBase n i c + r₁, tileVert_lt hi hc hr₁⟩
      ⟨tileBase n i c + r₂, tileVert_lt hi hc hr₂⟩ := by
  rw [graph_adj_iff hm bits]
  simp only [listAdj, List.any_eq_true, decide_eq_true_eq] at ha
  obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := ha
  · left
    rw [mem_gridEdges_iff]
    right
    exact ⟨i, hi, c, hc, (mem_tileBlockEdges_iff ..).mpr (Or.inl ⟨e, he, rfl⟩)⟩
  · right
    rw [mem_gridEdges_iff]
    right
    exact ⟨i, hi, c, hc, (mem_tileBlockEdges_iff ..).mpr (Or.inl ⟨e, he, rfl⟩)⟩

private theorem adj_varPos_row0 {m n j : ℕ} (hm : 0 < m) (bits : List Bool) (hj : j < n) :
    (Graph (gridInstance m n bits)).Adj
      ⟨varBase j + vPosOut, varVert_lt hj (by decide)⟩
      ⟨tileBase n 0 (2 * j) + tInV, tileVert_lt hm (by omega) (by decide)⟩ := by
  rw [graph_adj_iff hm bits]
  left
  rw [mem_gridEdges_iff]
  left
  refine ⟨j, hj, ?_⟩
  have htb : tileBase n 0 (2 * j) + tInV = n * varV + 2 * j * tileV + tInV := by
    dsimp only [tileBase]; ring
  dsimp only
  rw [htb]
  simp [varBlockEdges]

private theorem adj_varNeg_row0 {m n j : ℕ} (hm : 0 < m) (bits : List Bool) (hj : j < n) :
    (Graph (gridInstance m n bits)).Adj
      ⟨varBase j + vNegOut, varVert_lt hj (by decide)⟩
      ⟨tileBase n 0 (2 * j + 1) + tInV, tileVert_lt hm (by omega) (by decide)⟩ := by
  rw [graph_adj_iff hm bits]
  left
  rw [mem_gridEdges_iff]
  left
  refine ⟨j, hj, ?_⟩
  have htb : tileBase n 0 (2 * j + 1) + tInV = n * varV + 2 * j * tileV + tileV + tInV := by
    dsimp only [tileBase]; ring
  dsimp only
  rw [htb]
  simp [varBlockEdges]

private theorem adj_horiz {m n i c : ℕ} (hm : 0 < m) (bits : List Bool)
    (hi : i < m) (hcn : c + 1 < 2 * n) :
    (Graph (gridInstance m n bits)).Adj
      ⟨tileBase n i c + tOutH, tileVert_lt hi (by omega) (by decide)⟩
      ⟨tileBase n i (c + 1) + tInH, tileVert_lt hi hcn (by decide)⟩ := by
  rw [graph_adj_iff hm bits]
  left
  rw [mem_gridEdges_iff]
  right
  refine ⟨i, hi, c, by omega, (mem_tileBlockEdges_iff ..).mpr (Or.inr (Or.inl ⟨hcn, ?_⟩))⟩
  dsimp only [tileBase]
  ext <;> ring

private theorem adj_vert {m n i c : ℕ} (hm : 0 < m) (bits : List Bool)
    (him : i + 1 < m) (hc : c < 2 * n) :
    (Graph (gridInstance m n bits)).Adj
      ⟨tileBase n i c + tOutV, tileVert_lt (by omega) hc (by decide)⟩
      ⟨tileBase n (i + 1) c + tInV, tileVert_lt him hc (by decide)⟩ := by
  rw [graph_adj_iff hm bits]
  left
  rw [mem_gridEdges_iff]
  right
  exact ⟨i, by omega, c, hc, (mem_tileBlockEdges_iff ..).mpr (Or.inr (Or.inr ⟨him, rfl⟩))⟩

/-! ### Reverse adjacency characterization -/

private theorem varBase_inj_block {j₁ j₂ r₁ r₂ : ℕ} (hr₁ : r₁ < varV) (hr₂ : r₂ < varV)
    (h : varBase j₁ + r₁ = varBase j₂ + r₂) : j₁ = j₂ ∧ r₁ = r₂ := by
  dsimp only [varBase, varV] at h hr₁ hr₂
  exact ⟨by omega, by omega⟩

private theorem tileBase_inj_block {n i₁ i₂ c₁ c₂ r₁ r₂ : ℕ}
    (hc₁ : c₁ < 2 * n) (hc₂ : c₂ < 2 * n) (hr₁ : r₁ < tileV) (hr₂ : r₂ < tileV)
    (h : tileBase n i₁ c₁ + r₁ = tileBase n i₂ c₂ + r₂) :
    i₁ = i₂ ∧ c₁ = c₂ ∧ r₁ = r₂ := by
  dsimp only [tileBase, tileV] at h hr₁ hr₂
  have hq : i₁ * (2 * n) + c₁ = i₂ * (2 * n) + c₂ := by omega
  have hr : r₁ = r₂ := by omega
  have h2n : 0 < 2 * n := by omega
  have hi : i₁ = i₂ := by
    have h1 := congrArg (· / (2 * n)) hq
    rw [Nat.mul_comm i₁ (2 * n), Nat.mul_add_div h2n, Nat.div_eq_of_lt hc₁, Nat.add_zero,
      Nat.mul_comm i₂ (2 * n), Nat.mul_add_div h2n, Nat.div_eq_of_lt hc₂, Nat.add_zero] at h1
    exact h1
  subst hi
  exact ⟨rfl, by omega, hr⟩

private theorem var_ne_tile {n j i c r₁ r₂ : ℕ} (hj : j < n) (hr₁ : r₁ < varV) :
    varBase j + r₁ ≠ tileBase n i c + r₂ := by
  have h1 : (j + 1) * varV ≤ n * varV := Nat.mul_le_mul_right _ hj
  dsimp only [varBase, tileBase, varV] at h1 hr₁ ⊢
  omega

private theorem adj_from_var {m n j r : ℕ} (hm : 0 < m) (bits : List Bool)
    (hj : j < n) (hr : r < varV) {u : Fin (totalVerts m n)}
    (hadj : (Graph (gridInstance m n bits)).Adj ⟨varBase j + r, varVert_lt hj hr⟩ u) :
    (∃ r' < varV, u.1 = varBase j + r' ∧ listAdj varEdges r r' = true) ∨
    (r = vPosOut ∧ u.1 = tileBase n 0 (2 * j) + tInV) ∨
    (r = vNegOut ∧ u.1 = tileBase n 0 (2 * j + 1) + tInV) := by
  rw [graph_adj_iff hm bits] at hadj
  rcases hadj with h | h
  · rcases (mem_gridEdges_iff m n bits _).mp h with ⟨j', hj', h⟩ | ⟨i', hi', c', hc', h⟩
    · simp only [varBlockEdges, List.mem_cons, List.mem_reverse, shiftEdges, List.mem_map] at h
      rcases h with h | h | ⟨e₀, he₀, h⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := varBase_inj_block hr (by decide) h.1
        refine Or.inr (Or.inr ⟨rfl, ?_⟩)
        rw [h.2]; dsimp only [tileBase]; ring
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := varBase_inj_block hr (by decide) h.1
        refine Or.inr (Or.inl ⟨rfl, ?_⟩)
        rw [h.2]; dsimp only [tileBase]; ring
      · simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2, -⟩ := varEdges_valid e₀ he₀
        obtain ⟨rfl, hr'⟩ := varBase_inj_block hr (by omega : e₀.1 < varV) h.1.symm
        left
        refine ⟨e₀.2, h2, h.2.symm, ?_⟩
        simp only [listAdj, List.any_eq_true, decide_eq_true_eq]
        exact ⟨e₀, he₀, Or.inl ⟨hr'.symm, rfl⟩⟩
    · have hb := tileBlockEdges_bounds hi' hc' _ h
      dsimp only at hb
      have hlt : varBase j + r < n * varV := by
        have : (j + 1) * varV ≤ n * varV := Nat.mul_le_mul_right _ hj
        dsimp only [varBase, varV] at this hr ⊢; omega
      dsimp only [tileBase] at hb
      omega
  · rcases (mem_gridEdges_iff m n bits _).mp h with ⟨j', hj', h⟩ | ⟨i', hi', c', hc', h⟩
    · simp only [varBlockEdges, List.mem_cons, List.mem_reverse, shiftEdges, List.mem_map] at h
      rcases h with h | h | ⟨e₀, he₀, h⟩
      · simp only [Prod.mk.injEq] at h
        have hlt : varBase j + r < n * varV := by
          have : (j + 1) * varV ≤ n * varV := Nat.mul_le_mul_right _ hj
          dsimp only [varBase, varV] at this hr ⊢; omega
        omega
      · simp only [Prod.mk.injEq] at h
        have hlt : varBase j + r < n * varV := by
          have : (j + 1) * varV ≤ n * varV := Nat.mul_le_mul_right _ hj
          dsimp only [varBase, varV] at this hr ⊢; omega
        omega
      · simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2, -⟩ := varEdges_valid e₀ he₀
        obtain ⟨rfl, hr'⟩ := varBase_inj_block hr h2 h.2.symm
        left
        refine ⟨e₀.1, by omega, h.1.symm, ?_⟩
        simp only [listAdj, List.any_eq_true, decide_eq_true_eq]
        exact ⟨e₀, he₀, Or.inr ⟨rfl, hr'.symm⟩⟩
    · have hb := tileBlockEdges_bounds hi' hc' _ h
      dsimp only at hb
      have hlt : varBase j + r < n * varV := by
        have : (j + 1) * varV ≤ n * varV := Nat.mul_le_mul_right _ hj
        dsimp only [varBase, varV] at this hr ⊢; omega
      dsimp only [tileBase] at hb
      omega

private theorem adj_from_tile {m n i c r : ℕ} (hm : 0 < m) (bits : List Bool)
    (hi : i < m) (hc : c < 2 * n) (hr : r < tileV) {u : Fin (totalVerts m n)}
    (hadj : (Graph (gridInstance m n bits)).Adj ⟨tileBase n i c + r, tileVert_lt hi hc hr⟩ u) :
    (∃ r' < tileV, u.1 = tileBase n i c + r' ∧
      listAdj (tileConfigEdges (bits.getD (i * (2 * n) + c) false)
        (decide (c + 1 < 2 * n))) r r' = true) ∨
    (r = tOutH ∧ c + 1 < 2 * n ∧ u.1 = tileBase n i (c + 1) + tInH) ∨
    (r = tInH ∧ 0 < c ∧ u.1 = tileBase n i (c - 1) + tOutH) ∨
    (r = tOutV ∧ i + 1 < m ∧ u.1 = tileBase n (i + 1) c + tInV) ∨
    (r = tInV ∧ 0 < i ∧ u.1 = tileBase n (i - 1) c + tOutV) ∨
    (r = tInV ∧ i = 0 ∧ c % 2 = 0 ∧ u.1 = varBase (c / 2) + vPosOut) ∨
    (r = tInV ∧ i = 0 ∧ c % 2 = 1 ∧ u.1 = varBase (c / 2) + vNegOut) := by
  rw [graph_adj_iff hm bits] at hadj
  rcases hadj with h | h
  · rcases (mem_gridEdges_iff m n bits _).mp h with ⟨j', hj', h⟩ | ⟨i', hi', c', hc', h⟩
    · have hb := varBlockEdges_bounds hm hj' h
      have hge : n * varV ≤ tileBase n i c + r := by dsimp only [tileBase]; omega
      have hlt : (j' + 1) * varV ≤ n * varV := Nat.mul_le_mul_right _ hj'
      dsimp only [varBase] at hb
      omega
    · rcases (mem_tileBlockEdges_iff m n i' c' _ _).mp h with
        ⟨e₀, he₀, h⟩ | ⟨hcn, h⟩ | ⟨him, h⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2, -⟩ := tileAllEdges_valid e₀ (mem_tileAllEdges_of_config he₀)
        obtain ⟨rfl, rfl, hr'⟩ := tileBase_inj_block hc hc' hr (by omega : e₀.1 < tileV) h.1
        left
        refine ⟨e₀.2, h2, h.2, ?_⟩
        simp only [listAdj, List.any_eq_true, decide_eq_true_eq]
        exact ⟨e₀, he₀, Or.inl ⟨hr'.symm, rfl⟩⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := tileBase_inj_block hc hc' hr (by decide) h.1
        refine Or.inr (Or.inl ⟨rfl, hcn, ?_⟩)
        rw [h.2]; dsimp only [tileBase]; ring
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := tileBase_inj_block hc hc' hr (by decide) h.1
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, him, h.2⟩)))
  · rcases (mem_gridEdges_iff m n bits _).mp h with ⟨j', hj', h⟩ | ⟨i', hi', c', hc', h⟩
    · simp only [varBlockEdges, List.mem_cons, List.mem_reverse, shiftEdges, List.mem_map] at h
      rcases h with h | h | ⟨e₀, he₀, h⟩
      · simp only [Prod.mk.injEq] at h
        have htb : n * varV + 2 * j' * tileV + tileV + tInV =
            tileBase n 0 (2 * j' + 1) + tInV := by dsimp only [tileBase]; ring
        rw [htb] at h
        obtain ⟨rfl, rfl, rfl⟩ := tileBase_inj_block hc (by omega) hr (by decide) h.2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨rfl, rfl, by omega, by rw [h.1, show (2 * j' + 1) / 2 = j' by omega]⟩)))))
      · simp only [Prod.mk.injEq] at h
        have htb : n * varV + 2 * j' * tileV + tInV = tileBase n 0 (2 * j') + tInV := by
          dsimp only [tileBase]; ring
        rw [htb] at h
        obtain ⟨rfl, rfl, rfl⟩ := tileBase_inj_block hc (by omega) hr (by decide) h.2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl, rfl, by omega, by rw [h.1, show (2 * j') / 2 = j' by omega]⟩)))))
      · simp only [Prod.mk.injEq] at h
        obtain ⟨-, h2, -⟩ := varEdges_valid e₀ he₀
        exact absurd h.2 (var_ne_tile hj' h2)
    · rcases (mem_tileBlockEdges_iff m n i' c' _ _).mp h with
        ⟨e₀, he₀, h⟩ | ⟨hcn, h⟩ | ⟨him, h⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2, -⟩ := tileAllEdges_valid e₀ (mem_tileAllEdges_of_config he₀)
        obtain ⟨rfl, rfl, hr'⟩ := tileBase_inj_block hc hc' hr h2 h.2
        left
        refine ⟨e₀.1, by omega, h.1, ?_⟩
        simp only [listAdj, List.any_eq_true, decide_eq_true_eq]
        exact ⟨e₀, he₀, Or.inr ⟨rfl, hr'.symm⟩⟩
      · simp only [Prod.mk.injEq] at h
        have htb : tileBase n i' c' + tileV + tInH = tileBase n i' (c' + 1) + tInH := by
          dsimp only [tileBase]; ring
        rw [htb] at h
        obtain ⟨rfl, rfl, rfl⟩ := tileBase_inj_block hc hcn hr (by decide) h.2
        exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by rw [h.1, Nat.add_sub_cancel]⟩))
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := tileBase_inj_block hc hc' hr (by decide) h.2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl, by omega, by rw [h.1, Nat.add_sub_cancel]⟩))))

/-! ### Forward direction: satisfiable formula implies dominating set of size `≤ K` -/

private theorem forward_feasible {φ : CNF} {n : ℕ}
    (hm : 0 < φ.length) (hn : 0 < n) (hφ : ∀ c ∈ φ, c.length ≤ n)
    {a : List Bool} (ha : cnfSat φ a) :
    DominatingSetFeasible (gridInstance φ.length n (paddedBits n φ)) := by
  classical
  set m := φ.length
  set N := totalVerts m n
  set bits := paddedBits n φ
  -- For each clause i < m, choose a witness column c*(i) < 2*n where the literal is true under a.
  have hcol : ∀ i : ℕ, i < m →
      ∃ c < 2 * n, bits.getD (i * (2 * n) + c) false = true ∧
        (if c % 2 = 0 then a.getD (c / 2) false else !(a.getD (c / 2) false)) = true := by
    intro i hi
    have hci : φ[i] ∈ φ := List.getElem_mem hi
    obtain ⟨j, b, hcj, haj⟩ := ha φ[i] hci
    have hjlen : j < φ[i].length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hcj
      simp at hcj
    have hjn : j < n := lt_of_lt_of_le hjlen (hφ φ[i] hci)
    have hget : a.getD j false = b := by rw [List.getD_eq_getElem?_getD, haj]; rfl
    cases b with
    | true =>
      refine ⟨2 * j, by omega, ?_, ?_⟩
      · rw [getD_paddedBits hφ hi (by omega)]
        simpa [show (2 * j) / 2 = j by omega, show (2 * j) % 2 = 0 by omega] using hcj
      · simp only [show (2 * j) % 2 = 0 by omega, show (2 * j) / 2 = j by omega, ↓reduceIte, hget]
    | false =>
      refine ⟨2 * j + 1, by omega, ?_, ?_⟩
      · rw [getD_paddedBits hφ hi (by omega)]
        simpa [show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega] using hcj
      · simp only [show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega,
          one_ne_zero, ↓reduceIte, hget, Bool.not_false]
  let satCol (i : ℕ) : ℕ := if h : i < m then Classical.choose (hcol i h) else 0
  have hsatCol : ∀ i (hi : i < m),
      satCol i < 2 * n ∧ bits.getD (i * (2 * n) + satCol i) false = true ∧
      (if satCol i % 2 = 0 then a.getD (satCol i / 2) false
        else !(a.getD (satCol i / 2) false)) = true := by
    intro i hi
    simpa [satCol, hi] using Classical.choose_spec (hcol i hi)
  let vSig (c : ℕ) : Bool :=
    if c % 2 = 0 then a.getD (c / 2) false else !(a.getD (c / 2) false)
  let pickedNat : List ℕ :=
    ((List.range n).flatMap fun j => (varPick (a.getD j false)).map (varBase j + ·)) ++
    ((List.range m).flatMap fun i =>
      (List.range (2 * n)).flatMap fun c =>
        (tilePick (vSig c) (vSig c) (decide (satCol i < c)) (decide (satCol i ≤ c))
          (bits.getD (i * (2 * n) + c) false) (decide (c + 1 < 2 * n))).map
          (tileBase n i c + ·))
  have hlen_var : ((List.range n).flatMap fun j =>
      (varPick (a.getD j false)).map (varBase j + ·)).length = n * varK := by
    rw [List.length_flatMap]
    have hmap : ((List.range n).map fun j =>
        ((varPick (a.getD j false)).map (varBase j + ·)).length) =
        List.replicate n varK := by
      refine List.ext_getElem (by simp) fun k hk _ => ?_
      simp [(varPick_spec _).1]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have htile_ok : ∀ i < m, ∀ c < 2 * n,
      (vSig c = true → vSig c = true) ∧
      ((if decide (c + 1 < 2 * n) then decide (satCol i ≤ c) else true) = true →
        decide (satCol i < c) = true ∨
        (bits.getD (i * (2 * n) + c) false = true ∧ vSig c = true)) := by
    intro i hi c hc
    refine ⟨id, fun h => ?_⟩
    obtain ⟨hcs_lt, hcs_or, hcs_v⟩ := hsatCol i hi
    by_cases hlt : satCol i < c
    · exact Or.inl (decide_eq_true hlt)
    · right
      have heq : c = satCol i := by
        by_cases hrm : c + 1 < 2 * n
        · simp only [hrm, decide_true, ↓reduceIte, decide_eq_true_eq] at h; omega
        · omega
      subst heq
      exact ⟨hcs_or, hcs_v⟩
  have hlen_tile : ((List.range m).flatMap fun i =>
      (List.range (2 * n)).flatMap fun c =>
        (tilePick (vSig c) (vSig c) (decide (satCol i < c)) (decide (satCol i ≤ c))
          (bits.getD (i * (2 * n) + c) false) (decide (c + 1 < 2 * n))).map
          (tileBase n i c + ·)).length = m * (2 * n) * tileK := by
    rw [List.length_flatMap]
    have hrow : ∀ i < m,
        ((List.range (2 * n)).flatMap fun c =>
          (tilePick (vSig c) (vSig c) (decide (satCol i < c)) (decide (satCol i ≤ c))
            (bits.getD (i * (2 * n) + c) false) (decide (c + 1 < 2 * n))).map
            (tileBase n i c + ·)).length = 2 * n * tileK := by
      intro i hi
      rw [List.length_flatMap]
      have hmap : ((List.range (2 * n)).map fun c =>
          ((tilePick (vSig c) (vSig c) (decide (satCol i < c)) (decide (satCol i ≤ c))
            (bits.getD (i * (2 * n) + c) false) (decide (c + 1 < 2 * n))).map
            (tileBase n i c + ·)).length) = List.replicate (2 * n) tileK := by
        refine List.ext_getElem (by simp) fun c hc _ => ?_
        have hc' : c < 2 * n := by simpa using hc
        obtain ⟨hv, hh⟩ := htile_ok i hi c hc'
        simp only [List.getElem_map, List.getElem_range, List.length_map, List.getElem_replicate]
        exact (tilePick_spec _ _ _ _ _ _ hv hh).1
      rw [hmap, List.sum_replicate, smul_eq_mul]
    have hmap : ((List.range m).map fun i =>
        ((List.range (2 * n)).flatMap fun c =>
          (tilePick (vSig c) (vSig c) (decide (satCol i < c)) (decide (satCol i ≤ c))
            (bits.getD (i * (2 * n) + c) false) (decide (c + 1 < 2 * n))).map
            (tileBase n i c + ·)).length) = List.replicate m (2 * n * tileK) := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      have hi' : i < m := by simpa using hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      exact hrow i hi'
    rw [hmap, List.sum_replicate, smul_eq_mul]
    ring
  have hlen : pickedNat.length = totalK m n := by
    rw [List.length_append, hlen_var, hlen_tile]
  let S : Finset (Fin N) :=
    (pickedNat.pmap (fun u (h : u < N) => (⟨u, h⟩ : Fin N)) (by
      intro u hu
      simp only [pickedNat, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hu
      rcases hu with ⟨j, hj, r, hr, rfl⟩ | ⟨i, hi, c, hc, r, hr, rfl⟩
      · exact varVert_lt hj ((varPick_spec _).2.2.1 r hr)
      · obtain ⟨hv, hh⟩ := htile_ok i hi c hc
        exact tileVert_lt hi hc ((tilePick_spec _ _ _ _ _ _ hv hh).2.2.1 r hr))).toFinset
  have hmemS : ∀ u : Fin N, u ∈ S ↔ u.1 ∈ pickedNat := by
    intro u
    simp only [S, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, heq⟩; cases heq; exact ha
    · intro hu; exact ⟨u.1, hu, rfl⟩
  have hmemS_var : ∀ (j : ℕ) (hj : j < n) (r : ℕ) (hr : r < varV),
      r ∈ varPick (a.getD j false) → (⟨varBase j + r, varVert_lt hj hr⟩ : Fin N) ∈ S := by
    intro j hj r hr hpick
    rw [hmemS]
    simp only [pickedNat, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
    exact Or.inl ⟨j, hj, r, hpick, rfl⟩
  have hmemS_tile : ∀ (i : ℕ) (hi : i < m) (c : ℕ) (hc : c < 2 * n) (r : ℕ) (hr : r < tileV),
      r ∈ tilePick (vSig c) (vSig c) (decide (satCol i < c)) (decide (satCol i ≤ c))
        (bits.getD (i * (2 * n) + c) false) (decide (c + 1 < 2 * n)) →
      (⟨tileBase n i c + r, tileVert_lt hi hc hr⟩ : Fin N) ∈ S := by
    intro i hi c hc r hr hpick
    rw [hmemS]
    simp only [pickedNat, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
    exact Or.inr ⟨i, hi, c, hc, r, hpick, rfl⟩
  refine ⟨S, ?_, fun v => ?_⟩
  · calc S.card ≤ (pickedNat.pmap _ _).length := List.toFinset_card_le _
      _ = pickedNat.length := List.length_pmap
      _ = totalK m n := hlen
  · by_cases hv : v.1 < n * varV
    · set j := v.1 / varV
      set r := v.1 % varV
      have hr : r < varV := Nat.mod_lt _ (by decide)
      have hj : j < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hv)
      have hv_eq : v = ⟨varBase j + r, varVert_lt hj hr⟩ := by
        apply Fin.ext
        have hdm : varV * j + r = v.1 := Nat.div_add_mod v.1 varV
        dsimp only [varBase]
        nlinarith
      rw [hv_eq]
      rcases (varPick_spec (a.getD j false)).2.2.2.1 ⟨r, hr⟩ with hIn | ⟨u, hu, hadj⟩
      · exact Or.inl (hmemS_var j hj r hr hIn)
      · have hu_lt : u < varV := (varPick_spec _).2.2.1 u hu
        exact Or.inr ⟨⟨varBase j + u, varVert_lt hj hu_lt⟩, hmemS_var j hj u hu_lt hu,
          adj_of_var_listAdj hm bits hj hu_lt hr hadj⟩
    · set t := (v.1 - n * varV) / tileV
      set r := (v.1 - n * varV) % tileV
      set i := t / (2 * n)
      set c := t % (2 * n)
      have hr : r < tileV := Nat.mod_lt _ (by decide)
      have h2n : 0 < 2 * n := by omega
      have hc : c < 2 * n := Nat.mod_lt _ h2n
      have ht_lt : t < m * (2 * n) := by
        have hv2 : v.1 < n * varV + m * (2 * n) * tileV := v.2
        have hlt : v.1 - n * varV < tileV * (m * (2 * n)) := by
          rw [Nat.mul_comm tileV]; omega
        exact Nat.div_lt_of_lt_mul hlt
      have hi : i < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht_lt)
      have hv_eq : v = ⟨tileBase n i c + r, tileVert_lt hi hc hr⟩ := by
        apply Fin.ext
        have hdm1 : tileV * t + r = v.1 - n * varV := Nat.div_add_mod (v.1 - n * varV) tileV
        have hdm2 : 2 * n * i + c = t := Nat.div_add_mod t (2 * n)
        dsimp only [tileBase]
        have hge : n * varV ≤ v.1 := by omega
        have hadd : n * varV + (v.1 - n * varV) = v.1 := Nat.add_sub_of_le hge
        have hmul : (i * (2 * n) + c) * tileV = tileV * t := by
          rw [← hdm2]; ring
        omega
      rw [hv_eq]
      obtain ⟨hvo, hho⟩ := htile_ok i hi c hc
      rcases (tilePick_spec _ _ _ _ _ _ hvo hho).2.2.2.1 ⟨r, hr⟩ with
        hIn | ⟨u, hu, hadj⟩ | ⟨hrEq, hvin⟩ | ⟨hrEq, hhin⟩
      · exact Or.inl (hmemS_tile i hi c hc r hr hIn)
      · have hu_lt : u < tileV := (tilePick_spec _ _ _ _ _ _ hvo hho).2.2.1 u hu
        exact Or.inr ⟨⟨tileBase n i c + u, tileVert_lt hi hc hu_lt⟩,
          hmemS_tile i hi c hc u hu_lt hu,
          adj_of_tile_listAdj hm bits hi hc hu_lt hr hadj⟩
      · dsimp only at hrEq
        have hv_inV : (⟨tileBase n i c + r, tileVert_lt hi hc hr⟩ : Fin N) =
            ⟨tileBase n i c + tInV, tileVert_lt hi hc (by decide)⟩ := Fin.ext (by simp [hrEq])
        rw [hv_inV]
        by_cases hi0 : i = 0
        · by_cases hp : c % 2 = 0
          · have hcj : c = 2 * (c / 2) := by omega
            have hj : c / 2 < n := by omega
            have ha_true : a.getD (c / 2) false = true := by simpa [vSig, hp] using hvin
            have hpick : vPosOut ∈ varPick (a.getD (c / 2) false) :=
              (varPick_spec _).2.2.2.2.1.mpr ha_true
            refine Or.inr ⟨⟨varBase (c / 2) + vPosOut, varVert_lt hj (by decide)⟩,
              hmemS_var (c / 2) hj vPosOut (by decide) hpick, ?_⟩
            have heq : (⟨tileBase n i c + tInV, tileVert_lt hi hc (by decide)⟩ : Fin N) =
                ⟨tileBase n 0 (2 * (c / 2)) + tInV, tileVert_lt hm (by omega) (by decide)⟩ :=
              Fin.ext (by simp [hi0, ← hcj])
            rw [heq]
            exact adj_varPos_row0 hm bits hj
          · have hcj : c = 2 * (c / 2) + 1 := by omega
            have hj : c / 2 < n := by omega
            have ha_false : a.getD (c / 2) false = false := by
              have : !(a.getD (c / 2) false) = true := by simpa [vSig, hp] using hvin
              simpa using this
            have hpick : vNegOut ∈ varPick (a.getD (c / 2) false) :=
              (varPick_spec _).2.2.2.2.2.mpr ha_false
            refine Or.inr ⟨⟨varBase (c / 2) + vNegOut, varVert_lt hj (by decide)⟩,
              hmemS_var (c / 2) hj vNegOut (by decide) hpick, ?_⟩
            have heq : (⟨tileBase n i c + tInV, tileVert_lt hi hc (by decide)⟩ : Fin N) =
                ⟨tileBase n 0 (2 * (c / 2) + 1) + tInV, tileVert_lt hm (by omega) (by decide)⟩ :=
              Fin.ext (by simp [hi0, ← hcj])
            rw [heq]
            exact adj_varNeg_row0 hm bits hj
        · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
          have hi'_lt : i - 1 < m := Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi
          have hi' : i - 1 + 1 = i := Nat.sub_add_cancel hi_pos
          obtain ⟨hvo', hho'⟩ := htile_ok (i - 1) hi'_lt c hc
          have hpick : tOutV ∈ tilePick (vSig c) (vSig c) (decide (satCol (i - 1) < c))
              (decide (satCol (i - 1) ≤ c)) (bits.getD ((i - 1) * (2 * n) + c) false)
              (decide (c + 1 < 2 * n)) :=
            (tilePick_spec _ _ _ _ _ _ hvo' hho').2.2.2.2.1.mpr hvin
          refine Or.inr ⟨⟨tileBase n (i - 1) c + tOutV, tileVert_lt hi'_lt hc (by decide)⟩,
            hmemS_tile (i - 1) hi'_lt c hc tOutV (by decide) hpick, ?_⟩
          have heq : (⟨tileBase n i c + tInV, tileVert_lt hi hc (by decide)⟩ : Fin N) =
              ⟨tileBase n (i - 1 + 1) c + tInV, tileVert_lt (by omega) hc (by decide)⟩ :=
            Fin.ext (by simp [hi'])
          rw [heq]
          exact adj_vert hm bits (by omega) hc
      · dsimp only at hrEq
        have hv_inH : (⟨tileBase n i c + r, tileVert_lt hi hc hr⟩ : Fin N) =
            ⟨tileBase n i c + tInH, tileVert_lt hi hc (by decide)⟩ := Fin.ext (by simp [hrEq])
        rw [hv_inH]
        have hlt : satCol i < c := of_decide_eq_true hhin
        set c' := c - 1
        have hc' : c' + 1 = c := by omega
        obtain ⟨hvo', hho'⟩ := htile_ok i hi c' (by omega)
        have hpick : tOutH ∈ tilePick (vSig c') (vSig c') (decide (satCol i < c'))
            (decide (satCol i ≤ c')) (bits.getD (i * (2 * n) + c') false)
            (decide (c' + 1 < 2 * n)) :=
          ((tilePick_spec _ _ _ _ _ _ hvo' hho').2.2.2.2.2 (decide_eq_true (by omega))).mpr
            (decide_eq_true (by omega))
        refine Or.inr ⟨⟨tileBase n i c' + tOutH, tileVert_lt hi (by omega) (by decide)⟩,
          hmemS_tile i hi c' (by omega) tOutH (by decide) hpick, ?_⟩
        have heq : (⟨tileBase n i c + tInH, tileVert_lt hi hc (by decide)⟩ : Fin N) =
            ⟨tileBase n i (c' + 1) + tInH, tileVert_lt hi (by omega) (by decide)⟩ :=
          Fin.ext (by simp [hc'])
        rw [heq]
        exact adj_horiz hm bits hi (by omega)

/-! ### Backward direction: dominating set of size `≤ K` implies satisfiable formula -/

/- Abstract pigeonhole principle for a dominating set and disjoint witness neighborhoods. -/
private theorem pigeonhole_disjoint {α : Type} [DecidableEq α]
    (S : Finset α) (W : List (Finset α))
    (hdisj : W.Pairwise Disjoint)
    (hpos : ∀ A ∈ W, ∃ x ∈ A, x ∈ S)
    (hcard : S.card ≤ W.length) :
    (∀ A ∈ W, (S ∩ A).card = 1) ∧ (∀ x ∈ S, ∃ A ∈ W, x ∈ A) := by
  let f : Fin W.length → Finset α := fun k => S ∩ W[k.1]
  have hf_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin W.length))) f := by
    intro a _ b _ hab
    have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
    have hd : Disjoint W[a.1] W[b.1] := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hdisj a.1 b.1 a.2 b.2 hlt
      · exact (List.pairwise_iff_getElem.mp hdisj b.1 a.1 b.2 a.2 hgt).symm
    exact hd.mono Finset.inter_subset_right Finset.inter_subset_right
  let U : Finset α := Finset.univ.biUnion f
  have hU_sub : U ⊆ S := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨k, -, hkx⟩ := hx
    exact (Finset.mem_inter.mp hkx).1
  have hU_card : U.card = ∑ k : Fin W.length, (f k).card := Finset.card_biUnion hf_disj
  have hge1 : ∀ k : Fin W.length, 1 ≤ (f k).card := by
    intro k
    obtain ⟨x, hxA, hxS⟩ := hpos W[k.1] (List.getElem_mem k.2)
    exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxS, hxA⟩⟩
  have hsum_ge : W.length ≤ ∑ k : Fin W.length, (f k).card := by
    calc W.length = ∑ _k : Fin W.length, 1 := by simp
      _ ≤ ∑ k : Fin W.length, (f k).card := Finset.sum_le_sum fun k _ => hge1 k
  have hU_le : U.card ≤ W.length := (Finset.card_le_card hU_sub).trans hcard
  have hsum_eq : ∑ k : Fin W.length, (f k).card = ∑ _k : Fin W.length, 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  constructor
  · intro A hA
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hA
    by_contra hne
    have hgt : 2 ≤ (f ⟨k, hk⟩).card := by
      have h1 := hge1 ⟨k, hk⟩
      change (f ⟨k, hk⟩).card ≠ 1 at hne
      omega
    have hlt : ∑ _j : Fin W.length, 1 < ∑ j : Fin W.length, (f j).card :=
      Finset.sum_lt_sum (fun j _ => hge1 j) ⟨⟨k, hk⟩, Finset.mem_univ _, by omega⟩
    omega
  · intro x hxS
    have hUS : U = S := Finset.eq_of_subset_of_card_le hU_sub (by
      have hcard_le : S.card ≤ U.card := by
        rw [hU_card, hsum_eq]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        exact hcard
      exact hcard_le)
    rw [← hUS, Finset.mem_biUnion] at hxS
    obtain ⟨k, -, hkx⟩ := hxS
    exact ⟨W[k.1], List.getElem_mem k.2, (Finset.mem_inter.mp hkx).2⟩

private theorem backward_sat {φ : CNF} {n : ℕ}
    (hm : 0 < φ.length) (hn : 0 < n) (hφ : ∀ c ∈ φ, c.length ≤ n)
    (hfeas : DominatingSetFeasible (gridInstance φ.length n (paddedBits n φ))) :
    ∃ a : List Bool, cnfSat φ a := by
  classical
  set m := φ.length
  set N := totalVerts m n
  set bits := paddedBits n φ
  set G := Graph (gridInstance m n bits)
  obtain ⟨S, hScard, hSdom⟩ := hfeas
  -- Build the list of all K witness closed neighborhoods as Finsets on Fin N.
  let mkFinset (base : ℕ) (ls : List ℕ) : Finset (Fin N) :=
    (ls.filterMap fun u => if h : base + u < N then some ⟨base + u, h⟩ else none).toFinset
  have hmem_mkFinset : ∀ base ls (v : Fin N),
      v ∈ mkFinset base ls ↔ ∃ u ∈ ls, v.1 = base + u := by
    intro base ls v
    simp only [mkFinset, List.mem_toFinset, List.mem_filterMap]
    constructor
    · rintro ⟨u, hu, hsome⟩
      split_ifs at hsome with hlt
      · simp only [Option.some.injEq] at hsome
        exact ⟨u, hu, by rw [← hsome]⟩
    · rintro ⟨u, hu, heq⟩
      have hlt : base + u < N := heq ▸ v.2
      exact ⟨u, hu, by simp only [hlt, ↓reduceDIte, Option.some.injEq]; exact Fin.ext heq.symm⟩
  let varGroups : List (Finset (Fin N)) :=
    (List.range n).flatMap fun j => varWitnesses.map fun w => mkFinset (varBase j) w.2
  let tileGroups : List (Finset (Fin N)) :=
    (List.range m).flatMap fun i =>
      (List.range (2 * n)).flatMap fun c =>
        tileWitnesses.map fun w => mkFinset (tileBase n i c) w.2
  let W : List (Finset (Fin N)) := varGroups ++ tileGroups
  -- Length of W is totalK m n.
  have hW_len : W.length = totalK m n := by
    have h1 : varGroups.length = n * varK := by
      simp [varGroups, List.length_flatMap, varWitnesses_length]
    have h2 : tileGroups.length = m * (2 * n) * tileK := by
      simp [tileGroups, List.length_flatMap, tileWitnesses_length, Nat.mul_assoc]
    rw [List.length_append, h1, h2]
  -- Pairwise disjointness of W.
  have hnodup_flatMap_disj : ∀ (ls : List (ℕ × List ℕ)),
      (ls.flatMap Prod.snd).Nodup → ∀ (base : ℕ),
      (ls.map fun w => mkFinset base w.2).Pairwise Disjoint := by
    intro ls hnd base
    induction ls with
    | nil => exact List.Pairwise.nil
    | cons w ws ih =>
      rw [List.flatMap_cons, List.nodup_append] at hnd
      refine List.pairwise_cons.mpr ⟨?_, ih hnd.2.1⟩
      intro A hA
      rw [List.mem_map] at hA
      obtain ⟨w', hw', rfl⟩ := hA
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [hmem_mkFinset] at hv1 hv2
      obtain ⟨u1, hu1, heq1⟩ := hv1
      obtain ⟨u2, hu2, heq2⟩ := hv2
      have hu : u1 = u2 := by omega
      subst hu
      exact hnd.2.2 u1 hu1 u1 (List.mem_flatMap.mpr ⟨w', hw', hu2⟩) rfl
  have hvar_disj : varGroups.Pairwise Disjoint := by
    dsimp only [varGroups]
    rw [List.pairwise_flatMap]
    refine ⟨fun j _ => hnodup_flatMap_disj varWitnesses varWitnesses_disjoint_and_exact.1 _, ?_⟩
    refine (List.nodup_range (n := n)).imp fun {j₁ j₂} hne A hA B hB => ?_
    rw [List.mem_map] at hA hB
    obtain ⟨w₁, hw₁, rfl⟩ := hA
    obtain ⟨w₂, hw₂, rfl⟩ := hB
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [hmem_mkFinset] at hv1 hv2
    obtain ⟨u1, hu1, heq1⟩ := hv1
    obtain ⟨u2, hu2, heq2⟩ := hv2
    have hlt1 := (varWitnesses_disjoint_and_exact.2 w₁ hw₁).2.2.2.1 u1 hu1
    have hlt2 := (varWitnesses_disjoint_and_exact.2 w₂ hw₂).2.2.2.1 u2 hu2
    exact hne (varBase_inj_block hlt1 hlt2 (heq1.symm.trans heq2)).1
  have htile_disj : tileGroups.Pairwise Disjoint := by
    dsimp only [tileGroups]
    rw [List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _
      rw [List.pairwise_flatMap]
      refine ⟨fun c _ => hnodup_flatMap_disj tileWitnesses tileWitnesses_disjoint_and_exact.1 _, ?_⟩
      refine (List.pairwise_iff_getElem.mpr fun a b ha hb hlt => ?_)
      simp only [List.getElem_range]
      intro A hA B hB
      rw [List.mem_map] at hA hB
      obtain ⟨w₁, hw₁, rfl⟩ := hA
      obtain ⟨w₂, hw₂, rfl⟩ := hB
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [hmem_mkFinset] at hv1 hv2
      obtain ⟨u1, hu1, heq1⟩ := hv1
      obtain ⟨u2, hu2, heq2⟩ := hv2
      have hlt1 := (tileWitnesses_disjoint_and_exact.2 w₁ hw₁).2.2.2.2.2.1 u1 hu1
      have hlt2 := (tileWitnesses_disjoint_and_exact.2 w₂ hw₂).2.2.2.2.2.1 u2 hu2
      have ha' : a < 2 * n := by simpa using ha
      have hb' : b < 2 * n := by simpa using hb
      have heq := (tileBase_inj_block ha' hb' hlt1 hlt2 (heq1.symm.trans heq2)).2.1
      omega
    · refine (List.nodup_range (n := m)).imp fun {i₁ i₂} hne A hA B hB => ?_
      simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hA hB
      obtain ⟨c₁, hc₁, w₁, hw₁, rfl⟩ := hA
      obtain ⟨c₂, hc₂, w₂, hw₂, rfl⟩ := hB
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [hmem_mkFinset] at hv1 hv2
      obtain ⟨u1, hu1, heq1⟩ := hv1
      obtain ⟨u2, hu2, heq2⟩ := hv2
      have hlt1 := (tileWitnesses_disjoint_and_exact.2 w₁ hw₁).2.2.2.2.2.1 u1 hu1
      have hlt2 := (tileWitnesses_disjoint_and_exact.2 w₂ hw₂).2.2.2.2.2.1 u2 hu2
      exact hne (tileBase_inj_block hc₁ hc₂ hlt1 hlt2 (heq1.symm.trans heq2)).1
  have hW_disj : W.Pairwise Disjoint := by
    rw [List.pairwise_append]
    refine ⟨hvar_disj, htile_disj, fun A hA B hB => ?_⟩
    simp only [varGroups, tileGroups, List.mem_flatMap, List.mem_range, List.mem_map] at hA hB
    obtain ⟨j, hj, w₁, hw₁, rfl⟩ := hA
    obtain ⟨i, _, c, _, w₂, hw₂, rfl⟩ := hB
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [hmem_mkFinset] at hv1 hv2
    obtain ⟨u1, hu1, heq1⟩ := hv1
    obtain ⟨u2, hu2, heq2⟩ := hv2
    exact var_ne_tile hj ((varWitnesses_disjoint_and_exact.2 w₁ hw₁).2.2.2.1 u1 hu1)
      (heq1.symm.trans heq2)
  -- Every A ∈ W contains at least one element of S (as closed neighborhood of its witness).
  have hW_pos : ∀ A ∈ W, ∃ x ∈ A, x ∈ S := by
    intro A hA
    simp only [W, List.mem_append, varGroups, tileGroups, List.mem_flatMap, List.mem_range,
      List.mem_map] at hA
    rcases hA with ⟨j, hj, w, hw, rfl⟩ | ⟨i, hi, c, hc, w, hw, rfl⟩
    · obtain ⟨hw_lt, hnp, hnn, -, hexact⟩ := varWitnesses_disjoint_and_exact.2 w hw
      rcases hSdom ⟨varBase j + w.1, varVert_lt hj hw_lt⟩ with hIn | ⟨u, huS, hadj⟩
      · refine ⟨⟨varBase j + w.1, varVert_lt hj hw_lt⟩, ?_, hIn⟩
        rw [hmem_mkFinset]
        exact ⟨w.1, (hexact ⟨w.1, hw_lt⟩).mpr (Or.inl rfl), rfl⟩
      · refine ⟨u, ?_, huS⟩
        rw [hmem_mkFinset]
        rcases adj_from_var hm bits hj hw_lt hadj.symm with
          ⟨r', hr', hu', hl⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩
        · exact ⟨r', (hexact ⟨r', hr'⟩).mpr (Or.inr hl), hu'⟩
        · exact absurd hEq hnp
        · exact absurd hEq hnn
    · obtain ⟨hw_lt, hnh1, hnh2, hnv1, hnv2, -, hexAll, -⟩ :=
        tileWitnesses_disjoint_and_exact.2 w hw
      rcases hSdom ⟨tileBase n i c + w.1, tileVert_lt hi hc hw_lt⟩ with hIn | ⟨u, huS, hadj⟩
      · refine ⟨⟨tileBase n i c + w.1, tileVert_lt hi hc hw_lt⟩, ?_, hIn⟩
        rw [hmem_mkFinset]
        exact ⟨w.1, (hexAll ⟨w.1, hw_lt⟩).mpr (Or.inl rfl), rfl⟩
      · refine ⟨u, ?_, huS⟩
        rw [hmem_mkFinset]
        rcases adj_from_tile hm bits hi hc hw_lt hadj.symm with
          ⟨r', hr', hu', hl⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩
        · have hall : listAdj tileAllEdges w.1 r' = true := by
            simp only [listAdj, List.any_eq_true, decide_eq_true_eq] at hl ⊢
            obtain ⟨e, he, h⟩ := hl
            exact ⟨e, mem_tileAllEdges_of_config he, h⟩
          exact ⟨r', (hexAll ⟨r', hr'⟩).mpr (Or.inr hall), hu'⟩
        · exact absurd hEq hnh2
        · exact absurd hEq hnh1
        · exact absurd hEq hnv2
        · exact absurd hEq hnv1
        · exact absurd hEq hnv1
        · exact absurd hEq hnv1
  obtain ⟨hW_one, hS_in_W⟩ :=
    pigeonhole_disjoint S W hW_disj hW_pos (by rw [hW_len]; exact hScard)
  -- Helper: two distinct elements in the same local witness group cannot both be in S.
  have var_mutex_local : ∀ {j : ℕ} (hj : j < n) {w : ℕ × List ℕ} (hw : w ∈ varWitnesses)
      {a b : ℕ} (ha : a ∈ w.2) (hb : b ∈ w.2) (hab : a ≠ b)
      (ha_lt : a < varV) (hb_lt : b < varV),
      (⟨varBase j + a, varVert_lt hj ha_lt⟩ : Fin N) ∈ S →
      (⟨varBase j + b, varVert_lt hj hb_lt⟩ : Fin N) ∉ S := by
    intro j hj w hw a b ha hb hab ha_lt hb_lt hSa hSb
    let A := mkFinset (varBase j) w.2
    have hAW : A ∈ W := by
      simp only [W, List.mem_append, varGroups, List.mem_flatMap, List.mem_range, List.mem_map]
      exact Or.inl ⟨j, hj, w, hw, rfl⟩
    have hcard1 := hW_one A hAW
    have h1 : (⟨varBase j + a, varVert_lt hj ha_lt⟩ : Fin N) ∈ S ∩ A :=
      Finset.mem_inter.mpr ⟨hSa, (hmem_mkFinset ..).mpr ⟨a, ha, rfl⟩⟩
    have h2 : (⟨varBase j + b, varVert_lt hj hb_lt⟩ : Fin N) ∈ S ∩ A :=
      Finset.mem_inter.mpr ⟨hSb, (hmem_mkFinset ..).mpr ⟨b, hb, rfl⟩⟩
    have heq := Finset.card_le_one.mp hcard1.le _ h1 _ h2
    have := congrArg Fin.val heq
    dsimp only at this
    omega
  have tile_mutex_local : ∀ {i c : ℕ} (hi : i < m) (hc : c < 2 * n)
      {w : ℕ × List ℕ} (hw : w ∈ tileWitnesses)
      {a b : ℕ} (ha : a ∈ w.2) (hb : b ∈ w.2) (hab : a ≠ b)
      (ha_lt : a < tileV) (hb_lt : b < tileV),
      (⟨tileBase n i c + a, tileVert_lt hi hc ha_lt⟩ : Fin N) ∈ S →
      (⟨tileBase n i c + b, tileVert_lt hi hc hb_lt⟩ : Fin N) ∉ S := by
    intro i c hi hc w hw a b ha hb hab ha_lt hb_lt hSa hSb
    let A := mkFinset (tileBase n i c) w.2
    have hAW : A ∈ W := by
      simp only [W, List.mem_append, tileGroups, List.mem_flatMap, List.mem_range, List.mem_map]
      exact Or.inr ⟨i, hi, c, hc, w, hw, rfl⟩
    have hcard1 := hW_one A hAW
    have h1 : (⟨tileBase n i c + a, tileVert_lt hi hc ha_lt⟩ : Fin N) ∈ S ∩ A :=
      Finset.mem_inter.mpr ⟨hSa, (hmem_mkFinset ..).mpr ⟨a, ha, rfl⟩⟩
    have h2 : (⟨tileBase n i c + b, tileVert_lt hi hc hb_lt⟩ : Fin N) ∈ S ∩ A :=
      Finset.mem_inter.mpr ⟨hSb, (hmem_mkFinset ..).mpr ⟨b, hb, rfl⟩⟩
    have heq := Finset.card_le_one.mp hcard1.le _ h1 _ h2
    have := congrArg Fin.val heq
    dsimp only at this
    omega
  -- Helper: any constraint vertex is NOT in S, hence has a neighbor in S.
  have var_constraint_dom : ∀ {j r : ℕ} (hj : j < n) (hr : r < varV)
      (hnot : r ∉ varWitnesses.flatMap Prod.snd),
      ∃ u ∈ S, G.Adj ⟨varBase j + r, varVert_lt hj hr⟩ u := by
    intro j r hj hr hnot
    rcases hSdom ⟨varBase j + r, varVert_lt hj hr⟩ with hIn | ⟨u, huS, hadj⟩
    · exfalso
      obtain ⟨A, hAW, hvA⟩ := hS_in_W _ hIn
      simp only [W, List.mem_append, varGroups, tileGroups, List.mem_flatMap, List.mem_range,
        List.mem_map] at hAW
      rcases hAW with ⟨j', hj', w, hw, rfl⟩ | ⟨i', _, c', _, w, _, rfl⟩
      · rw [hmem_mkFinset] at hvA
        obtain ⟨u, hu, heq⟩ := hvA
        have hu_lt := (varWitnesses_disjoint_and_exact.2 w hw).2.2.2.1 u hu
        obtain ⟨-, rfl⟩ := varBase_inj_block hr hu_lt heq
        exact hnot (List.mem_flatMap.mpr ⟨w, hw, hu⟩)
      · rw [hmem_mkFinset] at hvA
        obtain ⟨u, _, heq⟩ := hvA
        exact var_ne_tile hj hr heq
    · exact ⟨u, huS, hadj.symm⟩
  have tile_constraint_dom : ∀ {i c r : ℕ} (hi : i < m) (hc : c < 2 * n) (hr : r < tileV)
      (hnot : r ∉ tileWitnesses.flatMap Prod.snd),
      ∃ u ∈ S, G.Adj ⟨tileBase n i c + r, tileVert_lt hi hc hr⟩ u := by
    intro i c r hi hc hr hnot
    rcases hSdom ⟨tileBase n i c + r, tileVert_lt hi hc hr⟩ with hIn | ⟨u, huS, hadj⟩
    · exfalso
      obtain ⟨A, hAW, hvA⟩ := hS_in_W _ hIn
      simp only [W, List.mem_append, varGroups, tileGroups, List.mem_flatMap, List.mem_range,
        List.mem_map] at hAW
      rcases hAW with ⟨j', hj', w, hw, rfl⟩ | ⟨i', _, c', hc', w, hw, rfl⟩
      · rw [hmem_mkFinset] at hvA
        obtain ⟨u, hu, heq⟩ := hvA
        have hu_lt := (varWitnesses_disjoint_and_exact.2 w hw).2.2.2.1 u hu
        exact var_ne_tile hj' hu_lt heq.symm
      · rw [hmem_mkFinset] at hvA
        obtain ⟨u, hu, heq⟩ := hvA
        have hu_lt := (tileWitnesses_disjoint_and_exact.2 w hw).2.2.2.2.2.1 u hu
        obtain ⟨-, -, rfl⟩ := tileBase_inj_block hc hc' hr hu_lt heq
        exact hnot (List.mem_flatMap.mpr ⟨w, hw, hu⟩)
    · exact ⟨u, huS, hadj.symm⟩
  -- Abbreviations for membership in S of local vertices.
  let inV (j r : ℕ) : Prop := ∃ h : varBase j + r < N, (⟨varBase j + r, h⟩ : Fin N) ∈ S
  let inT (i c r : ℕ) : Prop := ∃ h : tileBase n i c + r < N, (⟨tileBase n i c + r, h⟩ : Fin N) ∈ S
  have fin_mem : ∀ {u : ℕ} {h : u < N} {v : Fin N}, v ∈ S → v.1 = u → (⟨u, h⟩ : Fin N) ∈ S := by
    intro u h v hv heq
    have : (⟨u, h⟩ : Fin N) = v := Fin.ext heq.symm
    rwa [this]
  -- Generic local switch-step lemmas inside a variable gadget or a tile.
  have var_step : ∀ {j : ℕ} (hj : j < n) (u a f g t : ℕ),
      (u, [a, f]) ∈ varConstraintExpected →
      (g, [f, g, t]) ∈ varWitnesses →
      u ∈ [5, 11, 17, 23, 29, 35] →
      u < varV → a < varV → f < varV → t < varV → f ≠ t →
      u ≠ vPosOut → u ≠ vNegOut →
      inV j t → inV j a := by
    intro j hj u a f g t hce hgw huc hu ha hf ht hft hnp hnn ⟨_, hSt⟩
    obtain ⟨v, hvS, hadj⟩ := var_constraint_dom hj hu (var_constraints_not_in_witnesses u huc)
    rcases adj_from_var hm bits hj hu hadj with ⟨r', hr', hv', hl⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩
    · have hmem := var_constraint_nbhds (u, [a, f]) hce ⟨r', hr'⟩ hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hr_eq | hr_eq
      · subst hr_eq
        exact ⟨varVert_lt hj ha, by
          have : (⟨varBase j + r', varVert_lt hj ha⟩ : Fin N) = v := Fin.ext hv'.symm
          rwa [this]⟩
      · subst hr_eq
        exfalso
        have hSf : (⟨varBase j + r', varVert_lt hj hf⟩ : Fin N) ∈ S := by
          have : (⟨varBase j + r', varVert_lt hj hf⟩ : Fin N) = v := Fin.ext hv'.symm
          rwa [this]
        exact var_mutex_local hj hgw (by simp) (by simp) hft.symm ht hf hSt hSf
    · exact absurd hEq hnp
    · exact absurd hEq hnn
  have tile_step : ∀ {i c : ℕ} (hi : i < m) (hc : c < 2 * n) (u a f g t : ℕ),
      (u, [a, f]) ∈ tileConstraintExpected (bits.getD (i * (2 * n) + c) false)
        (decide (c + 1 < 2 * n)) →
      (g, [f, g, t]) ∈ tileWitnesses →
      u ∈ [13, 14, 15, 16, 22, 28, 39, 45, 51, 57, 63, 69, 75, 81] →
      u < tileV → a < tileV → f < tileV → t < tileV → f ≠ t →
      u ≠ tInH → u ≠ tOutH → u ≠ tInV → u ≠ tOutV →
      inT i c t → inT i c a := by
    intro i c hi hc u a f g t hce hgw huc hu ha hf ht hft h1 h2 h3 h4 ⟨_, hSt⟩
    obtain ⟨v, hvS, hadj⟩ := tile_constraint_dom hi hc hu (tile_constraints_not_in_witnesses u huc)
    rcases adj_from_tile hm bits hi hc hu hadj with
      ⟨r', hr', hv', hl⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩
    · have hmem := tile_constraint_nbhds _ _ (u, [a, f]) hce ⟨r', hr'⟩ hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hr_eq | hr_eq
      · subst hr_eq
        exact ⟨tileVert_lt hi hc ha, by
          have : (⟨tileBase n i c + r', tileVert_lt hi hc ha⟩ : Fin N) = v := Fin.ext hv'.symm
          rwa [this]⟩
      · subst hr_eq
        exfalso
        have hSf : (⟨tileBase n i c + r', tileVert_lt hi hc hf⟩ : Fin N) ∈ S := by
          have : (⟨tileBase n i c + r', tileVert_lt hi hc hf⟩ : Fin N) = v := Fin.ext hv'.symm
          rwa [this]
        exact tile_mutex_local hi hc hgw (by simp) (by simp) hft.symm ht hf hSt hSf
    · exact absurd hEq h2
    · exact absurd hEq h1
    · exact absurd hEq h4
    · exact absurd hEq h3
    · exact absurd hEq h3
    · exact absurd hEq h3
  -- Variable gadget implications and mutual exclusion.
  have var_pos_imp : ∀ j < n, inV j vPosOut → inV j 3 := fun j hj h =>
    var_step hj 5 3 6 8 9 (by decide) (var_switch_witnesses _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) <|
    var_step hj 11 9 12 14 15 (by decide) (var_switch_witnesses _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) <|
    var_step hj 17 15 18 20 21 (by decide) (var_switch_witnesses _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
  have var_neg_imp : ∀ j < n, inV j vNegOut → inV j 0 := fun j hj h =>
    var_step hj 23 0 24 26 27 (by decide) (var_switch_witnesses _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) <|
    var_step hj 29 27 30 32 33 (by decide) (var_switch_witnesses _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) <|
    var_step hj 35 33 36 38 39 (by decide) (var_switch_witnesses _ (by decide)) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
  have var_mutex : ∀ j < n, inV j 3 → ¬ inV j 0 := by
    intro j hj ⟨_, h3⟩ ⟨_, h0⟩
    exact var_mutex_local hj (var_switch_witnesses (2, [0, 2, 3]) (by decide))
      (by simp) (by simp) (by decide) (by decide) (by decide) h3 h0
  -- Tile vertical implication: tOutV -> fan_t (61) -> previous vertical output.
  have tile_outV_to_fan : ∀ {i c : ℕ} (hi : i < m) (hc : c < 2 * n),
      inT i c tOutV → inT i c 61 := by
    intro i c hi hc ⟨_, hSout⟩
    -- NW (16) has neighbors {7, 10, 17}; outV_t (20) ∈ S forces outV_f (17) ∉ S, so 7 or 10 ∈ S.
    obtain ⟨v1, hv1S, hadj1⟩ :=
      tile_constraint_dom hi hc (by decide : 16 < tileV)
        (tile_constraints_not_in_witnesses 16 (by decide))
    have hw34 : inT i c 7 ∨ inT i c 10 := by
      rcases adj_from_tile hm bits hi hc (by decide : 16 < tileV) hadj1 with
        ⟨r', hr', hv', hl⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩
      · have hmem := tile_constraint_nbhds _ _ (16, [7, 10, 17]) (by simp [tileConstraintExpected])
          ⟨r', hr'⟩ hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact Or.inl ⟨tileVert_lt hi hc (by decide), fin_mem hv1S hv'⟩
        · exact Or.inr ⟨tileVert_lt hi hc (by decide), fin_mem hv1S hv'⟩
        · exfalso
          have hS17 : (⟨tileBase n i c + 17, tileVert_lt hi hc (by decide)⟩ : Fin N) ∈ S :=
            fin_mem hv1S hv'
          exact tile_mutex_local hi hc (tile_switch_witnesses (19, [17, 19, 20]) (by decide))
            (by simp) (by simp) (by decide) (by decide) (by decide) hSout hS17
      all_goals (dsimp only [tInH, tOutH, tInV, tOutV] at hEq; omega)
    -- SE (14) has neighbors {1, 4, 85}; since 7 or 10 ∈ S, neither 1 nor 4 ∈ S, so 85 ∈ S!
    obtain ⟨v2, hv2S, hadj2⟩ :=
      tile_constraint_dom hi hc (by decide : 14 < tileV)
        (tile_constraints_not_in_witnesses 14 (by decide))
    have h85 : inT i c 85 := by
      rcases adj_from_tile hm bits hi hc (by decide : 14 < tileV) hadj2 with
        ⟨r', hr', hv', hl⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩
      · have hmem := tile_constraint_nbhds _ _ (14, [1, 4, 85]) (by simp [tileConstraintExpected])
          ⟨r', hr'⟩ hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        have hcore := tile_switch_witnesses (0, [0, 1, 4, 7, 10]) (by decide)
        rcases hmem with rfl | rfl | rfl
        · exfalso
          have hS1 : (⟨tileBase n i c + 1, tileVert_lt hi hc (by decide)⟩ : Fin N) ∈ S :=
            fin_mem hv2S hv'
          rcases hw34 with ⟨_, h7⟩ | ⟨_, h10⟩
          · exact tile_mutex_local hi hc hcore (by simp) (by simp) (by decide)
              (by decide) (by decide) h7 hS1
          · exact tile_mutex_local hi hc hcore (by simp) (by simp) (by decide)
              (by decide) (by decide) h10 hS1
        · exfalso
          have hS4 : (⟨tileBase n i c + 4, tileVert_lt hi hc (by decide)⟩ : Fin N) ∈ S :=
            fin_mem hv2S hv'
          rcases hw34 with ⟨_, h7⟩ | ⟨_, h10⟩
          · exact tile_mutex_local hi hc hcore (by simp) (by simp) (by decide)
              (by decide) (by decide) h7 hS4
          · exact tile_mutex_local hi hc hcore (by simp) (by simp) (by decide)
              (by decide) (by decide) h10 hS4
        · exact ⟨tileVert_lt hi hc (by decide), fin_mem hv2S hv'⟩
      all_goals (dsimp only [tInH, tOutH, tInV, tOutV] at hEq; omega)
    -- Chain R3 (85) -> R2 (79) -> R1 (73) -> fan (61).
    exact
      tile_step hi hc 69 61 70 72 73 (by simp [tileConstraintExpected])
        (tile_switch_witnesses _ (by decide)) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) <|
      tile_step hi hc 75 73 76 78 79 (by simp [tileConstraintExpected])
        (tile_switch_witnesses _ (by decide)) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) <|
      tile_step hi hc 81 79 82 84 85 (by simp [tileConstraintExpected])
        (tile_switch_witnesses _ (by decide)) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h85
  -- fan_t (61) -> previous row's tOutV (for i > 0) or variable gadget (for i = 0).
  have tile_fan_to_prev : ∀ {i c : ℕ} (hi : i < m) (hc : c < 2 * n),
      inT i c 61 →
        (0 < i ∧ inT (i - 1) c tOutV) ∨
        (i = 0 ∧ c % 2 = 0 ∧ inV (c / 2) vPosOut) ∨
        (i = 0 ∧ c % 2 = 1 ∧ inV (c / 2) vNegOut) := by
    intro i c hi hc ⟨_, hS61⟩
    obtain ⟨v, hvS, hadj⟩ :=
      tile_constraint_dom hi hc (by decide : tInV < tileV)
        (tile_constraints_not_in_witnesses tInV (by decide))
    rcases adj_from_tile hm bits hi hc (by decide : tInV < tileV) hadj with
      ⟨r', hr', hv', hl⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨-, hi0, hv'⟩ |
      ⟨-, hi0, hp, hv'⟩ | ⟨-, hi0, hp, hv'⟩
    · exfalso
      have hmem := tile_constraint_nbhds _ _ (57, [58]) (by simp [tileConstraintExpected])
        ⟨r', hr'⟩ hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      have hS58 : (⟨tileBase n i c + 58, tileVert_lt hi hc (by decide)⟩ : Fin N) ∈ S :=
        fin_mem hvS hv'
      exact tile_mutex_local hi hc (tile_switch_witnesses (60, [58, 60, 61]) (by decide))
        (by simp) (by simp) (by decide) (by decide) (by decide) hS61 hS58
    · dsimp only [tInV, tOutH] at hEq; omega
    · dsimp only [tInV, tInH] at hEq; omega
    · dsimp only [tInV, tOutV] at hEq; omega
    · exact Or.inl ⟨hi0, tileVert_lt (by omega) hc (by decide),
        fin_mem hvS hv'⟩
    · exact Or.inr (Or.inl ⟨hi0, hp, varVert_lt (by omega) (by decide),
        fin_mem hvS hv'⟩)
    · exact Or.inr (Or.inr ⟨hi0, hp, varVert_lt (by omega) (by decide),
        fin_mem hvS hv'⟩)
  -- By induction on i, inT i c 61 propagates all the way to the top variable switch.
  have vert_to_var : ∀ i < m, ∀ c < 2 * n, inT i c 61 →
      if c % 2 = 0 then inV (c / 2) 3 else inV (c / 2) 0 := by
    intro i
    induction i with
    | zero =>
      intro hi c hc h61
      rcases tile_fan_to_prev hi hc h61 with ⟨h0, -⟩ | ⟨-, hp, hpos⟩ | ⟨-, hp, hneg⟩
      · omega
      · simp only [hp, ↓reduceIte]; exact var_pos_imp (c / 2) (by omega) hpos
      · simp only [show c % 2 ≠ 0 by omega, ↓reduceIte]; exact var_neg_imp (c / 2) (by omega) hneg
    | succ i ih =>
      intro hi c hc h61
      rcases tile_fan_to_prev hi hc h61 with ⟨-, hprev⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
      · exact ih (by omega) c hc (tile_outV_to_fan (by omega) hc (by simpa using hprev))
      · omega
      · omega
  -- Tile horizontal implication: rightmost NE or tOutH ∈ S implies inH1_t (26) ∈ S.
  have tile_core_to_inH1 : ∀ {i c : ℕ} (hi : i < m) (hc : c < 2 * n),
      (c + 1 = 2 * n ∨ inT i c tOutH) → inT i c 26 := by
    intro i c hi hc hright
    -- First show w2 (4) or w3 (7) ∈ S from NE (15).
    obtain ⟨v1, hv1S, hadj1⟩ :=
      tile_constraint_dom hi hc (by decide : 15 < tileV)
        (tile_constraints_not_in_witnesses 15 (by decide))
    have hw23 : inT i c 4 ∨ inT i c 7 := by
      rcases adj_from_tile hm bits hi hc (by decide : 15 < tileV) hadj1 with
        ⟨r', hr', hv', hl⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩
      · have hmem := tile_constraint_nbhds _ _
          (15, if decide (c + 1 < 2 * n) then [4, 7, 34] else [4, 7])
          (by simp [tileConstraintExpected]) ⟨r', hr'⟩ hl
        by_cases hcn : c + 1 < 2 * n
        · simp only [hcn, decide_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
            or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact Or.inl ⟨tileVert_lt hi hc (by decide), fin_mem hv1S hv'⟩
          · exact Or.inr ⟨tileVert_lt hi hc (by decide), fin_mem hv1S hv'⟩
          · exfalso
            rcases hright with heq | hOutH
            · omega
            · -- Chain H4 (55) -> H3 (49) -> H2 (43) -> H1 (37), contradicting 34 ∈ S!
              have ⟨_, h37⟩ : inT i c 37 :=
                tile_step hi hc 39 37 40 42 43 (by simp [tileConstraintExpected])
                  (tile_switch_witnesses _ (by decide)) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) <|
                tile_step hi hc 45 43 46 48 49 (by simp [tileConstraintExpected])
                  (tile_switch_witnesses _ (by decide)) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) <|
                tile_step hi hc 51 49 52 54 55 (by simp [tileConstraintExpected])
                  (tile_switch_witnesses _ (by decide)) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) hOutH
              have hS34 : (⟨tileBase n i c + 34, tileVert_lt hi hc (by decide)⟩ : Fin N) ∈ S :=
                fin_mem hv1S hv'
              exact tile_mutex_local hi hc (tile_switch_witnesses (36, [34, 36, 37]) (by decide))
                (by simp) (by simp) (by decide) (by decide) (by decide) h37 hS34
        · simp only [hcn, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
            List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · exact Or.inl ⟨tileVert_lt hi hc (by decide), fin_mem hv1S hv'⟩
          · exact Or.inr ⟨tileVert_lt hi hc (by decide), fin_mem hv1S hv'⟩
      all_goals (dsimp only [tInH, tOutH, tInV, tOutV] at hEq; omega)
    -- From SW (13) with neighbors {1, 10, 32}, since 4 or 7 ∈ S, neither 1 nor 10 ∈ S, so 32 ∈ S!
    obtain ⟨v2, hv2S, hadj2⟩ :=
      tile_constraint_dom hi hc (by decide : 13 < tileV)
        (tile_constraints_not_in_witnesses 13 (by decide))
    have h32 : inT i c 32 := by
      rcases adj_from_tile hm bits hi hc (by decide : 13 < tileV) hadj2 with
        ⟨r', hr', hv', hl⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩
      · have hmem := tile_constraint_nbhds _ _ (13, [1, 10, 32]) (by simp [tileConstraintExpected])
          ⟨r', hr'⟩ hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        have hcore := tile_switch_witnesses (0, [0, 1, 4, 7, 10]) (by decide)
        rcases hmem with rfl | rfl | rfl
        · exfalso
          have hS1 : (⟨tileBase n i c + 1, tileVert_lt hi hc (by decide)⟩ : Fin N) ∈ S :=
            fin_mem hv2S hv'
          rcases hw23 with ⟨_, h4⟩ | ⟨_, h7⟩
          · exact tile_mutex_local hi hc hcore (by simp) (by simp) (by decide)
              (by decide) (by decide) h4 hS1
          · exact tile_mutex_local hi hc hcore (by simp) (by simp) (by decide)
              (by decide) (by decide) h7 hS1
        · exfalso
          have hS10 : (⟨tileBase n i c + 10, tileVert_lt hi hc (by decide)⟩ : Fin N) ∈ S :=
            fin_mem hv2S hv'
          rcases hw23 with ⟨_, h4⟩ | ⟨_, h7⟩
          · exact tile_mutex_local hi hc hcore (by simp) (by simp) (by decide)
              (by decide) (by decide) h4 hS10
          · exact tile_mutex_local hi hc hcore (by simp) (by simp) (by decide)
              (by decide) (by decide) h7 hS10
        · exact ⟨tileVert_lt hi hc (by decide), fin_mem hv2S hv'⟩
      all_goals (dsimp only [tInH, tOutH, tInV, tOutV] at hEq; omega)
    -- Chain inH2 (32) -> inH1 (26).
    exact tile_step hi hc 28 26 29 31 32 (by simp [tileConstraintExpected])
      (tile_switch_witnesses _ (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) h32
  -- inH1_t (26) -> either (c > 0 and prev tOutH) or (isOr = true and fan_t 61).
  have tile_inH1_to_prev : ∀ {i c : ℕ} (hi : i < m) (hc : c < 2 * n),
      inT i c 26 →
        (0 < c ∧ inT i (c - 1) tOutH) ∨
        (bits.getD (i * (2 * n) + c) false = true ∧ inT i c 61) := by
    intro i c hi hc ⟨_, hS26⟩
    obtain ⟨v, hvS, hadj⟩ :=
      tile_constraint_dom hi hc (by decide : tInH < tileV)
        (tile_constraints_not_in_witnesses tInH (by decide))
    rcases adj_from_tile hm bits hi hc (by decide : tInH < tileV) hadj with
      ⟨r', hr', hv', hl⟩ | ⟨hEq, -⟩ | ⟨-, hc0, hv'⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩
    · have hmem := tile_constraint_nbhds _ _
        (22, if bits.getD (i * (2 * n) + c) false then [23, 67] else [23])
        (by simp [tileConstraintExpected]) ⟨r', hr'⟩ hl
      by_cases hor : bits.getD (i * (2 * n) + c) false = true
      · simp only [hor, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exfalso
          have hS23 : (⟨tileBase n i c + 23, tileVert_lt hi hc (by decide)⟩ : Fin N) ∈ S :=
            fin_mem hvS hv'
          exact tile_mutex_local hi hc (tile_switch_witnesses (25, [23, 25, 26]) (by decide))
            (by simp) (by simp) (by decide) (by decide) (by decide) hS26 hS23
        · right
          refine ⟨hor, ?_⟩
          have h67 : inT i c 67 :=
            ⟨tileVert_lt hi hc (by decide), fin_mem hvS hv'⟩
          exact tile_step hi hc 63 61 64 66 67 (by simp [tileConstraintExpected])
            (tile_switch_witnesses _ (by decide)) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h67
      · have horf : bits.getD (i * (2 * n) + c) false = false := Bool.eq_false_iff.mpr hor
        simp only [horf, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false] at hmem
        subst hmem
        exfalso
        have hS23 : (⟨tileBase n i c + 23, tileVert_lt hi hc (by decide)⟩ : Fin N) ∈ S :=
          fin_mem hvS hv'
        exact tile_mutex_local hi hc (tile_switch_witnesses (25, [23, 25, 26]) (by decide))
          (by simp) (by simp) (by decide) (by decide) (by decide) hS26 hS23
    · dsimp only [tInH, tOutH] at hEq; omega
    · exact Or.inl ⟨hc0, tileVert_lt hi (by omega) (by decide),
        fin_mem hvS hv'⟩
    · dsimp only [tInH, tOutV] at hEq; omega
    · dsimp only [tInH, tInV] at hEq; omega
    · dsimp only [tInH, tInV] at hEq; omega
    · dsimp only [tInH, tInV] at hEq; omega
  -- For each clause i < m, walk left from c = 2*n - 1 to find an active OR-gate column.
  have exists_sat_col : ∀ i < m,
      ∃ c < 2 * n, bits.getD (i * (2 * n) + c) false = true ∧ inT i c 61 := by
    intro i hi
    have hwalk : ∀ c < 2 * n, inT i c 26 →
        ∃ c' ≤ c, bits.getD (i * (2 * n) + c') false = true ∧ inT i c' 61 := by
      intro c
      induction c with
      | zero =>
        intro hc h26
        rcases tile_inH1_to_prev hi hc h26 with ⟨h0, -⟩ | ⟨hor, h61⟩
        · omega
        · exact ⟨0, le_rfl, hor, h61⟩
      | succ c ih =>
        intro hc h26
        rcases tile_inH1_to_prev hi hc h26 with ⟨-, hprev⟩ | ⟨hor, h61⟩
        · obtain ⟨c', hc', hor, h61⟩ :=
            ih (by omega) (tile_core_to_inH1 hi (by omega) (Or.inr (by simpa using hprev)))
          exact ⟨c', by omega, hor, h61⟩
        · exact ⟨c + 1, le_rfl, hor, h61⟩
    have hlast : inT i (2 * n - 1) 26 :=
      tile_core_to_inH1 hi (by omega) (Or.inl (by omega))
    obtain ⟨c', hc', hor, h61⟩ := hwalk (2 * n - 1) (by omega) hlast
    exact ⟨c', by omega, hor, h61⟩
  -- Extract the satisfying assignment a of length n.
  let a : List Bool := (List.range n).map fun j => decide (inV j 3)
  refine ⟨a, fun cl hcl => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcl
  obtain ⟨c, hc, hor, h61⟩ := exists_sat_col i hi
  have hslot := (getD_paddedBits hφ hi hc).mp hor
  have hv := vert_to_var i hi c hc h61
  have hj : c / 2 < n := by omega
  have ha_get : a[c / 2]? = some (decide (inV (c / 2) 3)) := by
    simp [a, hj]
  refine ⟨c / 2, decide (c % 2 = 0), hslot, ?_⟩
  rw [ha_get]
  congr 1
  by_cases hp : c % 2 = 0
  · simp only [hp, ↓reduceIte] at hv
    simp [hp, hv]
  · simp only [hp, ↓reduceIte] at hv
    have hnot3 : ¬ inV (c / 2) 3 := fun h3 => var_mutex (c / 2) hj h3 hv
    simp [hp, hnot3]

/-! ### Combined equivalence -/

/- For every nonempty dense CNF formula `φ` whose clauses have length at most `n` (with `n ≥ 1`),
the partial-grid DOMINATING SET instance `gridInstance φ.length n (paddedBits n φ)` is feasible
if and only if `φ` is satisfiable. -/
theorem gridInstance_feasible_iff {φ : CNF} {n : ℕ}
    (hm : 0 < φ.length) (hn : 0 < n) (hφ : ∀ c ∈ φ, c.length ≤ n) :
    DominatingSetFeasible (gridInstance φ.length n (paddedBits n φ)) ↔
      ∃ a : List Bool, cnfSat φ a :=
  ⟨backward_sat hm hn hφ, fun ⟨_, ha⟩ => forward_feasible hm hn hφ ha⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Correctness
