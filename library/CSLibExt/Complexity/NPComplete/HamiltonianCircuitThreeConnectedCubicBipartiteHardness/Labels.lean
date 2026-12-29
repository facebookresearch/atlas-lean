/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Cubic
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Ports
import Mathlib.Data.List.Nodup

/-!
# Arithmetic labels of the rendered graph

One index covers the black vertex and the 65 labels of the white fragment at a
pair of mirror positions. The quotient recovers the vertex and position. The
remainder distinguishes the black vertex from the white fragment.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

open Selector HamiltonianCycleUndirected

namespace Layout

/-- Number of labels in the output graph. -/
@[expose] public def size (k : ℕ) := k * width k * 66

/-- Vertex type of the rendered graph. -/
public abbrev Vertex (k : ℕ) := Fin (size k)

variable {k : ℕ} {arc : ℕ → ℕ → Bool}

/-- Scaffold site containing a vertex. -/
@[expose] public def home (x : Vertex k) : Site := site k x.val

/-- The local label is 1 for a black vertex and 2 through 66 for a white fragment. -/
@[expose] public def mark (x : Vertex k) : ℕ := x.val % 66 + 1

/-- Legal local labels at each site. -/
@[expose] public def proper (u : Site) (p : ℕ) : Prop :=
  if white u then 2 ≤ p ∧ p ≤ 66 else p = 1

/-- The output for positive `k` has more than three vertices. -/
public theorem large (hk : 0 < k) : 3 < size k := by
  have hw : 0 < width k := by simp [width]
  have h := Nat.mul_pos hk hw
  unfold size
  omega

/-- For `k > 0`, encode the site and label modulo the size of the output graph. -/
@[expose] public def number (hk : 0 < k) (u : Site) (p : ℕ) : Vertex k :=
  ⟨(66 * (width k * u.2.1 + u.2.2) + (p - 1)) % size k,
    Nat.mod_lt _ (by have := large hk; omega)⟩

/-- Decoding always produces a valid site and a legal label there. -/
public theorem valid (x : Vertex k) : belongs k (home x) ∧ proper (home x) (mark x) := by
  have hw : 0 < width k := by simp [width]
  constructor
  · refine ⟨?_, Nat.mod_lt _ hw⟩
    change x.val / 66 / width k < k
    rw [Nat.div_lt_iff_lt_mul hw, Nat.div_lt_iff_lt_mul (by decide : 0 < 66)]
    exact x.isLt
  have hh (b : Bool) (r : ℕ) (hr : r < 66) :
      (if (b != (b != (r != 0))) = true then 2 ≤ r + 1 ∧ r + 1 ≤ 66 else r + 1 = 1) := by
    cases b <;> by_cases h : r = 0 <;> simp [h] <;> omega
  · exact hh _ _ (Nat.mod_lt _ (by decide))

/-- For positive `k`, decoding the index of a valid pair recovers both coordinates. -/
public theorem decode (hk : 0 < k) {u : Site} {p : ℕ} (hu : belongs k u) (hp : proper u p) :
    home (number hk u p) = u ∧ mark (number hk u p) = p := by
  obtain ⟨s, i, q⟩ := u
  obtain ⟨hi, hq⟩ := hu
  change i < k at hi
  change q < width k at hq
  have hw : 0 < width k := by simp [width]
  have range : 1 ≤ p ∧ p ≤ 66 := by unfold proper at hp; split at hp <;> omega
  have hr : p - 1 < 66 := by omega
  have small : 66 * (width k * i + q) + (p - 1) < size k := by
    have hmul := Nat.mul_le_mul_left (width k) (show i + 1 ≤ k from hi)
    rw [Nat.mul_succ, Nat.mul_comm (width k) k] at hmul
    unfold size
    omega
  have div : (number hk (s, i, q) p).val / 66 = width k * i + q := by
    simp only [number, Nat.mod_eq_of_lt small, Nat.mul_add_div (by decide : 0 < 66),
      Nat.div_eq_of_lt hr, Nat.add_zero]
  have md : (number hk (s, i, q) p).val % 66 = p - 1 := by
    simp only [number, Nat.mod_eq_of_lt small, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  simp only [home, mark, site, div, md, Nat.mul_add_mod, Nat.mul_add_div hw,
    Nat.div_eq_of_lt hq, Nat.add_zero, Nat.mod_eq_of_lt hq, Prod.mk.injEq, eq_self, and_true]
  simp only [proper, white] at hp
  cases s <;> cases h : light q <;> simp [h] at hp ⊢ <;> omega

/-- For positive `k`, encoding the recovered coordinates gives back the vertex. -/
public theorem encode (hk : 0 < k) (x : Vertex k) : number hk (home x) (mark x) = x := by
  apply Fin.ext
  simp only [number, home, site, mark, Nat.add_sub_cancel, Nat.div_add_mod,
    Nat.mod_eq_of_lt x.isLt]

/-- For positive `k`, a vertex is determined by its two coordinates. -/
public theorem ext (hk : 0 < k) {x y : Vertex k} (he : home x = home y)
    (hm : mark x = mark y) : x = y := by
  rw [← encode hk x, he, hm, encode]

/-- For positive `k` and a valid site, transport a complete listing of its local labels
to a listing without repetitions of exactly the vertices at that site. -/
public theorem fiber (hk : 0 < k) {u : Site} (hu : belongs k u) {p : List ℕ}
    (hp : Lists (proper u) p) : Lists (fun x => True ∧ home x = u) (p.map (number hk u)) := by
  constructor
  · apply hp.1.map_on
    intro i hi j hj he
    rw [← (decode hk hu ((hp.2 i).mp hi)).2, he, (decode hk hu ((hp.2 j).mp hj)).2]
  · intro x
    simp only [List.mem_map, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (decode hk hu ((hp.2 i).mp hi)).1
    · rintro rfl
      exact ⟨mark x, (hp.2 _).mpr (valid x).2, encode hk x⟩

/-- The ordered-pair filter produces a well-formed undirected instance for `k > 0`. -/
public theorem simple (hk : 0 < k) (arc : ℕ → ℕ → Bool) :
    HamiltonianCycleUndirected.WellFormed (render k arc) := by
  classical
  refine ⟨Nat.lt_trans (by decide : 0 < 3) (large hk),
    (List.nodup_range.product List.nodup_range).filter _, ?_⟩
  rintro ⟨i, j⟩ he
  simp only [render, List.mem_filter, List.mem_product, List.mem_range, decide_eq_true_eq] at he ⊢
  exact ⟨he.1.1, he.1.2, he.2.1.ne, fun h => he.2.1.not_ge h.2.1.le⟩

/-- Adjacency is precisely the symmetric closure of the emitted relation on distinct labels. -/
public theorem adjacent {x y : Vertex k} : (Graph (render k arc)).Adj x y ↔
    x ≠ y ∧ (joined k arc x y ∨ joined k arc y x) := by
  classical
  have hx : x.val < k * width k * 66 := x.isLt
  have hy : y.val < k * width k * 66 := y.isLt
  change (Cslib.Complexity.Karp.edgeGraph (size k) (render k arc).2).Adj x y ↔ _
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  simp only [render, List.mem_filter, List.mem_product, List.mem_range, decide_eq_true_eq,
    hx, hy, and_self, true_and, ne_eq, Fin.ext_iff]
  grind

end Layout

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
