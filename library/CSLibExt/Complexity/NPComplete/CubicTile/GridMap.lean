/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CubicTile.PolyAdj
public import CSLibExt.Computability.Complexity.Karp.Color
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# From the grid to a binary graph instance

Scan the square of the vertex range in lexicographic order. Keep the
increasing pairs that are adjacent. Each retained pair is delimited
once inside the edge list. The graph size and threshold are written in binary.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicTile

open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt ComplexityTheory BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

noncomputable section

variable {m n a b : ℕ} {bits : List Bool}

open Classical in
/-- Enumerate each edge of the grid gadget with the smaller endpoint first. -/
def edges (m n : ℕ) (bits : List Bool) : List (ℕ × ℕ) :=
  let vs := List.range (order m n)
  (vs ×ˢ vs).filter fun e => decide (e.1 < e.2 ∧ Adj m n bits e.1 e.2)

/-- The two endpoints are in range, strictly increasing, and adjacent. These
conditions suffice for membership. -/
theorem mem_edges : (a, b) ∈ edges m n bits ↔
    a < order m n ∧ b < order m n ∧ a < b ∧ Adj m n bits a b := by
  simp [edges, List.mem_product, and_assoc]

/-- The list has no repeated edges, by `List.Nodup.filter` and `List.Nodup.product` on two
duplicate-free ranges. -/
theorem nodup_edges (m n : ℕ) (bits : List Bool) : (edges m n bits).Nodup :=
  (List.nodup_range.product List.nodup_range).filter _

/-- Adjacency has no loops if the grid has at least two vertices. -/
theorem adj_ne (hn : 2 ≤ order m n) (ha : Adj m n bits a b) : a ≠ b := by
  rcases ha with h | ⟨_, h⟩
  · unfold Consecutive at h
    omega
  · exact h.bounds.2.2

/-- When there are at least two vertices the edge list realizes exactly
the prescribed adjacency on the vertex range. -/
theorem graph_adj (hn : 2 ≤ order m n) (i j : Fin (order m n)) :
    (edgeGraph (order m n) (edges m n bits)).Adj i j ↔ Adj m n bits i.val j.val := by
  rw [edgeGraph, SimpleGraph.fromRel_adj, mem_edges, mem_edges]
  constructor
  · rintro ⟨_, ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    have he := adj_ne hn h
    refine ⟨fun e => he (congrArg Fin.val e), ?_⟩
    rcases lt_or_gt_of_ne he with hl | hl
    · exact .inl ⟨i.isLt, j.isLt, hl, h⟩
    · exact .inr ⟨j.isLt, i.isLt, hl, h.symm⟩

/-- The graph instance with a threshold of 9179 times the number of cells. -/
def instanceOf (m n : ℕ) (bits : List Bool) : ℕ × List (ℕ × ℕ) × ℕ :=
  (order m n, edges m n bits, m * n * 9179)

open Classical in
private theorem encode_edges (m n : ℕ) (bits : List Bool) :
    bitEncode (edges m n bits) = (List.range (order m n)).flatMap fun a =>
      (List.range (order m n)).flatMap fun b =>
        if a < b ∧ Adj m n bits a b then delimit (bitEncode (a, b)) else [] := by
  let p := fun e : ℕ × ℕ => decide (e.1 < e.2 ∧ Adj m n bits e.1 e.2)
  have enc (l : List (ℕ × ℕ)) :
      bitEncode (l.filter p) = l.flatMap fun e => if p e then delimit (bitEncode e) else [] := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      cases he : p e
      · simp [he, ih]
      · simp only [List.filter_cons, he, List.flatMap_cons, ite_true, ← ih]
        rfl
  let vs := List.range (order m n)
  change bitEncode ((vs.flatMap (fun a => vs.map (Prod.mk a))).filter p) = _
  rw [enc, List.flatMap_assoc]
  simp only [List.flatMap_map, p, decide_eq_true_eq, vs]

variable {rows cols u v : List Bool → ℕ} {payload : List Bool → List Bool}

open Classical in
private theorem polyEmit (hm : PolyCount rows) (hn : PolyCount cols) (hf : IsPolyTime payload)
    (hu : PolyCount u) (hv : PolyCount v) : IsPolyTime (fun w =>
      if u w < v w ∧ Adj (rows w) (cols w) (payload w) (u w) (v w) then
        delimit (bitEncode (u w, v w)) else []) := by
  have hg := IsPolyTime.combine Bool.and ((hu.add (PolyCount.const 1)).le hv)
    (polyAdj hm hn hf hu hv)
  have hpair : IsPolyTime (fun w => bitEncode (u w, v w)) := polyPack hu.binary hv.binary
  simpa only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
    Nat.lt_iff_add_one_le] using
    polyIte hg (hpair.comp polyDelimit) (polyConst [])

/-- For polynomial-time unary dimensions and bit payload, the binary encoding
of the full edge list is polynomial-time computable. -/
theorem polyEdges (hm : PolyCount rows) (hn : PolyCount cols) (hf : IsPolyTime payload) :
    IsPolyTime (fun w => bitEncode (edges (rows w) (cols w) (payload w))) := by
  simp only [encode_edges]
  have hN : PolyCount (fun w => order (rows w) (cols w)) := (PolyCount.const _).mul (hm.mul hn)
  apply polyFlatMapRange hN
  apply polyFlatMapRange (hN.precomp polyAfterFrame)
  have ht := polyAfterFrame.comp polyAfterFrame
  have hi := PolyCount.length polyFirstFrame
  exact polyEmit (hm.precomp ht) (hn.precomp ht) (ht.comp hf) (hi.precomp polyAfterFrame) hi

/-- The binary encoding of the entire instance is polynomial-time computable
from polynomial-time unary dimensions and a polynomial-time bit payload. -/
theorem polyInstance (hm : PolyCount rows) (hn : PolyCount cols) (hf : IsPolyTime payload) :
    IsPolyTime (fun w => bitEncode (instanceOf (rows w) (cols w) (payload w))) := by
  have hN := (PolyCount.const 26376).mul (hm.mul hn)
  have hk := (hm.mul hn).mul (PolyCount.const 9179)
  exact polyPack hN.binary (polyPack (polyEdges hm hn hf) hk.binary)

end

end MetaMathlibExt.Complexity.NPComplete.CubicTile
