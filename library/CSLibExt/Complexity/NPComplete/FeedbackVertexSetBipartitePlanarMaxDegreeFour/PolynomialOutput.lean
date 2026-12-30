/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.PolyLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# Polynomial-time output of the numbered graph

Count the contribution of the clause cliques by assigning a fixed word to each cell type.
The incidence list is one indexed pass over the list of links. Both dimensions are lengths
of the unary headers; all other arithmetic uses binary integers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell

open Cslib.Complexity.PolynomialEncoding

private def tokens (hit e : Bool) : List Bool :=
  List.replicate (∑ c : Row, (last hit e c).val) true

private def counts (m n : ℕ) (bits : List Bool) : List Bool :=
  rectangle m n fun i j => tokens (flags n bits i j).1 (decide (j + 1 < n))

private theorem count_eq (m n : ℕ) (bits : List Bool) :
    limit (matrix m n bits) = 3 * (m * n * Fintype.card Offset) +
      (12 * (m * n * 15) + (counts m n bits).length) := by
  have hc : disks m n = m * n * Fintype.card Offset := by
    rw [disks, Fintype.card_congr (unpack (m := m) (n := n)), Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have ha : Fintype.card (Index m n × Var) = m * n * 15 := by
    simp [Index, Var]
  have hu : (cells m n).toFinset = Finset.univ := by
    ext z
    obtain ⟨i, j⟩ := z
    rw [List.mem_toFinset, cells, List.mem_product]
    simp
  have hd : (cells m n).Nodup := (List.nodup_finRange m).product (List.nodup_finRange n)
  rw [limit, hc, Board.budget, ha, Fintype.sum_prod_type, counts, rectangle_eq,
    List.length_flatMap, ← List.sum_toFinset _ hd, hu]
  simp only [tokens, List.length_replicate]
  rfl

variable {A : Type} [BitstringEncoding A]

private theorem poly_counts {x y bits : A → List Bool} (hx : PolyRaw x) (hy : PolyRaw y)
    (hb : PolyRaw bits) :
    PolyRaw (fun a => counts (x a).length (y a).length (bits a)) := by
  apply poly_rectangle hx hy (fun a i j => tokens (flags (y a).length (bits a) i j).1
    (decide (j + 1 < (y a).length)))
  have orig : PolyRaw (fun p : (A × ℕ) × ℕ => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have n := orig.comp (hy.comp PolyRaw.length)
  have f := (poly_flags n (orig.comp hb) (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd).comp
    PolyRaw.fst
  have e := (((PolyRaw.snd (α := A × ℕ) (β := ℕ)).comp PolyRaw.succ).pair n).comp PolyRaw.natLt
  have row (b : Bool) := PolyRaw.ite e (PolyRaw.const (tokens b true))
    (PolyRaw.const (tokens b false))
  refine (PolyRaw.ite f (row true) (row false)).congr fun p => ?_
  dsimp only
  cases (flags (y p.1.1).length (bits p.1.1) p.1.2 p.2).1 <;>
    cases decide (p.2 + 1 < (y p.1.1).length) <;> rfl

private theorem poly_limit {x y bits : A → List Bool} (hx : PolyRaw x) (hy : PolyRaw y)
    (hb : PolyRaw bits) :
    PolyRaw (fun a => limit (matrix (x a).length (y a).length (bits a))) := by
  have area := (hx.comp PolyRaw.length).natMul (hy.comp PolyRaw.length)
  have times (c k : ℕ) := (PolyRaw.const c).natMul (area.natMul (PolyRaw.const k))
  have t := (poly_counts hx hy hb).comp PolyRaw.length
  have cost (k : ℕ) : PolyRaw (fun a => 3 * ((x a).length * (y a).length * k) +
      (12 * ((x a).length * (y a).length * 15) +
        (counts (x a).length (y a).length (bits a)).length)) :=
    (times 3 k).natAdd ((times 12 15).natAdd t)
  simp_rw [count_eq]
  exact cost (Fintype.card Offset)

private theorem poly_pack {n k : A → ℕ} {l : A → List (ℕ × ℕ)} (hn : PolyRaw n)
    (hk : PolyRaw k) (hl : PolyRaw l) : PolyRaw (fun a => Fan.pack (n a) (k a) (l a)) := by
  have size := hn.natAdd (hl.comp PolyRaw.length)
  refine size.pair (PolyRaw.pair ?_ hk)
  apply PolyRaw.listFlatMapIdx (f := fun a t =>
    [(t.1.1, n a + t.2), (t.1.2, n a + t.2)]) hl
  have item : PolyRaw (fun p : A × (ℕ × ℕ) × ℕ => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have mid := (PolyRaw.fst.comp hn).natAdd
    ((PolyRaw.snd (α := A) (β := (ℕ × ℕ) × ℕ)).comp PolyRaw.snd)
  exact PolyRaw.cons ((item.comp PolyRaw.fst).pair mid)
    (PolyRaw.singleton ((item.comp PolyRaw.snd).pair mid))

/-- The entire numbered instance, on arbitrary payloads, is raw polynomial-time when both
dimensions are lengths of raw polynomial-time bit lists and the payload is raw polynomial-time. -/
public theorem poly_instanceOf {x y bits : A → List Bool} (hx : PolyRaw x) (hy : PolyRaw y)
    (hb : PolyRaw bits) :
    PolyRaw (fun a => instanceOf (x a).length (y a).length (bits a)) := by
  have area := (hx.comp PolyRaw.length).natMul (hy.comp PolyRaw.length)
  have hs (k : ℕ) : PolyRaw (fun a => (x a).length * (y a).length * k * 11) :=
    (area.natMul (PolyRaw.const k)).natMul (PolyRaw.const 11)
  exact poly_pack (n := fun a => sites (x a).length (y a).length) (hs (Fintype.card Offset))
    (poly_limit hx hy hb) (poly_pairs hx hy hb)

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell
