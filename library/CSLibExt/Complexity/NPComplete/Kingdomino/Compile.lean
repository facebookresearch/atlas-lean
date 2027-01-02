/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.Kingdomino.Tape
public import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Polynomial-time construction of the KINGDOMINO instance

The vertex count used to generate selectors comes from the length of the unary graph word,
not from a binary field in an arbitrary decoded instance. The score bound counts ordered
same-color pairs whose first cell has a crown.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction

open MetaMathlibExt BitstringEncoding ComplexityTheory Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding FrameLoop GraphColoring.Hardness

private abbrev Word := List Bool
private abbrev Edges := List (ℕ × ℕ)
private abbrev Cell := ℕ × ℕ

private theorem rawTile {α : Type} [BitstringEncoding α] {x y : α → ℕ}
    (hx : PolyRaw x) (hy : PolyRaw y) : PolyRaw (fun a => tile (x a) (y a)) := by
  have hm : PolyRaw (fun p : ℕ × ℕ => p.1 % p.2) := BinaryNatArith.natMod_raw
  exact (hx.pair ((hx.pair (PolyRaw.const 2)).comp hm)).pair
    (hy.pair ((hy.pair (PolyRaw.const 2)).comp hm))

private theorem rawCore : PolyRaw core := by
  have hi := PolyRaw.id (α := ℕ)
  have hb := (PolyRaw.const 10000).natMul hi
  have l : PolyRaw lower := hb.natAdd (PolyRaw.const 11)
  have u : PolyRaw upper := hb.natAdd (PolyRaw.const 13)
  have b (k : ℕ) : PolyRaw (fun i => bar i k) :=
    (hb.natAdd (PolyRaw.const 15)).natAdd (PolyRaw.const (2 * k))
  have w (k : ℕ) : PolyRaw (fun i => wire i k 0) :=
    ((hb.natAdd (PolyRaw.const 20)).natAdd (PolyRaw.const (820 * k))).natAdd (PolyRaw.const 0)
  change PolyRaw (fun i => core i)
  unfold core
  repeat' first | apply PolyRaw.cons | apply rawTile
  all_goals
    first | exact PolyRaw.nil | exact l | exact u | exact b _ | exact w _ | exact PolyRaw.const _

private theorem rawChain (k : ℕ) : PolyRaw (fun i => chain i k) := by
  apply PolyRaw.listMap (h := fun _ : ℕ => List.range 401)
    (f := fun i j => tile (wire i k j) (wire i k (j + 1))) (PolyRaw.const _)
  have h : PolyRaw (fun p : ℕ × ℕ => 10000 * p.1 + 20 + 820 * k) :=
    (((PolyRaw.const 10000).natMul PolyRaw.fst).natAdd (PolyRaw.const 20)).natAdd
      (PolyRaw.const (820 * k))
  exact rawTile (h.natAdd ((PolyRaw.const 2).natMul PolyRaw.snd))
    (h.natAdd ((PolyRaw.const 2).natMul (PolyRaw.snd.natAdd (PolyRaw.const 1))))

private theorem rawBlock : PolyRaw block :=
  ((PolyRaw.const _).append rawCore).append (((rawChain 0).append (rawChain 1)).append (rawChain 2))

private theorem rawTest (k : ℕ) :
    PolyRaw (fun p : (ℕ × ℕ) × ℕ => test p.2 p.1.1 p.1.2 k) := by
  have j : PolyRaw (fun p : (ℕ × ℕ) × ℕ => 10000 * p.2) :=
    (PolyRaw.const 10000).natMul PolyRaw.snd
  have c (s : ℕ) : PolyRaw (fun p : (ℕ × ℕ) × ℕ => contact p.2 k s) :=
    ((j.natAdd (PolyRaw.const 3000)).natAdd (PolyRaw.const (4 * k))).natAdd
      (PolyRaw.const (2 * s))
  have r : PolyRaw (fun p : (ℕ × ℕ) × ℕ => prize p.2 k) :=
    (j.natAdd (PolyRaw.const 3015)).natAdd (PolyRaw.const (2 * k))
  have ht {f : (ℕ × ℕ) × ℕ → ℕ} (hf : PolyRaw f) (s : ℕ) :
      PolyRaw (fun p => tap (f p) (contact p.2 k s) k) := by
    have hw : PolyRaw (fun p => wire (f p) k 401) :=
      ((((PolyRaw.const 10000).natMul hf).natAdd (PolyRaw.const 20)).natAdd
        (PolyRaw.const (820 * k))).natAdd (PolyRaw.const (2 * 401))
    exact (rawTile hw hw).cons (rawTile hw (c s)).singleton
  exact ((ht (PolyRaw.fst.comp PolyRaw.fst) 0).append (ht (PolyRaw.fst.comp PolyRaw.snd) 1)).append
    ((rawTile (c 0) (c 1)).cons (rawTile r (c 0)).singleton)

private theorem rawTape : PolyRaw (fun p : Word × Edges => tape p.1.length p.2) := by
  have hc : PolyRaw checks := ((rawTest 0).append (rawTest 1)).append (rawTest 2)
  exact ((PolyRaw.const start).append
    (PolyRaw.listFlatMap (f := fun _ i => block i) (PolyRaw.fst.comp PolyRaw.rangeLength)
      (PolyRaw.snd.comp rawBlock))).append
    (PolyRaw.listFlatMapIdx (f := fun _ ej => checks ej) PolyRaw.snd (PolyRaw.snd.comp hc))

private def hits (L : List Cell) (c : Cell) := if c.2 = 1 then
  (L.map Prod.fst).flatMap (fun k => if k = c.1 then [true] else []) else []

private theorem rawHits : PolyRaw (fun l : List Cell => (l.flatMap (hits l)).length) := by
  have h : PolyRaw (fun p : List Cell × Cell => hits p.1 p.2) := by
    have htest : PolyRaw (fun p : (List Cell × Cell) × ℕ =>
        if p.2 = p.1.2.1 then [true] else []) := by
      refine (PolyRaw.ite ((PolyRaw.snd.pair
        (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst))).comp PolyRaw.natEq)
        (PolyRaw.const [true]) (PolyRaw.const [])).congr ?_
      intro p; simp
    have hmap : PolyRaw (fun p : List Cell × Cell => p.1.map Prod.fst) :=
      PolyRaw.listMap (f := fun _ (c : Cell) => c.1) PolyRaw.fst (PolyRaw.snd.comp PolyRaw.fst)
    refine (PolyRaw.ite (((PolyRaw.snd.comp PolyRaw.snd).pair (PolyRaw.const 1)).comp
      PolyRaw.natEq) (PolyRaw.listFlatMap (f := fun p k => if k = p.2.1 then [true] else [])
        hmap htest) (PolyRaw.const [])).congr ?_
    intro p; simp [hits]
  exact (PolyRaw.listFlatMap (f := hits) PolyRaw.id h).comp PolyRaw.length

private theorem score_hits {L : List Cell} (ht : Tagged L) :
    (L.flatMap (hits L)).length = ceilingScore L := by
  rw [List.length_flatMap, ceilingScore]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  have h (l : List ℕ) : (l.flatMap (fun k => if k = c.1 then [true] else [])).length =
      l.count c.1 := by
    induction l with
    | nil => rfl
    | cons k l ih =>
      by_cases e : k = c.1 <;> simp [e, ih]
  have := ht c hc
  rcases (show c.2 = 0 ∨ c.2 = 1 by omega) with h' | h' <;> simp [hits, h', h]

private theorem rawInstance : PolyRaw (fun p : Word × Edges => instanceOf p.1.length p.2) := by
  have hs : PolyRaw stock := PolyRaw.listFlatMap (h := fun l : List Domino => l)
    (f := fun _ d => [d.1, d.2]) PolyRaw.id
    ((PolyRaw.snd.comp PolyRaw.fst).cons (PolyRaw.snd.comp PolyRaw.snd).singleton)
  exact (rawTape.pair ((rawTape.comp hs).comp rawHits)).congr fun p => by
    rw [score_hits (tagged_tape _ _)]; rfl

private def edges (w : Word) : Edges :=
  (bitDecode (α := GraphColoring.GraphColoringInstance)
    (GraphColoring.Transducer.convF w)).elim [] fun i => i.2.1

/-- **The bit map.** Convert the unary graph produced by the SAT reduction to a canonical edge
list, padding its vertex set using the unary word length. Then emit the encoded tile instance. -/
public def encode (x : List Bool) : List Bool :=
  let w := reduceCol x
  bitEncode (instanceOf (w ++ w ++ w).length (edges w))

/-- The map to KINGDOMINO instances is polynomial-time, including the score threshold. -/
public theorem encode_poly : IsPolyTime encode := by
  have hn := polyCanonical_nat
  have hd := polyDecodable_nat
  have he : IsPolyTime edges := GraphColoring.Transducer.isPolyTime_convF.comp
    (PolyRaw.decodeElim (polyCanonical_prod hn
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hn hn)) hn))
      (polyDecodable_prod hd (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod hd hd)) hd)) (PolyRaw.snd.comp PolyRaw.fst) [])
  have hw := PolyRaw.id (α := Word)
  have hp := (((hw.append hw).append hw).pair (PolyRaw.of_bits he)).comp rawInstance
  exact (isPolyTime_reduceCol.comp hp.isPolyTime).comp KeyTheorems.PHCollapse.polyEncode

/-- On every input the map outputs the instance of a loop-free graph with in-range endpoints.
SAT accepts precisely when this graph admits a proper three-coloring. -/
public theorem encode_spec (x : List Bool) :
    ∃ n es, encode x = bitEncode (instanceOf n es) ∧
      (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) ∧
      (Cslib.CookLevin.satDec x = true ↔ ∃ c, ColProper c es) := by
  obtain ⟨n, es, e, h⟩ := reduceCol_range x
  have hb : ∀ q ∈ es, q.1 < n ∧ q.2 < n := fun q hq => ⟨(h q hq).1, (h q hq).2.1⟩
  let w := encodeE n es
  have bound : n + 3 * es.length ≤ (w ++ w ++ w).length := by
    have hlen (l : Edges) : n + l.length ≤ (encodeE n l).length := by
      induction l with
      | nil => simp [encodeE]
      | cons a l ih =>
        simp only [encodeE, List.length_append, List.length_replicate, List.length_cons,
          List.flatMap_cons] at ih ⊢
        omega
    have := hlen es
    simp only [w, List.length_append]
    omega
  have hp : ∀ q ∈ gad n es, q.1 < n + 3 * es.length ∧ q.2 < n + 3 * es.length ∧ q.1 ≠ q.2 :=
    fun q hq => by
      obtain ⟨_, h₁, h₂, h₃, _⟩ := (gad_good n es n le_rfl hb).2 q hq
      exact ⟨h₁, h₂, h₃⟩
  refine ⟨(w ++ w ++ w).length, gad n es, ?_, ?_, ?_⟩
  · simp only [encode, e, edges, convF_encodeE, bitDecode_bitEncode]; rfl
  · exact fun q hq => ⟨(hp q hq).1.trans_le bound, (hp q hq).2.1.trans_le bound, (hp q hq).2.2⟩
  · rw [satDec_eq_col3Dec_reduceCol, e, col3Dec_encodeE_eq_true, and_iff_right hb,
      ← colorable_iff_exists_colProper hp]
    exact (colorable_target_iff h).symm

end MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction
