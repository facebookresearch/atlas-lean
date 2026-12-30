/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Stream
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.PolyComponents
import CSLibExt.Computability.Complexity.PairEncodingConverter

/-!
# Encoding the weighted-chain instance

Emit one delimited binary weight per job and convert the chain mask to a list
of immediate arcs. The last field scales the slot limit by a fixed factor.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

open ComplexityTheory BitstringEncoding
open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

local notation "Word" => List Bool

/-- The number of cuts read from a graph word. -/
def readCuts (s : Word) := cuts (vertices s) (edges s).length

/-- The unscaled bin quota read from a graph word. -/
def readQuota (s : Word) := quota (vertices s) (edges s).length

/-- The coloring item list of the graph read from a word. -/
def readItems (s : Word) := colorItems (vertices s) (edges s)

private theorem poly_readCuts : PolyCount readCuts := poly_cuts poly_vertices poly_edges_length

private theorem poly_readQuota : PolyCount readQuota := poly_quota poly_vertices poly_edges_length

private theorem poly_mask {n : Word → ℕ} (hn : PolyCount n) :
    IsPolyTime (fun s => mask (n s)) := by
  have h := polyFlatMapRange (f := fun s i => [decide (i + 1 < n s)]) hn
    (polyBit ((((PolyCount.length polyFirstFrame).add (PolyCount.const 1)).add
      (PolyCount.const 1)).le (hn.precomp polyAfterFrame)))
  convert h using 2 with s
  unfold mask
  induction List.range (n s) with
  | nil => rfl
  | cons k l ih => simp [ih]

/-- The serialized arc mask for the graph word is polynomial-time computable
before translating positions into binary arc labels. -/
theorem poly_bits :
    IsPolyTime (fun s => bits (readCuts s) (target (readCuts s) (readQuota s))
      ((readItems s).map (size (readCuts s)))) := by
  have hp := poly_readCuts
  have hb := poly_target hp poly_readQuota
  have hf : BlockMap (fun s i => mask (size (readCuts s) i)) :=
    fun hs hi => poly_mask (poly_size (hp.precomp hs) hi)
  simp only [bits, List.flatMap_map]
  exact polyAppend (poly_mask (poly_guardSize hp hb)) (poly_colorItems hf)

/-- The binary encoding of the immediate chain arcs is computable in polynomial
time on every graph word by the public mask-to-arcs machine. -/
theorem poly_arcs :
    IsPolyTime (fun s => bitEncode (packedArcs (readCuts s) (readQuota s) (readItems s))) :=
  poly_bits.comp isPolyTime_maskToArcs

private theorem emit_item :
    BlockMap (fun s i => (itemBlock (readCuts s)
      (base (readCuts s) (target (readCuts s) (readQuota s))) (size (readCuts s) i)).flatMap
        fun w => delimit (bitEncode w)) := by
  intro x k hx hk
  have hp := poly_readCuts.precomp hx
  have hb := poly_target hp (poly_readQuota.precomp hx)
  have hw := poly_base hp hb
  have ha := poly_size hp hk
  simp only [itemBlock, List.flatMap_map]
  apply polyFlatMapRange ha
  exact (poly_itemWeight (hp.precomp polyAfterFrame) (hw.precomp polyAfterFrame)
    (ha.precomp polyAfterFrame) (PolyCount.length polyFirstFrame)).binary.comp polyDelimit

/-- The binary weight list for a graph word is computable in polynomial time by
concatenating the guard stream with one stream per coloring item. -/
theorem poly_weights :
    IsPolyTime (fun s => bitEncode (packedWeights (readCuts s) (readQuota s) (readItems s))) := by
  have hp := poly_readCuts
  have hb := poly_target hp poly_readQuota
  have hw := poly_base hp hb
  simp only [packedWeights, weights, bitEncode_eq_flatMap, List.flatMap_append,
    List.flatMap_map, List.flatMap_assoc]
  apply polyAppend
  · apply polyFlatMapRange (poly_guardSize hp hb)
    exact (poly_guardWeight (hp.precomp polyAfterFrame) (hb.precomp polyAfterFrame)
      (hw.precomp polyAfterFrame) (PolyCount.length polyFirstFrame)).binary.comp polyDelimit
  · exact poly_colorItems emit_item

/-- The scaled slot limit has a polynomial-time binary encoding for each fixed
multiplier `d`, on every graph word. -/
theorem poly_bound (d : ℕ) :
    IsPolyTime (fun s => bitEncode (d * limit (readCuts s)
      (target (readCuts s) (readQuota s)))) :=
  ((PolyCount.const d).mul (poly_limit poly_readCuts
    (poly_target poly_readCuts poly_readQuota))).binary

/-- For a graph with `n` vertices and edge list `es`, form the chain weights,
immediate arcs and the slot limit multiplied by `d`. -/
def chainInstance (d n : ℕ) (es : List (ℕ × ℕ)) : List ℕ × List (ℕ × ℕ) × ℕ :=
  let P := cuts n es.length
  let b := quota n es.length
  (packedWeights P b (colorItems n es), packedArcs P b (colorItems n es),
    d * limit P (target P b))

/-- Read an arbitrary graph word and emit the binary chain instance with
fixed cost multiplier `d`. -/
def encodeChains (d : ℕ) (s : Word) :=
  bitEncode (chainInstance d (vertices s) (edges s))

/-- The chain encoder with fixed multiplier `d` is polynomial time on all words. -/
theorem poly_encodeChains (d : ℕ) : IsPolyTime (encodeChains d) :=
  polyPack poly_weights (polyPack poly_arcs (poly_bound d))

/-- On an encoded graph the chain encoder emits exactly the intended instance. -/
theorem encodeChains_encodeE (d n : ℕ) (es : List (ℕ × ℕ)) :
    encodeChains d (Cslib.Complexity.Karp.encodeE n es) = bitEncode (chainInstance d n es) := by
  rw [encodeChains, vertices_encodeE, edges_encodeE]

end MetaMathlibExt.Complexity.NPComplete.UnitChainPacking
