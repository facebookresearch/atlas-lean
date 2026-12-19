/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.CascadingBloomFilter

/-!
# Tests for cascading Bloom filters for de Bruijn graph nodes

Words are lists over `Fin 4`, with the letters `A, C, G, T` encoded as `0, 1, 2, 3`. The nodes are
the six `3`-mers `ACG, CGT, GTT, TTG, TGC, GCA` of the read `ACGTTGCA` (`kmers 3 read`). The hash
functions are `w ↦ (a · code w + b) mod (m + 1)`, where `code w` is the value of `w` in base `4`.
The filters `B₁, …, B₆` have `15, 6, 7, 4, 5, 4` bits, with the parameters `(a, b)` equal to
`(3, 1), (8, 9)` for `B₁`, `(4, 8), (7, 10)` for `B₂`, `(12, 3)` for `B₃`, `(7, 12)` for `B₄`,
`(12, 0)` for `B₅` and `(13, 13), (13, 9)` for `B₆`; every later filter has `2` bits and the
parameters `(1, 0)`. The cascade then has
`T₁ = {AGT, CAC, CGG, GGC, TGA}`, `T₂ = {GTT, TTG}`, `T₃ = {CGG, GGC}`, `T₄ = {TTG}` and `T₅ = ∅`,
and the first filter that rejects `AAC, ACG, AGT, GTT, CGG, TTG` is `B₁, B₂, …, B₆` in turn.
The memory examples use `e = 6` non-node extensions per node (and `e = 5` and `e = 2` once each),
the false-positive rates `q i = 1 / (i + 2)` and the ratios `r i = i + 1`.
Every example on words is checked by `decide +kernel`, and every example on real numbers from the
definitions with `norm_num` and rewriting, except the last, which applies
`hasSum_filterBits_const` with `e = 6`.
-/

@[expose] public section

namespace CSLibExtTest.Bioinformatics.Assembly.CascadingBloomFilter

open Cslib.Bioinformatics.Assembly.CascadingBloomFilter
open Cslib.Algorithms.Lean
open Cslib.Bioinformatics.Assembly.DeBruijn (kmers)
open Cslib.Bioinformatics.Assembly.CompactedDeBruijn (deBruijnAdj)

/-- The read `ACGTTGCA`. -/
def read : List (Fin 4) := [0, 1, 2, 3, 3, 2, 1, 0]

/-- The nodes: the `3`-mers of `read`. -/
def nodes : Finset (List (Fin 4)) := (kmers 3 read).toFinset

/-- The value of a word in base `4`. -/
def code (w : List (Fin 4)) : ℕ := w.foldl (fun acc x => 4 * acc + x.val) 0

/-- The hash function `w ↦ (a · code w + b) mod (m + 1)`. -/
def hashFn (m a b : ℕ) : List (Fin 4) → Fin (m + 1) := fun w =>
  ⟨(a * code w + b) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

/-- The number of bits of `Bᵢ₊₁`, minus one. -/
def bitsPred (i : ℕ) : ℕ := [14, 5, 6, 3, 4, 3].getD i 1

/-- The hash parameters `(a, b)` of `Bᵢ₊₁`. -/
def params (i : ℕ) : List (ℕ × ℕ) :=
  [[(3, 1), (8, 9)], [(4, 8), (7, 10)], [(12, 3)], [(7, 12)], [(12, 0)], [(13, 13), (13, 9)]].getD
    i [(1, 0)]

/-- The hash functions of the cascade. -/
def hashes : CascadeHashes (List (Fin 4)) where
  bits i := bitsPred i + 1
  hashes i := (params i).map fun p => hashFn (bitsPred i) p.1 p.2

/-- The cascade set `Tᵢ` of the fixture. -/
abbrev T (i : ℕ) : Finset (List (Fin 4)) := cascadeSet hashes nodes potentialNeighbors i

/-- The filter `Bᵢ₊₁` of the fixture. -/
abbrev B (i : ℕ) : BloomFilter (List (Fin 4)) (hashes.bits i) :=
  cascadeFilter hashes nodes potentialNeighbors i

/-! ### Nodes and potential neighbours -/

example : nodes = {[0, 1, 2], [1, 2, 3], [2, 3, 3], [3, 3, 2], [3, 2, 1], [2, 1, 0]} := by
  decide +kernel

/-- The right extensions of `ACG` are `CGA, CGC, CGG, CGT`. -/
example : rightExtensions [(0 : Fin 4), 1, 2] = {[1, 2, 0], [1, 2, 1], [1, 2, 2], [1, 2, 3]} := by
  decide +kernel

/-- The left extensions of `ACG` are `AAC, CAC, GAC, TAC`. -/
example : leftExtensions [(0 : Fin 4), 1, 2] = {[0, 0, 1], [1, 0, 1], [2, 0, 1], [3, 0, 1]} := by
  decide +kernel

example : (potentialNeighbors [(0 : Fin 4), 1, 2]).card = 8 := by decide +kernel

/-- `AAA` is both a right and a left extension of itself, so it has only seven potential
neighbours. -/
example : (potentialNeighbors [(0 : Fin 4), 0, 0]).card = 7 := by decide +kernel

/-- The right extensions of the one-letter word `C` are the four one-letter words. -/
example : rightExtensions [(1 : Fin 4)] = {[0], [1], [2], [3]} := by decide +kernel

/-- The left extensions of the one-letter word `C` are the four one-letter words. -/
example : leftExtensions [(1 : Fin 4)] = {[0], [1], [2], [3]} := by decide +kernel

/-! ### Bloom filters storing sets -/

/-- `B₁` stores the nodes: its set bits are `0, 4, 7, 10, 12`. -/
example : (B 0).bits.toList = [true, false, false, false, true, false, false, true, false, false,
    true, false, true, false, false] := by
  decide +kernel

/-- Storing a set inserts its elements: here in the order `GCA, TTG, ACG`. -/
example : (BloomFilter.storeSet (hashes.hashes 1) {[0, 1, 2], [3, 3, 2], [2, 1, 0]}).bits =
    ((BloomFilter.empty (hashes.hashes 1)).insertAll [[2, 1, 0], [3, 3, 2], [0, 1, 2]]).bits := by
  decide +kernel

/-- The filter with no hash functions storing the empty set accepts every word. -/
example :
    (BloomFilter.storeSet (m := 3) [] (∅ : Finset (List (Fin 4)))).mayContain [0, 1] = true := by
  decide +kernel

/-- `B₁` accepts the node `ACG`, rejects `AAC` and accepts the non-node `AGT` by mistake. -/
example : (B 0).mayContain [0, 1, 2] = true ∧ (B 0).mayContain [0, 0, 1] = false ∧
    (B 0).mayContain [0, 2, 3] = true := by
  decide +kernel

/-! ### The cascade sets -/

example : T 0 = nodes := by decide +kernel

/-- The critical false positives are `AGT, CAC, CGG, GGC, TGA`. -/
example : criticalFalsePositives hashes nodes potentialNeighbors =
    {[0, 2, 3], [1, 0, 1], [1, 2, 2], [2, 2, 1], [3, 2, 0]} := by
  decide +kernel

example : T 1 = {[0, 2, 3], [1, 0, 1], [1, 2, 2], [2, 2, 1], [3, 2, 0]} := by decide +kernel

/-- `T₂ = {GTT, TTG}`: the nodes that `B₂` accepts by mistake. -/
example : T 2 = {[2, 3, 3], [3, 3, 2]} := by decide +kernel

/-- `T₃ = {CGG, GGC}`. -/
example : T 3 = {[1, 2, 2], [2, 2, 1]} := by decide +kernel

/-- `T₄ = {TTG}`. -/
example : T 4 = {[3, 3, 2]} := by decide +kernel

example : T 5 = ∅ := by decide +kernel

/-- `B₂` stores `T₁`: it accepts the critical false positive `TGA`, rejects the node `ACG` and
accepts the node `GTT` by mistake. -/
example : (B 1).mayContain [3, 2, 0] = true ∧ (B 1).mayContain [0, 1, 2] = false ∧
    (B 1).mayContain [2, 3, 3] = true := by
  decide +kernel

/-! ### First rejecting filters and queries -/

/-- `TTG` passes `B₁, …, B₅`, and `B₆`, which stores `T₅ = ∅`, rejects it. -/
example : (∀ j < 5, (B j).mayContain [3, 3, 2] = true) ∧ (B 5).mayContain [3, 3, 2] = false := by
  decide +kernel

/-- `CGG` passes `B₁, …, B₄` and `B₅` rejects it. -/
example : (∀ j < 4, (B j).mayContain [1, 2, 2] = true) ∧ (B 4).mayContain [1, 2, 2] = false := by
  decide +kernel

/-- `GTT` passes `B₁, B₂, B₃` and `B₄` rejects it. -/
example : (∀ j < 3, (B j).mayContain [2, 3, 3] = true) ∧ (B 3).mayContain [2, 3, 3] = false := by
  decide +kernel

/-- `AGT` passes `B₁, B₂` and `B₃` rejects it. -/
example : (∀ j < 2, (B j).mayContain [0, 2, 3] = true) ∧ (B 2).mayContain [0, 2, 3] = false := by
  decide +kernel

/-- The answers with six filters for `AAC, ACG, AGT, GTT, CGG, TTG`, whose first rejecting filters
are `B₁, …, B₆`. -/
example : [[0, 0, 1], [0, 1, 2], [0, 2, 3], [2, 3, 3], [1, 2, 2], [3, 3, 2]].map
    (query hashes nodes potentialNeighbors 6) = [false, true, false, true, false, true] := by
  decide +kernel

/-- With two filters, `TTG ∈ T₂` passes both and is found in `T₂`; `CGG ∈ T₁` passes both and is
absent from `T₂`. -/
example : queryFrom hashes nodes potentialNeighbors [3, 3, 2] 0 2 = true ∧
    queryFrom hashes nodes potentialNeighbors [1, 2, 2] 0 2 = false := by
  decide +kernel

/-- With three filters, `CGG ∈ T₃` passes them all and is found in `T₃`; `TTG ∈ T₂` passes them
all and is absent from `T₃`. -/
example : queryFrom hashes nodes potentialNeighbors [1, 2, 2] 0 3 = false ∧
    queryFrom hashes nodes potentialNeighbors [3, 3, 2] 0 3 = true := by
  decide +kernel

/-- With no filter left, `queryFrom … u i 0` reads `Tᵢ`: `GTT ∈ T₂` gives yes, `CGG ∈ T₃` gives
no and `AGT ∉ T₃` gives yes. -/
example : queryFrom hashes nodes potentialNeighbors [2, 3, 3] 2 0 = true ∧
    queryFrom hashes nodes potentialNeighbors [1, 2, 2] 3 0 = false ∧
    queryFrom hashes nodes potentialNeighbors [0, 2, 3] 3 0 = true := by
  decide +kernel

/-- Every truncation `t ≤ 6` answers every node and potential neighbour correctly. -/
example : ∀ t < 7, ∀ u ∈ nodes ∪ nodes.biUnion potentialNeighbors,
    query hashes nodes potentialNeighbors t u = decide (u ∈ nodes) := by
  decide +kernel

/-- A word that is neither a node nor a potential neighbour can be answered wrongly: `CCC` passes
`B₁`, `B₂` rejects it, and the cascade calls it a node. -/
example : [1, 1, 1] ∉ nodes ∪ nodes.biUnion potentialNeighbors ∧
    (B 0).mayContain [1, 1, 1] = true ∧ (B 1).mayContain [1, 1, 1] = false ∧
    query hashes nodes potentialNeighbors 2 [1, 1, 1] = true := by
  decide +kernel

/-- `AAG` is no potential neighbour of a node. With one filter it passes `B₁` and is absent from
`T₁`, and the cascade calls it a node; with two filters it passes `B₂` too and is absent from
`T₂`. -/
example : [0, 0, 2] ∉ nodes ∪ nodes.biUnion potentialNeighbors ∧
    query hashes nodes potentialNeighbors 1 [0, 0, 2] = true ∧
    query hashes nodes potentialNeighbors 2 [0, 0, 2] = false := by
  decide +kernel

/-- `ATTG`, a word of length `4`, is neither a node nor a potential neighbour of a node. It passes
`B₁, …, B₅` and `B₆` rejects it, so among the cascades truncated after `t ≤ 6` filters exactly
those with `t = 0, 2, 4` answer no. -/
example : [0, 3, 3, 2] ∉ nodes ∪ nodes.biUnion potentialNeighbors ∧
    (∀ j < 5, (B j).mayContain [0, 3, 3, 2] = true) ∧ (B 5).mayContain [0, 3, 3, 2] = false ∧
    (List.range 7).map (fun t => query hashes nodes potentialNeighbors t [0, 3, 3, 2]) =
      [false, true, false, true, false, true, true] := by
  decide +kernel

/-! ### The de Bruijn graph -/

/-- The out-neighbours of `ACG` found with three filters: `CGT`. -/
example : (rightExtensions [(0 : Fin 4), 1, 2]).filter
    (fun v => query hashes nodes potentialNeighbors 3 v) = {[1, 2, 3]} := by
  decide +kernel

/-- The in-neighbours of `TGC` found with two filters: `TTG`. -/
example : (leftExtensions [(3 : Fin 4), 2, 1]).filter
    (fun v => query hashes nodes potentialNeighbors 2 v) = {[3, 3, 2]} := by
  decide +kernel

example : ∀ u ∈ nodes, ∀ v ∈ rightExtensions u,
    (deBruijnAdj nodes u v ↔ query hashes nodes potentialNeighbors 4 v = true) := by
  decide +kernel

/-! ### Memory estimates -/

/-- `c ^ (1 / log 2) = 1 / 2`. -/
example : fpBase ^ (1 / Real.log 2) = 1 / 2 := by
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [fpBase, ← Real.rpow_mul (by norm_num), mul_one_div_cancel h, Real.rpow_one]

example : estimatedSize 6 (fun i => 1 / ((i : ℝ) + 2)) 0 = 1 := by norm_num [estimatedSize]

example : estimatedSize 6 (fun i => 1 / ((i : ℝ) + 2)) 1 = 3 := by norm_num [estimatedSize]

example : estimatedSize 6 (fun i => 1 / ((i : ℝ) + 2)) 2 = 1 / 3 := by norm_num [estimatedSize]

example : estimatedSize 6 (fun i => 1 / ((i : ℝ) + 2)) 3 = 3 / 4 := by norm_num [estimatedSize]

example : estimatedSize 6 (fun i => 1 / ((i : ℝ) + 2)) 4 = 1 / 15 := by norm_num [estimatedSize]

example : estimatedSize 6 (fun i => 1 / ((i : ℝ) + 2)) 5 = 1 / 8 := by norm_num [estimatedSize]

/-- With `e = 5` non-node extensions per node. -/
example : estimatedSize 5 (fun i => 1 / ((i : ℝ) + 2)) 3 = 5 / 8 := by norm_num [estimatedSize]

example : filterBits 6 (fun i => (i : ℝ) + 1) 0 = 1 := by norm_num [filterBits, estimatedSize]

example : filterBits 6 (fun i => (i : ℝ) + 1) 1 = 12 * fpBase := by
  norm_num [filterBits, estimatedSize]
  ring

/-- With `e = 2` non-node extensions per node. -/
example : filterBits 2 (fun i => (i : ℝ) + 1) 1 = 4 * fpBase := by
  norm_num [filterBits, estimatedSize]
  ring

example : filterBits 6 (fun i => (i : ℝ) + 1) 2 = 3 * fpBase ^ (2 : ℝ) := by
  norm_num [filterBits, estimatedSize]

example : filterBits 6 (fun i => (i : ℝ) + 1) 3 = 24 * fpBase ^ (3 : ℝ) * fpBase := by
  norm_num [filterBits, estimatedSize]
  ring

/-- The source's uniform cascade with `e = 6`. -/
example {r : ℝ} (hr : 0 < r) :
    HasSum (filterBits 6 fun _ => r) ((1 + 6 * fpBase ^ r) * r / (1 - fpBase ^ r)) :=
  hasSum_filterBits_const hr

end CSLibExtTest.Bioinformatics.Assembly.CascadingBloomFilter
