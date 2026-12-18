/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Filtering.BlockwiseQGram
meta import CSLibExt.Bioinformatics.Filtering.BlockwiseQGram
import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Data.Fin.VecNotation

/-!
# Blockwise q-gram search witnesses

The oracle cuts a raw rotated list, enumerates its overlapping sublists and compares counts over
their union. It does not call the production gram encoder, block distance, or update function.
-/

namespace CSLibExtTest.Bioinformatics.Filtering.BlockwiseQGram

open Cslib.Bioinformatics.Filtering.BlockwiseQGram

private def grams (q : Nat) (w : List (Fin 2)) : List (List (Fin 2)) :=
  (List.range (w.length + 1 - q)).map fun i => (w.drop i).take q

private def literal (x y : List (Fin 2)) (β u v q i : Nat) : Int :=
  let z := x.drop i ++ x.take i
  ((List.range β).map fun j =>
    let a := grams q ((z.drop (j * u)).take u)
    let b := grams q ((y.drop (j * v)).take v)
    (((a ++ b).eraseDups).map fun g => |(a.count g : Int) - b.count g|).sum).sum

private def agrees {β u v : Nat} (x : Fin (β * u) → Fin 2) (y : Fin (β * v) → Fin 2)
    (q : Nat) : Bool :=
  let indices := List.range (β * u)
  let scores := indices.map (literal (List.ofFn x) (List.ofFn y) β u v q)
  let best := scores.min?
  (indices.all fun i => scores[i]? == some (blockDistance q (rotate x i) y)) &&
    (match minimizingRotation q x y, best with
    | none, none => true
    | some r, some d => r.score == d && scores.idxOf d == r.index &&
        r.updates == (if q ≤ u then 2 * β * (β * u - 1) else 0)
    | _, _ => false)

private def bits (m mask : Nat) (i : Fin m) : Fin 2 := ⟨mask / (2 ^ i.val) % 2, by omega⟩

-- All binary four-letter pairs, including periodic words and ties: 256 pairs × 5 q's.
#guard (List.range 16).all fun a => (List.range 16).all fun b => (List.range 5).all fun q =>
  agrees (β := 2) (u := 2) (v := 2) (bits 4 a) (bits 4 b) q

-- The last admissible rotation is the unique minimum. The wrong incoming endpoint would miss it.
#guard minimizingRotation (s := 2) (β := 2) (u := 2) (v := 2) 2 ![0, 0, 0, 1] ![1, 0, 0, 0] =
  some ⟨3, 0, 12⟩
#guard minimizingRotation (s := 2) (β := 2) (u := 2) (v := 2) 2 ![0, 0, 0, 1] ![0, 0, 1, 0] =
  some ⟨1, 0, 12⟩
-- The earliest of two distinct minimizers is chosen. Equal keys and repeated grams are not sets.
#guard minimizingRotation (s := 2) (β := 1) (u := 4) (v := 4) 2 ![0, 1, 0, 1] ![1, 0, 1, 0] =
  some ⟨1, 0, 6⟩
#guard profile (![0, 0, 0, 0] : Fin 4 → Fin 2) (![0, 0] : Fin 2 → Fin 2) = 3
#guard agrees (β := 1) (u := 3) (v := 3) ![0, 0, 0] ![0, 0, 0] 2
-- Five shifts of two rotating blocks: two updates per block, not per gram occurrence.
#guard ((minimizingRotation (s := 2) (β := 2) (u := 3) (v := 3) 1 (fun _ => 0) (fun _ => 0)).map
  SearchResult.updates) = some 20
-- Empty grams still have valid starts and the two same-key updates are counted separately.
#guard ((minimizingRotation (s := 2) (β := 2) (u := 3) (v := 3) 0 (fun _ => 0) (fun _ => 0)).map
  SearchResult.updates) = some 20
-- At q = u each rotating block still updates, even when each target block has no gram.
#guard minimizingRotation (s := 2) (β := 2) (u := 3) (v := 2) 3 (fun _ => 0) (fun _ => 0) =
  some ⟨0, 2, 20⟩
-- Unequal widths: x contributes no grams, while each y block contributes one.
#guard agrees (β := 2) (u := 2) (v := 3) ![0, 0, 0, 1] ![1, 1, 0, 1, 1, 0] 3
#guard minimizingRotation (s := 2) (β := 2) (u := 2) (v := 3) 3 ![0, 0, 0, 1] ![1, 1, 0, 1, 1, 0] =
  some ⟨0, 2, 0⟩
#guard agrees (β := 1) (u := 1) (v := 3) ![0] ![1, 1, 1] 1
#guard agrees (β := 1) (u := 0) (v := 2) Fin.elim0 ![0, 1] 1
#guard agrees (β := 0) (u := 4) (v := 2) Fin.elim0 Fin.elim0 1
-- Distinct words can have the same occurrence profile; this is not point separation.
#guard distance 1 (![0, 1] : Fin 2 → Fin 2) ![1, 0] = 0
#guard List.ofFn (rotate (![0, 1, 1] : Fin 3 → Fin 2) 10) = [1, 1, 0]

end CSLibExtTest.Bioinformatics.Filtering.BlockwiseQGram
