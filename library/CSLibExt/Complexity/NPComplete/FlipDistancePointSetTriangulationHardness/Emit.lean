/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.PolyGraph
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Lists
import CSLibExt.Computability.Complexity.PairEncodingConverter

/-!
# Writing the numbered instance in polynomial time

The coordinate loop emits one pair per ordinal. Each edge loop traverses the ordered
product of two ranges, emitting a frame only at an increasing pair that is an edge.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

variable {X : Type} {c : X → Word} {n k : X → ℕ} {t : ∀ x, Coeff (n x)}
  {f : ∀ x, Slot (n x) → Bool}

private theorem pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a : X → α} {b : X → β} (ha : Writes c (fun x => bitEncode (a x)))
    (hb : Writes c (fun x => bitEncode (b x))) :
    Writes c (fun x => bitEncode (a x,b x)) := ha.pack hb

private theorem coords (hn : Counts c n) (ht : Params c t) :
    Writes c (fun x => bitEncode (List.ofFn fun i => parts (site (t x) ((number _).symm i)))) := by
  let m := count ∘ n
  simp only [List.ofFn_eq_map,bitEncode_eq_flatMap,List.flatMap_map]
  apply loop hn.size
  have h := unrank (X := Σ x, Fin (m x)) (n := fun u => n u.1) (i := fun u => u.2) (index c m)
  have a := h.site (hn.up m) (ht.up m)
  have b := pair a.1.toNat.binary a.1.neg.toNat.binary
  have d := pair a.2.toNat.binary a.2.neg.toNat.binary
  exact (pair b d).map StreamScan.polyDelimit

private theorem edges (hn : Counts c n) (ht : Params c t) (hf : Bits c f) :
    Writes c (fun x => bitEncode (edgeList (count (n x)) (numbered (t x) (f x)))) := by
  classical
  let m := count ∘ n
  let s (u : Σ x, Fin (m x)) := m u.1
  have hp {k : ℕ} (l : List (Fin k)) : l ×ˢ l = l.flatMap (fun i => l.map (Prod.mk i)) := rfl
  simp only [edgeList,bitEncode_eq_flatMap,List.flatMap_map,skip,hp,List.flatMap_assoc,
    decide_eq_true_eq]
  apply loop hn.size
  apply loop (hn.size.up m)
  have i := (index c m).up s
  have j := index (push c m) s
  have a := unrank (X := Σ u, Fin (s u)) (n := fun w => n w.1.1) (i := fun w => w.1.2) i
  have b := unrank (X := Σ u, Fin (s u)) (n := fun w => n w.1.1) (i := fun w => w.2) j
  have h := outputEdge ((hn.up m).up s) ((ht.up m).up s) a b ((hf.up m).up s)
  exact ((i.lt j).both h).word ((pair i.binary j.binary).map StreamScan.polyDelimit) (const _ [])

/-- Print the full frozen encoding when the two source counters, parameters and input
bit test are available. No cover or triangulation search is needed. -/
theorem emit (hn : Counts c n) (hk : Counts c k) (ht : Params c t) (hf : Bits c f) :
    Writes c (fun x => bitEncode (instanceOf (t x) (k x) (f x))) := by
  have init : Bits (n := n) c (fun _ _ => false) := fixed _ (false = true)
  have suffix := pair (edges hn ht hf) (hn.allowance hk).binary
  exact pair hn.size.binary (pair (coords hn ht) (pair (edges hn ht init) suffix))

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code
