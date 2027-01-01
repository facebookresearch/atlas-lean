/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFreeHardness.Layout
public import CSLibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFreeHardness.UnaryInput
import CSLibExt.Computability.Complexity.PairEncodingConverter

/-!
# Writing the circuit in polynomial time

Each component has a fixed edge list. Only the labels depend on the input, and
all loop bounds and label arithmetic are computed in unary before encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree.Circuit

open MetaMathlibExt.BitstringEncoding ComplexityTheory PermutationGeneration.Internal
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop

/-- The bit encoding of the circuit graph built from the unary vertex count, edge count, and
endpoint pairs extracted from `x`. -/
@[expose] public def convertGraph (x : Bits) : Bits :=
  bitEncode (graph (unN x).length (unM x).length (input x))

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private theorem writes_map (es : Edges) {f : Bits → ℕ → ℕ} (hf : ∀ i, PolyCount fun x => f x i) :
    IsPolyTime fun x => (es.map (Prod.map (f x) (f x))).flatMap fun p => delimit (bitEncode p) := by
  induction es with
  | nil => exact polyConst []
  | cons p es ih =>
    simp only [List.map_cons, List.flatMap_cons]
    exact polyPack (polyPack (hf p.1).binary (hf p.2).binary) ih

/-- `polyIte` for two unary counts, testing equality of another count with a constant. -/
private theorem polyIf {f g t : Bits → ℕ} (ht : PolyCount t) (k : ℕ) (hf : PolyCount f)
    (hg : PolyCount g) : PolyCount fun w => if t w = k then f w else g w := by
  unfold PolyCount
  convert polyIte (ht.eq (.const k)) hf hg using 2 with w
  simp only [decide_eq_true_eq]
  split <;> rfl

private theorem polySpan {n m : Bits → ℕ} (hn : PolyCount n) (hm : PolyCount m) :
    PolyCount fun w => span (n w) (m w) :=
  ((((hn.add hm).mul (.const 3)).mul (((PolyCount.const 2).mul hm).add (.const 1))).mul
    (.const 13)).mul (.const 40)

/-- `PolyCount.length` applied to the vertex-count scan after a polynomial-time map. -/
private theorem countN {x : Bits → Bits} (hx : IsPolyTime x) :
    PolyCount fun w => (unN (x w)).length := by
  have h : IsPolyTime unN := polyScan _ _ _
  exact PolyCount.length (hx.comp h)

/-- `PolyCount.length` applied to the edge-count scan after a polynomial-time map. -/
private theorem countM {x : Bits → Bits} (hx : IsPolyTime x) :
    PolyCount fun w => (unM (x w)).length := by
  have ht : IsPolyTime unTail := polyScan _ _ _
  have h : IsPolyTime unM := ht.comp (polyScan _ _ _)
  exact PolyCount.length (hx.comp h)

/-- `IsPolyTime.comp` with `polyAfterFrame` reads the enclosing loop's input. -/
private theorem after {x : Bits → Bits} (hx : IsPolyTime x) :
    IsPolyTime fun w => afterFrame (x w) := hx.comp polyAfterFrame

/-- `PolyCount.length` with `polyFirstFrame` reads the unary loop index. -/
private theorem index {x : Bits → Bits} (hx : IsPolyTime x) :
    PolyCount fun w => (firstFrame (x w)).length := PolyCount.length (hx.comp polyFirstFrame)

private theorem feed_end (n m v c i : ℕ) :
    let p : Box × ℕ := if c = 2 then (.second v, 1) else (.first v, c)
    addr n m p.1 (2 * p.2 + i) = if c = 2 then addr n m (.second v) (2 + i)
      else addr n m (.first v) (2 * c + i) := by
  dsimp only
  split <;> rfl

set_option maxHeartbeats 2000000 in
-- Each loop produces a separate label calculation for every kind of component.
private theorem writes_edges :
    IsPolyTime fun x => bitEncode (graph (unN x).length (unM x).length (input x)).2.1 := by
  have hid : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode
  simp only [bitEncode_eq_flatMap, graph, boxes, List.flatMap_append, List.flatMap_assoc,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map]
  repeat' first | with_reducible apply polyAppend | with_reducible apply polyFlatMapRange
  all_goals
    try simp only [block, Box.kind]
  all_goals
    try with_reducible apply writes_map
  all_goals
    try
      intro i
      by_cases hi : i < 4 <;> by_cases hs : i / 2 = 0 <;>
        simp only [label, Box.kind, Kind.wire, Bool.false_eq_true, true_and, false_and,
          and_false, hi, hs, ↓reduceIte, Box.port, feed_end, input]
  all_goals
    try simp only [addr, Box.coords, Box.kind, Kind.wire, Bool.false_eq_true, ite_false, ite_true]
  all_goals
    with_reducible
      repeat' first
        | exact hid
        | apply PolyCount.const
        | apply countN
        | apply countM
        | apply index
        | apply after
        | apply polyEndpoint
        | apply polySpan
        | apply polyIf
        | apply PolyCount.add
        | apply PolyCount.mul

/-- The conversion from input bits to the encoded circuit graph runs in polynomial time. -/
public theorem polyConvert : IsPolyTime convertGraph := by
  exact polyPack (((PolyCount.const 2).mul (polySpan (countN (polyDecode polyEncode))
    (countM (polyDecode polyEncode)))).binary)
    (polyPack writes_edges (polyConst (bitEncode (3 : ℕ))))

/-- Converting `encodeE n es` gives the encoding of the circuit graph for `n` vertices and
`es.length` edges, using `(0, 0)` for indices outside `es`. -/
public theorem convert_encodeE (n : ℕ) (es : Edges) :
    convertGraph (encodeE n es) = bitEncode (graph n es.length (fun j => es.getD j (0, 0))) := by
  simp only [convertGraph, unN_encodeE, unM_encodeE, List.length_replicate, input_encodeE]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree.Circuit
