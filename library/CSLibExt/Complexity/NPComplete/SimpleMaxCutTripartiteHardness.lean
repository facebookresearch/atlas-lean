/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SimpleMaxCutTripartiteDefs
import CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree.Internal.ReductionGraph
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to SIMPLE MAX CUT on tripartite graphs

The reduction graph for the degree-three version already has a proper 3-coloring:
the first five bits of each vertex label determine its color. We keep the graph and
threshold and write their encodings by iterating over unary vertex and edge indices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTripartite

open SimpleMaxCutDegreeThree.Internal
open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding

private def color (v : ℕ) : Fin 3 :=
  let tag := (bitEncode v).take 5
  if tag ∈ [.zm, .x 0, .x 1, .x 2, .u1, .v1, .ea 0, .ea 1, .ea 2].map Tag.bits then 1
  else if tag ∈ [.w, .u2, .v3, .ec 0, .ec 1, .ec 2].map Tag.bits then 2
  else 0

private theorem color_vtx (t : Tag) (a b : ℕ) :
    color (vtx t a b) = match t with
      | .zm | .x _ | .u1 | .v1 | .ea _ => 1
      | .w | .u2 | .v3 | .ec _ => 2
      | _ => 0 := by
  have hlen : t.bits.length = 5 := rfl
  simp only [color, bitEncode_vtx, vtxBits, List.append_assoc, List.take_left' hlen]
  cases t with
  | x k | xm k | ea k | eb k | ec k => fin_cases k <;> decide
  | _ => decide

private theorem proper_target (n : ℕ) (es : List (ℕ × ℕ)) :
    ColProper color (targetEdges n es) := by
  have aux (t : ℕ) : ColProper color (edgeGad2Aux t es) := by
    induction es generalizing t with
    | nil => simp [ColProper, edgeGad2Aux]
    | cons e es ih =>
      rw [edgeGad2Aux, ColProper, List.forall_mem_append]
      exact ⟨by simp [edgeGad2Block, color_vtx], ih _⟩
  simp only [ColProper, targetEdges, zChainEdges, xChainEdges, vtxGadgetEdges, edgeGad1Edges,
    List.forall_mem_append, List.forall_mem_flatMap]
  refine ⟨?_, aux 0⟩
  simp [zStepEdges, xStepEdges, vtxBlockEdges, edgeGad1Block, color_vtx]

private theorem correct {n : ℕ} {es : List (ℕ × ℕ)} (hn : 0 < n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = simpleMaxCutTripartiteDec (bitEncode (targetInstance n es)) := by
  classical
  have hw := wellFormed_target hn hb
  have ht : WellFormed (targetInstance n es) := by
    refine ⟨hw.1, (colorable_iff_exists_colProper ?_).2 ⟨color, proper_target n es⟩, hw.2.2⟩
    intro e he
    obtain ⟨h₁, h₂, h₃, -⟩ := hw.1.2 e he
    exact ⟨h₁, h₂, h₃⟩
  rw [target_correct hn hb, Bool.eq_iff_iff, SimpleMaxCutDegreeThree.simpleMaxCutDegreeThreeDec,
    simpleMaxCutTripartiteDec, bitDecode_bitEncode, decide_eq_true_eq, decide_eq_true_eq,
    and_iff_right hw, and_iff_right ht]
  rfl

open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop FrameMap
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool

-- Frame the vertex count, then each edge as a single frame containing a framed first
-- endpoint and an unframed second endpoint. The state says whether to start a pair.
private def reframe : Bool → Bits → Bits :=
  scan (fun first b => if b then (first, if first then [true, true, true, true] else [true, true])
    else (!first, if first then [true, false] else [false])) (fun _ => [])

private def payload (e : ℕ × ℕ) : Bits :=
  delimit (List.replicate e.1 true) ++ List.replicate e.2 true

private def frames (es : List (ℕ × ℕ)) : Bits := ((es.map payload).map delimit).flatten

private theorem reframe_last (v : ℕ) (r : Bits) :
    reframe false (List.replicate v true ++ false :: r) =
      delimit (List.replicate v true) ++ reframe true r := by
  induction v with
  | zero => rfl
  | succ v ih => simpa [reframe, List.replicate_succ, scan, delimit] using ih

private theorem reframe_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    reframe false (encodeE n es) = delimit (List.replicate n true) ++ frames es := by
  rw [encodeE_eq, reframe_last]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    have step (u v : ℕ) : reframe true (List.replicate u true ++ false ::
        (List.replicate v true ++ false :: edgeBits es)) =
        delimit (payload (u, v)) ++ frames es := by
      induction u with
      | zero =>
        change true :: false :: reframe false _ = true :: false :: _
        rw [reframe_last, ih]; rfl
      | succ u h => simpa [reframe, payload, List.replicate_succ, scan, delimit] using h
    rw [show edgeBits (e :: es) = List.replicate e.1 true ++ false ::
        (List.replicate e.2 true ++ false :: edgeBits es) by simp [edgeBits, List.append_assoc],
      step]
    rfl

-- The last family of edges depends on the endpoints as well as the index.
private def links (s : Bits) (m t : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun i =>
    let p := firstFrame (afterFrame^[i] s)
    edgeGad2Block (t + i) (firstFrame p).length (afterFrame p).length

private theorem links_frames (es : List (ℕ × ℕ)) (t : ℕ) :
    links (frames es) es.length t = edgeGad2Aux t es := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    rw [edgeGad2Aux, ← ih, links, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map, show frames (e :: es) = delimit (payload e) ++ frames es from rfl]
    simp only [Function.iterate_zero_apply, Function.iterate_succ_apply,
      firstFrame_delimit, afterFrame_delimit, payload, List.length_replicate, Nat.add_zero,
      Nat.succ_eq_add_one, links, Nat.add_assoc, Nat.add_comm 1]

private def assemble (x : Bits) : Bits :=
  let n := (firstFrame x).length
  let s := afterFrame x
  let m := (frameMarks s).length
  bitEncode (targetN n m, zChainEdges (n + 3 * m) ++ xChainEdges n m ++ vtxGadgetEdges n ++
    edgeGad1Edges n m ++ links s m 0, targetK n m)

private theorem assemble_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    assemble (reframe false (encodeE n es)) = bitEncode (targetInstance n es) := by
  have hm : (frameMarks (frames es)).length = es.length := by
    simp only [frames, frameMarks_frames, List.length_replicate, List.length_map]
  simp only [assemble, reframe_encodeE, firstFrame_delimit, afterFrame_delimit,
    List.length_replicate, hm, links_frames, targetInstance, targetEdges, edgeGad2Edges]

private theorem polyVtx (tag : Tag) {a b : Bits → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    IsPolyTime fun x => bitEncode (vtx tag (a x) (b x)) := by
  have ones {f : Bits → ℕ} (h : PolyCount f) : IsPolyTime fun x => List.replicate (f x) true := by
    unfold PolyCount at h
    simpa [Function.comp_def] using h.comp (polyReplicate Polynomial.X)
  simp only [bitEncode_vtx, vtxBits]
  exact polyAppend (polyAppend (polyAppend (polyConst tag.bits) (ones ha))
    (polyAppend (polyConst [false]) (ones hb))) (polyConst [true])

private theorem polyCons {u v : Tag} {a b c d : Bits → ℕ} {es : Bits → List (ℕ × ℕ)}
    (ha : PolyCount a) (hb : PolyCount b) (hc : PolyCount c) (hd : PolyCount d)
    (hs : IsPolyTime fun x => bitEncode (es x)) :
    IsPolyTime fun x => bitEncode ((vtx u (a x) (b x), vtx v (c x) (d x)) :: es x) :=
  polyPack (polyPack (polyVtx u ha hb) (polyVtx v hc hd)) hs

private theorem polyLinks : IsPolyTime fun x =>
    bitEncode (links (afterFrame x) (frameMarks (afterFrame x)).length 0) := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have hi := PolyCount.length polyFirstFrame
  have hp := (polyCountIterate polyAfterFrame length_afterFrame_le hi
    (polyAfterFrame.comp polyAfterFrame)).comp polyFirstFrame
  have hu := PolyCount.length (hp.comp polyFirstFrame)
  have hv := PolyCount.length (hp.comp polyAfterFrame)
  simp only [links, PolyRaw.encode_flatMap]
  apply polyFlatMapRange (PolyCount.length (polyAfterFrame.comp hm))
  simp only [edgeGad2Block, Nat.zero_add]
  dsimp only [Function.comp_def] at hu hv
  have hi' := hi.add (PolyCount.const 1)
  repeat' with_reducible apply polyCons
  all_goals first | assumption | apply PolyCount.const | apply polyConst

private theorem polyAssemble : IsPolyTime assemble := by
  have hn := PolyCount.length polyFirstFrame
  have hmarks : IsPolyTime frameMarks := polyScan _ _ _
  have hm := PolyCount.length (polyAfterFrame.comp hmarks)
  have hr := hn.add ((PolyCount.const 3).mul hm)
  have hN : IsPolyTime fun x => bitEncode
      (targetN (firstFrame x).length (frameMarks (afterFrame x)).length) := by
    simp only [targetN, MetaMathlibExt.BinaryNatEncoding.bitEncode_nat, Emit3.encodeNat_two_pow]
    exact polyAppend (hr.add (PolyCount.const 7)) (polyConst [true])
  have hK := (((PolyCount.const 12).mul hn).add ((PolyCount.const 21).mul hm)).add
    (((PolyCount.const 6).mul hn).mul hm)
  unfold assemble
  simp only [PolyRaw.encode_pair, PolyRaw.encode_append]
  refine polyPack hN (polyPack (polyAppend (polyAppend (polyAppend (polyAppend ?z ?x) ?verts)
    ?edges) polyLinks) hK.binary)
  case' z =>
    simp only [zChainEdges, PolyRaw.encode_flatMap]
    apply polyFlatMapRange hr
    unfold zStepEdges
  case' x =>
    simp only [xChainEdges, PolyRaw.encode_flatMap]
    apply polyFlatMapRange hn
    apply polyFlatMapRange (PolyCount.length (polyAfterFrame.comp (polyAfterFrame.comp hmarks)))
    unfold xStepEdges
  case' verts =>
    simp only [vtxGadgetEdges, PolyRaw.encode_flatMap]
    apply polyFlatMapRange hn
    unfold vtxBlockEdges
  case' edges =>
    simp only [edgeGad1Edges, PolyRaw.encode_flatMap]
    apply polyFlatMapRange hm
    unfold edgeGad1Block
  -- Each block is a fixed list of edges. Its vertex indices use only the two loop
  -- counters, constants, addition and multiplication.
  all_goals
    have hv : PolyCount (fun x => (firstFrame (afterFrame x)).length) :=
      PolyCount.length (polyAfterFrame.comp polyFirstFrame)
    repeat' with_reducible apply polyCons
    repeat' first
      | exact hn
      | exact hv
      | apply PolyCount.add
      | apply PolyCount.mul
      | apply PolyCount.const
      | apply polyConst

/-- **SAT reduces to SIMPLE MAX CUT on tripartite graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Bodlaender and Jansen (1991; STACS 1994; Nordic J.
Computing 2000). -/
public theorem satDec_polyManyOneRed_simpleMaxCutTripartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec simpleMaxCutTripartiteDec := by
  have hp : IsPolyTime (reframe false) := polyScan _ _ _
  refine ⟨assemble ∘ reframe false ∘ reduceCol, (isPolyTime_reduceCol.comp hp).comp polyAssemble,
    fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol]
  simp only [Function.comp_apply, reduceCol]
  cases h : Cslib.CookLevin.decodeCNF x with
  | none =>
    simp only [noCol, assemble_encodeE]
    exact correct (by decide) (by decide)
  | some φ =>
    simp only [toCol, assemble_encodeE]
    have hg := colGood_colSt φ
    exact correct (by have := hg.three_le; omega) (fun e he => hg.em_lt e (List.mem_reverse.1 he))

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTripartite
