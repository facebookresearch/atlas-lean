/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Karp.Color
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to CLIQUE COVER

Karp, *Reducibility among combinatorial problems*, in R. E. Miller and J. W. Thatcher (eds.),
*Complexity of Computer Computations*, Plenum Press, 1972, 85–103, Main Theorem, problem 13
(p. 95): given a graph `G'` and a positive integer `ℓ`, decide whether the vertex set is the union
of `ℓ` or fewer cliques. Karp reduces CHROMATIC NUMBER to it by taking the complement graph and
`ℓ = k` (p. 99).

Encoding: an instance is a vertex count `n`, an edge list on `0, …, n - 1` and the bound `ℓ`,
decoded from a bitstring with the repository's canonical `MetaMathlibExt.BitstringEncoding`, as
for GRAPH COLORING (`MetaMathlibExt.Complexity.NPComplete.GraphColoring`). Undecodable bitstrings,
and bitstrings decoding to malformed instances, are no-instances. A cover by at most `ℓ` cliques
is a map from the vertices to `ℓ` labels whose classes are cliques: subsets of cliques are
cliques, so covers and partitions give the same problem.

We complement only the graphs produced by the reduction to GRAPH COLORING. The length of the
intermediate unary 3-COLOR encoding bounds the number of vertices up to a constant factor, so we
can enumerate the pairs in polynomial time even though the final vertex count is binary.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CliqueCover

/-- **A clique-cover instance.** A vertex count `n`, a list of edges on the vertices
`0, …, n - 1`, and the bound `ℓ` on the number of cliques (Karp 1972, problem 13). -/
abbrev CliqueCoverInstance := ℕ × List (ℕ × ℕ) × ℕ

/-- **The graph of a clique-cover instance.** The simple graph on `Fin n` whose edges are the
listed pairs, read in either orientation. -/
def Graph (i : CliqueCoverInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.1

/-- **Well-formed clique-cover instances.** The edge list has no repeated entry, and every listed
edge joins two distinct vertices below `n` and is not also listed in the reverse orientation. -/
def WellFormed (i : CliqueCoverInstance) : Prop :=
  i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1

/-- **Feasible clique-cover instances.** The vertices can be labelled with `ℓ` labels so that
any two distinct vertices with the same label are adjacent: the vertex set is the union of `ℓ` or
fewer cliques (Karp 1972, problem 13). -/
def CliqueCoverFeasible (i : CliqueCoverInstance) : Prop :=
  ∃ c : Fin i.1 → Fin i.2.2, ∀ u v, u ≠ v → c u = c v → (Graph i).Adj u v

open Classical in
/-- **The CLIQUE COVER decision problem.** It accepts a bitstring exactly when it decodes to a
well-formed, feasible clique-cover instance. -/
noncomputable def cliqueCoverDec : MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := CliqueCoverInstance) x with
  | some i => decide (WellFormed i ∧ CliqueCoverFeasible i)
  | none => false

open ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open KeyTheorems.PHCollapse (Bits polyConst polySize polyLengthLe)
open GraphColoring.Hardness
open GraphColoring.Transducer (convF isPolyTime_convF)

/-! ### Concatenating polynomial-time outputs over a unary range

`IsPolyTime.iterate` permits only constant growth per step. Reserve space for the entire output
in advance, then discard one padding bit for each bit prepended to the accumulator.
-/

private def trimStep (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem polyDropLength {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => (y s).drop (x s).length := by
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hstep : IsPolyTime trimStep := polyIte (polyFirstFrame.comp polyIsEmpty) hid
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hit := hstep.iterate 3 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    unfold trimStep
    split
    · omega
    · simp only [List.length_append, length_delimit, List.length_tail]; omega)
  have run (a b : Bits) (k : ℕ) (hk : a.length ≤ k) :
      afterFrame (trimStep^[k] (delimit a ++ b)) = b.drop a.length := by
    induction a generalizing k b with
    | nil => rw [Function.iterate_fixed (by simp [trimStep])]; simp
    | cons d a ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
        rw [Function.iterate_succ_apply, show trimStep (delimit (d :: a) ++ b) =
          delimit a ++ b.tail by simp [trimStep], ih _ k (by simpa using hk)]
        cases b <;> simp
  convert ((polyPack hx hy).comp hit).comp polyAfterFrame using 2 with s
  exact (run (x s) (y s) ((bitEncode (delimit (x s) ++ y s)).length + 1) (by
    simp only [length_bitEncode_bits, List.length_append, length_delimit]
    omega)).symm

private def rangeState (c u pad acc : Bits) : Bits :=
  delimit c ++ (delimit u ++ (delimit pad ++ acc))

private def rangeStep (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let u := firstFrame (afterFrame s)
  let pad := firstFrame (afterFrame (afterFrame s))
  let acc := afterFrame (afterFrame (afterFrame s))
  let chunk := f c u.tail.length
  if u.isEmpty then s else
    if decide (chunk.length ≤ pad.length) then
      rangeState c u.tail (pad.drop chunk.length) (chunk ++ acc)
    else s

private theorem polyRangeStep {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length) :
    IsPolyTime (rangeStep f) := by
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hu := hA.comp hF
  have hp := (hA.comp hA).comp hF
  have ha := (hA.comp hA).comp hA
  have hchunk : IsPolyTime fun s => f (firstFrame s) (firstFrame (afterFrame s)).tail.length := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hF (hu.comp polyTail)).comp hf
  exact polyIte (hu.comp polyIsEmpty) hid (polyIte ((polyPair hp hchunk).comp polyLengthLe)
    (polyPack hF (polyPack (hu.comp polyTail)
      (polyPack (polyDropLength hchunk hp) (polyAppend hchunk ha)))) hid)

private theorem rangeStep_length (f : Bits → ℕ → Bits) (s : Bits) :
    (bitEncode (rangeStep f s)).length ≤ (bitEncode s).length + 9 := by
  rw [length_bitEncode_bits, length_bitEncode_bits]
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_frames (afterFrame (afterFrame s))
  simp only [rangeStep, decide_eq_true_eq, List.length_tail]
  split_ifs
  · omega
  · simp only [rangeState, List.length_append, length_delimit, List.length_tail, List.length_drop]
    omega
  · omega

private def rangeResult (s : Bits) := afterFrame (afterFrame (afterFrame s))

private theorem rangeStep_run (f : Bits → ℕ → Bits) (c u pad acc : Bits) (k b : ℕ)
    (hk : u.length ≤ k) (hp : u.length * b ≤ pad.length)
    (hb : ∀ i < u.length, (f c i).length ≤ b) :
    rangeResult ((rangeStep f)^[k] (rangeState c u pad acc)) =
      (List.range u.length).flatMap (f c) ++ acc := by
  induction u generalizing k pad acc with
  | nil =>
    rw [Function.iterate_fixed (show rangeStep f (rangeState c [] pad acc) = _ by
      simp [rangeStep, rangeState])]
    simp [rangeResult, rangeState]
  | cons d u ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [List.length_cons, Nat.succ_mul] at hk hp hb ⊢
      have h := hb u.length (by omega)
      have hstep : rangeStep f (rangeState c (d :: u) pad acc) =
          rangeState c u (pad.drop (f c u.length).length) (f c u.length ++ acc) := by
        simp [rangeStep, rangeState, show (f c u.length).length ≤ pad.length by omega]
      rw [Function.iterate_succ_apply, hstep, ih _ _ k (by omega)
        (by rw [List.length_drop]; omega) (fun i hi => hb i (by omega)), List.range_succ]
      simp [List.append_assoc]

private theorem polyRangeMap {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length)
    {c u : Bits → Bits} (hc : IsPolyTime c) (hu : IsPolyTime u) :
    IsPolyTime fun s => (List.range (u s).length).flatMap (f (c s)) := by
  obtain ⟨p, hp⟩ := hf.length_bound
  let input (s : Bits) := delimit (c s) ++ u s
  let pad (s : Bits) := List.replicate ((Polynomial.X * p).eval (input s).length) false
  have hpad : IsPolyTime pad := (polyPack hc hu).comp (polySize _)
  have hi := polyPack hc (polyPack hu (polyPack hpad (polyConst [])))
  have hit := (polyRangeStep hf).iterate 9 (rangeStep_length f)
  have ho : IsPolyTime rangeResult := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  convert (hi.comp hit).comp ho using 2 with s
  let init := rangeState (c s) (u s) (pad s) []
  have h := rangeStep_run f (c s) (u s) (pad s) [] ((bitEncode init).length + 1)
    (p.eval (input s).length) (by
      simp only [init, rangeState, length_bitEncode_bits, List.length_append, length_delimit]
      omega) (by
      simp only [pad, List.length_replicate, Polynomial.eval_mul, Polynomial.eval_X]
      exact Nat.mul_le_mul_right _ (by simp [input])) (by
      intro i hi
      have h := hp (delimit (c s) ++ List.replicate i false)
      rw [firstFrame_delimit, afterFrame_delimit, List.length_replicate] at h
      exact h.trans (TM2Composition.eval_mono p (by simp [input, hi.le])))
  rw [List.append_nil] at h
  exact h.symm

/-! ### Writing the complement, one row at a time -/

private def samePair (p q : Bits) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))

private theorem polySamePair : IsPolyTime fun s => samePair (firstFrame s) (afterFrame s) :=
  IsPolyTime.combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private theorem hasPair_encode (i j : ℕ) (es : List (ℕ × ℕ)) :
    anyF samePair (delimit (encodeNat i) ++ encodeNat j) (bitEncode es) = true ↔
      (i, j) ∈ es := by
  change anyF _ _ ((es.map bitEncode).map delimit).flatten = true ↔ _
  rw [anyF, undelimitBlocks_flatten_delimit]
  simp only [List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨_, ⟨⟨a, b⟩, he, rfl⟩, h⟩
    change samePair _ (delimit (encodeNat a) ++ encodeNat b) = true at h
    have hij : i = a ∧ j = b := by simpa [samePair] using h
    rwa [hij.1, hij.2]
  · intro h
    exact ⟨delimit (encodeNat i) ++ encodeNat j, ⟨(i, j), h, rfl⟩, by simp [samePair]⟩

-- The context consists of a framed row number followed by the GRAPH COLORING instance.
private def emitPair (c : Bits) (j : ℕ) : Bits :=
  let i := firstFrame c
  let x := afterFrame c
  let es := firstFrame (afterFrame x)
  let p := delimit i ++ encodeNat j
  let q := delimit (encodeNat j) ++ i
  if decide (decodeNat i < decodeNat (firstFrame x)) &&
      !anyF samePair p es && !anyF samePair q es then delimit p else []

private theorem polyEmitPair :
    IsPolyTime fun s => emitPair (firstFrame s) (afterFrame s).length := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hi := hF.comp hF
  have hx := hF.comp hA
  have he := (hx.comp hA).comp hF
  have hj : IsPolyTime fun s => encodeNat (afterFrame s).length := by
    have h := (hA.comp CardinalitySubsetSum.polyFramedLength).comp hF
    simpa only [Function.comp_def, show ∀ p, firstFrame (delimit p) = p from fun p => by
      simpa using firstFrame_delimit p []] using h
  have hp := polyPack hi hj
  have hq := polyPack hj hi
  exact polyIte (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and
    (polyNatLt hi (hx.comp hF)) (polyNotB (polyAnyF polySamePair hp he)))
    (polyNotB (polyAnyF polySamePair hq he))) (hp.comp polyDelimit) (polyConst [])

private def emitRow (x : Bits) (i : ℕ) : Bits :=
  (List.range i).flatMap (emitPair (delimit (encodeNat i) ++ x))

private theorem polyEmitRow : IsPolyTime fun s => emitRow (firstFrame s) (afterFrame s).length :=
  polyRangeMap polyEmitPair
    (polyAppend (polyAfterFrame.comp CardinalitySubsetSum.polyFramedLength) polyFirstFrame)
    polyAfterFrame

private def triangularPairs (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun i => (List.range i).map (Prod.mk i)

private def keepPair (n : ℕ) (es : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n ∧ e ∉ es ∧ (e.2, e.1) ∉ es)

private def complementEdges (m n : ℕ) (es : List (ℕ × ℕ)) :=
  (triangularPairs m).filter (keepPair n es)

private theorem emitPair_encode (n k i j : ℕ) (es : List (ℕ × ℕ)) :
    emitPair (delimit (encodeNat i) ++ bitEncode (n, es, k)) j =
      if keepPair n es (i, j) then delimit (bitEncode (i, j)) else [] := by
  change emitPair (delimit (encodeNat i) ++ (delimit (encodeNat n) ++
    (delimit (bitEncode es) ++ encodeNat k))) j = _
  simp only [emitPair, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    hasPair_encode, keepPair, and_assoc]
  rfl

private theorem emitRows_encode (m n k : ℕ) (es : List (ℕ × ℕ)) :
    (List.range m).flatMap (emitRow (bitEncode (n, es, k))) =
      bitEncode (complementEdges m n es) := by
  have encode (l : List (ℕ × ℕ)) : bitEncode (l.filter (keepPair n es)) =
      l.flatMap fun e => if keepPair n es e then delimit (bitEncode e) else [] := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      cases h : keepPair n es e <;>
        simp [h, Cslib.Complexity.DenseSAT.Converter.bitEncode_cons, ih]
  rw [complementEdges, encode, triangularPairs, List.flatMap_assoc]
  apply congrArg (fun f : ℕ → Bits => (List.range m).flatMap f)
  funext i
  rw [emitRow, List.flatMap_map]
  apply congrArg (fun f : ℕ → Bits => (List.range i).flatMap f)
  funext j
  exact emitPair_encode n k i j es

private theorem mem_complementEdges {m n : ℕ} (hm : n ≤ m) (es : List (ℕ × ℕ)) (i j : ℕ) :
    (i, j) ∈ complementEdges m n es ↔ j < i ∧ i < n ∧ (i, j) ∉ es ∧ (j, i) ∉ es := by
  simp [complementEdges, triangularPairs, keepPair]
  omega

private theorem wellFormed_complement {m n : ℕ} (hm : n ≤ m) (es : List (ℕ × ℕ)) (k : ℕ) :
    WellFormed (n, complementEdges m n es, k) := by
  constructor
  · apply List.Nodup.filter
    unfold triangularPairs
    refine List.nodup_flatMap.mpr ⟨fun i _ => List.nodup_range.map (by simp [Function.Injective]),
      List.nodup_range.imp ?_⟩
    intro a b h x hx hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, he⟩ := List.mem_map.mp hy
    exact h (congrArg Prod.fst he).symm
  · rintro ⟨i, j⟩ he
    obtain ⟨hji, hin, -⟩ := (mem_complementEdges hm es i j).mp he
    exact ⟨hin, hji.trans hin, hji.ne', fun h =>
      hji.asymm ((mem_complementEdges hm es j i).mp h).1⟩

private theorem feasible_complement {m n : ℕ} (hm : n ≤ m) (es : List (ℕ × ℕ)) (k : ℕ) :
    CliqueCoverFeasible (n, complementEdges m n es, k) ↔ (edgeGraph n es).Colorable k := by
  have adj (i j : Fin n) (hne : i ≠ j) :
      (edgeGraph n (complementEdges m n es)).Adj i j ↔ ¬(edgeGraph n es).Adj i j := by
    rcases lt_or_gt_of_ne hne with h | h <;>
      simp [edgeGraph, SimpleGraph.fromRel_adj, mem_complementEdges hm, hne, h, h.not_gt,
        and_comm]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨SimpleGraph.Coloring.mk c fun {i j} h he =>
      (adj i j h.ne).mp (hc i j h.ne he) h⟩
  · rintro ⟨c⟩
    exact ⟨c, fun i j h he => (adj i j h).mpr fun ha => c.valid ha he⟩

/-! ### Composing with the reduction from SAT -/

private def convertGraph (x : Bits) : Bits :=
  let y := convF x
  let es := (List.range (x ++ x ++ x).length).flatMap (emitRow y)
  delimit (firstFrame y) ++ (delimit es ++ afterFrame (afterFrame y))

private theorem polyConvertGraph : IsPolyTime convertGraph := by
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have h := isPolyTime_convF
  exact polyPack (h.comp polyFirstFrame)
    (polyPack (polyRangeMap polyEmitRow h (polyAppend (polyAppend hid hid) hid))
      ((h.comp polyAfterFrame).comp polyAfterFrame))

private theorem target_bound (n : ℕ) (es : List (ℕ × ℕ)) :
    (target n es).1 ≤ (encodeE n es ++ encodeE n es ++ encodeE n es).length := by
  have hb : es.length ≤ (es.flatMap fun e => List.replicate e.1 true ++ false ::
      (List.replicate e.2 true ++ [false])).length := by
    induction es with
    | nil => exact le_rfl
    | cons e es ih =>
      rw [List.flatMap_cons, List.length_cons, List.length_append, List.length_append,
        List.length_cons]
      omega
  simp only [target, encodeE, List.length_append, List.length_replicate, List.length_cons]
  omega

private theorem convertGraph_correct (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    cliqueCoverDec (convertGraph (encodeE n es)) = col3Dec (encodeE n es) := by
  let m := (encodeE n es ++ encodeE n es ++ encodeE n es).length
  let t := target n es
  have hm : t.1 ≤ m := target_bound n es
  have he : convertGraph (encodeE n es) =
      bitEncode (t.1, complementEdges m t.1 t.2.1, t.2.2) := by
    rw [convertGraph, convF_encodeE]
    change delimit (firstFrame (delimit (bitEncode t.1) ++ bitEncode t.2)) ++
      (delimit ((List.range m).flatMap (emitRow (bitEncode (t.1, t.2.1, t.2.2)))) ++
        afterFrame (afterFrame (delimit (bitEncode t.1) ++
          (delimit (bitEncode t.2.1) ++ bitEncode t.2.2)))) = _
    rw [firstFrame_delimit, afterFrame_delimit, afterFrame_delimit, emitRows_encode]
    rfl
  rw [he, ← graphColoringDec_target hb]
  apply Bool.eq_iff_iff.mpr
  simp only [cliqueCoverDec, GraphColoring.graphColoringDec, bitDecode_bitEncode,
    decide_eq_true_eq, wellFormed_complement hm, feasible_complement hm, true_and]
  have hw : GraphColoring.WellFormed t :=
    wellFormed_target (fun e he => ⟨(hb e he).1, (hb e he).2.1⟩)
  exact ⟨fun h => ⟨hw, h⟩, fun h => h.2⟩

/-- **SAT reduces to CLIQUE COVER.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: R. M. Karp, "Reducibility among combinatorial problems",
1972, Main Theorem, problem 13, by the reduction CHROMATIC NUMBER ∝ CLIQUE COVER on p. 99. -/
public theorem satDec_polyManyOneRed_cliqueCover :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cliqueCoverDec := by
  refine ⟨convertGraph ∘ reduceCol, isPolyTime_reduceCol.comp polyConvertGraph, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he, convertGraph_correct n es hb]

end MetaMathlibExt.Complexity.NPComplete.CliqueCover
