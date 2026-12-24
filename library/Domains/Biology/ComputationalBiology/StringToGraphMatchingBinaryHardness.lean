/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.ComputationalBiology.StringToGraphMatching
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Consequences
import CSLibExt.Computability.Complexity.Karp.BinaryCspEmit
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Data.List.ToChunksUniform

/-!
# Hardness of finding a restricted matching over a binary alphabet

Run the matcher on the directed graph produced by the SAT-to-HAMPATH reduction, with one
fixed-width binary block per vertex. On a yes-instance the distinct blocks force the returned
path to visit every vertex once, and the arcs force its endpoints. Check the result with the
HAMPATH verifier, so no guarantee on the matcher is needed on no-instances.

The proof builds the labels and query by bounded iteration. It reuses the graph-to-CSP
encoder to convert the unary arc endpoints to binary, then drops the constraint relations.
In the other direction, the unary expansion of each returned vertex is capped at the length
of the HAMPATH input, even for a spurious answer.
-/

namespace WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted

open Domains.Biology.ComputationalBiology.StringToGraphMatching
open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize polyEncode
  polyDecode polyLengthLe)
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameMap

/-! ### Writing variable-length blocks in polynomial time -/

-- Debit one bit of reserved space per bit written. The two tails are advanced together.
private theorem polyDebit {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (b x).drop (a x).length) := by
  let step (s : Bits) := if (firstFrame s).isEmpty then s
    else delimit (firstFrame s).tail ++ (afterFrame s).tail
  have hs : IsPolyTime step := polyIte (polyFirstFrame.comp polyIsEmpty)
    (show IsPolyTime (id : Bits → Bits) from ⟨Turing.idComputableInPolyTime _⟩)
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hit := hs.iterate 3 fun s => by
    have := length_frames s
    simp only [length_bitEncode_bits, step]
    split
    · omega
    · simp only [List.length_append, length_delimit, List.length_tail]
      omega
  have run (u v : Bits) (k : ℕ) (hk : u.length ≤ k) :
      afterFrame (step^[k] (delimit u ++ v)) = v.drop u.length := by
    induction k generalizing u v with
    | zero => simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)]
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      cases u with
      | nil => simpa [step] using ih [] v (by simp)
      | cons d u =>
        simp only [List.length_cons, Nat.succ_le_succ_iff] at hk
        simpa [step, List.drop_tail] using ih u v.tail hk
  convert ((polyPack ha hb).comp hit).comp polyAfterFrame using 2 with x
  exact (run (a x) (b x) _ (by simp [length_bitEncode_bits, length_delimit]; omega)).symm

-- Count down in unary, prepending block i when the counter goes from i+1 to i. The space
-- budget keeps the encoded state from growing by more than a constant even on malformed data.
private def emitStep (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let x := firstFrame s
  let t := firstFrame (afterFrame s)
  let pad := firstFrame (afterFrame (afterFrame s))
  let out := afterFrame (afterFrame (afterFrame s))
  let w := f x t.tail.length
  if t.isEmpty then s else if decide (w.length ≤ pad.length) then
    delimit x ++ (delimit t.tail ++ (delimit (pad.drop w.length) ++ (w ++ out)))
  else s

private theorem polyEmitStep {f : Bits → ℕ → Bits}
    (hf : IsPolyTime (fun s => f (firstFrame s) (afterFrame s).length)) :
    IsPolyTime (emitStep f) := by
  have hId : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩
  have ht := polyAfterFrame.comp polyFirstFrame
  have hr := polyAfterFrame.comp polyAfterFrame
  have hp := hr.comp polyFirstFrame
  have hw := (polyPack polyFirstFrame (ht.comp polyTail)).comp hf
  simp only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] at hw
  exact polyIte (ht.comp polyIsEmpty) hId (polyIte ((polyPair hp hw).comp polyLengthLe)
    (polyPack polyFirstFrame (polyPack (ht.comp polyTail)
      (polyPack (polyDebit hw hp) (polyAppend hw (hr.comp polyAfterFrame))))) hId)

private theorem emitStep_run (f : Bits → ℕ → Bits) (x : Bits) (m : ℕ) (t pad out : Bits)
    (h : ∀ i < t.length, (f x i).length ≤ m) (hp : t.length * m ≤ pad.length)
    (k : ℕ) (hk : t.length ≤ k) :
    afterFrame (afterFrame (afterFrame ((emitStep f)^[k]
      (delimit x ++ (delimit t ++ (delimit pad ++ out)))))) =
      (List.range t.length).flatMap (f x) ++ out := by
  induction k generalizing t pad out with
  | zero => simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases t with
    | nil => simpa [emitStep] using ih [] pad out (by simp) (by simp) (by simp)
    | cons b t =>
      rw [List.length_cons, Nat.succ_mul] at hp
      have hw := h t.length (by simp)
      have hw' : (f x t.length).length ≤ pad.length := by omega
      have hrec := ih t (pad.drop (f x t.length).length) (f x t.length ++ out)
        (fun i hi => h i (by simp; omega)) (by rw [List.length_drop]; omega) (by simpa using hk)
      simpa only [emitStep, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, List.tail_cons, hw', decide_true, List.length_cons,
        List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc] using hrec

private theorem polyTabulate {g : Bits → Bits} (hg : IsPolyTime g) (f : Bits → ℕ → Bits)
    (hf : IsPolyTime (fun s => f (firstFrame s) (afterFrame s).length)) :
    IsPolyTime (fun x => (List.range (g x).length).flatMap (f x)) := by
  have hit := (polyEmitStep hf).iterate 9 fun s => by
    have := length_frames s
    have := length_frames (afterFrame s)
    have := length_frames (afterFrame (afterFrame s))
    simp only [length_bitEncode_bits, emitStep]
    split_ifs
    · omega
    · simp only [List.length_append, List.length_tail, length_delimit, List.length_drop,
        decide_eq_true_eq] at *
      omega
    · omega
  obtain ⟨q, hq⟩ := hf.length_bound
  have hId : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩
  have hpad := (polyPack hId hg).comp (polySize (Polynomial.X * q))
  have init := polyPack hId (polyPack hg (polyPack hpad (polyConst [])))
  convert (((init.comp hit).comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
    using 2 with x
  let z := delimit x ++ g x
  have h (i : ℕ) (hi : i < (g x).length) : (f x i).length ≤ q.eval z.length := by
    have hle : (delimit x ++ List.replicate i false).length ≤ z.length := by simp [z, hi.le]
    simpa using (hq _).trans (TM2Composition.eval_mono q hle)
  have hl : (g x).length ≤ z.length := by simp [z]
  let pad := List.replicate ((Polynomial.X * q).eval z.length) false
  have hp : (g x).length * q.eval z.length ≤ pad.length := by
    simp only [pad, List.length_replicate, Polynomial.eval_mul, Polynomial.eval_X]
    exact Nat.mul_le_mul_right _ hl
  rw [← List.append_nil ((List.range (g x).length).flatMap (f x))]
  exact (emitStep_run f x _ _ pad [] h hp _
    (by simp [length_bitEncode_bits, length_delimit]; omega)).symm

-- Use the existing unary-counter component with one counter symbol per input bit.
private theorem polyBinaryLength : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  refine Host.isPolyTime_reduction (c := UnaryNat.component false) (cX := EmitSS.K.A)
    (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U) (start := UnaryNat.Lab.emit .hv)
    (done := UnaryNat.Lab.done) (Equiv.refl _) _
    (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl fun x => ?_
  obtain ⟨v, S, hr, he, _⟩ := UnaryNat.run_raw x.length [] false
    (Function.update (fun k => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U))
    (by simp [TM2Program.cnt, List.map_const']) rfl rfl rfl rfl
  exact ⟨v, S, hr.mono (by simp), by simpa using he⟩

-- Expand one output block per frame. The context supplies a bound when writing unary words.
private def expandFrames (f : Bits → Bits → Bits) (c xs : Bits) : Bits :=
  (List.range (frameMarks xs).length).flatMap fun i => f c (frameAt (encodeNat i) xs)

private theorem polyExpandFrames {c xs : Bits → Bits} (hc : IsPolyTime c) (hx : IsPolyTime xs)
    (f : Bits → Bits → Bits) (hf : IsPolyTime (fun s => f (firstFrame s) (afterFrame s))) :
    IsPolyTime (fun x => expandFrames f (c x) (xs x)) := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  apply polyTabulate (hx.comp hm) (fun x i => f (c x) (frameAt (encodeNat i) (xs x)))
  have hi := polyAfterFrame.comp polyBinaryLength
  have h := (polyPack (polyFirstFrame.comp hc)
    (polyFrameAt hi (polyFirstFrame.comp hx))).comp hf
  simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using h

private theorem expandFrames_encode {α : Type} [BitstringEncoding α] (f : Bits → Bits → Bits)
    (c : Bits) (l : List α) :
    expandFrames f c (bitEncode l) = l.flatMap fun a => f c (bitEncode a) := by
  have hl : bitEncode l = ((l.map bitEncode).map delimit).flatten := rfl
  simp only [expandFrames, hl, frameMarks_frames, List.length_replicate, List.length_map,
    frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat, List.flatMap_def]
  apply congrArg List.flatten
  refine List.ext_getElem (by simp) fun i _ hi => ?_
  simp only [List.length_map] at hi
  simp [List.getElem?_eq_getElem hi]

/-! ### The binary instance on the HAMPATH graph -/

private def binaryInstance (n : ℕ) (es : List (ℕ × ℕ)) : CompatibilityInstance Bool :=
  (n, es, List.replicate n (List.replicate n false), binaryQuery n)

private theorem polyQuery : IsPolyTime (fun x : Bits => binaryQuery x.length) := by
  have hId : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩
  have he := (polyNatEq (polyAfterFrame.comp polyBinaryLength)
    ((polyFirstFrame.comp polyAfterFrame).comp polyBinaryLength)).comp isPolyTime_singleton
  have hb := polyTabulate polyFirstFrame (fun s j => [decide (j = (afterFrame s).length)])
    (by simpa only [Function.comp_def, decode_encodeNat] using he)
  have hr : IsPolyTime (fun s => binaryBlock (firstFrame s).length (afterFrame s).length) := by
    convert hb using 2 with s
    rw [binaryBlock, List.map_eq_flatMap]
  exact polyTabulate hId (fun x => binaryBlock x.length) hr

private theorem polyLabels :
    IsPolyTime (fun x : Bits =>
      bitEncode (List.replicate x.length (List.replicate x.length false))) := by
  have hId : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩
  have hz : IsPolyTime (fun x : Bits => List.replicate x.length false) := by
    simpa using polySize Polynomial.X
  have h := polyTabulate hId (fun x _ => delimit (bitEncode (List.replicate x.length false)))
    (((polyFirstFrame.comp hz).comp polyEncode).comp polyDelimit)
  convert h using 2 with x
  simp [DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_def, List.map_const']

-- Removing the unary source and target leaves exactly the graph encoding used by 3-COLOR.
private def skipNumber : Bits → Bits :=
  scan (fun done b => (done || !b, if done then [b] else [])) (fun _ => []) false

private theorem skipNumber_unary (n : ℕ) (r : Bits) :
    skipNumber (List.replicate n true ++ false :: r) = r := by
  induction n with
  | zero =>
    simp only [skipNumber, List.replicate_zero, List.nil_append, scan]
    induction r with
    | nil => rfl
    | cons b r ih => simpa [scan] using congrArg (List.cons b) ih
  | succ n ih => simpa [skipNumber, List.replicate_succ, scan] using ih

-- The graph-to-CSP emitter already converts both unary endpoints of each arc to binary.
-- Discard the extra relation field of each constraint, retaining the ordered pair.
private def edgePayload (_ p : Bits) :=
  delimit (delimit (firstFrame p) ++ firstFrame (afterFrame p))

private def instanceBits (z : Bits) :=
  let v := frameMarks (firstFrame z)
  delimit (encodeNat v.length) ++ (delimit (expandFrames edgePayload [] (afterFrame z)) ++
    (delimit (bitEncode (List.replicate v.length (List.replicate v.length false))) ++
      bitEncode (binaryQuery v.length)))

private theorem polyInstanceBits : IsPolyTime instanceBits := by
  have hv := polyFirstFrame.comp (show IsPolyTime frameMarks from polyScan _ _ _)
  have he := polyExpandFrames (polyConst []) polyAfterFrame edgePayload
    ((polyPack (polyAfterFrame.comp polyFirstFrame)
      ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)).comp polyDelimit)
  exact polyPack (hv.comp polyBinaryLength) (polyPack he
    (polyPack (hv.comp polyLabels) ((hv.comp polyQuery).comp polyEncode)))

private theorem instanceBits_encode (s t n : ℕ) (es : List (ℕ × ℕ)) :
    instanceBits (reduceCsp (skipNumber (skipNumber (Path.encodeP s t n es)))) =
      bitEncode (binaryInstance n es) := by
  rw [Path.encodeP, skipNumber_unary, skipNumber_unary, reduceCsp, decodeE_encodeE]
  let cs := es.map fun e => (e.1, e.2, cspEdgeRel e.1 e.2)
  change instanceBits (delimit (bitEncode (List.replicate n cspColors)) ++ bitEncode cs) = _
  have hcount : (frameMarks (bitEncode (List.replicate n cspColors))).length = n := by
    change (frameMarks
      (((List.replicate n cspColors).map bitEncode).map delimit).flatten).length = n
    rw [frameMarks_frames, List.length_replicate, List.length_map, List.length_replicate]
  have he : expandFrames edgePayload [] (bitEncode cs) = bitEncode es := by
    rw [expandFrames_encode, DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map]
    apply congrArg (fun f => es.flatMap f)
    funext e
    change edgePayload [] (delimit (bitEncode e.1) ++ (delimit (bitEncode e.2) ++
      bitEncode (cspEdgeRel e.1 e.2))) = _
    simp only [edgePayload, firstFrame_delimit, afterFrame_delimit]
    rfl
  simp only [instanceBits, firstFrame_delimit, afterFrame_delimit, hcount, he]
  rfl

open Cslib.CookLevin Cslib.Logic.LegacyPL

private def satInstance (x : Bits) : CompatibilityInstance Bool :=
  match decodeCNF x with
  | some φ => binaryInstance (hpT φ.length (hamVars φ).length + 1) (hamEdges φ)
  | none => binaryInstance 2 []

private theorem polySatInstance : IsPolyTime satInstance := by
  have hskip : IsPolyTime skipNumber := polyScan _ _ _
  apply polyDecode
  convert (((isPolyTime_reduceHam.comp hskip).comp hskip).comp isPolyTime_reduceCsp).comp
    polyInstanceBits using 2 with x
  simp only [Function.comp_apply, satInstance, reduceHam]
  cases decodeCNF x with
  | none => exact (instanceBits_encode 0 0 2 []).symm
  | some φ => exact (instanceBits_encode (hpT φ.length 0) (hpT φ.length (hamVars φ).length)
      _ (hamEdges φ)).symm

/-! ### Re-encoding a proposed path for the HAMPATH verifier -/

-- Never write more than |x| ones for a vertex: the matcher may give arbitrary binary numbers
-- on a no-instance. On a genuine path each vertex is smaller than the unary vertex count.
private def cappedVertex (x p : Bits) : Bits :=
  ((List.range x.length).flatMap fun j => if j < decodeNat p then [true] else []) ++ [false]

private theorem polyCappedVertex :
    IsPolyTime (fun s => cappedVertex (firstFrame s) (afterFrame s)) := by
  have h := polyNatLt (polyAfterFrame.comp polyBinaryLength) (polyFirstFrame.comp polyAfterFrame)
  have hword := polyTabulate polyFirstFrame
    (fun s j => if j < decodeNat (afterFrame s) then [true] else [])
    (by simpa only [Function.comp_def, decode_encodeNat, decide_eq_true_eq] using
      polyIte h (polyConst [true]) (polyConst []))
  exact polyAppend hword (polyConst [false])

private theorem witness_encode (x : Bits) (p : List ℕ) (hp : ∀ v ∈ p, v ≤ x.length) :
    expandFrames cappedVertex x (bitEncode p) = HamVerify.encW p := by
  rw [expandFrames_encode, HamVerify.encW]
  apply List.flatMap_congr
  intro v hv
  have h (n : ℕ) : ((List.range n).flatMap fun j => if j < v then [true] else []) =
      List.replicate (min n v) true := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
      by_cases hn : n < v
      · rw [ite_eq_left hn, min_eq_left hn.le, min_eq_left hn, List.replicate_succ']
      · rw [ite_eq_right hn, min_eq_right (by omega), min_eq_right (by omega), List.append_nil]
  change cappedVertex x (encodeNat v) = _
  rw [cappedVertex, decode_encodeNat, h, min_eq_right (hp v hv)]

/-! ### Every feasible output on a yes-instance is a Hamiltonian path -/

private theorem instance_labels (n : ℕ) (es : List (ℕ × ℕ)) :
    instanceLabel (binaryInstance n es) = fun _ => List.replicate n false := by
  funext v
  change (List.replicate n (List.replicate n false)).getD v.val [] = _
  have hv : v.val < n := v.isLt
  simp [hv]

private theorem compatible_of_hamPath {s t n : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {p : List ℕ} (hp : IsHamPath n es s t p) :
    IsCompatibleInstance (binaryInstance n es) := by
  refine ⟨⟨List.length_replicate, he⟩, ?_⟩
  rw [instance_labels]
  apply (hasCompatiblePath_binaryQuery_iff _ n).2
  obtain ⟨hnd, hlen, hv, _, _, hc⟩ := hp
  refine ⟨p.pmap (fun a ha => (⟨a, ha⟩ : Fin n)) hv, ?_, ?_, ?_⟩
  · exact List.isChain_pmap_of_isChain (fun _ _ _ _ h => h.1) hc hv
  · exact hnd.pmap fun _ _ _ _ e => congrArg Fin.val e
  · simpa [binaryInstance] using hlen

-- The model's `hasCompatiblePath_binaryQuery_iff` gives existence, not a statement about a
-- particular output. Recover its blocks using the public uniform-chunk uniqueness theorem.
private theorem returned_path {n : ℕ} {es : List (ℕ × ℕ)} (hn : 0 < n)
    {p : List (Fin n)} (hp : IsCompatible (instanceGraph (binaryInstance n es))
      (instanceLabel (binaryInstance n es)) (binaryQuery n) p) :
    (p.map Fin.val).Nodup ∧ (p.map Fin.val).length = n ∧
      (p.map Fin.val).IsChain (Path.arc n es) := by
  rw [instance_labels] at hp
  obtain ⟨hc, τ, hτ, hspell⟩ := hp
  change Fin n → List Bool at τ
  have hblocks : p.map τ = (List.range n).map (binaryBlock n) := by
    refine List.eq_of_flatten_eq_of_length_eq hn _ _ ?_ (by simp [binaryBlock]) hspell
    intro b hb
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    exact (hτ v).trans List.length_replicate
  have hd : (p.map τ).Nodup := by
    rw [hblocks]
    refine List.nodup_range.map_on fun i hi j _ hij => ?_
    have he := List.map_inj_left.mp hij i hi
    simpa using he.symm
  refine ⟨(List.Nodup.of_map τ hd).map Fin.val_injective, ?_, ?_⟩
  · simpa using congrArg List.length hblocks
  · rw [List.isChain_map]
    exact List.IsChain.imp (fun {a b} h => ⟨h, a.isLt, b.isLt⟩) hc

-- In the graph emitted by `reduceHam` nothing enters the first diamond top and nothing
-- leaves the last one. Thus a path through all vertices cannot miss either endpoint.
private theorem forcedEndpoints (φ : CNF) {p : List ℕ}
    (hd : p.Nodup) (hl : p.length = hpT φ.length (hamVars φ).length + 1)
    (hv : ∀ v ∈ p, v < hpT φ.length (hamVars φ).length + 1)
    (hc : p.IsChain (Path.arc (hpT φ.length (hamVars φ).length + 1) (hamEdges φ))) :
    IsHamPath (hpT φ.length (hamVars φ).length + 1) (hamEdges φ)
      (hpT φ.length 0) (hpT φ.length (hamVars φ).length) p := by
  have hne : p ≠ [] := by intro he; simp [he] at hl
  have h : IsHamPath _ _ (p.head hne) (p.getLast hne) p :=
    ⟨hd, hl, hv, List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne, hc⟩
  refine ⟨hd, hl, hv, ?_, ?_, hc⟩
  · have hs := mem_of_isHamPath h (Nat.lt_succ_of_le
      (hpT_mono (m := φ.length) (Nat.zero_le (hamVars φ).length)))
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hs
    cases i with
    | zero => rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi, he]
    | succ i =>
      have ha := (hc.getElem i hi).1
      rw [he] at ha
      obtain ⟨j, _, hj⟩ := hamEdges_cases ha
      have := le_hpT φ.length j
      rw [hpT_zero] at hj
      rcases hj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨l, _, h⟩ | ⟨l, _, h⟩ <;>
        simp only [hpR, hpT_succ] at h <;> omega
  · obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (mem_of_isHamPath h (Nat.lt_succ_self _))
    have hlast : i = p.length - 1 := by
      by_contra hn
      have ha := (hc.getElem i (by omega)).1
      rw [he] at ha
      have hb := (EmitHam.hamEdges_bound φ _ ha).2
      rcases hpT_arc ha with h | h <;> simp only [hpR, h] at hb <;> omega
    rw [List.getLast?_eq_getElem?, ← hlast, List.getElem?_eq_getElem hi, he]

/-- **Restricted matching is not approximable over a binary alphabet unless P = NP** (Theorem 3).
Let `A` be a polynomial-time computable map (`IsPolyTime`) from encoded instances over `Bool` to
lists of numbers such that, on every compatible encoded instance `i`, `A i` lists the vertices of a
restricted approximate matching of the query of `i`, requiring some number of edit operations. Then
`Cslib.Complexity.NP ⊆ Cslib.Complexity.P`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 3.2, Theorem 3. -/
public theorem np_subset_p_of_binaryRestrictedMatchingAlgorithm
    (A : CompatibilityInstance Bool → List ℕ) (hA : IsPolyTime A)
    (hfeas : ∀ i : CompatibilityInstance Bool, IsCompatibleInstance i →
      ∃ p : List (Fin i.1), A i = p.map Fin.val ∧
        ∃ k, IsRestrictedApproxMatching (instanceGraph i) (instanceLabel i) i.2.2.2 p k) :
    Cslib.Complexity.NP ⊆ Cslib.Complexity.P := by
  let w (x : Bits) := expandFrames cappedVertex (reduceHam x) (bitEncode (A (satInstance x)))
  have hw : IsPolyTime w := polyExpandFrames isPolyTime_reduceHam
    ((polySatInstance.comp hA).comp polyEncode) cappedVertex polyCappedVertex
  have heq : satDec = fun x => HamVerify.hamCheck (reduceHam x) (w x) := by
    funext x
    rw [satDec_eq_hamPathDec_reduceHam, Bool.eq_iff_iff]
    constructor
    · intro hy
      unfold w satInstance
      cases hx : decodeCNF x with
      | none => simp [reduceHam, hx, hamPathDec_noHam] at hy
      | some φ =>
        let t := hpT φ.length (hamVars φ).length
        have hy' : ∃ p, IsHamPath (t + 1) (hamEdges φ) (hpT φ.length 0) t p := by
          simpa only [reduceHam, hx, toHam, hamPathDec_encodeP] using hy
        obtain ⟨p, hp⟩ := hy'
        have he : ∀ e ∈ hamEdges φ, e.1 < t + 1 ∧ e.2 < t + 1 := by
          simpa only [Nat.lt_succ_iff] using EmitHam.hamEdges_bound φ
        obtain ⟨q, hq, hr⟩ := hfeas _ (compatible_of_hamPath he hp)
        have hcomp := isCompatible_iff_exists_isRestrictedApproxMatching.mpr hr
        obtain ⟨hd, hl, hc⟩ := returned_path (Nat.succ_pos t) hcomp
        have hv : ∀ v ∈ q.map Fin.val, v < t + 1 := by
          intro v h
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
          exact u.isLt
        have hbound : t + 1 ≤ (toHam φ).length := by
          rw [toHam, HamVerify.length_encodeP]
          unfold t
          omega
        simp only [reduceHam, hx]
        rw [hq, witness_encode (toHam φ) _ (fun v h => (hv v h).le.trans hbound),
          toHam, HamVerify.hamCheck_encode]
        exact HamVerify.hamOk_iff.mpr (forcedEndpoints φ hd hl hv hc)
    · intro h
      obtain ⟨s, t, n, es, p, he, _, hp⟩ := (HamVerify.hamCheck_iff _ _).mp h
      rw [← he, hamPathDec_encodeP]
      exact ⟨p, hp⟩
  apply NPHard.NP_subset_P (L := satDec) Cslib.Complexity.CookLevin.Hardness.satDec_npHard
  rw [heq]
  exact (polyPair isPolyTime_reduceHam hw).comp isPolyTime_hamCheck

end WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted
