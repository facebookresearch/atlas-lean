/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespanDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# SAT reduces to unit-time dedicated-processor scheduling with a makespan bound

Apply `Cslib.Complexity.Karp.reduceCol` and give each vertex a unit task. A processor for
an edge is required by both endpoints, so the three start times allowed by a makespan of three
play the role of colors. A processor used only by the vertex keeps even an isolated vertex's
list nonempty. We number processors by powers of two. The processor count can be exponential,
but no list enumerates the processors. For a graph encoding of length `L`, the processor count
and every label used by a task have at most `2 * L + 1` binary digits before framing.

Source: the graph-to-schedule construction and its polynomial-time proof are derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespan

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyLengthLe polySize)
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

/-! ### The conflict graph of the tasks -/

-- Odd exponents identify vertices. An even exponent identifies an edge occurrence by
-- the length of the remaining edge stream, so repeated edges get distinct processors.
private def row : List (ℕ × ℕ) → ℕ → List ℕ
  | [], v => [2 ^ (2 * v + 1)]
  | (a, b) :: es, v => row es v ++
      if v = a ∨ v = b then [2 ^ (2 * (edgeBits es).length)] else []

private def instanceOf (n : ℕ) (es : List (ℕ × ℕ)) : UnitDedicatedProcessorInstance :=
  (2 ^ (2 * (encodeE n es).length), (List.range n).map (row es), 3)

private theorem edge_lt (e : ℕ × ℕ) (es : List (ℕ × ℕ)) :
    (edgeBits es).length < (edgeBits (e :: es)).length := by
  simp [edgeBits]
  omega

private theorem row_ids (es : List (ℕ × ℕ)) (v k : ℕ) (hk : k ∈ row es v) :
    k = 2 ^ (2 * v + 1) ∨ ∃ i < (edgeBits es).length, k = 2 ^ (2 * i) := by
  induction es with
  | nil => exact Or.inl (List.mem_singleton.mp hk)
  | cons e es ih =>
    obtain ⟨a, b⟩ := e
    have lt := edge_lt (a, b) es
    rw [row, List.mem_append] at hk
    rcases hk with h | h
    · rcases ih h with hp | ⟨i, hi, rfl⟩
      · exact Or.inl hp
      · exact Or.inr ⟨i, hi.trans lt, rfl⟩
    · split at h
      · exact Or.inr ⟨_, lt, List.mem_singleton.mp h⟩
      · contradiction

private theorem fresh (es : List (ℕ × ℕ)) (v : ℕ) :
    2 ^ (2 * (edgeBits es).length) ∉ row es v := by
  intro h
  rcases row_ids es v _ h with he | ⟨i, hi, he⟩ <;>
    have := (Nat.pow_right_inj (by decide : 1 < 2)).mp he <;> omega

private theorem row_valid (es : List (ℕ × ℕ)) (v : ℕ) :
    row es v ≠ [] ∧ (row es v).Nodup := by
  induction es with
  | nil => simp [row]
  | cons e es ih =>
    obtain ⟨a, b⟩ := e
    rw [row]
    split
    · rw [List.nodup_append_comm]
      simp [ih.2, fresh]
    · simpa using ih

private theorem wellFormed_instanceOf (n : ℕ) (es : List (ℕ × ℕ)) :
    WellFormed (instanceOf n es) := by
  refine ⟨Nat.two_pow_pos _, ?_, Nat.zero_lt_succ 2⟩
  intro f hf
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hf
  have hvn := List.mem_range.mp hv
  refine ⟨(row_valid es v).1, (row_valid es v).2, fun k hk => ?_⟩
  have hl : (encodeE n es).length = n + ((edgeBits es).length + 1) := by simp [encodeE_eq]
  rcases row_ids es v k hk with rfl | ⟨i, hi, rfl⟩ <;>
    exact Nat.pow_lt_pow_right (by decide) (by omega)

private theorem shared_iff (es : List (ℕ × ℕ)) (u v : ℕ) (hne : u ≠ v) :
    (∃ k ∈ row es u, k ∈ row es v) ↔ (u, v) ∈ es ∨ (v, u) ∈ es := by
  induction es with
  | nil => simp [row, Nat.pow_right_inj (by decide : 1 < 2), hne]
  | cons e es ih =>
    obtain ⟨a, b⟩ := e
    have mem (w k : ℕ) : k ∈ row ((a, b) :: es) w ↔
        k ∈ row es w ∨ (w = a ∨ w = b) ∧ k = 2 ^ (2 * (edgeBits es).length) := by
      rw [row, List.mem_append]
      split <;> simp_all only [List.mem_singleton, List.not_mem_nil, false_and, true_and]
    simp only [mem, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro ⟨k, hu | ⟨hu, rfl⟩, hv | ⟨hv, he⟩⟩
      · have := ih.mp ⟨k, hu, hv⟩
        tauto
      · exact (fresh es u (he ▸ hu)).elim
      · exact (fresh es v hv).elim
      · rcases hu with hu | hu <;> rcases hv with hv | hv <;> grind
    · rintro ((⟨rfl, rfl⟩ | h) | (⟨rfl, rfl⟩ | h))
      · exact ⟨_, .inr ⟨.inl rfl, rfl⟩, .inr ⟨.inr rfl, rfl⟩⟩
      · obtain ⟨k, hu, hv⟩ := ih.mpr (.inl h)
        exact ⟨k, .inl hu, .inl hv⟩
      · exact ⟨_, .inr ⟨.inr rfl, rfl⟩, .inr ⟨.inl rfl, rfl⟩⟩
      · obtain ⟨k, hu, hv⟩ := ih.mpr (.inr h)
        exact ⟨k, .inl hu, .inl hv⟩

private theorem feasible_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    UnitDedicatedProcessorMakespanFeasible (instanceOf n es) ↔ ∃ c, ColProper c es := by
  simp only [UnitDedicatedProcessorMakespanFeasible, instanceOf, List.get_eq_getElem,
    List.getElem_map, List.getElem_range]
  rw [List.length_map, List.length_range]
  constructor
  · rintro ⟨s, hs, hd⟩
    let c : ℕ → Fin 3 := fun v => if h : v < n then ⟨s ⟨v, h⟩, hs _⟩ else 0
    refine ⟨c, fun e he => ?_⟩
    obtain ⟨hu, hv, hne⟩ := hb e he
    have sep := hd ⟨e.1, hu⟩ ⟨e.2, hv⟩ (fun h => hne (congrArg Fin.val h))
      ((shared_iff es _ _ hne).mpr (.inl he))
    simp only [c, dite_eq_left hu, dite_eq_left hv, ne_eq, Fin.mk.injEq]
    omega
  · rintro ⟨c, hc⟩
    refine ⟨fun j => (c j.val).val, fun j => (c j.val).isLt, fun i j hij h => ?_⟩
    have hne : c i.val ≠ c j.val := by
      rcases (shared_iff es _ _ (Fin.val_ne_of_ne hij)).mp h with he | he
      · exact hc _ he
      · exact (hc _ he).symm
    dsimp only
    omega

/-! ### Writing variable-length output in a loop -/

-- Emit a chunk for each step that strictly shortens the input, in reverse visit order.
private def collect (next emit : Bits → Bits) (s : Bits) : Bits :=
  if (next s).length < s.length then collect next emit (next s) ++ emit s else []
termination_by s.length

-- If `q` bounds one chunk, reserving `n * q(n)` bits pays for all future chunks. The
-- explicit size check also prevents growth on arbitrary strings that are not loop states.
private theorem polyCollect {next emit : Bits → Bits} (hn : IsPolyTime next)
    (he : IsPolyTime emit) : IsPolyTime (collect next emit) := by
  obtain ⟨q, hq⟩ := he.length_bound
  let pad (s : Bits) := List.replicate (s.length * q.eval s.length) false
  let store (s a : Bits) := delimit s ++ (delimit (pad s) ++ a)
  let out (t : Bits) := afterFrame (afterFrame t)
  let update (t : Bits) :=
    let s := firstFrame t
    store (next s) (emit s ++ out t)
  let step (t : Bits) :=
    if (firstFrame t).length ≤ (next (firstFrame t)).length then t
    else if (update t).length ≤ t.length then update t else t
  have hp : IsPolyTime pad := by
    convert polySize (Polynomial.X * q) using 1
    funext s
    rw [Polynomial.eval_mul, Polynomial.eval_X]
  have hi : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have ho : IsPolyTime out := polyAfterFrame.comp polyAfterFrame
  have hu : IsPolyTime update := by
    have hx := polyFirstFrame.comp hn
    exact polyPack hx (polyPack (hx.comp hp) (polyAppend (polyFirstFrame.comp he) ho))
  have hs : IsPolyTime step := by
    simpa only [Function.comp_apply, decide_eq_true_eq, id_eq, step] using
      polyIte ((polyPair (polyFirstFrame.comp hn) polyFirstFrame).comp polyLengthLe) hi
        (polyIte ((polyPair hi hu).comp polyLengthLe) hu hi)
  have hiter := hs.iterate 0 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    split_ifs <;> omega)
  have move (s a : Bits) (hlt : (next s).length < s.length) :
      step (store s a) = store (next s) (emit s ++ a) := by
    have budget := Nat.mul_le_mul_right (q.eval s.length) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at budget
    have smaller := Nat.mul_le_mul_left (next s).length (TM2Composition.eval_mono q hlt.le)
    have enough : (store (next s) (emit s ++ a)).length ≤ (store s a).length := by
      simp only [store, pad, List.length_append, length_delimit, List.length_replicate]
      have := hq s
      omega
    simp only [step, update, out, store, firstFrame_delimit, afterFrame_delimit,
      not_le.mpr hlt, ↓reduceIte]
    exact ite_eq_left enough
  have run (k : ℕ) (s a : Bits) (hk : s.length ≤ k) :
      out (step^[k] (store s a)) = collect next emit s ++ a := by
    induction k generalizing s a with
    | zero =>
      rw [collect, ite_eq_right (by omega)]
      simp [out, store]
    | succ k ih =>
      rw [Function.iterate_succ_apply, collect]
      split
      · rename_i h
        rw [move s a h, ih _ _ (by omega), List.append_assoc]
      · rename_i h
        have stop : step (store s a) = store s a := by
          simp only [step, store, firstFrame_delimit, le_of_not_gt h, ↓reduceIte]
        rw [stop, Function.iterate_fixed stop, List.nil_append]
        simp [out, store]
  have init : IsPolyTime (fun s => store s []) := polyPack hi (polyPack hp (polyConst []))
  convert (init.comp hiter).comp ho using 1
  funext s
  change collect next emit s = out (step^[(bitEncode (store s [])).length + 1] (store s []))
  rw [run _ s [] (by simp [store, length_bitEncode_bits, length_delimit]; omega), List.append_nil]

/-! ### From the unary graph stream to the canonical scheduling encoding -/

-- Read the initial run of ones (`left = true`) or skip it and its terminating zero.
private def unaryPart (left : Bool) : Bits → Bits :=
  scan (fun q b => (q && b, if q then (if left && b then [true] else [])
    else if left then [] else [b])) (fun _ => []) true

private theorem unaryPart_eq (left : Bool) (n : ℕ) (r : Bits) :
    unaryPart left (List.replicate n true ++ false :: r) =
      if left then List.replicate n true else r := by
  unfold unaryPart
  induction n with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, scan, Bool.and_false, ↓reduceIte]
    induction r with
    | nil => cases left <;> rfl
    | cons b r ih => cases left <;> simpa [scan] using ih
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, scan]
    cases left <;> simpa using ih

private theorem polyUnary (left : Bool) : IsPolyTime (unaryPart left) := polyScan _ _ _

private theorem polyLengthEq {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => decide ((a s).length = (b s).length)) := by
  convert IsPolyTime.combine Bool.and ((polyPair hb ha).comp polyLengthLe)
    ((polyPair ha hb).comp polyLengthLe) using 1
  funext s
  simp [le_antisymm_iff]

private theorem polyLabel (d : ℕ) :
    IsPolyTime (fun x : Bits => bitEncode (2 ^ (2 * x.length + d) : ℕ)) := by
  convert polyAppend (polySize (Polynomial.X + Polynomial.X + Polynomial.C d))
    (polyConst [true]) using 1
  funext x
  change Computability.encodeNat _ = _
  rw [Emit3.encodeNat_two_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_X, two_mul]

-- Inner loop: hold the vertex in the first frame, remove two unary numbers per edge,
-- and emit a processor exactly for incident edges.
private def skipEdge (s : Bits) : Bits := unaryPart false (unaryPart false (afterFrame s))

private def nextEdge (s : Bits) : Bits := delimit (firstFrame s) ++ skipEdge s

private def emitEdge (s : Bits) : Bits :=
  let r := afterFrame s
  let v := (firstFrame s).length
  if v = (unaryPart true r).length ∨ v = (unaryPart true (unaryPart false r)).length
  then delimit (bitEncode (2 ^ (2 * (skipEdge s).length) : ℕ)) else []

private theorem polyEdges : IsPolyTime (collect nextEdge emitEdge) := by
  have hr := polyAfterFrame.comp (polyUnary false)
  have hskip : IsPolyTime skipEdge := hr.comp (polyUnary false)
  apply polyCollect (polyPack polyFirstFrame hskip)
  have ha := polyLengthEq polyFirstFrame (polyAfterFrame.comp (polyUnary true))
  have hb := polyLengthEq polyFirstFrame (hr.comp (polyUnary true))
  convert polyIte (IsPolyTime.combine Bool.or ha hb) ((hskip.comp (polyLabel 0)).comp polyDelimit)
    (polyConst []) using 1
  funext s
  simp only [emitEdge, Function.comp_apply, Bool.or_eq_true, decide_eq_true_eq, Nat.add_zero]

private theorem encode_row (es : List (ℕ × ℕ)) (v : ℕ) :
    delimit (bitEncode (2 ^ (2 * v + 1) : ℕ)) ++
      collect nextEdge emitEdge (delimit (List.replicate v true) ++ edgeBits es) =
        bitEncode (row es v) := by
  induction es with
  | nil =>
    rw [collect, ite_eq_right (by
      simp only [nextEdge, firstFrame_delimit, List.length_append]
      change ¬ _ < _ + 0
      omega)]
    rfl
  | cons e es ih =>
    obtain ⟨a, b⟩ := e
    have hstream : edgeBits ((a, b) :: es) = List.replicate a true ++
        false :: (List.replicate b true ++ false :: edgeBits es) := by simp [edgeBits]
    let s := delimit (List.replicate v true) ++ edgeBits ((a, b) :: es)
    have hs : skipEdge s = edgeBits es := by
      simp only [skipEdge, s, afterFrame_delimit, hstream, unaryPart_eq, Bool.false_eq_true,
        ↓reduceIte]
    have hn : nextEdge s = delimit (List.replicate v true) ++ edgeBits es := by
      rw [nextEdge, hs, show firstFrame s = _ from firstFrame_delimit _ _]
    have lt : (nextEdge s).length < s.length := by
      rw [hn]
      simpa only [s, List.length_append, Nat.add_lt_add_iff_left] using edge_lt (a, b) es
    have he : emitEdge s = if v = a ∨ v = b then
        delimit (bitEncode (2 ^ (2 * (edgeBits es).length) : ℕ)) else [] := by
      simp only [emitEdge, hs]
      simp only [s, firstFrame_delimit, afterFrame_delimit, hstream, unaryPart_eq,
        Bool.false_eq_true, ↓reduceIte, List.length_replicate]
    rw [collect, ite_eq_left lt, hn, ← List.append_assoc, ih, he, row]
    split <;> simp [bitEncode_eq_flatMap]

-- Outer loop: keep the edges in the first frame and count down from `n` to zero.
private def nextVertex (s : Bits) : Bits := delimit (firstFrame s) ++ (afterFrame s).tail

private def emitVertex (s : Bits) : Bits :=
  let v := (afterFrame s).tail
  delimit (delimit (bitEncode (2 ^ (2 * v.length + 1) : ℕ)) ++
    collect nextEdge emitEdge (delimit v ++ firstFrame s))

private theorem polyVertices : IsPolyTime (collect nextVertex emitVertex) := by
  have hv := polyAfterFrame.comp polyTail
  exact polyCollect (polyPack polyFirstFrame hv)
    ((polyPack (hv.comp (polyLabel 1)) ((polyPack hv polyFirstFrame).comp polyEdges)).comp
      polyDelimit)

private theorem encode_tasks (n : ℕ) (es : List (ℕ × ℕ)) :
    collect nextVertex emitVertex (delimit (edgeBits es) ++ List.replicate n true) =
      bitEncode ((List.range n).map (row es)) := by
  induction n with
  | zero =>
    rw [collect, ite_eq_right (by
      simp only [nextVertex, firstFrame_delimit, afterFrame_delimit]
      simp)]
    rfl
  | succ n ih =>
    rw [collect, ite_eq_left (by simp [nextVertex])]
    simp only [nextVertex, emitVertex, firstFrame_delimit, afterFrame_delimit, List.tail_replicate,
      Nat.add_sub_cancel, List.length_replicate, ih, encode_row]
    simp [List.range_succ, bitEncode_eq_flatMap]

private def convertGraph (x : Bits) : Bits :=
  delimit (bitEncode (2 ^ (2 * x.length) : ℕ)) ++
    (delimit (collect nextVertex emitVertex (delimit (unaryPart false x) ++ unaryPart true x)) ++
      bitEncode (3 : ℕ))

private theorem polyConvertGraph : IsPolyTime convertGraph :=
  polyPack (polyLabel 0) (polyPack ((polyPack (polyUnary false) (polyUnary true)).comp
    polyVertices) (polyConst _))

private theorem convertGraph_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    convertGraph (encodeE n es) = bitEncode (instanceOf n es) := by
  simp only [convertGraph, encodeE_eq, unaryPart_eq, Bool.false_eq_true, ↓reduceIte, encode_tasks]
  rfl

/-- **SAT reduces to UNIT-TIME DEDICATED-PROCESSOR SCHEDULING with makespan bound (`P|fixⱼ, pⱼ =
1|C_max`).** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Hoogeveen, van de Velde and Veltman (1994), Theorem 2.5. -/
public theorem satDec_polyManyOneRed_unitDedicatedProcessorMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitDedicatedProcessorMakespanDec := by
  refine ⟨convertGraph ∘ reduceCol, isPolyTime_reduceCol.comp polyConvertGraph, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, convertGraph_encodeE,
    Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr, colorable_iff_exists_colProper hb]
  simp only [unitDedicatedProcessorMakespanDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed_instanceOf, feasible_iff hb, true_and]

end MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespan
