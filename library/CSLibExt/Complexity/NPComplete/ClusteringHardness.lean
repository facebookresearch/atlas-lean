/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ClusteringDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to CLUSTERING

Use the loop-free graphs emitted by the SAT to 3-COLOR reduction. Give adjacent vertices
distance two and every other pair distance zero, with bound one. Three extra isolated
vertices let a coloring use all three blocks, regardless of which colors it used originally.

A finite-state scan frames the unary edge pairs. A polynomial-time loop then emits the
canonical matrix encoding one entry at a time, checking each pair against the framed edges.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Clustering

open Cslib.Complexity.Karp BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyLengthLe polyConst polySize)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Word := List Bool

private def entry (es : Edges) (i j : ℕ) : ℕ :=
  if (i, j) ∈ es ∨ (j, i) ∈ es then 2 else 0

private def row (es : Edges) (m i : ℕ) := (List.range m).map (entry es i)

private def target (n : ℕ) (es : Edges) : ClusteringInstance :=
  ((List.range (n + 3)).map (row es (n + 3)), 3, 1)

private theorem target_size (n : ℕ) (es : Edges) : (target n es).1.length = n + 3 := by
  simp [target]

private theorem target_distance {n i j : ℕ} {es : Edges} (hi : i < (target n es).1.length)
    (hj : j < (target n es).1.length) : distance (target n es) i j = entry es i j := by
  rw [target_size] at hj
  unfold distance
  rw [List.getD_eq_getElem _ _ hi]
  simp only [target, List.getElem_map, List.getElem_range, row]
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]

private theorem target_correct {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = clusteringDec (bitEncode (target n es)) := by
  have hw : WellFormed (target n es) := by
    refine ⟨?_, fun i hi j hj => ?_, fun i hi => ?_, Nat.zero_lt_succ 2, Nat.zero_lt_succ 0⟩
    · simp [target, row]
    · rw [target_distance hi hj, target_distance hj hi]
      simp [entry, or_comm]
    · have h : (i, i) ∉ es := fun he => (hb _ he).2.2 rfl
      rw [target_distance hi hi]
      simp [entry, h]
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb]
  simp only [clusteringDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and]
  have lt (i : ℕ) (h : i < n) : i < (target n es).1.length := by rw [target_size]; omega
  constructor
  · rintro ⟨-, f, hf⟩
    have size := target_size n es
    let c (i : Fin (target n es).1.length) : Fin 3 :=
      if i.val < n then f i.val else ⟨i.val - n, by omega⟩
    have old (i : Fin (target n es).1.length) (hi : i.val < n) : c i = f i.val := by
      simp [c, hi]
    refine ⟨c, ?_, fun i j hij => ?_⟩
    · change Function.Surjective c
      intro k
      refine ⟨⟨n + k.val, by omega⟩, ?_⟩
      apply Fin.ext
      simp [c]
    · change c i = c j at hij
      rw [target_distance i.isLt j.isLt]
      change entry es i j ≤ 1
      unfold entry
      split
      · rename_i he
        rcases he with he | he
        · exact (hf _ he (by rwa [← old i (hb _ he).1, ← old j (hb _ he).2.1])).elim
        · exact (hf _ he (by rw [← old j (hb _ he).1, ← old i (hb _ he).2.1, hij])).elim
      · decide
  · rintro ⟨c, -, hc⟩
    refine ⟨fun e he => ⟨(hb e he).1, (hb e he).2.1⟩,
      fun i => if h : i < n then c ⟨i, lt i h⟩ else 0, fun e he h => ?_⟩
    obtain ⟨hu, hv, -⟩ := hb e he
    have hd := hc ⟨e.1, lt _ hu⟩ ⟨e.2, lt _ hv⟩ (by simpa [hu, hv] using! h)
    rw [target_distance (lt _ hu) (lt _ hv)] at hd
    change entry es e.1 e.2 ≤ 1 at hd
    simp [entry, he] at hd

/-! ### Framing the graph and testing for an edge -/

private def unary (n : ℕ) : Word := List.replicate n true

private def pairWord (e : ℕ × ℕ) : Word := delimit (unary e.1) ++ unary e.2

private def edgeWords (es : Edges) : Word := ((es.map pairWord).map delimit).flatten

-- States 0, 1 and 2 read the vertex count, first endpoint and second endpoint respectively.
private def frameStep : Fin 3 → Bool → Fin 3 × Word
  | 0, true => (0, [true, true])
  | 0, false => (1, [false])
  | 1, true => (1, [true, true, true, true])
  | 1, false => (2, [true, false])
  | _, true => (2, [true, true])
  | _, false => (1, [false])

private def frameGraph := scan frameStep (fun _ => [])

private theorem frameGraph_encode (n : ℕ) (es : Edges) :
    frameGraph 0 (encodeE n es) = delimit (unary n) ++ edgeWords es := by
  have second (v : ℕ) (r : Word) : frameGraph 2 (unary v ++ false :: r) =
      delimit (unary v) ++ frameGraph 1 r := by
    induction v with
    | zero => rfl
    | succ v ih => exact congrArg (fun w => true :: true :: w) ih
  have first (u v : ℕ) (r : Word) :
      frameGraph 1 (unary u ++ false :: (unary v ++ false :: r)) =
        delimit (pairWord (u, v)) ++ frameGraph 1 r := by
    induction u with
    | zero => exact congrArg (fun w => true :: false :: w) (second v r)
    | succ u ih => exact congrArg (fun w => true :: true :: true :: true :: w) ih
  have edges : frameGraph 1 (edgeBits es) = edgeWords es := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [show edgeBits (e :: es) = unary e.1 ++ false :: (unary e.2 ++ false :: edgeBits es)
        by simp [unary, edgeBits, List.append_assoc], first, ih]
      rfl
  rw [encodeE_eq]
  induction n with
  | zero => exact congrArg (false :: ·) edges
  | succ n ih => exact congrArg (fun w => true :: true :: w) ih

private def sameLen (a b : Word) := decide (a.length ≤ b.length) && decide (b.length ≤ a.length)

private def matchesEdge (p e : Word) :=
  (sameLen (firstFrame p) (firstFrame e) && sameLen (afterFrame p) (afterFrame e)) ||
  (sameLen (firstFrame p) (afterFrame e) && sameLen (afterFrame p) (firstFrame e))

private def cell (es i j : Word) : Word :=
  if anyF matchesEdge (delimit i ++ j) es then bitEncode (2 : ℕ) else bitEncode (0 : ℕ)

private theorem cell_eq (es : Edges) (i j : ℕ) :
    cell (edgeWords es) (unary i) (unary j) = bitEncode (entry es i j) := by
  have same (x y : ℕ) : sameLen (unary x) (unary y) = true ↔ x = y := by
    simp only [sameLen, unary, List.length_replicate, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have h : anyF matchesEdge (delimit (unary i) ++ unary j) (edgeWords es) = true ↔
      (i, j) ∈ es ∨ (j, i) ∈ es := by
    simp only [anyF, edgeWords, undelimitBlocks_flatten_delimit, List.any_eq_true,
      List.mem_map, matchesEdge, firstFrame_delimit, afterFrame_delimit]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, h⟩
      simp only [pairWord, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
        Bool.and_eq_true, same] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl he
      · exact Or.inr he
    · rintro (h | h)
      · exact ⟨_, ⟨_, h, rfl⟩, by simp [pairWord, same]⟩
      · exact ⟨_, ⟨_, h, rfl⟩, by simp [pairWord, same]⟩
  simp only [cell, entry, h, apply_ite bitEncode]

private theorem polyCell {es i j : Word → Word} (he : IsPolyTime es) (hi : IsPolyTime i)
    (hj : IsPolyTime j) : IsPolyTime (fun s => cell (es s) (i s) (j s)) := by
  have eqLen {a b : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime (fun s => sameLen (a s) (b s)) :=
    combine Bool.and ((polyPair hb ha).comp polyLengthLe) ((polyPair ha hb).comp polyLengthLe)
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hm : IsPolyTime (fun s => matchesEdge (firstFrame s) (afterFrame s)) :=
    combine Bool.or
      (combine Bool.and (eqLen (f.comp f) (a.comp f)) (eqLen (f.comp a) (a.comp a)))
      (combine Bool.and (eqLen (f.comp f) (a.comp a)) (eqLen (f.comp a) (a.comp f)))
  exact polyIte (polyAnyF (P := matchesEdge) hm (polyPack hi hj) he)
    (polyConst _) (polyConst _)

/-! ### Writing the matrix -/

-- The context holds padding, the matrix dimension and the framed edges. The remaining
-- fields are the two unary indices, the current row, and the completed rows, in order.
private def state (ctx i j r out : Word) : Word :=
  delimit ctx ++ (delimit i ++ (delimit j ++ (delimit r ++ out)))

private def step (s : Word) : Word :=
  let ctx := firstFrame s
  let m := firstFrame (afterFrame ctx)
  let es := afterFrame (afterFrame ctx)
  let i := firstFrame (afterFrame s)
  let j := firstFrame (afterFrame (afterFrame s))
  let rest := afterFrame (afterFrame (afterFrame s))
  let r := firstFrame rest
  let out := afterFrame rest
  if decide (m.length ≤ i.length) then s
  else if decide (m.length ≤ j.length) then
    state ctx (true :: i) [] [] (out ++ delimit r)
  else state ctx i (true :: j) (r ++ delimit (cell es i j)) out

private theorem polyStep : IsPolyTime step := by
  have a := polyAfterFrame
  have f := polyFirstFrame
  have m := (f.comp a).comp f
  have es := (f.comp a).comp a
  have i := a.comp f
  have j := (a.comp a).comp f
  have rest := (a.comp a).comp a
  have r := rest.comp f
  have out := rest.comp a
  have ident : IsPolyTime (fun s : Word => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  exact polyIte ((polyPair i m).comp polyLengthLe) ident
    (polyIte ((polyPair j m).comp polyLengthLe)
      (polyPack f (polyPack (polyAppend (polyConst [true]) i)
        (polyPack (polyConst []) (polyPack (polyConst []) (polyAppend out (r.comp polyDelimit))))))
      (polyPack f (polyPack i (polyPack (polyAppend (polyConst [true]) j)
        (polyPack (polyAppend r ((polyCell es i j).comp polyDelimit)) out)))))

-- Even on malformed states each step adds only a constant number of bits. In particular,
-- committing a row just moves its already framed payload to the output.
private theorem step_length (s : Word) : (step s).length ≤ s.length + 16 := by
  have h₀ := length_frames s
  have h₁ := length_frames (afterFrame s)
  have h₂ := length_frames (afterFrame (afterFrame s))
  have h₃ := length_frames (afterFrame (afterFrame (afterFrame s)))
  have bound (es i j : Word) : (cell es i j).length ≤ 2 := by
    unfold cell
    split <;> decide
  dsimp only [step]
  split
  · omega
  split
  · simp only [state, List.length_append, length_delimit, List.length_nil, List.length_cons]
    omega
  · have := bound (afterFrame (afterFrame (firstFrame s))) (firstFrame (afterFrame s))
      (firstFrame (afterFrame (afterFrame s)))
    simp only [state, List.length_append, length_delimit, List.length_cons]
    omega

private def context (pad : Word) (m : ℕ) (es : Edges) :=
  delimit pad ++ (delimit (unary m) ++ edgeWords es)

private theorem encode_extend {α : Type} [BitstringEncoding α] (f : ℕ → α) (k : ℕ) :
    bitEncode ((List.range (k + 1)).map f) =
      bitEncode ((List.range k).map f) ++ delimit (bitEncode (f k)) := by
  rw [List.range_succ, List.map_append, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
    List.flatMap_append, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  simp

private theorem writeRow (pad : Word) (es : Edges) (out : Word) {m i : ℕ} (hi : i < m) :
    step^[m + 1] (state (context pad m es) (unary i) [] [] out) =
      state (context pad m es) (unary (i + 1)) [] []
        (out ++ delimit (bitEncode (row es m i))) := by
  have cols (j : ℕ) (hj : j ≤ m) :
      step^[j] (state (context pad m es) (unary i) [] [] out) =
        state (context pad m es) (unary i) (unary j) (bitEncode (row es j i)) out := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have h : j < m := hj
      simp only [step, state, context, firstFrame_delimit, afterFrame_delimit,
        show ∀ k, (unary k).length = k from fun k => List.length_replicate,
        decide_eq_true_eq, not_le.mpr hi, not_le.mpr h, ite_false, cell_eq, row, encode_extend]
      rfl
  rw [Function.iterate_succ_apply', cols m le_rfl]
  simp only [step, state, context, firstFrame_delimit, afterFrame_delimit,
    show ∀ k, (unary k).length = k from fun k => List.length_replicate,
    decide_eq_true_eq, not_le.mpr hi, le_refl, ite_false, ite_true]
  rfl

private theorem writeMatrix (pad : Word) (es : Edges) (m k : ℕ) (hk : m * (m + 1) ≤ k) :
    step^[k] (state (context pad m es) [] [] [] []) =
      state (context pad m es) (unary m) [] [] (bitEncode ((List.range m).map (row es m))) := by
  have rows (i : ℕ) (hi : i ≤ m) :
      step^[i * (m + 1)] (state (context pad m es) [] [] [] []) =
        state (context pad m es) (unary i) [] [] (bitEncode ((List.range i).map (row es m))) := by
    induction i with
    | zero => rw [Nat.zero_mul]; rfl
    | succ i ih =>
      rw [Nat.succ_mul, Nat.add_comm (i * _), Function.iterate_add_apply, ih (by omega),
        writeRow pad es _ (show i < m from hi), encode_extend]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm, Function.iterate_add_apply, rows m le_rfl]
  apply Function.iterate_fixed
  simp only [step, state, context, firstFrame_delimit, afterFrame_delimit,
    decide_eq_true_eq, le_refl, ite_true]

-- The iteration combinator takes one more step than the encoded input length. Supply
-- m(m+1) padding bits for m rows of m entries and one row commit each.
private def initial (g : Word) : Word :=
  let m := (firstFrame g).length + 3
  state (delimit (List.replicate (m * (m + 1)) false) ++ (List.replicate 6 true ++ g)) [] [] [] []

private def finish (s : Word) : Word :=
  delimit (afterFrame (afterFrame (afterFrame (afterFrame s)))) ++ bitEncode ((3, 1) : ℕ × ℕ)

private def convertGraph : Word → Word :=
  finish ∘ ((fun s : Word => step^[(bitEncode s).length + 1] s) ∘ (initial ∘ frameGraph 0))

private theorem polyInitial : IsPolyTime initial := by
  have hpad : IsPolyTime (fun g => List.replicate
      (((firstFrame g).length + 3) * ((firstFrame g).length + 3 + 1)) false) := by
    convert polyFirstFrame.comp (polySize ((Polynomial.X + Polynomial.C 3) *
      (Polynomial.X + Polynomial.C 3 + 1))) using 2 with g
    simp
  have ident : IsPolyTime (fun s : Word => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  exact polyPack (polyPack hpad (polyAppend (polyConst (List.replicate 6 true)) ident))
    (polyConst (delimit [] ++ (delimit [] ++ (delimit [] ++ []))))

private theorem polyConvert : IsPolyTime convertGraph := by
  have loop := polyStep.iterate 48 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := step_length s
    omega)
  have a := polyAfterFrame
  have done : IsPolyTime finish := polyPack (((a.comp a).comp a).comp a)
    (polyConst (bitEncode ((3, 1) : ℕ × ℕ)))
  have graph : IsPolyTime (frameGraph 0) := polyScan _ _ _
  exact ((graph.comp polyInitial).comp loop).comp done

private theorem convertGraph_encode (n : ℕ) (es : Edges) :
    convertGraph (encodeE n es) = bitEncode (target n es) := by
  let m := n + 3
  let pad := List.replicate (m * (m + 1)) false
  have init : initial (frameGraph 0 (encodeE n es)) = state (context pad m es) [] [] [] [] := by
    rw [frameGraph_encode]
    simp only [initial, firstFrame_delimit, unary, List.length_replicate]
    rfl
  have enough : m * (m + 1) ≤ (bitEncode (state (context pad m es) [] [] [] [])).length + 1 := by
    rw [length_bitEncode_bits]
    simp only [state, context, pad, List.length_append, length_delimit, List.length_replicate]
    omega
  simp only [convertGraph, Function.comp_apply, init, writeMatrix pad es m _ enough]
  simp only [finish, state, afterFrame_delimit]
  rfl

/-- **SAT reduces to CLUSTERING.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [MS9]; Brucker (1978); Gonzalez
(1985). -/
public theorem satDec_polyManyOneRed_clustering :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec clusteringDec := by
  refine ⟨convertGraph ∘ reduceCol, isPolyTime_reduceCol.comp polyConvert, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply]
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [hx, convertGraph_encode]
  exact target_correct hb

end MetaMathlibExt.Complexity.NPComplete.Clustering
