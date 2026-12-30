/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LongestDirectedPathDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to longest directed path

The reduction translates the directed Hamiltonian path instance produced from SAT. It discards
loops and repeated arcs, assigns length one to each arc, and joins the prescribed endpoint to
a fresh sink. The threshold is the number of original vertices, so a feasible path must visit
them all before taking the final arc to the sink.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LongestDirectedPath

open Cslib.Complexity Cslib.Complexity.Karp Cslib.Algorithms.Lean.DirectedAdjacency
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.UnaryNat (component run_framed)
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons)
open Computability Function

private def unitArc (e : ℕ × ℕ) : ℕ × ℕ × ℕ := (e.1, e.2, 1)

private def insertArc (acc : List (ℕ × ℕ)) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  if e.1 = e.2 ∨ e ∈ acc then acc else e :: acc

private theorem mem_insertArc (acc : List (ℕ × ℕ)) (e a : ℕ × ℕ) :
    a ∈ insertArc acc e ↔ a ∈ acc ∨ a = e ∧ e.1 ≠ e.2 := by
  unfold insertArc
  by_cases he : e.1 = e.2
  · simp [he]
  by_cases hm : e ∈ acc
  · simp [he, hm, or_iff_left_of_imp (fun h : a = e => h.symm ▸ hm)]
  · simp [he, hm, or_comm]

private theorem foldArcs_spec (es acc : List (ℕ × ℕ)) (hd : acc.Nodup) :
    (es.foldl insertArc acc).Nodup ∧ ∀ a,
      a ∈ es.foldl insertArc acc ↔ a ∈ acc ∨ a ∈ es ∧ a.1 ≠ a.2 := by
  induction es generalizing acc with
  | nil => simpa using hd
  | cons e es ih =>
    have hd' : (insertArc acc e).Nodup := by
      unfold insertArc
      split
      · exact hd
      · rename_i h
        exact List.nodup_cons.mpr ⟨fun hm => h (Or.inr hm), hd⟩
    obtain ⟨hn, hm⟩ := ih _ hd'
    refine ⟨hn, fun a => ?_⟩
    rw [List.foldl_cons, hm, mem_insertArc]
    by_cases ha : a = e
    · subst a
      simp only [List.mem_cons, eq_self, true_or, true_and]
      tauto
    · simp [ha]

private def instanceOf (s t n : ℕ) (es : List (ℕ × ℕ)) : LongestDirectedPathInstance :=
  (n + 1, (es.foldl insertArc [(t, n)]).map unitArc, n, s, n)

private theorem mem_arcs (s t n : ℕ) (es : List (ℕ × ℕ)) (a : ℕ × ℕ) :
    a ∈ (instanceOf s t n es).2.1.map (fun w => (w.1, w.2.1)) ↔
      a = (t, n) ∨ a ∈ es ∧ a.1 ≠ a.2 := by
  change a ∈ ((es.foldl insertArc [(t, n)]).map unitArc).map (fun w => (w.1, w.2.1)) ↔ _
  rw [List.map_map]
  change a ∈ (es.foldl insertArc [(t, n)]).map id ↔ _
  rw [List.map_id]
  simpa using (foldArcs_spec es [(t, n)] (by simp)).2 a

private theorem instanceOf_wellFormed {s t n : ℕ} {es : List (ℕ × ℕ)}
    (hs : s < n) (ht : t < n) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    WellFormed (instanceOf s t n es) := by
  refine ⟨?_, ?_, Nat.zero_lt_of_lt hs, Nat.lt_succ_of_lt hs, Nat.lt_succ_self n⟩
  · change (((es.foldl insertArc [(t, n)]).map unitArc).map (fun w => (w.1, w.2.1))).Nodup
    rw [List.map_map]
    change ((es.foldl insertArc [(t, n)]).map id).Nodup
    simpa only [List.map_id] using (foldArcs_spec es [(t, n)] (by simp)).1
  · intro w hw
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
    rcases (foldArcs_spec es [(t, n)] (by simp)).2 e |>.mp he with he | ⟨he, hne⟩
    · simp only [List.mem_singleton] at he
      subst e
      exact ⟨Nat.lt_succ_of_lt ht, Nat.lt_succ_self n, Nat.ne_of_lt ht, Nat.zero_lt_one⟩
    · exact ⟨Nat.lt_succ_of_lt (hb e he).1, Nat.lt_succ_of_lt (hb e he).2, hne, Nat.zero_lt_one⟩

/-! ### Encoding the new instance -/

private theorem poly_binaryLength {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun w => bitEncode (f w).length) := by
  have emit : IsPolyTime (fun w : List Bool => delimit (bitEncode w.length) ++ []) := by
    apply Host.isPolyTime_reduction (c := component true) (cX := .A) (cO := .O)
      (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
      _ (Polynomial.C 708 * Polynomial.X + Polynomial.C 304) rfl
    intro w
    obtain ⟨st, run, out, _⟩ := run_framed w.length [] false
      (update (fun _ => []) .A (w.map fun _ => EmitSS.U))
      (by simp [MetaMathlibExt.TM2Program.cnt]) rfl rfl rfl
    exact ⟨false, st, by simpa using run, by simpa using out⟩
  simpa only [comp_def, firstFrame_delimit] using (hf.comp emit).comp polyFirstFrame

-- In the Hamiltonian path encoding, false ends a field and each true adds a unary digit.
private def frameUnary (bits : List Bool) : List Bool :=
  bits.flatMap fun b => if b then [true, true] else [false]

private theorem poly_frameUnary : IsPolyTime frameUnary := by
  let step (_ : Unit) (b : Bool) : Unit × List Bool := ((), if b then [true, true] else [false])
  have eqScan (w : List Bool) : scan step (fun _ => []) () w = frameUnary w := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      exact congrArg ((if b then [true, true] else [false]) ++ ·) ih
  rw [← funext eqScan]
  exact polyScan _ _ _

private theorem frameUnary_field (n : ℕ) (r : List Bool) :
    frameUnary (List.replicate n true ++ false :: r) =
      delimit (List.replicate n true) ++ frameUnary r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    exact congrArg (true :: true :: ·) ih

private def frameEdges : List (ℕ × ℕ) → List Bool
  | [] => []
  | (u, v) :: es =>
    delimit (List.replicate u true) ++ delimit (List.replicate v true) ++ frameEdges es

private theorem frameUnary_edges (es : List (ℕ × ℕ)) :
    frameUnary (edgeBits es) = frameEdges es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    rw [HamVerify.edgeBits_cons]
    simp only [List.append_assoc, frameUnary_field, ih, frameEdges]

private def endpoint (w : List Bool) : ℕ := (firstFrame w).length

private def codeArc (u v : List Bool) : List Bool :=
  delimit (u ++ (delimit v ++ bitEncode (1 : ℕ)))

private theorem codeArc_eq (u v : ℕ) :
    codeArc (delimit (bitEncode u)) (bitEncode v) = delimit (bitEncode (unitArc (u, v))) := rfl

-- Compare the two endpoints of a canonical arc with the candidate endpoints.
private def sameArc (c w : List Bool) : Bool :=
  decide (decodeNat (firstFrame c) = decodeNat (firstFrame w)) &&
    decide (decodeNat (afterFrame c) = decodeNat (firstFrame (afterFrame w)))

private theorem sameArc_poly : IsPolyTime (fun w => sameArc (firstFrame w) (afterFrame w)) :=
  IsPolyTime.combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame)
      (polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame)))

private theorem any_sameArc (e : ℕ × ℕ) (acc : List (ℕ × ℕ)) :
    anyF sameArc (bitEncode e) (bitEncode (acc.map unitArc)) = decide (e ∈ acc) := by
  change (match undelimitBlocks ((((acc.map unitArc).map bitEncode).map delimit).flatten) with
    | some bs => bs.any (sameArc (bitEncode e))
    | none => false) = _
  rw [undelimitBlocks_flatten_delimit]
  induction acc with
  | nil => rfl
  | cons a acc ih =>
    obtain ⟨u, v⟩ := e
    obtain ⟨i, j⟩ := a
    have hpair : bitEncode ((u, v) : ℕ × ℕ) = delimit (bitEncode u) ++ bitEncode v := rfl
    have harc : bitEncode (unitArc (i, j)) =
        delimit (bitEncode i) ++ (delimit (bitEncode j) ++ bitEncode (1 : ℕ)) := rfl
    simp only [List.map_cons, List.any_cons, List.mem_cons, Bool.decide_or, ← ih,
      hpair, harc, sameArc, firstFrame_delimit, afterFrame_delimit,
      BinaryNatEncoding.bitEncode_nat, decode_encodeNat, Prod.mk.injEq, Bool.decide_and]

-- On an exhausted input both endpoint fields are empty. The loop test then keeps the
-- accumulator fixed, so the same step can run for any sufficient number of iterations.
private def advance (w : List Bool) : List Bool :=
  let pending := firstFrame w
  let u := bitEncode (endpoint pending)
  let v := bitEncode (endpoint (afterFrame pending))
  let acc := afterFrame w
  let skip := decide (decodeNat u = decodeNat v) || anyF sameArc (delimit u ++ v) acc
  delimit (afterFrame (afterFrame pending)) ++ (if skip then acc else codeArc (delimit u) v ++ acc)

private theorem advance_poly : IsPolyTime advance := by
  have next := polyFirstFrame.comp polyAfterFrame
  have u := poly_binaryLength (polyFirstFrame.comp polyFirstFrame)
  have v := poly_binaryLength (next.comp polyFirstFrame)
  have skip := IsPolyTime.combine Bool.or (polyNatEq u v)
    (polyAnyF sameArc_poly (polyPack u v) polyAfterFrame)
  have consArc := polyPack (polyPack u (polyPack v (polyConst (bitEncode (1 : ℕ))))) polyAfterFrame
  exact polyPack (next.comp polyAfterFrame) (polyIte skip polyAfterFrame consArc)

private theorem advance_size (w : List Bool) : (advance w).length ≤ w.length + 13 := by
  have h := length_frames w
  have h₁ := length_frames (firstFrame w)
  have h₂ := length_frames (afterFrame (firstFrame w))
  have hu : (endpoint (firstFrame w)).size ≤ endpoint (firstFrame w) :=
    Nat.size_le.mpr Nat.lt_two_pow_self
  have hv : (endpoint (afterFrame (firstFrame w))).size ≤ endpoint (afterFrame (firstFrame w)) :=
    Nat.size_le.mpr Nat.lt_two_pow_self
  unfold advance
  dsimp only
  split
  · simp only [List.length_append, length_delimit]
    omega
  · simp only [codeArc, List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    dsimp only [endpoint] at hu hv ⊢
    have hOne : Nat.size 1 = 1 := by decide
    omega

private theorem advance_edges (e : ℕ × ℕ) (es acc : List (ℕ × ℕ)) :
    advance (delimit (frameEdges (e :: es)) ++ bitEncode (acc.map unitArc)) =
      delimit (frameEdges es) ++ bitEncode ((insertArc acc e).map unitArc) := by
  obtain ⟨u, v⟩ := e
  have hp : delimit (bitEncode u) ++ bitEncode v = bitEncode ((u, v) : ℕ × ℕ) := rfl
  have hdecode (a : ℕ) : decodeNat (bitEncode a) = a := decode_encodeNat a
  simp only [advance, frameEdges, List.append_assoc, endpoint, firstFrame_delimit,
    afterFrame_delimit, List.length_replicate, hdecode]
  rw [hp, any_sameArc, codeArc_eq]
  by_cases he : u = v ∨ (u, v) ∈ acc
  · simp [insertArc, he]
  · simp [insertArc, he, bitEncode_cons]

private theorem advance_run (es acc : List (ℕ × ℕ)) (k : ℕ) (hk : es.length ≤ k) :
    advance^[k] (delimit (frameEdges es) ++ bitEncode (acc.map unitArc)) =
      delimit [] ++ bitEncode ((es.foldl insertArc acc).map unitArc) := by
  induction es generalizing k acc with
  | nil =>
    apply Function.iterate_fixed
    simp [advance, frameEdges]
  | cons e es ih =>
    obtain _ | k := k
    · simp at hk
    rw [Function.iterate_succ_apply, advance_edges, List.foldl_cons]
    exact ih _ _ (by simpa using hk)

private def edgeList (x startArc : List Bool) : List Bool :=
  let w := delimit x ++ startArc
  afterFrame (advance^[(bitEncode w).length + 1] w)

private theorem edgeList_eq (es : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    edgeList (frameEdges es) (bitEncode [unitArc e]) =
      bitEncode ((es.foldl insertArc [e]).map unitArc) := by
  have h : es.length ≤ (frameEdges es).length := by
    induction es with
    | nil => simp [frameEdges]
    | cons a es ih =>
      obtain ⟨u, v⟩ := a
      simp only [frameEdges, List.length_cons, List.length_append, length_delimit]
      omega
  change afterFrame (advance^[(bitEncode (delimit (frameEdges es) ++
    bitEncode ([e].map unitArc))).length + 1]
    (delimit (frameEdges es) ++ bitEncode ([e].map unitArc))) = _
  rw [advance_run es [e], afterFrame_delimit]
  rw [length_bitEncode_bits, List.length_append, length_delimit]
  omega

private theorem poly_edgeList {arcs seed : List Bool → List Bool}
    (ha : IsPolyTime arcs) (hs : IsPolyTime seed) :
    IsPolyTime (fun w => edgeList (arcs w) (seed w)) := by
  apply ((polyPack ha hs).comp (advance_poly.iterate 39 ?_)).comp polyAfterFrame
  intro w
  simp only [length_bitEncode_bits]
  have := advance_size w
  omega

-- The three unary header payloads supply the old endpoints and vertex count. The seed
-- inserts the arc to the fresh sink before the old arcs are scanned.
private def pathCode (s t n es : List Bool) : List Bool :=
  let count := bitEncode n.length
  let seed := codeArc (delimit (bitEncode t.length)) count
  delimit (bitEncode (true :: n).length) ++ (delimit (edgeList es seed) ++
    (delimit count ++ (delimit (bitEncode s.length) ++ count)))

private theorem poly_pathCode {s t n es : List Bool → List Bool}
    (hs : IsPolyTime s) (ht : IsPolyTime t) (hn : IsPolyTime n) (he : IsPolyTime es) :
    IsPolyTime (fun w => pathCode (s w) (t w) (n w) (es w)) := by
  have count := poly_binaryLength hn
  have sink := polyPack count (polyConst (bitEncode (1 : ℕ)))
  have seed := (polyPack (poly_binaryLength ht) sink).comp polyDelimit
  exact polyPack (poly_binaryLength (polyAppend (polyConst [true]) hn))
    (polyPack (poly_edgeList he seed) (polyPack count (polyPack (poly_binaryLength hs) count)))

private def convert (x : List Bool) : List Bool :=
  let fields := frameUnary x
  let fromTarget := afterFrame fields
  let fromCount := afterFrame fromTarget
  pathCode (firstFrame fields) (firstFrame fromTarget) (firstFrame fromCount) (afterFrame fromCount)

private theorem convert_poly : IsPolyTime convert := by
  have target := poly_frameUnary.comp polyAfterFrame
  have count := target.comp polyAfterFrame
  exact poly_pathCode (poly_frameUnary.comp polyFirstFrame) (target.comp polyFirstFrame)
    (count.comp polyFirstFrame) (count.comp polyAfterFrame)

private theorem convert_encode (s t n : ℕ) (es : List (ℕ × ℕ)) :
    convert (Path.encodeP s t n es) = bitEncode (instanceOf s t n es) := by
  rw [Path.encodeP, Karp.encodeE_eq]
  simp only [convert, frameUnary_field, frameUnary_edges, afterFrame_delimit, firstFrame_delimit,
    pathCode, List.length_cons, List.length_replicate, codeArc_eq]
  have h : delimit (bitEncode (unitArc (t, n))) = bitEncode [unitArc (t, n)] := by
    change _ = _ ++ []
    rw [List.append_nil]
  rw [h, edgeList_eq]
  rfl

/-! ### Paths in the new graph -/

private theorem edge_instanceOf {s t n : ℕ} {es : List (ℕ × ℕ)}
    {u v : Fin (instanceOf s t n es).1} :
    (Graph (instanceOf s t n es)).Edge u v ↔
      (u.val, v.val) = (t, n) ∨ (u.val, v.val) ∈ es ∧ u.val ≠ v.val := by
  simp only [Edge, Graph, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  exact mem_arcs s t n es (u.val, v.val)

private theorem arcLength_instanceOf {s t n : ℕ} {es : List (ℕ × ℕ)}
    {u v : Fin (instanceOf s t n es).1}
    (h : (Graph (instanceOf s t n es)).Edge u v) :
    arcLength (instanceOf s t n es) u v = 1 := by
  let arcs := (instanceOf s t n es).2.1
  have hm : (u.val, v.val) ∈ arcs.map (fun a => (a.1, a.2.1)) := by
    simpa only [Edge, Graph, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      using h
  change ((arcs.find? fun a => decide (a.1 = u.val ∧ a.2.1 = v.val)).map
    (fun a => a.2.2)).getD 0 = 1
  cases hf : arcs.find? (fun a => decide (a.1 = u.val ∧ a.2.1 = v.val)) with
  | none =>
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
    have hmatch := Prod.mk.inj he
    have hn := List.find?_eq_none.mp hf a ha
    simp [hmatch.1, hmatch.2] at hn
  | some a =>
    have ha : a ∈ (es.foldl insertArc [(t, n)]).map unitArc := List.mem_of_find?_eq_some hf
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
    rfl

private theorem weight_eq_length {s t n : ℕ} {es : List (ℕ × ℕ)}
    {p : List (Fin (instanceOf s t n es).1)}
    (h : p.IsChain (Graph (instanceOf s t n es)).Edge) :
    pathWeight (arcLength (instanceOf s t n es)) p = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons u p ih =>
    cases p with
    | nil => rfl
    | cons v p =>
      obtain ⟨huv, htail⟩ := List.isChain_cons_cons.mp h
      rw [pathWeight, arcLength_instanceOf huv, ih htail]
      simp only [List.length_cons]
      omega

private theorem ham_feasible {s t n : ℕ} {es : List (ℕ × ℕ)} (hs : s < n) (ht : t < n) :
    (∃ p, IsHamPath n es s t p) → LongestDirectedPathFeasible (instanceOf s t n es) := by
  rintro ⟨p, hd, hl, hb, hh, ht', hc⟩
  let i := instanceOf s t n es
  let a : Fin i.1 := ⟨s, Nat.lt_succ_of_lt hs⟩
  let b : Fin i.1 := ⟨t, Nat.lt_succ_of_lt ht⟩
  let z : Fin i.1 := ⟨n, Nat.lt_succ_self n⟩
  have hb' (x : ℕ) (hx : x ∈ p) : x < i.1 := Nat.lt_succ_of_lt (hb x hx)
  let q : List (Fin i.1) := (p.attachWith (· < i.1) hb').map (fun x => ⟨x.1, x.2⟩)
  have hq : q.map Fin.val = p := by
    simp only [q, List.map_map, Function.comp_def]
    exact (List.attachWith_map_val (f := id) hb').trans (List.map_id _)
  have hqq : q.Nodup := List.Nodup.of_map Fin.val (by rwa [hq])
  have hhc : q.IsChain (Graph i).Edge := by
    rw [List.isChain_iff_getElem]
    rw [List.isChain_iff_getElem] at hc
    intro j hj
    have hpj : j + 1 < p.length := by simpa [← hq] using hj
    have he := hc j hpj
    have hne : p[j] ≠ p[j + 1] := fun h => by
      have := hd.getElem_inj_iff.mp h
      omega
    apply edge_instanceOf.mpr
    apply Or.inr
    simpa only [← hq, List.getElem_map] using And.intro he.1 hne
  have hqa : q.head? = some a := by
    have he := congrArg List.head? hq
    rw [List.head?_map, hh] at he
    cases h : q.head? with
    | none => simp [h] at he
    | some u => simpa [h] using Fin.ext (Option.some.inj (by simpa [h] using he))
  have hqb : q.getLast? = some b := by
    have he := congrArg List.getLast? hq
    rw [List.getLast?_map, ht'] at he
    cases h : q.getLast? with
    | none => simp [h] at he
    | some u => simpa [h] using Fin.ext (Option.some.inj (by simpa [h] using he))
  have hne : q ≠ [] := by
    rintro he
    simp [he] at hqa
  have hchain : q.IsChainFromTo (Graph i).Edge a b := by
    refine ⟨hhc, hne, ?_, ?_⟩
    · simpa [List.head?_eq_some_head hne] using hqa
    · simpa [List.getLast?_eq_some_getLast hne] using hqb
  have hlast : (Graph i).Edge b z := edge_instanceOf.mpr (Or.inl rfl)
  have hnew := hchain.snoc hlast
  refine ⟨a, z, rfl, rfl, q ++ [z], hnew, ?_, ?_⟩
  · apply List.nodup_append.mpr
    refine ⟨hqq, by simp, ?_⟩
    intro v hv w hw he
    simp only [List.mem_singleton] at hw
    subst w
    subst v
    have hm : n ∈ p := by
      rw [← hq]
      exact List.mem_map.mpr ⟨z, hv, rfl⟩
    exact (Nat.lt_irrefl n) (hb n hm)
  · rw [weight_eq_length hnew.isChain]
    have hlen := congrArg List.length hq
    simp only [List.length_map] at hlen
    change n ≤ (q ++ [z]).length - 1
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel, hlen, hl,
      le_refl]

private theorem feasible_ham {s t n : ℕ} {es : List (ℕ × ℕ)} (hs : s < n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    LongestDirectedPathFeasible (instanceOf s t n es) → ∃ p, IsHamPath n es s t p := by
  rintro ⟨a, z, ha, hz, p, hc, hd, hw⟩
  change a.val = s at ha
  change z.val = n at hz
  change n ≤ _ at hw
  rw [weight_eq_length hc.isChain] at hw
  have hcard : p.length ≤ n + 1 := by
    change p.length ≤ (instanceOf s t n es).1
    have h := (hd.subperm (l₂ := List.finRange (instanceOf s t n es).1)
      (fun v _ => List.mem_finRange v)).length_le
    rwa [List.length_finRange] at h
  have hsplit : p.dropLast ++ [z] = p := by
    rw [← hc.getLast_eq, List.dropLast_append_getLast]
  let q := p.dropLast
  change q ++ [z] = p at hsplit
  have hlen : q.length = n := by
    have h := congrArg List.length hsplit
    simp only [List.length_append, List.length_singleton] at h
    omega
  have hne : q ≠ [] := by
    intro h
    simp only [h, List.length_nil] at hlen
    omega
  have hchain := hc.isChain
  rw [← hsplit] at hchain hd
  obtain ⟨hnd, _, hnz⟩ := List.nodup_append.mp hd
  have hbound (v : Fin (instanceOf s t n es).1) (hv : v ∈ q) : v.val < n := by
    have hl : v.val < n + 1 := v.isLt
    have hne' : v.val ≠ n := fun h => hnz v hv z (by simp) (Fin.ext (h.trans hz.symm))
    omega
  have hlast := hchain.rel_getLast_head_of_append hne (by simp)
  change (Graph (instanceOf s t n es)).Edge (q.getLast hne) z at hlast
  have ht' : (q.getLast hne).val = t := by
    rcases edge_instanceOf.mp hlast with h | ⟨hm, _⟩
    · exact congrArg Prod.fst h
    · have hzn : z.val < n := (hb _ hm).2
      exact (Nat.ne_of_lt hzn hz).elim
  refine ⟨q.map Fin.val, hnd.map Fin.val_injective, by simpa, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact hbound u hu
  · have hh : p.head? = some a := by rw [List.head?_eq_some_head hc.ne_nil, hc.head_eq]
    have hq : q.head? = some a := by
      rw [← hsplit] at hh
      cases he : q with
      | nil => exact (hne he).elim
      | cons v vs => simpa only [he, List.cons_append, List.head?_cons] using hh
    simp only [List.head?_map, hq, Option.map_some, ha]
  · simp [List.getLast?_eq_some_getLast hne, ht']
  · rw [List.isChain_map, List.isChain_iff_getElem]
    have hi := List.isChain_iff_getElem.mp hchain.left_of_append
    intro j hj
    have hj' := hbound q[j + 1] (List.getElem_mem (l := q) hj)
    rcases edge_instanceOf.mp (hi j hj) with h | ⟨hm, _⟩
    · exact False.elim ((Nat.ne_of_lt hj') (congrArg Prod.snd h))
    · exact ⟨hm, (hb _ hm).1, (hb _ hm).2⟩

private theorem reduceHam_range (x : List Bool) :
    ∃ s t n es, reduceHam x = Path.encodeP s t n es ∧ s < n ∧ t < n ∧
      ∀ e ∈ es, e.1 < n ∧ e.2 < n := by
  unfold reduceHam
  split
  · rename_i φ _
    exact ⟨_, _, _, _, rfl, Nat.lt_succ_of_le (hpT_mono (Nat.zero_le _)), Nat.lt_succ_self _,
      fun e he => let h := EmitHam.hamEdges_bound φ e he
                  ⟨Nat.lt_succ_of_le h.1, Nat.lt_succ_of_le h.2⟩⟩
  · exact ⟨0, 0, 2, [], rfl, by decide, by decide, by simp⟩

/-- **SAT reduces to LONGEST DIRECTED PATH.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND29], comment; Karp (1972),
DIRECTED HAMILTONIAN CIRCUIT. -/
public theorem satDec_polyManyOneRed_longestDirectedPath :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec longestDirectedPathDec := by
  refine ⟨convert ∘ reduceHam, isPolyTime_reduceHam.comp convert_poly, fun x => ?_⟩
  obtain ⟨s, t, n, es, hx, hs, ht, hb⟩ := reduceHam_range x
  rw [satDec_eq_hamPathDec_reduceHam, Function.comp_apply, hx, convert_encode, Bool.eq_iff_iff,
    hamPathDec_encodeP, longestDirectedPathDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, instanceOf_wellFormed hs ht hb, true_and]
  exact ⟨ham_feasible hs ht, feasible_ham hs hb⟩

end MetaMathlibExt.Complexity.NPComplete.LongestDirectedPath
