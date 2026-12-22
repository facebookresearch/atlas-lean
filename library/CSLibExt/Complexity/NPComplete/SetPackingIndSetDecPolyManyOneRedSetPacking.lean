/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SetPackingDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# A polynomial-time reduction from INDEPENDENT SET to SET PACKING

Each vertex gives one set containing a private label and the labels of its incident edges.
Packing these sets is equivalent to choosing independent vertices. The reduction checks the
unary graph headers and the number of pair bits, and sends malformed strings to a fixed
rejected output.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SetPacking

open Cslib.Complexity Cslib.Complexity.Karp
open BitstringEncoding ComplexityTheory Function
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize polyLengthLe)
open Computability (encodeNat decodeNat)

private def incident (n : ℕ) (bits : Bits) (v t : ℕ) : Bool :=
  let e := (pairs n).getD t (0, 0)
  bits.getD t false && (v == e.1 || v == e.2)

private def vertexSet (n : ℕ) (bits : Bits) (v : ℕ) : List ℕ :=
  v :: (((List.range bits.length).filter (incident n bits v)).map (n + ·))

private def packing (k n : ℕ) (bits : Bits) : SetPackingInstance :=
  (n + bits.length, (List.range n).map (vertexSet n bits), k)

private theorem vertexSet_injective (n : ℕ) (bits : Bits) :
    Injective (vertexSet n bits) :=
  fun _ _ h => List.cons.inj h |>.1

private theorem mem_vertexSet {n : ℕ} {bits : Bits} {v a : ℕ} :
    a ∈ vertexSet n bits v ↔ a = v ∨
      ∃ t < bits.length, incident n bits v t = true ∧ a = n + t := by
  simp only [vertexSet, List.mem_cons, List.mem_map, List.mem_filter, List.mem_range]
  aesop

private theorem packing_wellFormed (k n : ℕ) (bits : Bits) :
    WellFormed (packing k n bits) := by
  intro s hs
  change s ∈ (List.range n).map (vertexSet n bits) at hs
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs
  have hvn := List.mem_range.mp hv
  constructor
  · apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨t, _, he⟩ := List.mem_map.mp h
      omega
    · exact (List.nodup_range.filter _).map (fun _ _ h => Nat.add_left_cancel h)
  · intro a ha
    rcases mem_vertexSet.mp ha with rfl | ⟨t, ht, _, rfl⟩ <;> change _ < n + bits.length <;> omega

private theorem incident_at {n : ℕ} {bits : Bits} (hlen : bits.length = (pairs n).length)
    {t v : ℕ} (ht : t < bits.length) :
    incident n bits v t = true ↔
      bits[t] = true ∧
        (v = ((pairs n)[t]'(hlen ▸ ht)).1 ∨ v = ((pairs n)[t]'(hlen ▸ ht)).2) := by
  simp [incident, ht, hlen ▸ ht]

private theorem overlap_iff_adj {n : ℕ} {bits : Bits} (hlen : bits.length = (pairs n).length)
    {u v : Fin n} (hne : u ≠ v) :
    (∃ a, a ∈ vertexSet n bits u ∧ a ∈ vertexSet n bits v) ↔ (toGraph n bits).Adj u v := by
  have hval : u.val ≠ v.val := fun h => hne (Fin.ext h)
  constructor
  · rintro ⟨a, hu, hv⟩
    rcases mem_vertexSet.mp hu with he | ⟨t, ht, hit, he⟩ <;>
      rcases mem_vertexSet.mp hv with hf | ⟨s, hs, his, hf⟩
    · exact (hval (he.symm.trans hf)).elim
    · have := u.isLt
      omega
    · have := v.isLt
      omega
    · have hts : s = t := by omega
      subst s
      have hp : t < (pairs n).length := hlen ▸ ht
      let e := (pairs n)[t]'hp
      have he' : e.1 < e.2 ∧ e.2 < n := mem_pairs.mp (by
        simpa only [Prod.mk.eta] using (List.getElem_mem (l := pairs n) (n := t) hp))
      obtain ⟨hb, hu⟩ := (incident_at hlen ht).mp hit
      have hv := ((incident_at hlen ht).mp his).2
      change _ ∧ _ at ⊢
      refine ⟨hne, ?_⟩
      have hidx : (pairs n).idxOf e = t := (pairs_nodup n).idxOf_getElem t hp
      have hread : adjBits n bits e.1 e.2 = true := by
        rw [adjBits_eq_getElem hlen he'.1 he'.2]
        simpa only [Prod.mk.eta, hidx] using hb
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact (hval (hu.trans hv.symm)).elim
      · simpa only [hu, hv] using hread
      · rw [adjBits_comm]
        simpa only [hu, hv] using hread
      · exact (hval (hu.trans hv.symm)).elim
  · intro hadj
    let i := min u.val v.val
    let j := max u.val v.val
    have hij : i < j := by dsimp [i, j]; omega
    have hj : j < n := max_lt_iff.mpr ⟨u.isLt, v.isLt⟩
    let t := (pairs n).idxOf (i, j)
    have ht : t < bits.length := hlen.symm ▸ List.idxOf_lt_length_of_mem (mem_pairs.mpr ⟨hij, hj⟩)
    have he : (pairs n)[t]'(hlen ▸ ht) = (i, j) := List.getElem_idxOf (hlen ▸ ht)
    have hb : bits[t] = true := by
      have h := hadj.2
      change adjBits n bits u.val v.val = true at h
      rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
      · rw [adjBits_eq_getElem hlen hlt v.isLt] at h
        simpa only [t, i, j, min_eq_left hlt.le, max_eq_right hlt.le] using h
      · rw [adjBits_comm, adjBits_eq_getElem hlen hgt u.isLt] at h
        simpa only [t, i, j, min_eq_right hgt.le, max_eq_left hgt.le] using h
    refine ⟨n + t, mem_vertexSet.mpr (Or.inr ⟨t, ht, ?_, rfl⟩),
      mem_vertexSet.mpr (Or.inr ⟨t, ht, ?_, rfl⟩)⟩
    · exact (incident_at hlen ht).mpr ⟨hb, by rw [he]; dsimp [i, j]; omega⟩
    · exact (incident_at hlen ht).mpr ⟨hb, by rw [he]; dsimp [i, j]; omega⟩

open scoped Classical in
private theorem packing_feasible {k n : ℕ} {bits : Bits}
    (hlen : bits.length = (pairs n).length) :
    SetPackingFeasible (packing k n bits) ↔ ∃ s, (toGraph n bits).IsNIndepSet k s := by
  let f : Fin n → List ℕ := fun v => vertexSet n bits v
  have hf : Injective f := fun _ _ h => Fin.ext (vertexSet_injective n bits h)
  have hlist : (List.finRange n).map f = (packing k n bits).2.1 := by
    have hr : (List.finRange n).map Fin.val = List.range n :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    simp only [packing, f, ← hr, List.map_map, comp_def]
  constructor
  · rintro ⟨sub, hsub, -, hk, hdisjoint⟩
    rw [← hlist] at hsub
    obtain ⟨vs, hvs, rfl⟩ := List.sublist_map_iff.mp hsub
    have hnodup := (List.nodup_finRange n).sublist hvs
    have hcard : k ≤ vs.toFinset.card := by
      rwa [List.toFinset_card_of_nodup hnodup, ← List.length_map f]
    obtain ⟨s, hs, hsk⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨s, ?_, hsk⟩
    intro u hu v hv hne hadj
    obtain ⟨a, ha, ha'⟩ := (overlap_iff_adj hlen hne).mpr hadj
    exact hdisjoint (f u) (List.mem_map_of_mem (List.mem_toFinset.mp (hs hu)))
      (f v) (List.mem_map_of_mem (List.mem_toFinset.mp (hs hv))) (fun h => hne (hf h)) a ha ha'
  · rintro ⟨s, hind, hcard⟩
    let vs := (List.finRange n).filter fun v => decide (v ∈ s)
    have hsub : vs.Sublist (List.finRange n) := List.filter_sublist
    have hm (v : Fin n) : v ∈ vs ↔ v ∈ s := by simp [vs]
    have hs : vs.toFinset = s := by ext v; simp [hm]
    have hnodup := (List.nodup_finRange n).sublist hsub
    refine ⟨vs.map f, hlist ▸ hsub.map f, hnodup.map hf, ?_, ?_⟩
    · change k ≤ (vs.map f).length
      rw [List.length_map, ← List.toFinset_card_of_nodup hnodup, hs, hcard]
    · intro a ha b hb hab x hx hx'
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
      have hne : u ≠ v := fun h => hab (congrArg f h)
      exact hind ((hm u).mp hu) ((hm v).mp hv) hne
        ((overlap_iff_adj hlen hne).mp ⟨x, hx, hx'⟩)

/-! ### Enumerating a unary range -/

private theorem polyRewrite {α : Type} [BitstringEncoding α] {f g : Bits → α}
    (hf : IsPolyTime f) (h : ∀ s, f s = g s) : IsPolyTime g := by
  rwa [← funext h]

private theorem polyId : IsPolyTime (id : Bits → Bits) :=
  MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyDecode
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private def indices (descending : Bool) (n : ℕ) : List ℕ :=
  if descending then (List.range n).reverse else List.range n

private def joinOutput (descending : Bool) (item acc : Bits) : Bits :=
  if descending then acc ++ item else item ++ acc

-- A clock tick releases enough padding for the next item, even when item sizes vary.
private def loopState (q : Polynomial ℕ) (ctx clock acc : Bits) : Bits :=
  let m := (delimit clock ++ ctx).length
  delimit ctx ++ delimit clock ++ delimit acc ++ List.replicate (2 * (m * q.eval m)) false

private def clockField (s : Bits) : Bits := firstFrame (afterFrame s)

private def outputField (s : Bits) : Bits := firstFrame (afterFrame (afterFrame s))

private def advanceState (descending : Bool) (q : Polynomial ℕ) (body : Bits → ℕ → Bits)
    (s : Bits) : Bits :=
  let ctx := firstFrame s
  let clock := (clockField s).tail
  loopState q ctx clock (joinOutput descending (body ctx clock.length) (outputField s))

private def loopStep (descending : Bool) (q : Polynomial ℕ) (body : Bits → ℕ → Bits)
    (s : Bits) : Bits :=
  let next := advanceState descending q body s
  if (clockField s).isEmpty then s else
    if decide (next.length ≤ s.length) then next else s

private theorem polyLoopState (q : Polynomial ℕ) {ctx clock acc : Bits → Bits}
    (hc : IsPolyTime ctx) (ht : IsPolyTime clock) (ha : IsPolyTime acc) :
    IsPolyTime (fun x => loopState q (ctx x) (clock x) (acc x)) := by
  have hp := (polyPack ht hc).comp (polySize (Polynomial.C 2 * (Polynomial.X * q)))
  simpa only [loopState, List.append_assoc, comp_def, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C]
    using polyPack hc (polyPack ht (polyPack ha hp))

private theorem polyLoopStep (descending : Bool) (q : Polynomial ℕ) {body : Bits → ℕ → Bits}
    (hb : IsPolyTime fun s => body (afterFrame s) (firstFrame s).length) :
    IsPolyTime (loopStep descending q body) := by
  have ht : IsPolyTime clockField := polyAfterFrame.comp polyFirstFrame
  have ha : IsPolyTime outputField := polyAfterFrame.comp ht
  have hf := ht.comp polyTail
  have hi : IsPolyTime fun s => body (firstFrame s) (clockField s).tail.length := by
    simpa [comp_def] using (polyPack hf polyFirstFrame).comp hb
  have hj : IsPolyTime fun s => joinOutput descending
      (body (firstFrame s) (clockField s).tail.length) (outputField s) := by
    cases descending
    · exact polyAppend hi ha
    · exact polyAppend ha hi
  have hn : IsPolyTime (advanceState descending q body) :=
    polyLoopState q polyFirstFrame hf hj
  have hle := (polyPair polyId hn).comp polyLengthLe
  exact polyIte (ht.comp polyIsEmpty) polyId (polyIte hle hn polyId)

private theorem loopState_succ (descending : Bool) {q : Polynomial ℕ} {body : Bits → ℕ → Bits}
    (hb : ∀ s, (body (afterFrame s) (firstFrame s).length).length ≤ q.eval s.length)
    (ctx clock acc : Bits) (b : Bool) :
    loopStep descending q body (loopState q ctx (b :: clock) acc) =
      loopState q ctx clock (joinOutput descending (body ctx clock.length) acc) := by
  let m := (delimit clock ++ ctx).length
  have hitem : (body ctx clock.length).length ≤ q.eval m := by
    simpa only [m, firstFrame_delimit, afterFrame_delimit] using hb (delimit clock ++ ctx)
  have hpad : m * q.eval m + (body ctx clock.length).length ≤ (m + 2) * q.eval (m + 2) :=
    calc
      _ ≤ (m + 2) * q.eval m := by rw [Nat.add_mul, Nat.two_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (TM2Composition.eval_mono q (by omega))
  have hm : (delimit (b :: clock) ++ ctx).length = m + 2 := by
    simp [m, length_delimit]
    omega
  have hjoin : (joinOutput descending (body ctx clock.length) acc).length =
      (body ctx clock.length).length + acc.length := by
    cases descending <;> simp [joinOutput, Nat.add_comm]
  have hlength : (loopState q ctx clock (joinOutput descending (body ctx clock.length) acc)).length
      ≤ (loopState q ctx (b :: clock) acc).length := by
    -- The accumulator itself is framed, so each emitted bit occupies two cells.
    simp only [loopState, hm]
    simp only [List.length_append, length_delimit, List.length_replicate, List.length_cons]
    rw [show 2 * clock.length + 1 + ctx.length = m by simp [m], hjoin]
    omega
  have hclock : clockField (loopState q ctx (b :: clock) acc) = b :: clock := by
    simp [clockField, loopState, List.append_assoc]
  have hnext : advanceState descending q body (loopState q ctx (b :: clock) acc) =
      loopState q ctx clock (joinOutput descending (body ctx clock.length) acc) := by
    simp [advanceState, clockField, outputField, loopState, List.append_assoc]
  simp [loopStep, hclock, hnext, hlength]

private theorem loopRun (descending : Bool) {q : Polynomial ℕ} {body : Bits → ℕ → Bits}
    (hb : ∀ s, (body (afterFrame s) (firstFrame s).length).length ≤ q.eval s.length)
    (ctx clock acc : Bits) (steps : ℕ) (hsteps : clock.length ≤ steps) :
    (loopStep descending q body)^[steps] (loopState q ctx clock acc) =
      loopState q ctx [] (joinOutput descending
        ((indices descending clock.length).flatMap (body ctx)) acc) := by
  induction clock generalizing acc steps with
  | nil =>
    have hfix : loopStep descending q body (loopState q ctx [] acc) =
        loopState q ctx [] acc := by
      simp [loopStep, clockField, loopState, List.append_assoc]
    rw [iterate_fixed hfix]
    cases descending <;> simp [indices, joinOutput]
  | cons b clock ih =>
    cases steps with
    | zero => simp at hsteps
    | succ steps =>
      rw [iterate_succ_apply, loopState_succ descending hb, ih _ _ (by simpa using hsteps)]
      cases descending <;> simp [indices, joinOutput, List.range_succ, List.flatMap_append,
        List.append_assoc]

private theorem polyEnumerate (descending : Bool) {body : Bits → ℕ → Bits}
    {ctx clock : Bits → Bits} (hc : IsPolyTime ctx) (ht : IsPolyTime clock)
    (hb : IsPolyTime fun s => body (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun s => (indices descending (clock s).length).flatMap (body (ctx s)) := by
  obtain ⟨q, hq⟩ := IsPolyTime.length_bound hb
  have h := IsPolyTime.iterate (polyLoopStep descending q hb) 0 (fun s => by
    simp only [length_bitEncode_bits, loopStep, Nat.add_zero, decide_eq_true_eq]
    split
    · exact le_rfl
    · split <;> omega)
  have ha : IsPolyTime outputField := polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame)
  refine polyRewrite ((polyLoopState q hc ht (polyConst [])).comp (h.comp ha)) ?_
  intro s
  simp only [comp_apply]
  rw [loopRun descending hq]
  · cases descending <;> simp [outputField, loopState, joinOutput, List.append_assoc]
  · simp only [length_bitEncode_bits, loopState, List.length_append, length_delimit,
      List.length_replicate]
    omega

/-! ### Constructing the encoded packing -/

private theorem encodeList {α : Type} [BitstringEncoding α] (xs : List α) :
    bitEncode xs = xs.flatMap fun a => delimit (bitEncode a) := by
  change ((xs.map bitEncode).map delimit).flatten = _
  rw [List.flatMap_def, List.map_map]
  rfl

private theorem frameAt_encoded {α : Type} [BitstringEncoding α] {xs : List α}
    {i : ℕ} (hi : i < xs.length) :
    frameAt (encodeNat i) (bitEncode xs) = bitEncode xs[i] := by
  change frameAt (encodeNat i) ((xs.map bitEncode).map delimit).flatten = _
  rw [frameAt, undelimitBlocks_flatten_delimit, Computability.decode_encodeNat]
  have hm : i < (xs.map bitEncode).length := by simpa using hi
  change (xs.map bitEncode).getD i [] = _
  rw [List.getD_eq_getElem _ [] hm, List.getElem_map]

private theorem polyLengthCode : IsPolyTime (fun xs : Bits => encodeNat xs.length) := by
  apply Host.isPolyTime_reduction (c := UnaryNat.component false) (cX := .A) (cO := .O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    (fun xs => encodeNat xs.length) (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro xs
  let init := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k)))
    .A (xs.map fun _ => EmitSS.U)
  have hA : init .A = TM2Program.cnt EmitSS.U xs.length := by simp [init, TM2Program.cnt]
  obtain ⟨w, final, run, hout, -⟩ :=
    UnaryNat.run_raw xs.length [] false init hA rfl rfl rfl rfl
  exact ⟨w, final, by simpa [init] using run, by simpa using hout⟩

private def pairEntry (i : Bits) (j : ℕ) : Bits :=
  if decodeNat i < j then delimit (delimit i ++ encodeNat j) else []

private theorem polyPairEntry :
    IsPolyTime fun s => pairEntry (afterFrame s) (firstFrame s).length := by
  have hj := polyFirstFrame.comp polyLengthCode
  have hlt := polyNatLt polyAfterFrame hj
  simpa [pairEntry, comp_def] using
    polyIte hlt ((polyPack polyAfterFrame hj).comp polyDelimit) (polyConst [])

private def pairRow (clock : Bits) (i : ℕ) : Bits :=
  (indices true clock.length).flatMap (pairEntry (encodeNat i))

private def pairTable (clock : Bits) : Bits :=
  (indices false clock.length).flatMap (pairRow clock)

private theorem polyPairTable : IsPolyTime pairTable := by
  exact polyEnumerate false polyId polyId
    (polyEnumerate true (polyFirstFrame.comp polyLengthCode) polyAfterFrame polyPairEntry)

private theorem pairTable_eq (clock : Bits) :
    pairTable clock = bitEncode (pairs clock.length) := by
  rw [encodeList]
  simp only [pairTable, indices, Bool.false_eq_true, ↓reduceIte, pairs, List.flatMap_assoc]
  congr 1
  funext i
  change (List.range clock.length).reverse.flatMap (pairEntry (encodeNat i)) =
    (((List.range clock.length).reverse.filter (i < ·)).map (i, ·)).flatMap
      (fun a => delimit (bitEncode a))
  induction (List.range clock.length).reverse with
  | nil => rfl
  | cons j js ih =>
    have he : bitEncode (i, j) = delimit (encodeNat i) ++ encodeNat j := rfl
    by_cases h : i < j
    · simp [pairEntry, h, ih, he]
    · simp [pairEntry, h, ih]

private def edgeChunk (n v bits table : Bits) (t : ℕ) : Bits :=
  let b := (frameAt (encodeNat t) bits).headD false
  let e := frameAt (encodeNat t) table
  if b && (decide (decodeNat v = decodeNat (firstFrame e)) ||
      decide (decodeNat v = decodeNat (afterFrame e))) then
    delimit (encodeNat (decodeNat n + t))
  else []

private theorem polyEdgeChunk {n v bits table clock : Bits → Bits}
    (hn : IsPolyTime n) (hv : IsPolyTime v) (hb : IsPolyTime bits)
    (hp : IsPolyTime table) (ht : IsPolyTime clock) :
    IsPolyTime fun s => edgeChunk (n s) (v s) (bits s) (table s) (clock s).length := by
  have hi := ht.comp polyLengthCode
  have he := polyFrameAt hi hp
  have hl := polyNatEq hv (he.comp polyFirstFrame)
  have hr := polyNatEq hv (he.comp polyAfterFrame)
  have hactive := IsPolyTime.combine Bool.and (polyHead (polyFrameAt hi hb))
    (IsPolyTime.combine Bool.or hl hr)
  have hvalue := (polyEncodeAdd hn hi).comp polyDelimit
  simpa [edgeChunk, comp_def] using polyIte hactive hvalue (polyConst [])

private def setFrame (n bits table : Bits) (v : ℕ) : Bits :=
  delimit (delimit (encodeNat v) ++ (indices false bits.length).flatMap
    (edgeChunk (encodeNat n.length) (encodeNat v) (bitEncode bits) table))

private theorem polySetFrame {n bits table clock : Bits → Bits}
    (hn : IsPolyTime n) (hb : IsPolyTime bits) (hp : IsPolyTime table) (hv : IsPolyTime clock) :
    IsPolyTime fun s => setFrame (n s) (bits s) (table s) (clock s).length := by
  have hbin := hv.comp polyLengthCode
  have hbits := hb.comp
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode (α := Bits))
  have hctx := polyPack (hn.comp polyLengthCode) (polyPack hbin (polyPack hbits hp))
  let body : Bits → ℕ → Bits := fun ctx =>
    edgeChunk (firstFrame ctx) (firstFrame (afterFrame ctx))
      (firstFrame (afterFrame (afterFrame ctx))) (afterFrame (afterFrame (afterFrame ctx)))
  have ha := polyAfterFrame
  have hx := ha.comp ha
  have hrest := polyEnumerate false hctx hb (body := body)
    (polyEdgeChunk (ha.comp polyFirstFrame) (hx.comp polyFirstFrame)
      ((hx.comp ha).comp polyFirstFrame) (hx.comp hx) polyFirstFrame)
  simpa [setFrame, body, comp_def] using (polyPack hbin hrest).comp polyDelimit

private theorem setFrame_eq (n bits : Bits) (v : ℕ) (hlen : bits.length = (pairs n.length).length) :
    setFrame n bits (pairTable n) v = delimit (bitEncode (vertexSet n.length bits v)) := by
  rw [vertexSet, encodeList]
  simp only [setFrame, indices, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons,
    BinaryNatEncoding.bitEncode_nat, pairTable_eq]
  congr 2
  have h (xs : List ℕ) (hsub : ∀ t ∈ xs, t < bits.length) :
      xs.flatMap (edgeChunk (encodeNat n.length) (encodeNat v) (bitEncode bits)
        (bitEncode (pairs n.length))) =
        ((xs.filter (incident n.length bits v)).map (n.length + ·)).flatMap
          fun a => delimit (encodeNat a) := by
    induction xs with
    | nil => rfl
    | cons t ts ih =>
      have ht := hsub t (by simp)
      have hpair : t < (pairs n.length).length := hlen ▸ ht
      rw [List.flatMap_cons, ih (fun a ha => hsub a (List.mem_cons_of_mem _ ha))]
      rw [edgeChunk, frameAt_encoded ht, frameAt_encoded hpair]
      have hf : firstFrame (bitEncode ((pairs n.length)[t]'hpair)) =
          encodeNat ((pairs n.length)[t]'hpair).1 :=
        firstFrame_delimit _ _
      have hs : afterFrame (bitEncode ((pairs n.length)[t]'hpair)) =
          encodeNat ((pairs n.length)[t]'hpair).2 :=
        afterFrame_delimit _ _
      have hbit : (bitEncode bits[t]).headD false = bits[t] := rfl
      rw [hf, hs, hbit, Computability.decode_encodeNat, Computability.decode_encodeNat,
        Computability.decode_encodeNat, Computability.decode_encodeNat]
      have htest : (bits[t] && (decide (v = ((pairs n.length)[t]'hpair).1) ||
          decide (v = ((pairs n.length)[t]'hpair).2))) = incident n.length bits v t := by
        apply Bool.eq_iff_iff.mpr
        simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using
          (incident_at hlen (v := v) ht).symm
      rw [htest]
      cases ha : incident n.length bits v t <;> simp [ha]
  exact h _ (fun t ht => List.mem_range.mp ht)

private def writePacking (k n bits : Bits) : Bits :=
  delimit (encodeNat (n.length + bits.length)) ++
    (delimit ((indices false n.length).flatMap
      (setFrame n bits (pairTable n))) ++ encodeNat k.length)

private theorem polyWritePacking {k n bits : Bits → Bits}
    (hk : IsPolyTime k) (hn : IsPolyTime n) (hb : IsPolyTime bits) :
    IsPolyTime fun s => writePacking (k s) (n s) (bits s) := by
  let body : Bits → ℕ → Bits := fun s =>
    setFrame (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s))
  have hc := polyPack hn (polyPack hb (hn.comp polyPairTable))
  have ha := polyAfterFrame
  have hs := polyEnumerate false hc hn (body := body)
    (polySetFrame (ha.comp polyFirstFrame) ((ha.comp ha).comp polyFirstFrame)
      ((ha.comp ha).comp ha) polyFirstFrame)
  have hu := (polyAppend hn hb).comp polyLengthCode
  simpa [writePacking, body, comp_def] using polyPack hu (polyPack hs (hk.comp polyLengthCode))

private theorem writePacking_eq (k n bits : Bits) (hlen : bits.length = (pairs n.length).length) :
    writePacking k n bits = bitEncode (packing k.length n.length bits) := by
  change _ = delimit (encodeNat (n.length + bits.length)) ++
    (delimit (bitEncode ((List.range n.length).map (vertexSet n.length bits))) ++
      encodeNat k.length)
  have hsets : setFrame n bits (pairTable n) =
      fun v => delimit (bitEncode (vertexSet n.length bits v)) :=
    funext fun v => setFrame_eq n bits v hlen
  simp only [writePacking, indices, Bool.false_eq_true, ↓reduceIte, hsets]
  rw [encodeList, List.flatMap_map]

/-! ### Reading the graph headers and preserving the decision -/

private def unaryPrefix : Bits → Bits :=
  scan (fun reading b => (reading && b, if reading && b then [true] else []))
    (fun _ => []) true

private def atSeparator : Bits → Bits :=
  scan (fun copying b => (copying || !b, if copying || !b then [b] else []))
    (fun _ => []) false

private def afterSeparator (x : Bits) : Bits := (atSeparator x).tail

private theorem unaryPrefix_false (r : Bits) : unaryPrefix (false :: r) = [] := by
  change scan _ _ false r = []
  induction r with
  | nil => rfl
  | cons b r ih => cases b <;> exact ih

private theorem atSeparator_false (r : Bits) : atSeparator (false :: r) = false :: r := by
  change false :: scan _ _ true r = false :: r
  congr 1
  induction r with
  | nil => rfl
  | cons b r ih => cases b <;> simp_all [scan]

private theorem unary_read (x : Bits) :
    Cslib.CookLevin.readUnaryLength x =
      if (atSeparator x).isEmpty then none
      else some ((unaryPrefix x).length, afterSeparator x) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b
    · simp [Cslib.CookLevin.readUnaryLength, unaryPrefix_false, atSeparator_false, afterSeparator]
    · have hp : unaryPrefix (true :: x) = true :: unaryPrefix x := rfl
      have hs : atSeparator (true :: x) = atSeparator x := rfl
      simp only [Cslib.CookLevin.readUnaryLength, hp, hs, List.length_cons, afterSeparator, ih]
      split <;> rfl

private def validLength (n bits : Bits) : Bool :=
  frameCountEq (encodeNat bits.length) (pairTable n)

private theorem validLength_eq (n bits : Bits) :
    validLength n bits = decide (bits.length = (pairs n.length).length) := by
  rw [validLength, pairTable_eq, frameCountEq_decode (bitDecode_bitEncode (pairs n.length))]
  simp [eq_comm]

private def reducePacking (x : Bits) : Bits :=
  let ks := atSeparator x
  let rest := afterSeparator x
  let ns := atSeparator rest
  let n := unaryPrefix rest
  let bits := afterSeparator rest
  if (ks.isEmpty || ns.isEmpty) || !validLength n bits then []
  else writePacking (unaryPrefix x) n bits

private theorem polyReducePacking : IsPolyTime reducePacking := by
  have hs : IsPolyTime atSeparator := polyScan _ _ _
  have hp : IsPolyTime unaryPrefix := polyScan _ _ _
  have hr : IsPolyTime afterSeparator := hs.comp polyTail
  have hn := hr.comp hp
  have hb := hr.comp hr
  have hc : IsPolyTime fun x => validLength (unaryPrefix (afterSeparator x))
      (afterSeparator (afterSeparator x)) :=
    polyFrameCountEq (hb.comp polyLengthCode) (hn.comp polyPairTable)
  have hguard := IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.or (hs.comp polyIsEmpty) ((hr.comp hs).comp polyIsEmpty))
    (polyNotB hc)
  exact polyIte hguard (polyConst []) (polyWritePacking hp hn hb)

private theorem reject_empty : setPackingDec [] = false := rfl

private theorem packing_decision (x : Bits) : indSetDec x = setPackingDec (reducePacking x) := by
  by_cases hk : atSeparator x = []
  · have hd : decodeKG x = none := by simp [decodeKG, unary_read, hk]
    rw [indSetDec, kgDec_of_decodeKG_eq_none hd]
    simpa [reducePacking, hk] using reject_empty.symm
  let rest := afterSeparator x
  by_cases hn : atSeparator (afterSeparator x) = []
  · have hd : decodeKG x = none := by simp [decodeKG, unary_read, hk, hn]
    rw [indSetDec, kgDec_of_decodeKG_eq_none hd]
    simpa [reducePacking, hk, hn] using reject_empty.symm
  let k := (unaryPrefix x).length
  let n := (unaryPrefix rest).length
  let bits := afterSeparator rest
  have hd : decodeKG x = some (k, n, bits) := by
    change decodeKG x = some ((unaryPrefix x).length,
      (unaryPrefix (afterSeparator x)).length, afterSeparator (afterSeparator x))
    simp [decodeKG, unary_read, hk, hn]
  have hx := decodeKG_eq_some_iff.mp hd
  apply Bool.eq_iff_iff.mpr
  rw [indSetDec, hx, kgDec_encodeKG_eq_true]
  rw [← hx]
  have hreduce : reducePacking x = if bits.length = (pairs n).length then
      writePacking (unaryPrefix x) (unaryPrefix rest) bits else [] := by
    change (if ((atSeparator x).isEmpty || (atSeparator rest).isEmpty) ||
      !validLength (unaryPrefix rest) bits then [] else
        writePacking (unaryPrefix x) (unaryPrefix rest) bits) = _
    have hr : atSeparator rest ≠ [] := hn
    by_cases hlen : bits.length = (pairs n).length <;>
      simp [hk, hr, validLength_eq, ← show n = (unaryPrefix rest).length from rfl, hlen]
  rw [hreduce]
  by_cases hlen : bits.length = (pairs n).length
  · have hwrite := writePacking_eq (unaryPrefix x) (unaryPrefix rest) bits hlen
    simp only [hlen, ↓reduceIte, hwrite, setPackingDec, bitDecode_bitEncode, decide_eq_true_eq,
      packing_wellFormed, true_and]
    exact (packing_feasible hlen).symm
  · simp [hlen, reject_empty]

/-- **INDEPENDENT SET reduces to SET PACKING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), SET PACKING; R. M. Karp, "Reducibility among combinatorial problems"
(1972). -/
public theorem indSetDec_polyManyOneRed_setPacking :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.indSetDec setPackingDec
    := by
  exact ⟨reducePacking, polyReducePacking, packing_decision⟩

end MetaMathlibExt.Complexity.NPComplete.SetPacking
