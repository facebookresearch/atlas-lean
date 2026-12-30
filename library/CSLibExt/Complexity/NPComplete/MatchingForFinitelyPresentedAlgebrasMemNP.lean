/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MatchingForFinitelyPresentedAlgebrasDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MatchingForFinitelyPresentedAlgebras.Internal.Certificate
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.BinaryNatEncoding
import MathlibExt.Computability.TuringMachine.Composition

/-!
# MATCHING FOR FINITELY PRESENTED ALGEBRAS belongs to NP

Membership in `Cslib.Complexity.NP` is witnessed by a certificate consisting of:

1. a bottom-up subterm DAG over ground subterms (with explicit operator indices and child indices
   so binary generator counts never expand in unary);
2. prefix parse tables for each defining relation pair and for the ground target expression;
3. a parse table for the pattern expression assigning each variable occurrence a consistent DAG
   node and each operator node a DAG node congruent to the corresponding operator application;
4. a sequence of congruence-closure merge steps from distinct initial classes to a final class
   table in which the pattern root and target root share a class.

The bit-string verifier `verify` checks decodability of both encodings and every local condition on
framed bit-string fields in polynomial time (agreeing with `Internal.check` on well-formed
encodings as produced by `MetaMathlibExt.BitstringEncoding.bitEncode`). Every yes-instance admits
an accepted certificate whose encoding length is bounded by a cubic polynomial in the input length.
This certificate and verifier construction is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MatchingForFinitelyPresentedAlgebras

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.NPComplete.MatchingForFinitelyPresentedAlgebras.Internal

/-! ### Raw bit-string decoding helpers -/

private theorem decode_pair_delimit {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a b : Bits} {av : α} {bv : β} (ha : bitDecode a = some av) (hb : bitDecode b = some bv) :
    bitDecode (α := α × β) (delimit a ++ b) = some (av, bv) := by
  change (match undelimit (delimit a ++ b) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some x, some y => some (x, y)
      | _, _ => none) = _
  simp [undelimit_delimit, ha, hb]

private theorem list_isEmpty_of_decode {α : Type} [BitstringEncoding α] {x : Bits} {as : List α}
    (hx : bitDecode x = some as) : x.isEmpty = as.isEmpty := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hl := length_eq_of_mapM_eq_some _ hm
  rw [blocks_decode_sound hb]
  cases bs with
  | nil => cases as with | nil => rfl | cons _ _ => simp at hl
  | cons b bs =>
    cases as with
    | nil => simp at hl
    | cons _ _ => cases b <;> simp [delimit]

private theorem decode_firstFrame_of_list {α : Type} [BitstringEncoding α] {x : Bits} {a : α}
    {as : List α} (hx : bitDecode x = some (a :: as)) :
    bitDecode (firstFrame x) = some a := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some (a :: as) at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  cases bs with
  | nil => simp at hm
  | cons b bs =>
    rw [blocks_decode_sound hb]
    simp only [List.map_cons, List.flatten_cons, firstFrame_delimit]
    simp only [List.mapM_cons, bind, Option.bind] at hm
    cases h1 : bitDecode (α := α) b with
    | none => simp [h1] at hm
    | some a' =>
      cases h2 : bs.mapM (bitDecode (α := α)) with
      | none => simp [h1, h2] at hm
      | some as' =>
        simp only [h1, h2, Option.pure_def, Option.some.injEq, List.cons.injEq] at hm
        rw [hm.1]

private theorem decode_append_delimit {α : Type} [BitstringEncoding α] {x s : Bits} {as : List α}
    {a : α} (hx : bitDecode x = some as) (hs : bitDecode s = some a) :
    bitDecode (x ++ delimit s) = some (as ++ [a]) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have heq : x ++ delimit s = ((bs ++ [s]).map delimit).flatten := by
    rw [blocks_decode_sound hb, List.map_append, List.flatten_append]
    simp
  change (undelimitBlocks (x ++ delimit s)).bind (List.mapM bitDecode) = _
  rw [heq, undelimitBlocks_flatten_delimit]
  simp only [Option.bind_some, List.mapM_append, hm, List.mapM_cons, List.mapM_nil, hs]
  rfl

private theorem decode_shift_list {α : Type} [BitstringEncoding α] {x s : Bits} {as : List α}
    {a : α} (hx : bitDecode x = some as) (hs : bitDecode s = some a) :
    bitDecode (afterFrame (x ++ delimit s)) =
      some (match as with | [] => [] | _ :: rest => rest ++ [a]) := by
  cases as with
  | nil =>
    have hem : x = [] := List.isEmpty_iff.mp (list_isEmpty_of_decode hx)
    subst hem
    rw [List.nil_append, ← List.append_nil (delimit s), afterFrame_delimit]
    rfl
  | cons b rest =>
    change (undelimitBlocks x).bind (List.mapM bitDecode) = some (b :: rest) at hx
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
    cases bs with
    | nil => simp at hm
    | cons p ps =>
      have hps : bitDecode (α := List α) (ps.map delimit).flatten = some rest := by
        change (undelimitBlocks (ps.map delimit).flatten).bind (List.mapM bitDecode) = some rest
        rw [undelimitBlocks_flatten_delimit]
        simp only [Option.bind_some]
        simp only [List.mapM_cons, bind, Option.bind] at hm
        cases h1 : bitDecode (α := α) p with
        | none => simp [h1] at hm
        | some a' =>
          cases h2 : ps.mapM (bitDecode (α := α)) with
          | none => simp [h1, h2] at hm
          | some rs =>
            simp only [h1, h2, Option.pure_def, Option.some.injEq, List.cons.injEq] at hm
            rw [hm.2]
      rw [blocks_decode_sound hb]
      simp only [List.map_cons, List.flatten_cons, List.append_assoc, afterFrame_delimit]
      exact decode_append_delimit hps hs

private theorem frameAt_decode_eq {α : Type} [BitstringEncoding α] {x j : Bits} {as : List α}
    {k : ℕ} (hx : bitDecode (α := List α) x = some as) (hj : decodeNat j = k)
    (hk : k < as.length) : bitDecode (α := α) (frameAt j x) = some as[k] := by
  have h := frameAt_decode hx (by rwa [hj])
  simpa only [hj] using h

private theorem decodeNat_frameAt {x : Bits} {as : List ℕ}
    (hx : bitDecode (α := List ℕ) x = some as) (j : Bits) :
    decodeNat (frameAt j x) = as.getD (decodeNat j) 0 := by
  by_cases hlt : decodeNat j < as.length
  · rw [List.getD_eq_getElem _ _ hlt]
    exact Option.some.inj (frameAt_decode hx hlt)
  · rw [List.getD_eq_default _ _ (by omega)]
    rw [decode_list_nat] at hx
    obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hx
    simp only [frameAt, hb]
    rw [List.getD_eq_default _ _ (by simp at hlt; omega)]
    rfl

/-! ### The raw bit-string verifier -/

private def hasVarRaw (toks : Bits) : Bool :=
  anyF (fun _ tok => (firstFrame tok).isEmpty) [] toks

private def indexedRaw (pad sent L : Bits) : Bool :=
  !L.isEmpty && (firstFrame (firstFrame L)).isEmpty &&
    all2 (fun _ a b =>
      decide (decodeNat (encodeNat (decodeNat (firstFrame a) + decodeNat [true])) =
        decodeNat (firstFrame b)))
      [] L (afterFrame (L ++ delimit (delimit sent ++ pad)))

private def dagNodeOkRaw (ctx node : Bits) : Bool :=
  let g := firstFrame ctx
  let ops := afterFrame ctx
  let idx := firstFrame node
  let sym := firstFrame (afterFrame node)
  let opIdx := firstFrame (afterFrame (afterFrame node))
  let ch := afterFrame (afterFrame (afterFrame node))
  allF (fun idx' c => decide (decodeNat c < decodeNat idx')) idx ch &&
    if decide (decodeNat sym < decodeNat g) then ch.isEmpty
    else frameLt opIdx ops &&
      decide (decodeNat (encodeNat (decodeNat g + decodeNat opIdx)) = decodeNat sym) &&
      frameCountEq (frameAt opIdx ops) ch

private def checkDagRaw (g ops dagSize D : Bits) : Bool :=
  indexedRaw [false, false] dagSize D && allF dagNodeOkRaw (delimit g ++ ops) D

private def sliceOkRaw (P entry : Bits) : Bool :=
  let pos := firstFrame entry
  let endPos := firstFrame (afterFrame entry)
  let ch := firstFrame (afterFrame (afterFrame entry))
  let total := firstFrame (afterFrame (firstFrame P))
  decide (decodeNat pos < decodeNat endPos) &&
    !decide (decodeNat total < decodeNat endPos) &&
    if ch.isEmpty then
      decide (decodeNat (encodeNat (decodeNat pos + decodeNat [true])) = decodeNat endPos)
    else
      decide (decodeNat (encodeNat (decodeNat pos + decodeNat [true])) =
          decodeNat (firstFrame ch)) &&
        all2 (fun P' c nxt => frameLt c P' &&
          decide (decodeNat (firstFrame (afterFrame (frameAt c P'))) = decodeNat nxt))
          P ch (afterFrame (ch ++ delimit endPos))

private def groundEntryOkRaw (ctx tok entry : Bits) : Bool :=
  let D := firstFrame ctx
  let P := afterFrame ctx
  let ch := firstFrame (afterFrame (afterFrame entry))
  let node := afterFrame (afterFrame (afterFrame entry))
  let d := frameAt node D
  sliceOkRaw P entry && frameLt node D &&
    decide (decodeNat (firstFrame tok) = decodeNat [true]) &&
    decide (decodeNat (afterFrame tok) = decodeNat (firstFrame (afterFrame d))) &&
    all2 (fun P' c dc => frameLt c P' &&
      decide (decodeNat (afterFrame (afterFrame (afterFrame (frameAt c P')))) = decodeNat dc))
      P ch (afterFrame (afterFrame (afterFrame d)))

private def checkGroundParseRaw (D toks P : Bits) : Bool :=
  indexedRaw [false, false] (firstFrame (afterFrame (firstFrame P))) P &&
    all2 groundEntryOkRaw (delimit D ++ P) toks P

private def checkRelPairRaw (D pair pPair : Bits) : Bool :=
  checkGroundParseRaw D (firstFrame pair) (firstFrame pPair) &&
    checkGroundParseRaw D (afterFrame pair) (afterFrame pPair)

private def strictDecRaw (c : Bits) : Bool :=
  all2 (fun _ a b => decide (decodeNat b < decodeNat a)) [] c (afterFrame (c ++ delimit []))

private def axiomHitRaw (ab pPair : Bits) : Bool :=
  let a := firstFrame ab
  let b := afterFrame ab
  let nl := afterFrame (afterFrame (afterFrame (firstFrame (firstFrame pPair))))
  let nr := afterFrame (afterFrame (afterFrame (firstFrame (afterFrame pPair))))
  (decide (decodeNat nl = decodeNat a) && decide (decodeNat nr = decodeNat b)) ||
    (decide (decodeNat nl = decodeNat b) && decide (decodeNat nr = decodeNat a))

private def congHitRaw (D c a b : Bits) : Bool :=
  let da := frameAt a D
  let db := frameAt b D
  decide (decodeNat (firstFrame (afterFrame da)) = decodeNat (firstFrame (afterFrame db))) &&
    all2 (fun c' u v => decide (decodeNat (frameAt u c') = decodeNat (frameAt v c')))
      c (afterFrame (afterFrame (afterFrame da))) (afterFrame (afterFrame (afterFrame db)))

private def stepOkRaw (ctx cur nxt : Bits) : Bool :=
  let D := firstFrame ctx
  let PΓ := afterFrame ctx
  let c := firstFrame cur
  let ab := afterFrame cur
  let a := firstFrame ab
  let b := afterFrame ab
  let c' := firstFrame nxt
  let ca := frameAt a c
  let cb := frameAt b c
  frameLt a D && frameLt b D &&
    (anyF axiomHitRaw ab PΓ || congHitRaw D c a b) &&
    all2 (fun cab x y =>
      if decide (decodeNat x = decodeNat (afterFrame cab)) then
        decide (decodeNat y = decodeNat (firstFrame cab))
      else decide (decodeNat y = decodeNat x))
      (delimit ca ++ cb) c c'

private def checkCongruenceRaw (D PΓ steps cFinal : Bits) : Bool :=
  let tail := steps ++ delimit (delimit cFinal ++ [false])
  let cFirst := firstFrame (firstFrame tail)
  all2 (fun _ _ _ => true) [] cFirst D &&
    strictDecRaw cFirst &&
    all2 stepOkRaw (delimit D ++ PΓ) steps (afterFrame tail)

private def patEntryOkRaw (ctx tok entry : Bits) : Bool :=
  let D := firstFrame ctx
  let v := firstFrame (afterFrame ctx)
  let cFinal := firstFrame (afterFrame (afterFrame ctx))
  let Q := afterFrame (afterFrame (afterFrame ctx))
  let ch := firstFrame (afterFrame (afterFrame entry))
  let node := afterFrame (afterFrame (afterFrame entry))
  let d := frameAt node D
  sliceOkRaw Q entry && frameLt node D &&
    if (firstFrame tok).isEmpty then
      decide (decodeNat (afterFrame tok) < decodeNat v) && ch.isEmpty
    else
      decide (decodeNat (firstFrame tok) = decodeNat [true]) &&
        decide (decodeNat (afterFrame tok) = decodeNat (firstFrame (afterFrame d))) &&
        all2 (fun qc c dc => frameLt c (firstFrame qc) &&
          decide (decodeNat (frameAt (afterFrame (afterFrame (afterFrame
            (frameAt c (firstFrame qc))))) (afterFrame qc)) =
            decodeNat (frameAt dc (afterFrame qc))))
          (delimit Q ++ cFinal) ch (afterFrame (afterFrame (afterFrame d)))

private def varPairOkRaw (a tok entry : Bits) : Bool :=
  if (firstFrame tok).isEmpty && decide (decodeNat (afterFrame tok) = decodeNat (firstFrame a)) then
    decide (decodeNat (afterFrame (afterFrame (afterFrame entry))) = decodeNat (afterFrame a))
  else true

private def varRowOkRaw (pq tok entry : Bits) : Bool :=
  if (firstFrame tok).isEmpty then
    all2 varPairOkRaw (delimit (afterFrame tok) ++ afterFrame (afterFrame (afterFrame entry)))
      (firstFrame pq) (afterFrame pq)
  else true

private def checkPatternRaw (D v cFinal Ptgt pat Qpat : Bits) : Bool :=
  indexedRaw [false, false] (firstFrame (afterFrame (firstFrame Qpat))) Qpat &&
    all2 patEntryOkRaw (delimit D ++ (delimit v ++ (delimit cFinal ++ Qpat))) pat Qpat &&
    all2 varRowOkRaw (delimit pat ++ Qpat) pat Qpat &&
    decide (decodeNat (frameAt (afterFrame (afterFrame (afterFrame (firstFrame Qpat)))) cFinal) =
      decodeNat (frameAt (afterFrame (afterFrame (afterFrame (firstFrame Ptgt)))) cFinal))

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  let g := firstFrame x
  let r1 := afterFrame x
  let ops := firstFrame r1
  let r2 := afterFrame r1
  let rawΓ := firstFrame r2
  let r3 := afterFrame r2
  let v := firstFrame r3
  let r4 := afterFrame r3
  let rawX := firstFrame r4
  let rawY := afterFrame r4
  let dagPart := firstFrame w
  let dagSize := firstFrame dagPart
  let D := afterFrame dagPart
  let w1 := afterFrame w
  let PΓ := firstFrame w1
  let w2 := afterFrame w1
  let Ptgt := firstFrame w2
  let w3 := afterFrame w2
  let Qpat := firstFrame w3
  let w4 := afterFrame w3
  let steps := firstFrame w4
  let cFinal := afterFrame w4
  let hx := hasVarRaw rawX
  let hy := hasVarRaw rawY
  let pat := if hx then rawX else rawY
  let tgt := if hx then rawY else rawX
  (bitDecode (α := Inst) x).isSome &&
    (bitDecode (α := Cert) w).isSome &&
    (hx != hy) &&
    checkDagRaw g ops dagSize D &&
    all2 checkRelPairRaw D rawΓ PΓ &&
    checkGroundParseRaw D tgt Ptgt &&
    checkCongruenceRaw D PΓ steps cFinal &&
    checkPatternRaw D v cFinal Ptgt pat Qpat

/-! ### Raw checks agree with decoded checks -/

private theorem hasVarRaw_eq {x : Bits} {l : List Tok} (hx : bitDecode x = some l) :
    hasVarRaw x = hasVar l := by
  rw [hasVarRaw, hasVar, anyF_decode hx]
  intro b tok hb
  obtain ⟨h1, _⟩ := decode_pair_fields hb
  have e1 : decodeNat (firstFrame b) = tok.1 := Option.some.inj h1
  rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_iff, ← e1, decodeNat_eq_zero_iff]

private theorem indexedRaw_eq {β : Type} [BitstringEncoding β] {pad sent L : Bits}
    {b0 : β} {m : ℕ} {as : List (ℕ × β)}
    (hpad : bitDecode pad = some b0) (hs : bitDecode sent = some m) (hL : bitDecode L = some as) :
    indexedRaw pad sent L = isIndexed m as := by
  unfold indexedRaw
  rw [list_isEmpty_of_decode hL]
  cases as with
  | nil => simp [isIndexed]
  | cons a rest =>
    have hhd := decode_firstFrame_of_list hL
    have ha1 : decodeNat (firstFrame (firstFrame L)) = a.1 :=
      Option.some.inj (decode_pair_fields hhd).1
    have h0 : (firstFrame (firstFrame L)).isEmpty = decide (a.1 = 0) := by
      rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_iff, ← ha1, decodeNat_eq_zero_iff]
    have hsent : bitDecode (α := ℕ × β) (delimit sent ++ pad) = some (m, b0) :=
      decode_pair_delimit hs hpad
    have hshift := decode_shift_list hL hsent
    simp only [isIndexed, List.isEmpty_cons, Bool.not_false, Bool.true_and, h0]
    congr 1
    rw [all2_decode hL hshift (Q := fun p q => decide (p.1 + 1 = q.1))]
    · simp only [List.length_cons, List.length_append, List.length_nil, decide_true, Bool.true_and]
      have : (rest ++ [(m, b0)]).map Prod.fst = rest.map Prod.fst ++ [m] := by simp
      rw [← this, List.zip_map_right, List.all_map]
      rfl
    · intro x y p q hx hy
      have ex : decodeNat (firstFrame x) = p.1 := Option.some.inj (decode_pair_fields hx).1
      have ey : decodeNat (firstFrame y) = q.1 := Option.some.inj (decode_pair_fields hy).1
      have e1 : decodeNat [true] = 1 := rfl
      rw [ex, ey, e1, decode_encodeNat]

private theorem dagNodeOkRaw_eq {g ops node : Bits} {gv : ℕ} {opsv : List ℕ} {nv : DagNode}
    (hg : bitDecode g = some gv) (hops : bitDecode ops = some opsv)
    (hn : bitDecode node = some nv) :
    dagNodeOkRaw (delimit g ++ ops) node = dagNodeOk gv opsv nv := by
  obtain ⟨idx, sym, opIdx, ch⟩ := nv
  obtain ⟨h1, r1⟩ := decode_pair_fields hn
  obtain ⟨h2, r2⟩ := decode_pair_fields r1
  obtain ⟨h3, h4⟩ := decode_pair_fields r2
  have eg : decodeNat g = gv := Option.some.inj hg
  have e1 : decodeNat (firstFrame node) = idx := Option.some.inj h1
  have e2 : decodeNat (firstFrame (afterFrame node)) = sym := Option.some.inj h2
  have e3 : decodeNat (firstFrame (afterFrame (afterFrame node))) = opIdx := Option.some.inj h3
  have hall : allF (fun idx' c => decide (decodeNat c < decodeNat idx')) (firstFrame node)
      (afterFrame (afterFrame (afterFrame node))) = ch.all fun c => decide (c < idx) := by
    rw [allF_decode h4 (Q := fun c => decide (c < idx))]
    intro b a hb
    rw [e1, Option.some.inj hb]
  simp only [dagNodeOkRaw, dagNodeOk, firstFrame_delimit, afterFrame_delimit, eg, e2, hall]
  congr 1
  split_ifs with hlt
  · exact list_isEmpty_of_decode h4
  · rw [frameLt_decode hops, e3]
    by_cases hop : opIdx < opsv.length
    · simp only [hop, decide_true, Bool.true_and]
      have hat := frameAt_decode_eq hops e3 hop
      have eop : decodeNat (frameAt (firstFrame (afterFrame (afterFrame node))) ops) =
          opsv[opIdx] := Option.some.inj hat
      rw [decode_encodeNat, frameCountEq_decode h4, eop, List.getD_eq_getElem _ _ hop]
    · simp [hop]

private theorem checkDagRaw_eq {g ops dagSize D : Bits} {gv dv : ℕ} {opsv : List ℕ}
    {Dv : List DagNode} (hg : bitDecode g = some gv) (hops : bitDecode ops = some opsv)
    (hd : bitDecode dagSize = some dv) (hD : bitDecode D = some Dv) :
    checkDagRaw g ops dagSize D = checkDag gv opsv dv Dv := by
  have hpad : bitDecode (α := ℕ × ℕ × List ℕ) [false, false] = some (0, 0, []) := rfl
  rw [checkDagRaw, checkDag, indexedRaw_eq hpad hd hD,
    allF_decode hD (Q := dagNodeOk gv opsv) fun b a hb => dagNodeOkRaw_eq hg hops hb]

private theorem sliceOkRaw_eq {P entry : Bits} {Pv : List ParseEntry} {ev : ParseEntry}
    (hP : bitDecode P = some Pv) (hPne : Pv ≠ []) (he : bitDecode entry = some ev) :
    sliceOkRaw P entry = sliceOk Pv ev := by
  obtain ⟨pos, endPos, ch, node⟩ := ev
  obtain ⟨h1, r1⟩ := decode_pair_fields he
  obtain ⟨h2, r2⟩ := decode_pair_fields r1
  obtain ⟨h3, _⟩ := decode_pair_fields r2
  have e1 : decodeNat (firstFrame entry) = pos := Option.some.inj h1
  have e2 : decodeNat (firstFrame (afterFrame entry)) = endPos := Option.some.inj h2
  obtain ⟨p0, ps, hPv⟩ := List.exists_cons_of_ne_nil hPne
  have hhd := decode_firstFrame_of_list (hPv ▸ hP)
  have etot : decodeNat (firstFrame (afterFrame (firstFrame P))) =
      (Pv.headD (0, 0, [], 0)).2.1 := by
    rw [hPv]; exact Option.some.inj (decode_pair_fields (decode_pair_fields hhd).2).1
  simp only [sliceOkRaw, sliceOk, e1, e2, etot, list_isEmpty_of_decode h3]
  congr 1
  cases ch with
  | nil =>
    have eone : decodeNat [true] = 1 := rfl
    simp [eone, decode_encodeNat]
  | cons c₀ cs =>
    have hc0 : decodeNat (firstFrame (firstFrame (afterFrame (afterFrame entry)))) = c₀ :=
      Option.some.inj (decode_firstFrame_of_list h3)
    have hshift := decode_shift_list h3 h2
    have eone : decodeNat [true] = 1 := rfl
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, eone, hc0, decode_encodeNat]
    congr 1
    rw [all2_decode h3 hshift (Q := fun c nxt => decide (c < Pv.length) &&
        decide ((Pv.getD c (0, 0, [], 0)).2.1 = nxt))]
    · simp
    · intro x y c nxt hx hy
      have ex : decodeNat x = c := Option.some.inj hx
      have ey : decodeNat y = nxt := Option.some.inj hy
      rw [frameLt_decode hP, ex, ey]
      by_cases hlt : c < Pv.length
      · simp only [hlt, decide_true, Bool.true_and]
        have hat := frameAt_decode_eq hP ex hlt
        have hpe : decodeNat (firstFrame (afterFrame (frameAt x P))) = Pv[c].2.1 :=
          Option.some.inj (decode_pair_fields (decode_pair_fields hat).2).1
        rw [hpe, List.getD_eq_getElem _ _ hlt]
      · simp [hlt]

private theorem groundEntryOkRaw_eq {D P tok entry : Bits} {Dv : List DagNode}
    {Pv : List ParseEntry} {tv : Tok} {ev : ParseEntry}
    (hD : bitDecode D = some Dv) (hP : bitDecode P = some Pv) (hPne : Pv ≠ [])
    (ht : bitDecode tok = some tv) (he : bitDecode entry = some ev) :
    groundEntryOkRaw (delimit D ++ P) tok entry = groundEntryOk Dv Pv tv ev := by
  obtain ⟨pos, endPos, ch, node⟩ := ev
  obtain ⟨_, r1⟩ := decode_pair_fields he
  obtain ⟨_, r2⟩ := decode_pair_fields r1
  obtain ⟨h3, h4⟩ := decode_pair_fields r2
  obtain ⟨ht1, ht2⟩ := decode_pair_fields ht
  have en : decodeNat (afterFrame (afterFrame (afterFrame entry))) = node := Option.some.inj h4
  have et1 : decodeNat (firstFrame tok) = tv.1 := Option.some.inj ht1
  have et2 : decodeNat (afterFrame tok) = tv.2 := Option.some.inj ht2
  have eone : decodeNat [true] = 1 := rfl
  simp only [groundEntryOkRaw, groundEntryOk, firstFrame_delimit, afterFrame_delimit,
    sliceOkRaw_eq hP hPne he, frameLt_decode hD, en, et1, et2, eone]
  by_cases hn : node < Dv.length
  · simp only [hn, decide_true, Bool.and_true]
    have hd := frameAt_decode_eq hD en hn
    rw [List.getD_eq_getElem _ _ hn]
    have hdsym : decodeNat (firstFrame (afterFrame (frameAt (afterFrame (afterFrame
        (afterFrame entry))) D))) = Dv[node].2.1 :=
      Option.some.inj (decode_pair_fields (decode_pair_fields hd).2).1
    have hdch : bitDecode (α := List ℕ) (afterFrame (afterFrame (afterFrame (frameAt
        (afterFrame (afterFrame (afterFrame entry))) D)))) = some Dv[node].2.2.2 :=
      (decode_pair_fields (decode_pair_fields (decode_pair_fields hd).2).2).2
    rw [hdsym, all2_decode h3 hdch (Q := fun c dc => decide (c < Pv.length) &&
        decide ((Pv.getD c (0, 0, [], 0)).2.2.2 = dc))]
    intro x y c dc hx hy
    have ex : decodeNat x = c := Option.some.inj hx
    have ey : decodeNat y = dc := Option.some.inj hy
    rw [frameLt_decode hP, ex, ey]
    by_cases hlt : c < Pv.length
    · simp only [hlt, decide_true, Bool.true_and]
      have hp := frameAt_decode_eq hP ex hlt
      have hpn : decodeNat (afterFrame (afterFrame (afterFrame (frameAt x P)))) = Pv[c].2.2.2 :=
        Option.some.inj (decode_pair_fields (decode_pair_fields (decode_pair_fields hp).2).2).2
      rw [hpn, List.getD_eq_getElem _ _ hlt]
    · simp [hlt]
  · simp [hn]

private theorem checkGroundParseRaw_eq {D toks P : Bits} {Dv : List DagNode} {tv : List Tok}
    {Pv : List ParseEntry} (hD : bitDecode D = some Dv) (ht : bitDecode toks = some tv)
    (hP : bitDecode P = some Pv) :
    checkGroundParseRaw D toks P = checkGroundParse Dv tv Pv := by
  unfold checkGroundParseRaw checkGroundParse
  have hpad : bitDecode (α := ℕ × List ℕ × ℕ) [false, false] = some (0, [], 0) := rfl
  cases Pv with
  | nil =>
    have hem : P = [] := List.isEmpty_iff.mp (list_isEmpty_of_decode hP)
    simp [hem, indexedRaw, isIndexed]
  | cons p0 ps =>
    have hhd := decode_firstFrame_of_list hP
    have hsent := (decode_pair_fields (decode_pair_fields hhd).2).1
    rw [indexedRaw_eq hpad hsent hP]
    congr 1
    exact all2_decode ht hP (Q := groundEntryOk Dv (p0 :: ps)) fun b c t e hb hc =>
      groundEntryOkRaw_eq hD hP (List.cons_ne_nil _ _) hb hc

private theorem strictDecRaw_eq {c : Bits} {cv : List ℕ} (hc : bitDecode c = some cv) :
    strictDecRaw c = strictDec cv := by
  have hz : bitDecode (α := ℕ) [] = some 0 := rfl
  have hshift := decode_shift_list hc hz
  rw [strictDecRaw, all2_decode hc hshift (Q := fun a b => decide (b < a))]
  · cases cv with
    | nil => rfl
    | cons x xs => simp [strictDec]
  · intro x y a b hx hy
    rw [Option.some.inj hx, Option.some.inj hy]

private theorem axiomHitRaw_eq {ab pPair : Bits} {abv : ℕ × ℕ}
    {ppv : List ParseEntry × List ParseEntry}
    (hab : bitDecode ab = some abv) (hpp : bitDecode pPair = some ppv)
    (hl : ppv.1 ≠ []) (hr : ppv.2 ≠ []) :
    axiomHitRaw ab pPair =
      ((decide ((ppv.1.headD (0, 0, [], 0)).2.2.2 = abv.1) &&
          decide ((ppv.2.headD (0, 0, [], 0)).2.2.2 = abv.2)) ||
        (decide ((ppv.1.headD (0, 0, [], 0)).2.2.2 = abv.2) &&
          decide ((ppv.2.headD (0, 0, [], 0)).2.2.2 = abv.1))) := by
  obtain ⟨ha, hb⟩ := decode_pair_fields hab
  obtain ⟨hp1, hp2⟩ := decode_pair_fields hpp
  obtain ⟨l0, ls, hlv⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨r0, rs, hrv⟩ := List.exists_cons_of_ne_nil hr
  have hl0 := decode_firstFrame_of_list (hlv ▸ hp1)
  have hr0 := decode_firstFrame_of_list (hrv ▸ hp2)
  have enl : decodeNat (afterFrame (afterFrame (afterFrame (firstFrame (firstFrame pPair))))) =
      (ppv.1.headD (0, 0, [], 0)).2.2.2 := by
    rw [hlv]; exact Option.some.inj
      (decode_pair_fields (decode_pair_fields (decode_pair_fields hl0).2).2).2
  have enr : decodeNat (afterFrame (afterFrame (afterFrame (firstFrame (afterFrame pPair))))) =
      (ppv.2.headD (0, 0, [], 0)).2.2.2 := by
    rw [hrv]; exact Option.some.inj
      (decode_pair_fields (decode_pair_fields (decode_pair_fields hr0).2).2).2
  simp only [axiomHitRaw, Option.some.inj ha, Option.some.inj hb, enl, enr]

private theorem congHitRaw_eq {D c a b : Bits} {Dv : List DagNode} {cv : List ℕ} {av bv : ℕ}
    (hD : bitDecode D = some Dv) (hc : bitDecode c = some cv)
    (ha : bitDecode a = some av) (hb : bitDecode b = some bv)
    (hav : av < Dv.length) (hbv : bv < Dv.length) :
    congHitRaw D c a b = congHit Dv cv av bv := by
  have ea : decodeNat a = av := Option.some.inj ha
  have eb : decodeNat b = bv := Option.some.inj hb
  have hda := frameAt_decode_eq hD ea hav
  have hdb := frameAt_decode_eq hD eb hbv
  have hsa : decodeNat (firstFrame (afterFrame (frameAt a D))) = Dv[av].2.1 :=
    Option.some.inj (decode_pair_fields (decode_pair_fields hda).2).1
  have hsb : decodeNat (firstFrame (afterFrame (frameAt b D))) = Dv[bv].2.1 :=
    Option.some.inj (decode_pair_fields (decode_pair_fields hdb).2).1
  have hca : bitDecode (α := List ℕ) (afterFrame (afterFrame (afterFrame (frameAt a D)))) =
      some Dv[av].2.2.2 :=
    (decode_pair_fields (decode_pair_fields (decode_pair_fields hda).2).2).2
  have hcb : bitDecode (α := List ℕ) (afterFrame (afterFrame (afterFrame (frameAt b D)))) =
      some Dv[bv].2.2.2 :=
    (decode_pair_fields (decode_pair_fields (decode_pair_fields hdb).2).2).2
  simp only [congHitRaw, congHit, List.getD_eq_getElem _ _ hav, List.getD_eq_getElem _ _ hbv,
    hsa, hsb]
  congr 1
  rw [all2_decode hca hcb (Q := fun u v => decide (cv.getD u 0 = cv.getD v 0))]
  intro x y u v hx hy
  rw [decodeNat_frameAt hc, decodeNat_frameAt hc, Option.some.inj hx, Option.some.inj hy]

private theorem checkCongruenceRaw_eq {D PΓ steps cFinal : Bits} {Dv : List DagNode}
    {PΓv : List (List ParseEntry × List ParseEntry)} {sv : List MergeStep} {cfv : List ℕ}
    (hD : bitDecode D = some Dv) (hPΓ : bitDecode PΓ = some PΓv)
    (hPΓne : ∀ p ∈ PΓv, p.1 ≠ [] ∧ p.2 ≠ [])
    (hs : bitDecode steps = some sv) (hcf : bitDecode cFinal = some cfv) :
    checkCongruenceRaw D PΓ steps cFinal = checkCongruence Dv PΓv sv cfv := by
  have hpad : bitDecode (α := ℕ × ℕ) [false] = some (0, 0) := rfl
  have hsent : bitDecode (α := MergeStep) (delimit cFinal ++ [false]) = some (cfv, (0, 0)) :=
    decode_pair_delimit hcf hpad
  have htail := decode_append_delimit hs hsent
  have hshift := decode_shift_list hs hsent
  have hfirst_step : bitDecode (α := MergeStep)
      (firstFrame (steps ++ delimit (delimit cFinal ++ [false]))) =
      some (sv.headD (cfv, (0, 0))) := by
    cases sv with
    | nil => exact decode_firstFrame_of_list htail
    | cons s rest => exact decode_firstFrame_of_list htail
  have hcFirst := (decode_pair_fields hfirst_step).1
  unfold checkCongruenceRaw checkCongruence
  dsimp only
  rw [all2_decode hcFirst hD (Q := fun _ _ => true) (fun _ _ _ _ _ _ => rfl),
    strictDecRaw_eq hcFirst]
  have hall_true : ∀ xs : List (ℕ × DagNode), (xs.all fun _ => true) = true :=
    fun xs => List.all_eq_true.mpr fun _ _ => rfl
  simp only [hall_true, Bool.and_true]
  congr 1
  rw [all2_decode hs hshift (Q := stepOk Dv PΓv)]
  · cases sv with
    | nil => rfl
    | cons s rest => simp
  · intro x y cur nxt hx hy
    obtain ⟨c, a, b⟩ := cur
    obtain ⟨c', _⟩ := nxt
    obtain ⟨hc, hab⟩ := decode_pair_fields hx
    obtain ⟨ha, hb⟩ := decode_pair_fields hab
    obtain ⟨hc', _⟩ := decode_pair_fields hy
    have ea : decodeNat (firstFrame (afterFrame x)) = a := Option.some.inj ha
    have eb : decodeNat (afterFrame (afterFrame x)) = b := Option.some.inj hb
    simp only [stepOkRaw, stepOk, firstFrame_delimit, afterFrame_delimit, frameLt_decode hD, ea, eb]
    by_cases hlt : a < Dv.length ∧ b < Dv.length
    · simp only [hlt.1, hlt.2, decide_true, Bool.true_and]
      have hax : anyF axiomHitRaw (afterFrame x) PΓ = axiomHit PΓv (a, b) := by
        unfold axiomHit
        have hblocks : ∃ bs, undelimitBlocks PΓ = some bs ∧
            List.Forall₂ (fun bb pp => bitDecode bb = some pp) bs PΓv := by
          change (undelimitBlocks PΓ).bind (List.mapM bitDecode) = some PΓv at hPΓ
          obtain ⟨bs, hb', hm⟩ := Option.bind_eq_some_iff.mp hPΓ
          exact ⟨bs, hb', List.mapM_eq_some_iff_forall₂.mp hm⟩
        obtain ⟨bs, hb', hfa⟩ := hblocks
        simp only [anyF, hb']
        clear hPΓ hb'
        induction hfa with
        | nil => rfl
        | cons hbp _ ih =>
          simp only [List.any_cons]
          have hne := hPΓne _ List.mem_cons_self
          rw [axiomHitRaw_eq hab hbp hne.1 hne.2,
            ih (fun p hp => hPΓne p (List.mem_cons_of_mem _ hp))]
      rw [hax, congHitRaw_eq hD hc ha hb hlt.1 hlt.2]
      congr 1
      rw [all2_decode hc hc' (Q := fun u v =>
        if decide (u = c.getD b 0) then decide (v = c.getD a 0) else decide (v = u))]
      intro u v uv vv hu hv
      have eca : decodeNat (frameAt (firstFrame (afterFrame x)) (firstFrame x)) = c.getD a 0 := by
        rw [decodeNat_frameAt hc, ea]
      have ecb : decodeNat (frameAt (afterFrame (afterFrame x)) (firstFrame x)) = c.getD b 0 := by
        rw [decodeNat_frameAt hc, eb]
      simp only [firstFrame_delimit, afterFrame_delimit, Option.some.inj hu, Option.some.inj hv,
        eca, ecb]
    · by_cases ha' : a < Dv.length
      · have hb' : ¬ b < Dv.length := fun h => hlt ⟨ha', h⟩
        simp [ha', hb']
      · simp [ha']

private theorem checkPatternRaw_eq {D v cFinal Ptgt pat Qpat : Bits} {Dv : List DagNode}
    {vv : ℕ} {cfv : List ℕ} {Ptv Qv : List ParseEntry} {patv : List Tok}
    (hD : bitDecode D = some Dv) (hv : bitDecode v = some vv) (hcf : bitDecode cFinal = some cfv)
    (hPt : bitDecode Ptgt = some Ptv) (hPtne : Ptv ≠ [])
    (hpat : bitDecode pat = some patv) (hQ : bitDecode Qpat = some Qv) :
    checkPatternRaw D v cFinal Ptgt pat Qpat = checkPattern Dv vv cfv Ptv patv Qv := by
  unfold checkPatternRaw checkPattern
  have hpad : bitDecode (α := ℕ × List ℕ × ℕ) [false, false] = some (0, [], 0) := rfl
  cases Qv with
  | nil =>
    have hem : Qpat = [] := List.isEmpty_iff.mp (list_isEmpty_of_decode hQ)
    simp [hem, indexedRaw, isIndexed]
  | cons q0 qs =>
    have hQhd := decode_firstFrame_of_list hQ
    have hQsent := (decode_pair_fields (decode_pair_fields hQhd).2).1
    rw [indexedRaw_eq hpad hQsent hQ]
    have hpatEntries : all2 patEntryOkRaw (delimit D ++ (delimit v ++ (delimit cFinal ++ Qpat)))
        pat Qpat = (decide (patv.length = (q0 :: qs).length) &&
        (patv.zip (q0 :: qs)).all fun p => patEntryOk Dv vv cfv (q0 :: qs) p.1 p.2) := by
      rw [all2_decode hpat hQ (Q := patEntryOk Dv vv cfv (q0 :: qs))]
      intro b c tok entry hb hc
      obtain ⟨pos, endPos, ch, node⟩ := entry
      obtain ⟨_, r1⟩ := decode_pair_fields hc
      obtain ⟨_, r2⟩ := decode_pair_fields r1
      obtain ⟨h3, h4⟩ := decode_pair_fields r2
      obtain ⟨ht1, ht2⟩ := decode_pair_fields hb
      have en : decodeNat (afterFrame (afterFrame (afterFrame c))) = node := Option.some.inj h4
      have et1 : decodeNat (firstFrame b) = tok.1 := Option.some.inj ht1
      have et2 : decodeNat (afterFrame b) = tok.2 := Option.some.inj ht2
      have ev : decodeNat v = vv := Option.some.inj hv
      have eone : decodeNat [true] = 1 := rfl
      have h0 : (firstFrame b).isEmpty = decide (tok.1 = 0) := by
        rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_iff, ← et1, decodeNat_eq_zero_iff]
      simp only [patEntryOkRaw, patEntryOk, firstFrame_delimit, afterFrame_delimit,
        sliceOkRaw_eq hQ (List.cons_ne_nil _ _) hc, frameLt_decode hD, en, h0, et1, et2, ev, eone]
      by_cases hn : node < Dv.length
      · simp only [hn, decide_true, Bool.and_true]
        split_ifs with hvar0
        · rw [list_isEmpty_of_decode h3]
        · have hd := frameAt_decode_eq hD en hn
          rw [List.getD_eq_getElem _ _ hn]
          have hdsym : decodeNat (firstFrame (afterFrame (frameAt (afterFrame (afterFrame
              (afterFrame c))) D))) = Dv[node].2.1 :=
            Option.some.inj (decode_pair_fields (decode_pair_fields hd).2).1
          have hdch : bitDecode (α := List ℕ) (afterFrame (afterFrame (afterFrame (frameAt
              (afterFrame (afterFrame (afterFrame c))) D)))) = some Dv[node].2.2.2 :=
            (decode_pair_fields (decode_pair_fields (decode_pair_fields hd).2).2).2
          rw [hdsym, all2_decode h3 hdch (Q := fun ci dc => decide (ci < (q0 :: qs).length) &&
              decide (cfv.getD ((q0 :: qs).getD ci (0, 0, [], 0)).2.2.2 0 = cfv.getD dc 0))]
          intro x y ci dc hx hy
          have ex : decodeNat x = ci := Option.some.inj hx
          have ey : decodeNat y = dc := Option.some.inj hy
          simp only [firstFrame_delimit, afterFrame_delimit, frameLt_decode hQ, ex,
            decodeNat_frameAt hcf, ey]
          by_cases hlt : ci < (q0 :: qs).length
          · simp only [hlt, decide_true, Bool.true_and]
            have hq := frameAt_decode_eq hQ ex hlt
            have hqn : decodeNat (afterFrame (afterFrame (afterFrame (frameAt x Qpat)))) =
                (q0 :: qs)[ci].2.2.2 :=
              Option.some.inj
                (decode_pair_fields (decode_pair_fields (decode_pair_fields hq).2).2).2
            rw [hqn, List.getD_eq_getElem _ _ hlt]
          · have hle : ¬ ci ≤ qs.length := by simp at hlt; omega
            simp [hle]
      · simp [hn]
    have hvar : all2 varRowOkRaw (delimit pat ++ Qpat) pat Qpat =
        varConsistent patv (q0 :: qs) := by
      rw [varConsistent, all2_decode hpat hQ (Q := fun t₁ e₁ =>
        if decide (t₁.1 = 0) then
          decide (patv.length = (q0 :: qs).length) &&
            (patv.zip (q0 :: qs)).all fun p₂ =>
              if decide (p₂.1.1 = 0) && decide (p₂.1.2 = t₁.2) then
                decide (p₂.2.2.2.2 = e₁.2.2.2)
              else true
        else true)]
      intro b₁ c₁ t₁ e₁ hb₁ hc₁
      obtain ⟨ht1, ht2⟩ := decode_pair_fields hb₁
      have et1 : decodeNat (firstFrame b₁) = t₁.1 := Option.some.inj ht1
      have et2 : decodeNat (afterFrame b₁) = t₁.2 := Option.some.inj ht2
      have en1 : decodeNat (afterFrame (afterFrame (afterFrame c₁))) = e₁.2.2.2 :=
        Option.some.inj (decode_pair_fields (decode_pair_fields (decode_pair_fields hc₁).2).2).2
      have h0 : (firstFrame b₁).isEmpty = decide (t₁.1 = 0) := by
        rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_iff, ← et1, decodeNat_eq_zero_iff]
      simp only [varRowOkRaw, firstFrame_delimit, afterFrame_delimit, h0]
      split_ifs with hv1
      · rw [all2_decode hpat hQ (Q := fun t₂ e₂ =>
          if decide (t₂.1 = 0) && decide (t₂.2 = t₁.2) then decide (e₂.2.2.2 = e₁.2.2.2) else true)]
        intro b₂ c₂ t₂ e₂ hb₂ hc₂
        obtain ⟨ht1', ht2'⟩ := decode_pair_fields hb₂
        have et1' : decodeNat (firstFrame b₂) = t₂.1 := Option.some.inj ht1'
        have et2' : decodeNat (afterFrame b₂) = t₂.2 := Option.some.inj ht2'
        have en2 : decodeNat (afterFrame (afterFrame (afterFrame c₂))) = e₂.2.2.2 :=
          Option.some.inj (decode_pair_fields (decode_pair_fields (decode_pair_fields hc₂).2).2).2
        have h0' : (firstFrame b₂).isEmpty = decide (t₂.1 = 0) := by
          rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_iff, ← et1', decodeNat_eq_zero_iff]
        simp only [varPairOkRaw, firstFrame_delimit, afterFrame_delimit, h0', et2', et2, en2, en1]
      · rfl
    obtain ⟨pt0, pts, hPtv⟩ := List.exists_cons_of_ne_nil hPtne
    have hPthd := decode_firstFrame_of_list (hPtv ▸ hPt)
    have hQn0 : decodeNat (afterFrame (afterFrame (afterFrame (firstFrame Qpat)))) = q0.2.2.2 :=
      Option.some.inj (decode_pair_fields (decode_pair_fields (decode_pair_fields hQhd).2).2).2
    have hPtn0 : decodeNat (afterFrame (afterFrame (afterFrame (firstFrame Ptgt)))) =
        (Ptv.headD (0, 0, [], 0)).2.2.2 := by
      rw [hPtv]; exact Option.some.inj
        (decode_pair_fields (decode_pair_fields (decode_pair_fields hPthd).2).2).2
    rw [hpatEntries, hvar, decodeNat_frameAt hcf, decodeNat_frameAt hcf, hQn0, hPtn0]
    rfl

private theorem verify_eq {x w : Bits} {iv : Inst} {cv : Cert}
    (hx : bitDecode x = some iv) (hw : bitDecode w = some cv) :
    verify (x, w) = check iv cv := by
  obtain ⟨g, ops, rawΓ, v, rawX, rawY⟩ := iv
  obtain ⟨⟨dagSize, D⟩, PΓ, Ptgt, Qpat, steps, cFinal⟩ := cv
  obtain ⟨hg, xr1⟩ := decode_pair_fields hx
  obtain ⟨hops, xr2⟩ := decode_pair_fields xr1
  obtain ⟨hΓ, xr3⟩ := decode_pair_fields xr2
  obtain ⟨hv, xr4⟩ := decode_pair_fields xr3
  obtain ⟨hX, hY⟩ := decode_pair_fields xr4
  obtain ⟨hdag, wr1⟩ := decode_pair_fields hw
  obtain ⟨hds, hD⟩ := decode_pair_fields hdag
  obtain ⟨hPΓ, wr2⟩ := decode_pair_fields wr1
  obtain ⟨hPt, wr3⟩ := decode_pair_fields wr2
  obtain ⟨hQ, wr4⟩ := decode_pair_fields wr3
  obtain ⟨hst, hcf⟩ := decode_pair_fields wr4
  have hPat : bitDecode (if hasVar rawX then
      firstFrame (afterFrame (afterFrame (afterFrame (afterFrame x))))
      else afterFrame (afterFrame (afterFrame (afterFrame (afterFrame x))))) =
      some (if hasVar rawX then rawX else rawY) := by
    split_ifs <;> assumption
  have hTgt : bitDecode (if hasVar rawX then
      afterFrame (afterFrame (afterFrame (afterFrame (afterFrame x))))
      else firstFrame (afterFrame (afterFrame (afterFrame (afterFrame x))))) =
      some (if hasVar rawX then rawY else rawX) := by
    split_ifs <;> assumption
  have hrel : all2 checkRelPairRaw (afterFrame (firstFrame w))
      (firstFrame (afterFrame (afterFrame x))) (firstFrame (afterFrame w)) =
      (decide (rawΓ.length = PΓ.length) &&
        (rawΓ.zip PΓ).all fun p =>
          checkGroundParse D p.1.1 p.2.1 && checkGroundParse D p.1.2 p.2.2) := by
    rw [all2_decode hΓ hPΓ (Q := fun p pp =>
      checkGroundParse D p.1 pp.1 && checkGroundParse D p.2 pp.2)]
    intro b c p pp hb hc
    obtain ⟨hb1, hb2⟩ := decode_pair_fields hb
    obtain ⟨hc1, hc2⟩ := decode_pair_fields hc
    rw [checkRelPairRaw, checkGroundParseRaw_eq hD hb1 hc1, checkGroundParseRaw_eq hD hb2 hc2]
  simp only [verify, check, hx, hw, Option.isSome_some, Bool.true_and, hasVarRaw_eq hX,
    hasVarRaw_eq hY, checkDagRaw_eq hg hops hds hD, hrel, checkGroundParseRaw_eq hD hTgt hPt]
  by_cases hpre : ((((hasVar rawX != hasVar rawY) && checkDag g ops dagSize D) &&
      (decide (rawΓ.length = PΓ.length) &&
        (rawΓ.zip PΓ).all fun p =>
          checkGroundParse D p.1.1 p.2.1 && checkGroundParse D p.1.2 p.2.2)) &&
      checkGroundParse D (if hasVar rawX then rawY else rawX) Ptgt) = true
  · simp only [hpre, Bool.true_and]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpre
    obtain ⟨⟨⟨-, -⟩, hΓlen, hΓall⟩, htgt_ok⟩ := hpre
    have hPΓne : ∀ p ∈ PΓ, p.1 ≠ [] ∧ p.2 ≠ [] := by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      have hmem : (rawΓ[k]'(by omega), PΓ[k]) ∈ rawΓ.zip PΓ := by
        have := List.getElem_mem (l := rawΓ.zip PΓ) (n := k) (by simp [hΓlen, hk])
        simpa using this
      obtain ⟨h1, h2⟩ := hΓall _ hmem
      simp only [checkGroundParse, Bool.and_eq_true] at h1 h2
      exact ⟨List.ne_nil_of_length_pos (isIndexed_iff.mp h1.1).2.1,
        List.ne_nil_of_length_pos (isIndexed_iff.mp h2.1).2.1⟩
    have hPtne : Ptgt ≠ [] := by
      simp only [checkGroundParse, Bool.and_eq_true] at htgt_ok
      exact List.ne_nil_of_length_pos (isIndexed_iff.mp htgt_ok.1).2.1
    rw [checkCongruenceRaw_eq hD hPΓ hPΓne hst hcf,
      checkPatternRaw_eq hD hv hcf hPt hPtne hPat hQ]
  · have hf : ((((hasVar rawX != hasVar rawY) && checkDag g ops dagSize D) &&
        (decide (rawΓ.length = PΓ.length) &&
          (rawΓ.zip PΓ).all fun p =>
            checkGroundParse D p.1.1 p.2.1 && checkGroundParse D p.1.2 p.2.2)) &&
        checkGroundParse D (if hasVar rawX then rawY else rawX) Ptgt) = false :=
      Bool.eq_false_iff.mpr hpre
    simp only [hf, Bool.false_and]

/-! ### Polynomial-time computability of `verify` -/

private theorem polyIndexedRaw (pad : Bits) {sent L : Bits → Bits}
    (hs : IsPolyTime sent) (hL : IsPolyTime L) :
    IsPolyTime fun s => indexedRaw pad (sent s) (L s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hstep : IsPolyTime fun s =>
      decide (decodeNat (encodeNat (decodeNat (firstFrame (firstFrame (afterFrame s))) +
        decodeNat [true])) = decodeNat (firstFrame (afterFrame (afterFrame s)))) :=
    polyNatEq (polyEncodeAdd ((g.comp f).comp f) (polyConst [true])) ((g.comp g).comp f)
  have hshift := (polyAppend hL ((polyPack hs (polyConst pad)).comp polyDelimit)).comp g
  exact combine Bool.and (combine Bool.and (polyNotB (hL.comp polyIsEmpty))
    ((hL.comp (f.comp f)).comp polyIsEmpty)) (polyAll2 hstep (polyConst []) hL hshift)

private theorem polySliceOkRaw {P entry : Bits → Bits} (hP : IsPolyTime P)
    (he : IsPolyTime entry) : IsPolyTime fun s => sliceOkRaw (P s) (entry s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hpos := he.comp f
  have hend := (he.comp g).comp f
  have hch := ((he.comp g).comp g).comp f
  have htot := ((hP.comp f).comp g).comp f
  have hstep : IsPolyTime fun s => frameLt (firstFrame (afterFrame s)) (firstFrame s) &&
      decide (decodeNat (firstFrame (afterFrame (frameAt (firstFrame (afterFrame s))
        (firstFrame s)))) = decodeNat (afterFrame (afterFrame s))) :=
    combine Bool.and (polyFrameLt (g.comp f) f)
      (polyNatEq (((polyFrameAt (g.comp f) f).comp g).comp f) (g.comp g))
  have hshift := (polyAppend hch (hend.comp polyDelimit)).comp g
  exact combine Bool.and (combine Bool.and (polyNatLt hpos hend) (polyNotB (polyNatLt htot hend)))
    (polyIteB (hch.comp polyIsEmpty)
      (polyNatEq (polyEncodeAdd hpos (polyConst [true])) hend)
      (combine Bool.and (polyNatEq (polyEncodeAdd hpos (polyConst [true])) (hch.comp f))
        (polyAll2 hstep hP hch hshift)))

private theorem polyCheckGroundParseRaw {D toks P : Bits → Bits} (hD : IsPolyTime D)
    (ht : IsPolyTime toks) (hP : IsPolyTime P) :
    IsPolyTime fun s => checkGroundParseRaw (D s) (toks s) (P s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hch_step : IsPolyTime fun s => frameLt (firstFrame (afterFrame s)) (firstFrame s) &&
      decide (decodeNat (afterFrame (afterFrame (afterFrame
        (frameAt (firstFrame (afterFrame s)) (firstFrame s))))) =
        decodeNat (afterFrame (afterFrame s))) :=
    combine Bool.and (polyFrameLt (g.comp f) f)
      (polyNatEq ((((polyFrameAt (g.comp f) f).comp g).comp g).comp g) (g.comp g))
  have hentry : IsPolyTime fun s =>
      groundEntryOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have hD' := f.comp f
    have hP' := f.comp g
    have htok := g.comp f
    have he := g.comp g
    have hch := ((he.comp g).comp g).comp f
    have hnode := ((he.comp g).comp g).comp g
    have hd := polyFrameAt hnode hD'
    exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polySliceOkRaw hP' he) (polyFrameLt hnode hD'))
      (polyNatEq (htok.comp f) (polyConst [true])))
      (polyNatEq (htok.comp g) ((hd.comp g).comp f)))
      (polyAll2 hch_step hP' hch (((hd.comp g).comp g).comp g))
  exact combine Bool.and (polyIndexedRaw [false, false] (((hP.comp f).comp g).comp f) hP)
    (polyAll2 hentry (polyPack hD hP) ht hP)

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := f.comp hu
  have hw := g.comp hu
  have hNat := polyDecodable_nat
  have hTok := polyDecodable_prod hNat hNat
  have hListNat := polyDecodable_list hNat
  have hListTok := polyDecodable_list hTok
  have hInst : PolyDecodable Inst :=
    polyDecodable_prod hNat (polyDecodable_prod hListNat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod hListTok hListTok))
      (polyDecodable_prod hNat (polyDecodable_prod hListTok hListTok))))
  have hDagNode : PolyDecodable DagNode :=
    polyDecodable_prod hNat (polyDecodable_prod hNat (polyDecodable_prod hNat hListNat))
  have hPE : PolyDecodable ParseEntry :=
    polyDecodable_prod hNat (polyDecodable_prod hNat (polyDecodable_prod hListNat hNat))
  have hListPE := polyDecodable_list hPE
  have hStep : PolyDecodable MergeStep :=
    polyDecodable_prod hListNat (polyDecodable_prod hNat hNat)
  have hCert : PolyDecodable Cert :=
    polyDecodable_prod (polyDecodable_prod hNat (polyDecodable_list hDagNode))
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hListPE hListPE))
        (polyDecodable_prod hListPE (polyDecodable_prod hListPE
          (polyDecodable_prod (polyDecodable_list hStep) hListNat))))
  have hHasVar {t : Bits → Bits} (ht : IsPolyTime t) : IsPolyTime fun s => hasVarRaw (t s) :=
    polyAnyF ((g.comp f).comp polyIsEmpty) (polyConst []) ht
  have hg := hx.comp f
  have hops := (hx.comp g).comp f
  have hrawΓ := ((hx.comp g).comp g).comp f
  have hv := (((hx.comp g).comp g).comp g).comp f
  have hrawX := ((((hx.comp g).comp g).comp g).comp g).comp f
  have hrawY := ((((hx.comp g).comp g).comp g).comp g).comp g
  have hdagSize := (hw.comp f).comp f
  have hD := (hw.comp f).comp g
  have hPΓ := (hw.comp g).comp f
  have hPtgt := ((hw.comp g).comp g).comp f
  have hQpat := (((hw.comp g).comp g).comp g).comp f
  have hsteps := ((((hw.comp g).comp g).comp g).comp g).comp f
  have hcFinal := ((((hw.comp g).comp g).comp g).comp g).comp g
  have hhx := hHasVar hrawX
  have hhy := hHasVar hrawY
  have hpat := polyIte hhx hrawX hrawY
  have htgt := polyIte hhx hrawY hrawX
  have hDagNodeOk : IsPolyTime fun s => dagNodeOkRaw (firstFrame s) (afterFrame s) := by
    have hg' := f.comp f
    have hops' := f.comp g
    have hidx := g.comp f
    have hsym := (g.comp g).comp f
    have hopIdx := ((g.comp g).comp g).comp f
    have hch := ((g.comp g).comp g).comp g
    exact combine Bool.and (polyAllF (polyNatLt g f) hidx hch)
      (polyIteB (polyNatLt hsym hg') (hch.comp polyIsEmpty)
        (combine Bool.and (combine Bool.and (polyFrameLt hopIdx hops')
          (polyNatEq (polyEncodeAdd hg' hopIdx) hsym))
          (polyFrameCountEq (polyFrameAt hopIdx hops') hch)))
  have hCheckDag := combine Bool.and (polyIndexedRaw [false, false] hdagSize hD)
    (polyAllF hDagNodeOk (polyPack hg hops) hD)
  have hRelPair : IsPolyTime fun s =>
      checkRelPairRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and (polyCheckGroundParseRaw f ((g.comp f).comp f) ((g.comp g).comp f))
      (polyCheckGroundParseRaw f ((g.comp f).comp g) ((g.comp g).comp g))
  have hStrictDec {c : Bits → Bits} (hc : IsPolyTime c) : IsPolyTime fun s => strictDecRaw (c s) :=
    polyAll2 (polyNatLt (g.comp g) (g.comp f)) (polyConst []) hc
      ((polyAppend hc (polyConst (delimit []))).comp g)
  have hAxHit : IsPolyTime fun s => axiomHitRaw (firstFrame s) (afterFrame s) := by
    have ha := f.comp f
    have hb := f.comp g
    have hnl := ((((g.comp f).comp f).comp g).comp g).comp g
    have hnr := ((((g.comp g).comp f).comp g).comp g).comp g
    exact combine Bool.or (combine Bool.and (polyNatEq hnl ha) (polyNatEq hnr hb))
      (combine Bool.and (polyNatEq hnl hb) (polyNatEq hnr ha))
  have hStepOk : IsPolyTime fun s =>
      stepOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have hD' := f.comp f
    have hPΓ' := f.comp g
    have hc := (g.comp f).comp f
    have hab := (g.comp f).comp g
    have ha := hab.comp f
    have hb := hab.comp g
    have hc' := (g.comp g).comp f
    have hda := polyFrameAt ha hD'
    have hdb := polyFrameAt hb hD'
    have hcongEq : IsPolyTime fun s =>
        decide (decodeNat (frameAt (firstFrame (afterFrame s)) (firstFrame s)) =
          decodeNat (frameAt (afterFrame (afterFrame s)) (firstFrame s))) :=
      polyNatEq (polyFrameAt (g.comp f) f) (polyFrameAt (g.comp g) f)
    have hcong := combine Bool.and (polyNatEq ((hda.comp g).comp f) ((hdb.comp g).comp f))
      (polyAll2 (P := fun c' u v => decide (decodeNat (frameAt u c') = decodeNat (frameAt v c')))
        hcongEq hc (((hda.comp g).comp g).comp g) (((hdb.comp g).comp g).comp g))
    have hmerge := polyAll2
      (P := fun cab x y =>
        if decide (decodeNat x = decodeNat (afterFrame cab)) then
          decide (decodeNat y = decodeNat (firstFrame cab))
        else decide (decodeNat y = decodeNat x))
      (polyIteB (polyNatEq (g.comp f) (f.comp g)) (polyNatEq (g.comp g) (f.comp f))
        (polyNatEq (g.comp g) (g.comp f)))
      (polyPack (polyFrameAt ha hc) (polyFrameAt hb hc)) hc hc'
    exact combine Bool.and (combine Bool.and (combine Bool.and (polyFrameLt ha hD')
      (polyFrameLt hb hD')) (combine Bool.or (polyAnyF hAxHit hab hPΓ') hcong)) hmerge
  have hTail := polyAppend hsteps ((polyPack hcFinal (polyConst [false])).comp polyDelimit)
  have hcFirst := (hTail.comp f).comp f
  have hCheckCong := combine Bool.and (combine Bool.and
    (polyAll2 (P := fun _ _ _ => true)
      (combine (fun _ _ => true) polyIsEmpty polyIsEmpty) (polyConst []) hcFirst hD)
    (hStrictDec hcFirst))
    (polyAll2 hStepOk (polyPack hD hPΓ) hsteps (hTail.comp g))
  have hPatEntry : IsPolyTime fun s =>
      patEntryOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have hD' := f.comp f
    have hv' := (f.comp g).comp f
    have hcf' := ((f.comp g).comp g).comp f
    have hQ' := ((f.comp g).comp g).comp g
    have htok := g.comp f
    have he := g.comp g
    have hch := ((he.comp g).comp g).comp f
    have hnode := ((he.comp g).comp g).comp g
    have hd := polyFrameAt hnode hD'
    have hchStep : IsPolyTime fun s =>
        frameLt (firstFrame (afterFrame s)) (firstFrame (firstFrame s)) &&
        decide (decodeNat (frameAt (afterFrame (afterFrame (afterFrame
          (frameAt (firstFrame (afterFrame s)) (firstFrame (firstFrame s))))))
          (afterFrame (firstFrame s))) =
          decodeNat (frameAt (afterFrame (afterFrame s)) (afterFrame (firstFrame s)))) :=
      combine Bool.and (polyFrameLt (g.comp f) (f.comp f))
        (polyNatEq (polyFrameAt ((((polyFrameAt (g.comp f) (f.comp f)).comp g).comp g).comp g)
          (f.comp g)) (polyFrameAt (g.comp g) (f.comp g)))
    exact combine Bool.and (combine Bool.and (polySliceOkRaw hQ' he) (polyFrameLt hnode hD'))
      (polyIteB ((htok.comp f).comp polyIsEmpty)
        (combine Bool.and (polyNatLt (htok.comp g) hv') (hch.comp polyIsEmpty))
        (combine Bool.and (combine Bool.and (polyNatEq (htok.comp f) (polyConst [true]))
          (polyNatEq (htok.comp g) ((hd.comp g).comp f)))
          (polyAll2 hchStep (polyPack hQ' hcf') hch (((hd.comp g).comp g).comp g))))
  have hVarPair : IsPolyTime fun s =>
      varPairOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyIteB (combine Bool.and (((g.comp f).comp f).comp polyIsEmpty)
        (polyNatEq ((g.comp f).comp g) (f.comp f)))
      (polyNatEq ((((g.comp g).comp g).comp g).comp g) (f.comp g))
      (combine (fun _ _ => true) polyIsEmpty polyIsEmpty)
  have hVarRow : IsPolyTime fun s =>
      varRowOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyIteB (((g.comp f).comp f).comp polyIsEmpty)
      (polyAll2 hVarPair (polyPack ((g.comp f).comp g) ((((g.comp g).comp g).comp g).comp g))
        (f.comp f) (f.comp g))
      (combine (fun _ _ => true) polyIsEmpty polyIsEmpty)
  have hCheckPat := combine Bool.and (combine Bool.and (combine Bool.and
    (polyIndexedRaw [false, false] (((hQpat.comp f).comp g).comp f) hQpat)
    (polyAll2 hPatEntry (polyPack hD (polyPack hv (polyPack hcFinal hQpat))) hpat hQpat))
    (polyAll2 hVarRow (polyPack hpat hQpat) hpat hQpat))
    (polyNatEq (polyFrameAt ((((hQpat.comp f).comp g).comp g).comp g) hcFinal)
      (polyFrameAt ((((hPtgt.comp f).comp g).comp g).comp g) hcFinal))
  have hall := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (hInst _ hx) (hCert _ hw))
      (combine (· != ·) hhx hhy)) hCheckDag) (polyAll2 hRelPair hD hrawΓ hPΓ))
    (polyCheckGroundParseRaw hD htgt hPtgt)) hCheckCong) hCheckPat
  refine polyFromRaw hall fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify, checkDagRaw, checkCongruenceRaw, checkPatternRaw]

/-! ### Polynomial certificate size bound -/

private theorem nat_size_le_of_decode {b : Bits} {n : ℕ} (h : bitDecode b = some n) :
    n.size ≤ b.length + 1 := by
  have e : decodeNat b = n := Option.some.inj h
  rw [← e, ← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le b

private theorem tok_snd_size_le_of_decode {b : Bits} {ts : List Tok}
    (h : bitDecode b = some ts) {tok : Tok} (ht : tok ∈ ts) : tok.2.size ≤ b.length + 1 := by
  change (undelimitBlocks b).bind (List.mapM bitDecode) = some ts at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hfa := List.mapM_eq_some_iff_forall₂.mp hm
  rw [blocks_decode_sound hb]
  clear h hb hm
  induction hfa with
  | nil => simp at ht
  | cons hd _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp ht with rfl | ht'
    · obtain ⟨_, p2, rfl, _, hp2⟩ := decoded_pair_parts hd
      have h2 := nat_size_le_of_decode hp2
      simp only [List.length_append, length_delimit]
      omega
    · have := ih ht'
      omega

private theorem tok_pair_list_snd_size_le {b : Bits} {rs : List (List Tok × List Tok)}
    (h : bitDecode b = some rs) {tok : Tok} (ht : tok ∈ rs.flatMap fun p => p.1 ++ p.2) :
    tok.2.size ≤ b.length + 1 := by
  change (undelimitBlocks b).bind (List.mapM bitDecode) = some rs at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hfa := List.mapM_eq_some_iff_forall₂.mp hm
  rw [blocks_decode_sound hb]
  clear h hb hm
  induction hfa with
  | nil => simp at ht
  | cons hd _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
    simp only [List.flatMap_cons, List.mem_append] at ht
    rcases ht with (ht1 | ht2) | ht'
    · obtain ⟨b1, b2, rfl, h1, _⟩ := decoded_pair_parts hd
      have := tok_snd_size_le_of_decode h1 ht1
      simp only [List.length_append, length_delimit]; omega
    · obtain ⟨b1, b2, rfl, _, h2⟩ := decoded_pair_parts hd
      have := tok_snd_size_le_of_decode h2 ht2
      simp only [List.length_append, length_delimit]; omega
    · have := ih ht'; omega

private theorem inst_decode_bounds {x : Bits} {g v : ℕ} {ops : List ℕ}
    {rawΓ : List (List Tok × List Tok)} {rawX rawY : List Tok}
    (hx : bitDecode (α := Inst) x = some (g, ops, rawΓ, v, rawX, rawY)) :
    ops.length ≤ x.length ∧ rawΓ.length ≤ x.length ∧
    (rawΓ.map fun p => p.1.length + p.2.length).sum + rawX.length + rawY.length ≤ x.length ∧
    (∀ tok ∈ (rawΓ.flatMap fun p => p.1 ++ p.2) ++ rawX ++ rawY, tok.2.size ≤ x.length + 1) := by
  obtain ⟨pg, r1, rfl, _, hr1⟩ := decoded_pair_parts hx
  obtain ⟨pops, r2, rfl, hops, hr2⟩ := decoded_pair_parts hr1
  obtain ⟨pΓ, r3, rfl, hΓ, hr3⟩ := decoded_pair_parts hr2
  obtain ⟨pv, r4, rfl, _, hr4⟩ := decoded_pair_parts hr3
  obtain ⟨pX, pY, rfl, hX, hY⟩ := decoded_pair_parts hr4
  have hops_le : ops.length ≤ pops.length := decoded_list_length_le hops
  have hΓ_len : rawΓ.length ≤ pΓ.length := decoded_list_length_le hΓ
  have hX_le : rawX.length ≤ pX.length := decoded_list_length_le hX
  have hY_le : rawY.length ≤ pY.length := decoded_list_length_le hY
  have hΓ_sum : (rawΓ.map fun p => p.1.length + p.2.length).sum ≤ pΓ.length := by
    apply sum_le_of_decode (fun p : List Tok × List Tok => p.1.length + p.2.length) _ hΓ
    intro b p hb
    obtain ⟨b1, b2, rfl, h1, h2⟩ := decoded_pair_parts hb
    have l1 := decoded_list_length_le h1
    have l2 := decoded_list_length_le h2
    simp only [List.length_append, length_delimit]
    omega
  have hlen_all : pops.length + pΓ.length + pX.length + pY.length ≤
      (delimit pg ++ (delimit pops ++ (delimit pΓ ++
        (delimit pv ++ (delimit pX ++ pY))))).length := by
    simp only [List.length_append, length_delimit]
    omega
  refine ⟨by omega, by omega, by omega, fun tok htok => ?_⟩
  simp only [List.mem_append] at htok
  rcases htok with (h1 | h2) | h3
  · have := tok_pair_list_snd_size_le hΓ h1; omega
  · have := tok_snd_size_le_of_decode hX h2; omega
  · have := tok_snd_size_le_of_decode hY h3; omega

private theorem list_encode_length_le {α : Type} [BitstringEncoding α] (as : List α) (B : ℕ)
    (h : ∀ a ∈ as, (bitEncode a).length ≤ B) :
    (bitEncode as).length ≤ as.length * (2 * B + 1) := by
  induction as with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have ht := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    change (delimit (bitEncode a) ++ bitEncode as).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem size_le_of_le {a L : ℕ} (h : a ≤ L) : a.size ≤ L + 1 :=
  Nat.size_le.mpr (lt_of_le_of_lt h ((Nat.lt_succ_self L).trans Nat.lt_two_pow_self))

private theorem parseEntry_encode_le {e : ParseEntry} {L : ℕ}
    (h1 : e.1 ≤ L) (h2 : e.2.1 ≤ L) (h3 : e.2.2.1.length ≤ L)
    (h4 : ∀ c ∈ e.2.2.1, c ≤ L) (h5 : e.2.2.2 ≤ L) :
    (bitEncode e).length ≤ 14 * (L + 1) ^ 2 := by
  obtain ⟨p, ep, ch, nd⟩ := e
  dsimp only at h1 h2 h3 h4 h5
  have hc := bounded_nat_list_encode_length_le ch (L + 1) (by omega) fun c hc => by
    have := h4 c hc; omega
  have hp := size_le_of_le h1
  have hep := size_le_of_le h2
  have hnd := size_le_of_le h5
  change (delimit (bitEncode p) ++ (delimit (bitEncode ep) ++
    (delimit (bitEncode ch) ++ bitEncode nd))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

private theorem parseList_encode_le {P : List ParseEntry} {L : ℕ}
    (h : ∀ e ∈ P, e.1 ≤ L ∧ e.2.1 ≤ L ∧ e.2.2.1.length ≤ L ∧
      (∀ c ∈ e.2.2.1, c ≤ L) ∧ e.2.2.2 ≤ L) :
    (bitEncode P).length ≤ P.length * (29 * (L + 1) ^ 2) := by
  have h1 := list_encode_length_le P (14 * (L + 1) ^ 2) fun e he => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := h e he
    exact parseEntry_encode_le a1 a2 a3 a4 a5
  have h2 : 2 * (14 * (L + 1) ^ 2) + 1 ≤ 29 * (L + 1) ^ 2 := by
    have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L)
    omega
  exact h1.trans (Nat.mul_le_mul_left _ h2)

private theorem cert_length_le {L : ℕ} {cert : Cert}
    (hdsize : cert.1.1 = cert.1.2.length)
    (hDlen : cert.1.2.length ≤ L)
    (hDmem : ∀ d ∈ cert.1.2, d.1 ≤ L ∧ d.2.1.size ≤ L + 1 ∧ d.2.2.1 ≤ L ∧
      d.2.2.2.length ≤ L ∧ ∀ c ∈ d.2.2.2, c ≤ L)
    (hPΓlen : cert.2.1.length ≤ L)
    (hPΓsum : (cert.2.1.map fun p => p.1.length + p.2.length).sum ≤ L)
    (hPΓmem : ∀ p ∈ cert.2.1,
      (∀ e ∈ p.1, e.1 ≤ L ∧ e.2.1 ≤ L ∧ e.2.2.1.length ≤ L ∧ (∀ c ∈ e.2.2.1, c ≤ L) ∧ e.2.2.2 ≤ L) ∧
      (∀ e ∈ p.2, e.1 ≤ L ∧ e.2.1 ≤ L ∧ e.2.2.1.length ≤ L ∧ (∀ c ∈ e.2.2.1, c ≤ L) ∧ e.2.2.2 ≤ L))
    (hPtlen : cert.2.2.1.length ≤ L)
    (hPtmem : ∀ e ∈ cert.2.2.1, e.1 ≤ L ∧ e.2.1 ≤ L ∧ e.2.2.1.length ≤ L ∧
      (∀ c ∈ e.2.2.1, c ≤ L) ∧ e.2.2.2 ≤ L)
    (hQlen : cert.2.2.2.1.length ≤ L)
    (hQmem : ∀ e ∈ cert.2.2.2.1, e.1 ≤ L ∧ e.2.1 ≤ L ∧ e.2.2.1.length ≤ L ∧
      (∀ c ∈ e.2.2.1, c ≤ L) ∧ e.2.2.2 ≤ L)
    (hstlen : cert.2.2.2.2.1.length ≤ L)
    (hstmem : ∀ st ∈ cert.2.2.2.2.1, st.1.length ≤ L ∧ (∀ a ∈ st.1, a ≤ L) ∧
      st.2.1 ≤ L ∧ st.2.2 ≤ L)
    (hcflen : cert.2.2.2.2.2.length ≤ L)
    (hcfmem : ∀ a ∈ cert.2.2.2.2.2, a ≤ L) :
    (bitEncode cert).length ≤ (Polynomial.C 500 * (Polynomial.X + 1) ^ 3).eval L := by
  obtain ⟨⟨dagSize, D⟩, PΓ, Ptgt, Qpat, steps, cFinal⟩ := cert
  dsimp only at hdsize hDlen hDmem hPΓlen hPΓsum hPΓmem hPtlen hPtmem hQlen hQmem
  dsimp only at hstlen hstmem hcflen hcfmem
  have hM1 : 1 ≤ L + 1 := by omega
  have hM2 : L + 1 ≤ (L + 1) ^ 2 := by nlinarith
  have hM3 : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := by nlinarith
  have hD_enc : (bitEncode (dagSize, D)).length ≤ 28 * (L + 1) ^ 3 := by
    have hDn : (bitEncode D).length ≤ 25 * (L + 1) ^ 3 := by
      have h1 := list_encode_length_le D (12 * (L + 1) ^ 2) fun d hd => by
        obtain ⟨idx, sym, opIdx, ch⟩ := d
        obtain ⟨a1, a2, a3, a4, a5⟩ := hDmem _ hd
        dsimp only at a1 a2 a3 a4 a5
        have hc := bounded_nat_list_encode_length_le ch (L + 1) (by omega) fun c hc => by
          have := a5 c hc; omega
        have hidx := size_le_of_le a1
        have hop := size_le_of_le a3
        change (delimit (bitEncode idx) ++ (delimit (bitEncode sym) ++
          (delimit (bitEncode opIdx) ++ bitEncode ch))).length ≤ _
        simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
        nlinarith
      have h2 : 2 * (12 * (L + 1) ^ 2) + 1 ≤ 25 * (L + 1) ^ 2 := by omega
      calc (bitEncode D).length ≤ D.length * (2 * (12 * (L + 1) ^ 2) + 1) := h1
        _ ≤ (L + 1) * (25 * (L + 1) ^ 2) := Nat.mul_le_mul (by omega) h2
        _ = 25 * (L + 1) ^ 3 := by ring
    have hds : dagSize.size ≤ L + 1 := size_le_of_le (by omega)
    change (delimit (bitEncode dagSize) ++ bitEncode D).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have hPΓ_enc : (bitEncode PΓ).length ≤ 120 * (L + 1) ^ 3 := by
    have hsum_enc : ∀ (ps : List (List ParseEntry × List ParseEntry)),
        (∀ p ∈ ps,
          (∀ e ∈ p.1, e.1 ≤ L ∧ e.2.1 ≤ L ∧ e.2.2.1.length ≤ L ∧
            (∀ c ∈ e.2.2.1, c ≤ L) ∧ e.2.2.2 ≤ L) ∧
          (∀ e ∈ p.2, e.1 ≤ L ∧ e.2.1 ≤ L ∧ e.2.2.1.length ≤ L ∧
            (∀ c ∈ e.2.2.1, c ≤ L) ∧ e.2.2.2 ≤ L)) →
        (bitEncode ps).length ≤
          116 * (L + 1) ^ 2 * (ps.map fun p => p.1.length + p.2.length).sum + 3 * ps.length := by
      intro ps
      induction ps with
      | nil => intro _; exact Nat.zero_le _
      | cons p ps ih =>
        intro hps
        obtain ⟨h1, h2⟩ := hps p List.mem_cons_self
        have ht := ih fun q hq => hps q (List.mem_cons_of_mem _ hq)
        have e1 := parseList_encode_le h1
        have e2 := parseList_encode_le h2
        change (delimit (delimit (bitEncode p.1) ++ bitEncode p.2) ++ bitEncode ps).length ≤ _
        simp only [List.length_append, length_delimit, List.map_cons, List.sum_cons,
          List.length_cons]
        have hstep : 2 * (2 * (bitEncode p.1).length + 1 + (bitEncode p.2).length) + 1 ≤
            116 * (L + 1) ^ 2 * (p.1.length + p.2.length) + 3 := by nlinarith
        have hmul : 116 * (L + 1) ^ 2 * (p.1.length + p.2.length +
            (ps.map fun q => q.1.length + q.2.length).sum) =
            116 * (L + 1) ^ 2 * (p.1.length + p.2.length) +
            116 * (L + 1) ^ 2 * (ps.map fun q => q.1.length + q.2.length).sum := by ring
        omega
    have h1 := hsum_enc PΓ hPΓmem
    have h2 : 116 * (L + 1) ^ 2 * (PΓ.map fun p => p.1.length + p.2.length).sum ≤
        116 * (L + 1) ^ 3 := by
      calc 116 * (L + 1) ^ 2 * (PΓ.map fun p => p.1.length + p.2.length).sum
          ≤ 116 * (L + 1) ^ 2 * (L + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = 116 * (L + 1) ^ 3 := by ring
    omega
  have hPt_enc : (bitEncode Ptgt).length ≤ 29 * (L + 1) ^ 3 := by
    calc (bitEncode Ptgt).length ≤ Ptgt.length * (29 * (L + 1) ^ 2) := parseList_encode_le hPtmem
      _ ≤ (L + 1) * (29 * (L + 1) ^ 2) := Nat.mul_le_mul_right _ (by omega)
      _ = 29 * (L + 1) ^ 3 := by ring
  have hQ_enc : (bitEncode Qpat).length ≤ 29 * (L + 1) ^ 3 := by
    calc (bitEncode Qpat).length ≤ Qpat.length * (29 * (L + 1) ^ 2) := parseList_encode_le hQmem
      _ ≤ (L + 1) * (29 * (L + 1) ^ 2) := Nat.mul_le_mul_right _ (by omega)
      _ = 29 * (L + 1) ^ 3 := by ring
  have hst_enc : (bitEncode steps).length ≤ 23 * (L + 1) ^ 3 := by
    have h1 := list_encode_length_le steps (11 * (L + 1) ^ 2) fun st hst => by
      obtain ⟨c, a, b⟩ := st
      obtain ⟨a1, a2, a3, a4⟩ := hstmem _ hst
      dsimp only at a1 a2 a3 a4
      have hc := bounded_nat_list_encode_length_le c (L + 1) (by omega) fun x hx => by
        have := a2 x hx; omega
      have ha := size_le_of_le a3
      have hb := size_le_of_le a4
      change (delimit (bitEncode c) ++ (delimit (bitEncode a) ++ bitEncode b)).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      nlinarith
    have h2 : 2 * (11 * (L + 1) ^ 2) + 1 ≤ 23 * (L + 1) ^ 2 := by omega
    calc (bitEncode steps).length ≤ steps.length * (2 * (11 * (L + 1) ^ 2) + 1) := h1
      _ ≤ (L + 1) * (23 * (L + 1) ^ 2) := Nat.mul_le_mul (by omega) h2
      _ = 23 * (L + 1) ^ 3 := by ring
  have hcf_enc : (bitEncode cFinal).length ≤ 3 * (L + 1) ^ 3 := by
    have h1 := bounded_nat_list_encode_length_le cFinal (L + 1) (by omega) fun x hx => by
      have := hcfmem x hx; omega
    nlinarith
  change (delimit (bitEncode (dagSize, D)) ++ (delimit (bitEncode PΓ) ++
    (delimit (bitEncode Ptgt) ++ (delimit (bitEncode Qpat) ++
    (delimit (bitEncode steps) ++ bitEncode cFinal))))).length ≤ _
  simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  omega

/-- **MATCHING FOR FINITELY PRESENTED ALGEBRAS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem matchingForFinitelyPresentedAlgebras_mem_NP :
    matchingForFinitelyPresentedAlgebrasDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 500 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [matchingForFinitelyPresentedAlgebrasDec, hx, verify]
  | some i =>
    simp only [matchingForFinitelyPresentedAlgebrasDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨g, ops, rawΓ, v, rawX, rawY⟩ := i
      obtain ⟨hops_le, hΓlen_le, htot_le, htok_size⟩ := inst_decode_bounds hx
      obtain ⟨cert, hchk, hbounds⟩ := check_complete hw hf
      obtain ⟨⟨dagSize, D⟩, PΓ, Ptgt, Qpat, steps, cFinal⟩ := cert
      dsimp only at hbounds
      obtain ⟨hdsize, hDlen, hDmem, hPΓlen, hPΓsum, hPΓmem, hPtlen, hPtmem,
        hQlen, hQmem, hstlen, hstmem, hcflen, hcfmem⟩ := hbounds
      refine ⟨bitEncode ((dagSize, D), PΓ, Ptgt, Qpat, steps, cFinal), ?_, ?_⟩
      · refine cert_length_le hdsize (hDlen.trans htot_le) ?_ (hPΓlen ▸ hΓlen_le)
          (hPΓsum.trans htot_le) ?_ (hPtlen.trans htot_le) ?_ (hQlen.trans htot_le) ?_
          (hstlen.trans htot_le) ?_ (hcflen.trans htot_le) fun a ha => (hcfmem a ha).trans htot_le
        · intro d hd
          obtain ⟨a1, a2, a3, a4, tok, htok, hsym⟩ := hDmem d hd
          exact ⟨a1.trans htot_le, hsym ▸ htok_size tok htok, a2.trans hops_le,
            a3.trans htot_le, fun c hc => (a4 c hc).trans htot_le⟩
        · intro p hp
          obtain ⟨h1, h2⟩ := hPΓmem p hp
          exact ⟨fun e he => by
              obtain ⟨a1, a2, a3, a4, a5⟩ := h1 e he
              exact ⟨a1.trans htot_le, a2.trans htot_le, a3.trans htot_le,
                fun c hc => (a4 c hc).trans htot_le, a5.trans htot_le⟩,
            fun e he => by
              obtain ⟨a1, a2, a3, a4, a5⟩ := h2 e he
              exact ⟨a1.trans htot_le, a2.trans htot_le, a3.trans htot_le,
                fun c hc => (a4 c hc).trans htot_le, a5.trans htot_le⟩⟩
        · intro e he
          obtain ⟨a1, a2, a3, a4, a5⟩ := hPtmem e he
          exact ⟨a1.trans htot_le, a2.trans htot_le, a3.trans htot_le,
            fun c hc => (a4 c hc).trans htot_le, a5.trans htot_le⟩
        · intro e he
          obtain ⟨a1, a2, a3, a4, a5⟩ := hQmem e he
          exact ⟨a1.trans htot_le, a2.trans htot_le, a3.trans htot_le,
            fun c hc => (a4 c hc).trans htot_le, a5.trans htot_le⟩
        · intro st hst
          obtain ⟨a1, a2, a3, a4⟩ := hstmem st hst
          exact ⟨a1.trans htot_le, fun a ha => (a2 a ha).trans htot_le,
            a3.trans htot_le, a4.trans htot_le⟩
      · rw [verify_eq hx (bitDecode_bitEncode _)]
        exact hchk
    · rintro ⟨w, -, hv⟩
      have hw_some : (bitDecode (α := Cert) w).isSome = true := by
        simp only [verify, Bool.and_eq_true] at hv
        exact hv.1.1.1.1.1.1.2
      obtain ⟨cert, hcert⟩ := Option.isSome_iff_exists.mp hw_some
      rw [verify_eq hx hcert] at hv
      exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MatchingForFinitelyPresentedAlgebras
