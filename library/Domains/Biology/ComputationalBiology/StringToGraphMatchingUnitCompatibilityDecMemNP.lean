/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
public import Domains.Biology.ComputationalBiology.StringToGraphMatching
public import Mathlib.Computability.Partrec
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatPair

/-!
# Compatibility with labels of length one is in NP

`WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted.unitCompatibilityDec_mem_NP`
uses a certificate recording one vertex and one query symbol per position. The verifier checks
the input format, vertex bounds, consecutive arcs, query symbols, and agreement of symbols at
repeated vertices. Framed list checks and binary comparisons give polynomial verification time.

## Reference

* R. Dondi, G. Mauri and I. Zoppis, *Complexity issues of string to graph approximate
  matching*, extended version of a LATA 2020 paper, arXiv:2001.01961 (2020), Section 3.1, Theorem 1.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted

open Domains.Biology.ComputationalBiology.StringToGraphMatching
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open Computability (decodeNat)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)

/-! ### The framed verifier -/

private def endpointsIn (n edge : Bits) : Bool :=
  decide (decodeNat (firstFrame edge) < decodeNat n) &&
    decide (decodeNat (afterFrame edge) < decodeNat n)

-- Repeated visits must assign the same symbol to their shared vertex.
private def consistentVisits (rows : Bits) : Bool :=
  allF (fun visits a => allF (fun u v =>
    decide (decodeNat (afterFrame u) = decodeNat (afterFrame v)) ||
      !decide (decodeNat (firstFrame u) = decodeNat (firstFrame v))) a visits) rows rows

private def matchesArc (ab edge : Bits) : Bool :=
  decide (decodeNat (firstFrame ab) = decodeNat (firstFrame edge)) &&
    decide (decodeNat (afterFrame ab) = decodeNat (afterFrame edge))

-- The extra vertex n can occur only in the two boundary rows. Padding on opposite ends
-- lets the lockstep check inspect all the consecutive pairs, including for the empty path.
private def stepAllowed (context a b : Bits) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame context)) ||
    decide (decodeNat (firstFrame b) = decodeNat (firstFrame context)) ||
    anyF matchesArc (delimit (firstFrame a) ++ firstFrame b) (afterFrame context)

private def queryMatches (_ : Bits) (row symbol : Bits) : Bool :=
  decide (decodeNat (afterFrame row) = decodeNat symbol)

private def validUnitGraph (n edges labels : Bits) : Bool :=
  (frameCountEq n labels && allF endpointsIn n edges) && allF frameCountEq [true] labels

private def pathChecks (n edges query rows : Bits) : Bool :=
  let boundary := delimit (delimit n)
  (allF (fun size row => decide (decodeNat (firstFrame row) < decodeNat size)) n rows &&
    all2 queryMatches [] rows query) &&
    (all2 stepAllowed (delimit n ++ edges) (boundary ++ rows) (rows ++ boundary) &&
      consistentVisits rows)

private def acceptsPath (input visits : Bits) : Bool :=
  let n := firstFrame input
  let graph := afterFrame input
  let edges := firstFrame graph
  let strings := afterFrame graph
  ((bitDecode (α := CompatibilityInstance ℕ) input).isSome &&
    (bitDecode (α := List (ℕ × ℕ)) visits).isSome) &&
    (validUnitGraph n edges (firstFrame strings) && pathChecks n edges (afterFrame strings) visits)

private theorem polyValidUnitGraph {n edges labels : Bits → Bits}
    (hn : IsPolyTime n) (he : IsPolyTime edges) (hl : IsPolyTime labels) :
    IsPolyTime fun s => validUnitGraph (n s) (edges s) (labels s) := by
  have ends : IsPolyTime fun s => endpointsIn (firstFrame s) (afterFrame s) :=
    IsPolyTime.combine Bool.and
      (polyNatLt (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
      (polyNatLt (polyAfterFrame.comp polyAfterFrame) polyFirstFrame)
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (polyFrameCountEq hn hl) (polyAllF ends hn he))
    (polyAllF (P := frameCountEq) (polyFrameCountEq polyFirstFrame polyAfterFrame)
      (polyConst [true]) hl)

private theorem polyStepAllowed : IsPolyTime fun s =>
    stepAllowed (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  let first := polyFirstFrame
  let rest := polyAfterFrame
  have left := (rest.comp first).comp first
  have right := (rest.comp rest).comp first
  have arc : IsPolyTime fun s => matchesArc (firstFrame s) (afterFrame s) :=
    IsPolyTime.combine Bool.and (polyNatEq (first.comp first) (rest.comp first))
      (polyNatEq (first.comp rest) (rest.comp rest))
  exact IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.or (polyNatEq left (first.comp first))
      (polyNatEq right (first.comp first)))
    (polyAnyF arc (polyPack left right) (first.comp rest))

private theorem polyPathChecks {n edges query rows : Bits → Bits}
    (hn : IsPolyTime n) (he : IsPolyTime edges) (hq : IsPolyTime query) (hr : IsPolyTime rows) :
    IsPolyTime fun s => pathChecks (n s) (edges s) (query s) (rows s) := by
  let first := polyFirstFrame
  let rest := polyAfterFrame
  have boundary := (hn.comp polyDelimit).comp polyDelimit
  have agreement : IsPolyTime fun s => consistentVisits (rows s) := by
    unfold consistentVisits
    refine polyAllF ?_ hr hr
    refine polyAllF ?_ rest first
    exact IsPolyTime.combine (fun symbols vertices => symbols || !vertices)
      (polyNatEq (first.comp rest) (rest.comp rest))
      (polyNatEq (first.comp first) (rest.comp first))
  refine IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and ?_ ?_)
    (IsPolyTime.combine Bool.and ?_ agreement)
  · exact polyAllF (P := fun size row => decide (decodeNat (firstFrame row) < decodeNat size))
      (polyNatLt (rest.comp first) first) hn hr
  · exact polyAll2 (P := queryMatches) (polyNatEq ((rest.comp first).comp rest) (rest.comp rest))
      (polyConst []) hr hq
  · exact polyAll2 polyStepAllowed (polyPack hn he)
      (polyAppend boundary hr) (polyAppend hr boundary)

private theorem polyAcceptsPath : IsPolyTime (Function.uncurry acceptsPath) := by
  have unpack : IsPolyTime unframeBits := polyBlocks _ _ _
  have input := polyFirstFrame.comp unpack
  have visits := polyAfterFrame.comp unpack
  have n := input.comp polyFirstFrame
  have graph := input.comp polyAfterFrame
  have edges := graph.comp polyFirstFrame
  have strings := graph.comp polyAfterFrame
  have instanceFormat : PolyDecodable (CompatibilityInstance ℕ) := by
    repeat first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  have visitsFormat := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  apply polyFromRaw (IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (instanceFormat _ input) (visitsFormat _ visits))
    (IsPolyTime.combine Bool.and (polyValidUnitGraph n edges (strings.comp polyFirstFrame))
      (polyPathChecks n edges (strings.comp polyAfterFrame) visits)))
  intro ⟨x, w⟩
  have encoded : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [encoded, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, Function.uncurry_apply_pair, acceptsPath]

/-! ### Correctness on decoded inputs -/

private theorem rowOfDecode {b : Bits} {r : ℕ × ℕ} (h : bitDecode b = some r) :
    decodeNat (firstFrame b) = r.1 ∧ decodeNat (afterFrame b) = r.2 := by
  have hs := decode_pair_fields (a := r.1) (b := r.2) h
  exact ⟨Option.some.inj hs.1, Option.some.inj hs.2⟩

private theorem decodeAppendFrame {α : Type} [MetaMathlibExt.BitstringEncoding α]
    {xs b : Bits} {as : List α} {a : α} (hx : bitDecode xs = some as)
    (hb : bitDecode b = some a) :
    bitDecode (xs ++ delimit b) = some (as ++ [a]) := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some as at hx
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hx
  rw [blocks_decode_sound hbs]
  have he : (bs.map delimit).flatten ++ delimit b = ((bs ++ [b]).map delimit).flatten := by simp
  rw [he]
  change (undelimitBlocks ((bs ++ [b]).map delimit).flatten).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit]
  simp [List.mapM_append, hm, hb]

private theorem decodedChain {nBits edges w : Bits} {n : ℕ} {es rows : List (ℕ × ℕ)}
    (hn : decodeNat nBits = n) (he : bitDecode edges = some es)
    (hw : bitDecode w = some rows) (hv : ∀ r ∈ rows, r.1 < n) :
    all2 stepAllowed (delimit nBits ++ edges)
        (delimit (delimit nBits) ++ w) (w ++ delimit (delimit nBits)) = true ↔
      rows.IsChain (fun a b => (a.1, b.1) ∈ es) := by
  have hp : bitDecode (delimit nBits) = some ((n, 0) : ℕ × ℕ) := by
    have h := undelimit_delimit nBits []
    rw [List.append_nil] at h
    rw [NatPair.decode_pair_nat, h]
    change some (decodeNat nBits, 0) = some (n, 0)
    rw [hn]
  have hleft : bitDecode (delimit (delimit nBits) ++ w) = some ((n, 0) :: rows) := by
    rw [decode_list_delimit, hp, hw]
    rfl
  let R (a b : ℕ × ℕ) : Prop := a.1 = n ∨ b.1 = n ∨ (a.1, b.1) ∈ es
  have hstep : ∀ aBits bBits a b, bitDecode aBits = some a → bitDecode bBits = some b →
      stepAllowed (delimit nBits ++ edges) aBits bBits = decide (R a b) := by
    intro aBits bBits a b ha hb
    obtain ⟨ha, _⟩ := rowOfDecode ha
    obtain ⟨hb, _⟩ := rowOfDecode hb
    have hmem := anyF_decode (c := delimit (firstFrame aBits) ++ firstFrame bBits)
      (P := matchesArc)
      (Q := fun e : ℕ × ℕ => decide ((a.1, b.1) = e)) he (by
        intro eBits e h
        obtain ⟨h₁, h₂⟩ := rowOfDecode h
        simp [matchesArc, ha, hb, h₁, h₂, Prod.ext_iff, Bool.decide_and])
    simp only [stepAllowed, firstFrame_delimit, afterFrame_delimit, hn, ha, hb, hmem]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, R]
    simp [eq_comm, or_assoc]
  have hpadded : ((n, 0) :: rows ++ [(n, 0)]).IsChain R ↔ rows.IsChain R := by
    rw [List.cons_append, List.isChain_cons, List.isChain_append]
    simp [R]
  have hcheck : all2 stepAllowed (delimit nBits ++ edges)
      (delimit (delimit nBits) ++ w) (w ++ delimit (delimit nBits)) = true ↔
      ((n, 0) :: rows ++ [(n, 0)]).IsChain R := by
    rw [all2_decode hleft (decodeAppendFrame hw hp) hstep,
      List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Prod.forall]
  rw [hcheck, hpadded]
  exact ⟨List.IsChain.imp_of_mem_imp (fun a b ha hb h =>
      h.resolve_left (Nat.ne_of_lt (hv a ha)) |>.resolve_left (Nat.ne_of_lt (hv b hb))),
    List.IsChain.imp (fun _ _ h => Or.inr (Or.inr h))⟩

private theorem decodedSymbols {w q : Bits} {rows : List (ℕ × ℕ)} {s : List ℕ}
    (hw : bitDecode w = some rows) (hq : bitDecode q = some s) :
    all2 queryMatches [] w q = true ↔ rows.map Prod.snd = s := by
  rw [all2_decode hw hq (Q := fun a b => decide (a.2 = b)) (by
    intro aBits bBits a b ha hb
    simp [queryMatches, (rowOfDecode ha).2, (Option.some.inj hb : decodeNat bBits = b)])]
  conv_rhs => rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]

private theorem decodedAgreement {w : Bits} {rows : List (ℕ × ℕ)}
    (hw : bitDecode w = some rows) :
    consistentVisits w = true ↔
      ∀ a ∈ rows, ∀ b ∈ rows, a.1 = b.1 → a.2 = b.2 := by
  unfold consistentVisits
  rw [allF_decode hw (Q := fun a => rows.all fun b => decide (a.1 = b.1 → a.2 = b.2)) (by
    intro aBits a ha
    apply allF_decode hw
    intro bBits b hb
    obtain ⟨ha₁, ha₂⟩ := rowOfDecode ha
    obtain ⟨hb₁, hb₂⟩ := rowOfDecode hb
    rw [ha₁, ha₂, hb₁, hb₂]
    by_cases he : a.1 = b.1 <;> simp [he])]
  simp only [List.all_eq_true, decide_eq_true_eq]

private theorem acceptsPath_iff {x w : Bits} {n : ℕ} {edges rows : List (ℕ × ℕ)}
    {labels : List (List ℕ)} {query : List ℕ}
    (hx : bitDecode (α := CompatibilityInstance ℕ) x = some (n, edges, labels, query))
    (hw : bitDecode w = some rows) :
    acceptsPath x w = true ↔
      WellFormedInstance (n, edges, labels, query) ∧
      HasUnitLabels (n, edges, labels, query) ∧
      (∀ a ∈ rows, a.1 < n) ∧ rows.map Prod.snd = query ∧
      rows.IsChain (fun a b => (a.1, b.1) ∈ edges) ∧
      ∀ a ∈ rows, ∀ b ∈ rows, a.1 = b.1 → a.2 = b.2 := by
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨he, hrest⟩ := decode_pair_fields hrest
  obtain ⟨hl, hq⟩ := decode_pair_fields hrest
  have hn : decodeNat (firstFrame x) = n := Option.some.inj hn
  have hlabels := allF_decode (P := fun n l => frameCountEq n l) (c := [true])
    (Q := fun l : List ℕ => decide (l.length = 1)) hl (by
      intro b l hb
      exact frameCountEq_decode hb [true])
  have hbounds := allF_decode (P := endpointsIn) (c := firstFrame x)
    (Q := fun e : ℕ × ℕ => decide (e.1 < n ∧ e.2 < n)) he (by
      intro b e hb
      obtain ⟨h₁, h₂⟩ := rowOfDecode hb
      simp [endpointsIn, hn, h₁, h₂, Bool.decide_and])
  have hvertices := allF_decode (P := fun n r => decide (decodeNat (firstFrame r) < decodeNat n))
    (c := firstFrame x) (Q := fun r : ℕ × ℕ => decide (r.1 < n)) hw (by
      intro b a hb
      rw [hn, (rowOfDecode hb).1])
  simp only [acceptsPath, validUnitGraph, pathChecks, hx, hw, Option.isSome_some, Bool.true_and,
    hlabels, hbounds, hvertices, frameCountEq_decode hl, hn, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, decodedSymbols hw hq, decodedAgreement hw, WellFormedInstance, HasUnitLabels]
  constructor
  · rintro ⟨⟨hf, hu⟩, ⟨hv, hs⟩, hp, ha⟩
    exact ⟨hf, hu, hv, hs, (decodedChain hn he hw hv).1 hp, ha⟩
  · rintro ⟨hf, hu, hv, hs, hp, ha⟩
    exact ⟨⟨hf, hu⟩, ⟨hv, hs⟩, (decodedChain hn he hw hv).2 hp, ha⟩

private theorem rowAgreement {rows : List (ℕ × ℕ)} :
    (∀ a ∈ rows, ∀ b ∈ rows, a.1 = b.1 → a.2 = b.2) ↔
      ∀ i j : ℕ, (rows.map Prod.fst)[i]? = (rows.map Prod.fst)[j]? →
        (rows.map Prod.snd)[i]? = (rows.map Prod.snd)[j]? := by
  simp only [List.getElem?_map]
  constructor
  · intro h i j hij
    cases hi : rows[i]? <;> cases hj : rows[j]? <;> simp only [hi, hj, Option.map_none,
      Option.map_some, Option.some.injEq, reduceCtorEq] at hij ⊢
    exact h _ (List.mem_of_getElem? hi) _ (List.mem_of_getElem? hj) hij
  · intro h a ha b hb hab
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hb
    simpa only [hi, hj, Option.map_some, Option.some.injEq] using h i j (by simp [hi, hj, hab])

private theorem pathOfRows {n : ℕ} {es : List (ℕ × ℕ)} {labels : List (List ℕ)} {s : List ℕ}
    {p : List (Fin n)} {rows : List (ℕ × ℕ)} (hval : p.map Fin.val = rows.map Prod.fst)
    (hs : rows.map Prod.snd = s) :
    (IsPath (instanceGraph (n, es, labels, s)) p ∧ p.length = s.length ∧
      ∀ i j : ℕ, p[i]? = p[j]? → s[i]? = s[j]?) ↔
      rows.IsChain (fun a b => (a.1, b.1) ∈ es) ∧
        ∀ a ∈ rows, ∀ b ∈ rows, a.1 = b.1 → a.2 = b.2 := by
  have hp : p.length = rows.length := by
    simpa only [List.length_map] using congrArg List.length hval
  have hlen : p.length = s.length := hp.trans (by
    simpa only [List.length_map] using congrArg List.length hs)
  have hchain : IsPath (instanceGraph (n, es, labels, s)) p ↔
      rows.IsChain (fun a b => (a.1, b.1) ∈ es) := by
    change p.IsChain (fun a b => (a.val, b.val) ∈ es) ↔ _
    have hmap : (p.map Fin.val).IsChain (fun a b => (a, b) ∈ es) ↔
        p.IsChain (fun a b => (a.val, b.val) ∈ es) := List.isChain_map Fin.val
    rw [← hmap, hval, List.isChain_map]
  have hinj (a b : Option (Fin n)) : a.map Fin.val = b.map Fin.val ↔ a = b :=
    (Option.map_injective (Fin.val_injective (n := n))).eq_iff
  simp only [hchain, hlen, true_and]
  apply and_congr_right
  intro _
  rw [rowAgreement, ← hval]
  simp only [← hs, List.getElem?_map, hinj]

private theorem lengthOne {n : ℕ} {edges : List (ℕ × ℕ)} {labels : List (List ℕ)} {s : List ℕ}
    (hf : WellFormedInstance (n, edges, labels, s))
    (hu : HasUnitLabels (n, edges, labels, s))
    (v : Fin n) : (instanceLabel (n, edges, labels, s) v).length = 1 := by
  have hcount : labels.length = n := hf.1
  have hv : v.val < labels.length := hcount ▸ v.isLt
  change (labels.getD v.val []).length = 1
  rw [List.getD_eq_getElem _ _ hv]
  exact hu _ (List.getElem_mem hv)

/-! ### Certificate size and NP membership -/

private theorem rowsLength (rows : List (ℕ × ℕ)) (m : ℕ)
    (h : ∀ r ∈ rows, r.1.size ≤ m ∧ r.2.size ≤ m) :
    (bitEncode rows).length ≤ rows.length * (6 * m + 3) := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons a rows ih =>
      have ha := h a (by simp)
      have ht := ih (fun b hb => h b (by simp [hb]))
      change (delimit (bitEncode a) ++ bitEncode rows).length ≤ _
      simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul,
        MetaMathlibExt.BinaryNatEncoding.bitEncode_pair_nat_length]
      omega

private theorem querySize {q : Bits} {s : List ℕ} (h : bitDecode q = some s) :
    ∀ a ∈ s, a.size ≤ 3 * q.length := by
  have size_le (as : List ℕ) (a : ℕ) (ha : a ∈ as) : a.size ≤ (bitEncode as).length := by
    induction as with
    | nil => simp at ha
    | cons b bs ih =>
        change a.size ≤ (delimit (bitEncode b) ++ bitEncode bs).length
        simp only [List.length_append, length_delimit,
          MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
        rcases List.mem_cons.1 ha with rfl | ha
        · omega
        · have := ih ha
          omega
  exact fun a ha => (size_le s a ha).trans (decoded_list_nat_encode_length_le h)

private theorem verifies (x : Bits) :
    unitCompatibilityDec x ↔
      ∃ w : Bits, w.length ≤ x.length * (18 * x.length + 3) ∧ acceptsPath x w := by
  classical
  cases hx : bitDecode (α := CompatibilityInstance ℕ) x with
  | none => simp [unitCompatibilityDec, acceptsPath, hx]
  | some i =>
      obtain ⟨n, edges, labels, query⟩ := i
      have hdecision : unitCompatibilityDec x =
          decide (HasUnitLabels (n, edges, labels, query) ∧
            IsCompatibleInstance (n, edges, labels, query)) := by
        unfold unitCompatibilityDec
        rw [hx]
      change unitCompatibilityDec x = true ↔ _
      rw [hdecision, decide_eq_true_eq, IsCompatibleInstance]
      constructor
      · rintro ⟨hu, hf, hc⟩
        obtain ⟨p, hp⟩ := (hasCompatiblePath_iff_of_length_one (lengthOne hf hu)).1 hc
        let vs := p.map Fin.val
        let rows := vs.zip query
        have hs : rows.map Prod.snd = query := List.map_snd_zip (by simpa [vs] using hp.2.1.ge)
        have hval : vs = rows.map Prod.fst :=
          (List.map_fst_zip (by simpa [vs] using hp.2.1.le)).symm
        have hrows := (pathOfRows (es := edges) (labels := labels) hval hs).1 hp
        have hv : ∀ a ∈ rows, a.1 < n := by
          intro a ha
          have hm : a.1 ∈ vs := (List.of_mem_zip ha).1
          obtain ⟨v, _, he⟩ := List.mem_map.1 hm
          rw [← he]
          exact v.isLt
        let w := bitEncode rows
        have hw : bitDecode w = some rows := bitDecode_bitEncode rows
        refine ⟨w, ?_, ?_⟩
        · obtain ⟨_, hrest⟩ := decode_pair_fields hx
          obtain ⟨_, hrest⟩ := decode_pair_fields hrest
          obtain ⟨hl, hq⟩ := decode_pair_fields hrest
          have ha := length_afterFrame_le x
          have hb := length_afterFrame_le (afterFrame x)
          have hqle := length_afterFrame_le (afterFrame (afterFrame x))
          have hlle := length_frames (afterFrame (afterFrame x))
          have hn := decoded_list_length_le hl
          have hn' : n ≤ x.length := by
            have hcount : labels.length = n := hf.1
            omega
          have hlen : rows.length ≤ x.length := by
            have hlens : rows.length = query.length := by simpa using congrArg List.length hs
            have := decoded_list_length_le hq
            omega
          have hwidth : ∀ a ∈ rows, a.1.size ≤ 3 * x.length ∧ a.2.size ≤ 3 * x.length := by
            intro a ha'
            have h₁ : a.1.size ≤ x.length := Nat.size_le.2
              (lt_trans (lt_of_lt_of_le (hv a ha') hn') Nat.lt_two_pow_self)
            have h₂ := querySize hq a.2 (List.of_mem_zip ha').2
            exact ⟨by omega, by omega⟩
          refine (rowsLength rows (3 * x.length) hwidth).trans ?_
          have hmul : 6 * (3 * x.length) = 18 * x.length := by rw [← Nat.mul_assoc]
          simpa only [hmul] using Nat.mul_le_mul_right (18 * x.length + 3) hlen
        · exact (acceptsPath_iff hx hw).2 ⟨hf, hu, hv, hs, hrows.1, hrows.2⟩
      · rintro ⟨w, _, h⟩
        cases hw : bitDecode (α := List (ℕ × ℕ)) w with
        | none => simp [acceptsPath, hw] at h
        | some rows =>
            obtain ⟨hf, hu, hv, hs, hp, hc⟩ := (acceptsPath_iff hx hw).1 h
            let p := rows.pmap (fun r h => (⟨r.1, h⟩ : Fin n)) hv
            have hval : p.map Fin.val = rows.map Prod.fst := by
              simp [p, List.map_pmap, List.pmap_eq_map]
            exact ⟨hu, hf, (hasCompatiblePath_iff_of_length_one (lengthOne hf hu)).2
              ⟨p, (pathOfRows hval hs).2 ⟨hp, hc⟩⟩⟩

/-- **Compatibility with labels of length one is in NP** (Theorem 1, membership). The decision
problem `unitCompatibilityDec`, which accepts the bitstrings that decode to an encoded instance
`(N, E, ℓ, s)` over `ℕ` with labels of length one, well formed and with a path compatible with
`s`, belongs to `Cslib.Complexity.NP`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 3.1, Theorem 1. -/
public theorem unitCompatibilityDec_mem_NP :
    unitCompatibilityDec ∈ Cslib.Complexity.NP
    := by
  refine ⟨Polynomial.X * (Polynomial.C 18 * Polynomial.X + Polynomial.C 3),
    Function.uncurry acceptsPath, polyAcceptsPath, fun x => ?_⟩
  simpa only [Function.uncurry_apply_pair, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C] using verifies x

end WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted
