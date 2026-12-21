/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumLinearArrangementDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.List.FinRange

/-!
# MINIMUM LINEAR ARRANGEMENT belongs to NP

The binary vertex count can be exponentially larger than the input, so the certificate records
positions only for endpoints of edges. The table of vertex-position pairs must be a partial
bijection; `extendTable` fills in the unmentioned vertices without changing any edge length.
The remaining fields give the total and one distance per edge. Two addition tests suffice for
each absolute difference, and the SUBSET-SUM verifier checks the total with every entry selected.

To detect repeated edges even with noncanonical input, we check both that the raw edge records
are distinct and that two records with the same decoded endpoints have identical bits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLinearArrangement

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.SSVerify (ssCheck ssCheck_encode decodeSS_eq_some)
open ResourceConstrainedScheduling (polyAddEq size_decodeNat_le)

private abbrev Table := List (ℕ × ℕ)
private abbrev Certificate := Table × ℕ × List ℕ
private abbrev Bits := List Bool

private def Valid (n : ℕ) (T : Table) : Prop :=
  (∀ p ∈ T, p.1 < n ∧ p.2 < n) ∧ ∀ p ∈ T, ∀ q ∈ T, (p.1 = q.1 ↔ p.2 = q.2)

private theorem extendTable {n : ℕ} {T : Table} (h : Valid n T) :
    ∃ l : List ℕ, l.Perm (List.range n) ∧ ∀ p ∈ T, l.idxOf p.1 = p.2 := by
  let V := ↥T.toFinset
  have hm (p : V) : p.val ∈ T := List.mem_toFinset.mp p.property
  let f (p : V) : Fin n := ⟨p.val.1, (h.1 _ (hm p)).1⟩
  let g (p : V) : Fin n := ⟨p.val.2, (h.1 _ (hm p)).2⟩
  have hf : Function.Injective f := by
    intro p q he
    have he' : p.val.1 = q.val.1 := congrArg Fin.val he
    exact Subtype.ext (Prod.ext he' ((h.2 _ (hm p) _ (hm q)).mp he'))
  have hg : Function.Injective g := by
    intro p q he
    have he' : p.val.2 = q.val.2 := congrArg Fin.val he
    exact Subtype.ext (Prod.ext ((h.2 _ (hm p) _ (hm q)).mpr he') he')
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair g f hg hf
  let l := List.ofFn fun i => (σ i).val
  have hd : l.Nodup := List.nodup_ofFn_ofInjective (Fin.val_injective.comp σ.injective)
  have hs : l ⊆ List.range n := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact List.mem_range.mpr (σ i).isLt
  refine ⟨l, (hd.subperm hs).perm_of_length_le (by simp [l]), fun p hp => ?_⟩
  let v : V := ⟨p, List.mem_toFinset.mpr hp⟩
  have hi : p.2 < l.length := by simpa [l] using (h.1 p hp).2
  have he : l.get ⟨p.2, hi⟩ = p.1 := by
    rw [List.get_eq_getElem, List.getElem_ofFn]
    exact congrArg Fin.val (hσ v)
  exact he ▸ List.get_idxOf hd ⟨p.2, hi⟩

private def fits (T : Table) (e : ℕ × ℕ) (d : ℕ) : Bool :=
  T.any fun p => T.any fun q => decide (e.1 = p.1) && decide (e.2 = q.1) &&
    (decide (p.2 + d = q.2) || decide (q.2 + d = p.2))

private def costs (l : List ℕ) (e : ℕ × ℕ) : ℕ := Nat.dist (l.idxOf e.1) (l.idxOf e.2)

private theorem fits_iff (T : Table) (e : ℕ × ℕ) (d : ℕ) :
    fits T e d = true ↔ ∃ p ∈ T, ∃ q ∈ T, e.1 = p.1 ∧ e.2 = q.1 ∧ Nat.dist p.2 q.2 = d := by
  simp only [fits, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    and_assoc]
  have he (a b : ℕ) : (a + d = b ∨ b + d = a) ↔ Nat.dist a b = d := by
    unfold Nat.dist
    omega
  simp only [he]

private theorem feasible_of_table {n K : ℕ} {E T : Table} {D : List ℕ} (hv : Valid n T)
    (hlen : E.length = D.length) (hf : ∀ r ∈ E.zip D, fits T r.1 r.2 = true)
    (hs : D.sum ≤ K) : MinimumLinearArrangementFeasible (n, E, K) := by
  obtain ⟨l, hl, hp⟩ := extendTable hv
  have he : E.map (costs l) = D := by
    apply List.ext_getElem (by simp [hlen])
    intro j hj hj'
    have hz : j < (E.zip D).length := by simp [hlen, hj']
    have h := hf _ (List.getElem_mem hz)
    rw [List.getElem_zip, fits_iff] at h
    obtain ⟨p, h₁, q, h₂, ha, hb, hd⟩ := h
    rw [List.getElem_map, costs, ha, hb, hp _ h₁, hp _ h₂, hd]
  exact ⟨l, hl, he.symm ▸ hs⟩

private def tableOf (l : List ℕ) (E : Table) : Table :=
  (E.map Prod.fst ++ E.map Prod.snd).map fun a => (a, l.idxOf a)

private theorem tableOf_valid {n K : ℕ} {E : Table} {l : List ℕ} (hw : WellFormed (n, E, K))
    (hl : l.Perm (List.range n)) : Valid n (tableOf l E) := by
  have hm (a : ℕ) (ha : a ∈ E.map Prod.fst ++ E.map Prod.snd) : a ∈ l := by
    apply hl.mem_iff.mpr
    apply List.mem_range.mpr
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact (hw.2 e he).1
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact (hw.2 e he).2.1
  constructor
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    exact ⟨List.mem_range.mp (hl.mem_iff.mp (hm a ha)), by
      simpa [hl.length_eq] using List.idxOf_lt_length_of_mem (hm a ha)⟩
  · intro p hp q hq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hq
    exact (List.idxOf_inj (hm a ha)).symm

private theorem tableOf_fits (l : List ℕ) (E : Table) :
    ∀ r ∈ E.zip (E.map (costs l)), fits (tableOf l E) r.1 r.2 = true := by
  intro r hr
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
  rw [List.getElem_zip, List.getElem_map, fits_iff]
  have he : j < E.length := by simpa using hj
  have hm := List.getElem_mem he
  exact ⟨_, List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem hm)),
    _, List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem hm)), rfl, rfl, rfl⟩

/-! ### Checking pairs of records on the raw input -/

private def readPair (p : Bits) : ℕ × ℕ := (decodeNat (firstFrame p), decodeNat (afterFrame p))

private theorem readPair_eq {p : Bits} {e : ℕ × ℕ} (hp : bitDecode p = some e) :
    readPair p = e := by
  obtain ⟨ha, hb⟩ := decode_pair_fields hp
  exact Prod.ext (Option.some.inj ha) (Option.some.inj hb)

private theorem records {r : Bits} {E : Table} (h : bitDecode r = some E) :
    ∃ L, undelimitBlocks r = some L ∧ L.map readPair = E := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some E at h
  obtain ⟨L, hL, hm⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨L, hL, ?_⟩
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hm hL
  induction hf with
  | nil => rfl
  | cons h _ ih => simp [readPair_eq h, ih]

private def below (N p : Bits) : Bool :=
  decide ((readPair p).1 < decodeNat N) && decide ((readPair p).2 < decodeNat N)

private def both (P : Bits → Bits → Bool) (r : Bits) : Bool :=
  allF (fun c p => allF P p c) r r

private def compatible (p q : Bits) : Bool :=
  decide ((readPair p).1 = (readPair q).1) == decide ((readPair p).2 = (readPair q).2)

private def validRaw (N r : Bits) : Bool := allF below N r && both compatible r

private theorem validRaw_iff (N : Bits) {r : Bits} {T : Table} (h : bitDecode r = some T) :
    validRaw N r = true ↔ Valid (decodeNat N) T := by
  obtain ⟨L, hL, rfl⟩ := records h
  have compat (p q : Bits) : compatible p q = true ↔
      ((readPair p).1 = (readPair q).1 ↔ (readPair p).2 = (readPair q).2) := by
    rw [compatible, beq_iff_eq, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  simp only [Valid, List.forall_mem_map, validRaw, both, allF, hL, Bool.and_eq_true,
    List.all_eq_true, below, decide_eq_true_eq, compat]

-- A collision of decoded edges must be a collision of raw records. Also reject reversed pairs.
private def apart (p q : Bits) : Bool :=
  (!(decide ((readPair p).1 = (readPair q).1) && decide ((readPair p).2 = (readPair q).2)) ||
    decide (p = q)) &&
  !(decide ((readPair p).2 = (readPair q).1) && decide ((readPair p).1 = (readPair q).2))

private theorem apart_iff (p q : Bits) : apart p q = true ↔
    (readPair p = readPair q → p = q) ∧ readPair q ≠ ((readPair p).2, (readPair p).1) := by
  simp only [apart, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq, ne_eq, Prod.ext_iff]
  grind

private def graphRaw (N r : Bits) : Bool :=
  FrameCount.countCheck false r [true, true] && allF below N r && both apart r

private theorem graphRaw_iff (N : Bits) {r : Bits} {E : Table} (h : bitDecode r = some E)
    (K : ℕ) : graphRaw N r = true ↔ WellFormed (decodeNat N, E, K) := by
  obtain ⟨L, hL, rfl⟩ := records h
  have hn : FrameCount.countCheck false r [true, true] = true ↔ L.Nodup := by
    simp only [FrameCount.countCheck, hL, List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not,
      List.length_cons, List.length_nil, List.nodup_iff_count_eq_one]
    apply forall_congr' fun p => ?_
    apply forall_congr' fun hp => ?_
    have := List.count_pos_iff.mpr hp
    omega
  simp only [graphRaw, Bool.and_eq_true, hn, both, allF, hL, List.all_eq_true, below,
    decide_eq_true_eq, apart_iff, WellFormed, List.forall_mem_map]
  constructor
  · rintro ⟨⟨hd, hb⟩, ha⟩
    refine ⟨hd.map_on (fun p hp q hq => (ha p hp q hq).1), fun p hp =>
      ⟨(hb p hp).1, (hb p hp).2, ?_, ?_⟩⟩
    · intro he
      exact (ha p hp p hp).2 (Prod.ext he he.symm)
    · intro hm
      obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
      exact (ha p hp q hq).2 he
  · rintro ⟨hd, hb⟩
    exact ⟨⟨hd.of_map _, fun p hp => ⟨(hb p hp).1, (hb p hp).2.1⟩⟩, fun p hp q hq =>
      ⟨List.inj_on_of_nodup_map hd hp hq, fun he => (hb p hp).2.2.2
        (List.mem_map.mpr ⟨q, hq, he⟩)⟩⟩

/-! ### Distance and sum checks -/

-- The inner loop has the edge, the distance and the first table entry as its context.
private def matchSecond (c q : Bits) : Bool :=
  let e := readPair (firstFrame c)
  let d := decodeNat (firstFrame (afterFrame c))
  let p := readPair (afterFrame (afterFrame c))
  decide (e.1 = p.1) && decide (e.2 = (readPair q).1) &&
    (decide (p.2 + d = (readPair q).2) || decide ((readPair q).2 + d = p.2))

private def matchFirst (c p : Bits) : Bool :=
  anyF matchSecond (delimit (firstFrame (afterFrame c)) ++
    (delimit (afterFrame (afterFrame c)) ++ p)) (firstFrame c)

private def fitsRaw (r e d : Bits) : Bool := anyF matchFirst (delimit r ++ (delimit e ++ d)) r

private theorem fitsRaw_eq {r : Bits} {T : Table} (h : bitDecode r = some T) (e d : Bits) :
    fitsRaw r e d = fits T (readPair e) (decodeNat d) := by
  rw [fitsRaw, fits, anyF_decode h]
  intro p a hp
  simp only [matchFirst, firstFrame_delimit, afterFrame_delimit]
  rw [anyF_decode h]
  intro q b hq
  simp only [matchSecond, firstFrame_delimit, afterFrame_delimit, readPair_eq hp, readPair_eq hq]

private theorem distances_iff {r u v : Bits} {T E : Table} {D : List ℕ}
    (ht : bitDecode r = some T) (he : bitDecode u = some E) (hd : bitDecode v = some D) :
    all2 fitsRaw r u v = true ↔
      E.length = D.length ∧ ∀ z ∈ E.zip D, fits T z.1 z.2 = true := by
  rw [all2_decode he hd (Q := fits T), Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  intro e d a b ha hb
  rw [fitsRaw_eq ht, readPair_eq ha, Option.some.inj hb]

-- The tail of the certificate is itself a SUBSET-SUM encoding, with a target and a list of
-- numbers. Supplying one mark per frame selects the entire list.
private def totalRaw (s : Bits) : Bool := ssCheck s (marks [true] (afterFrame s))

private theorem encodedTotal (t : ℕ) (D : List ℕ) : bitEncode (t, D) = encodeSS D t := by
  change delimit (encodeNat t) ++ bitEncode D = _
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  rfl

private theorem totalRaw_iff (t : ℕ) (D : List ℕ) :
    totalRaw (bitEncode (t, D)) = true ↔ D.sum = t := by
  have he : afterFrame (bitEncode (t, D)) = ((D.map bitEncode).map delimit).flatten := by
    change afterFrame (delimit (bitEncode t) ++ bitEncode D) = _
    rw [afterFrame_delimit, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
      List.flatMap_def, List.map_map]
    rfl
  rw [totalRaw, he, marks_frames, List.length_map, List.flatten_replicate_singleton,
    encodedTotal, ssCheck_encode, Cslib.Complexity.SSVerifierSum.pick_all _ _ le_rfl]

private theorem totalRaw_sound {s : Bits} {t : ℕ} {D : List ℕ}
    (h : bitDecode s = some (t, D)) (hs : totalRaw s = true) : D.sum = t := by
  have hc : ∃ (a : ℕ) (b : List ℕ), bitEncode (a, b) = s := by
    unfold totalRaw ssCheck at hs
    split at hs
    · rename_i ds k hk
      exact ⟨k, ds, (encodedTotal k ds).trans (decodeSS_eq_some.mp hk)⟩
    · contradiction
  obtain ⟨a, b, rfl⟩ := hc
  rw [bitDecode_bitEncode, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact (totalRaw_iff _ _).mp hs

/-! ### The verifier and its running time -/

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  let T := firstFrame w
  let s := afterFrame w
  (bitDecode (α := MinimumLinearArrangementInstance) x).isSome &&
    (bitDecode (α := Certificate) w).isSome && graphRaw N E && validRaw N T &&
    all2 fitsRaw T E (afterFrame s) && !decide (decodeNat K < decodeNat (firstFrame s)) &&
    totalRaw s

-- Appending a high bit makes the total binary decoder injective on arbitrary words.
private theorem polySameBits {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (a s = b s) := by
  have he (x : Bits) : encodeNat (decodeNat (x ++ [true])) = x ++ [true] := by
    rw [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    simp [Cslib.Complexity.FramedCNF.normalizeNat]
  have hi : Function.Injective (fun x : Bits => decodeNat (x ++ [true])) := by
    intro x y h
    apply List.append_cancel_right (bs := [true])
    exact (he x).symm.trans ((congrArg encodeNat h).trans (he y))
  have h := polyNatEq (polyAppend ha (polyConst [true])) (polyAppend hb (polyConst [true]))
  convert h using 1
  funext s
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, decide_eq_true_eq]; exact hi.eq_iff.symm)

private theorem polyBoth {P : Bits → Bits → Bool}
    (h : IsPolyTime fun s => P (firstFrame s) (afterFrame s))
    {r : Bits → Bits} (hr : IsPolyTime r) : IsPolyTime fun s => both P (r s) :=
  polyAllF (P := fun c p => allF P p c) (polyAllF h polyAfterFrame polyFirstFrame) hr hr

private theorem polyBelow : IsPolyTime fun s => below (firstFrame s) (afterFrame s) :=
  combine Bool.and (polyNatLt (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
    (polyNatLt (polyAfterFrame.comp polyAfterFrame) polyFirstFrame)

private theorem polyGraph {n e : Bits → Bits} (hn : IsPolyTime n) (he : IsPolyTime e) :
    IsPolyTime fun s => graphRaw (n s) (e s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have h : IsPolyTime fun s => apart (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.or (polyNotB (combine Bool.and
      (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a)))) (polySameBits f a))
      (polyNotB (combine Bool.and (polyNatEq (f.comp a) (a.comp f))
        (polyNatEq (f.comp f) (a.comp a))))
  have hc := (polyPair he (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and hc (polyAllF polyBelow hn he)) (polyBoth h he)

private theorem polyValid {n t : Bits → Bits} (hn : IsPolyTime n) (ht : IsPolyTime t) :
    IsPolyTime fun s => validRaw (n s) (t s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have h : IsPolyTime fun s => compatible (firstFrame s) (afterFrame s) :=
    combine (fun x y => x == y) (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a))
  exact combine Bool.and (polyAllF polyBelow hn ht) (polyBoth h ht)

private theorem polyFits : IsPolyTime fun s => fitsRaw (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have e := f.comp f
  have d := (f.comp a).comp f
  have p := (f.comp a).comp a
  have hp := p.comp a
  have hq := a.comp a
  have hs : IsPolyTime fun s => matchSecond (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatEq (e.comp f) (p.comp f))
      (polyNatEq (e.comp a) (a.comp f))) (combine Bool.or (polyAddEq hp d hq) (polyAddEq hq d hp))
  have hf : IsPolyTime fun s => matchFirst (firstFrame s) (afterFrame s) :=
    polyAnyF hs (polyPack d (polyPack p a)) e
  exact polyAnyF hf (polyPack f (polyPack (a.comp f) (a.comp a))) f

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp hu
  have w := a.comp hu
  have n := x.comp f
  have e := (x.comp a).comp f
  have t := w.comp f
  have s := w.comp a
  have ht : PolyDecodable Table :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hx : PolyDecodable MinimumLinearArrangementInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod ht polyDecodable_nat)
  have hw : PolyDecodable Certificate :=
    polyDecodable_prod ht (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list polyDecodable_nat))
  have hsum : IsPolyTime fun y => totalRaw (afterFrame (unframeBits (afterFrame y))) :=
    (polyPair s ((s.comp a).comp (polyBlocks _ _ _))).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  have hg := combine Bool.and (combine Bool.and (hx _ x) (hw _ w)) (polyGraph n e)
  have hc := combine Bool.and (combine Bool.and hg (polyValid n t))
    (polyAll2 polyFits t e (s.comp a))
  have hb := polyNotB (polyNatLt ((x.comp a).comp a) (s.comp f))
  refine polyFromRaw (combine Bool.and (combine Bool.and hc hb) hsum) ?_
  rintro ⟨u, v⟩
  rw [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

private theorem verify_iff {x w : Bits} {n K t : ℕ} {E T : Table} {D : List ℕ}
    (hx : bitDecode x = some (n, E, K)) (hw : bitDecode w = some (T, t, D)) :
    verify (x, w) = true ↔ WellFormed (n, E, K) ∧ Valid n T ∧ E.length = D.length ∧
      (∀ z ∈ E.zip D, fits T z.1 z.2 = true) ∧ t ≤ K ∧ totalRaw (afterFrame w) = true := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  obtain ⟨hT, hs⟩ := decode_pair_fields hw
  obtain ⟨ht, hd⟩ := decode_pair_fields hs
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    graphRaw_iff _ he K, validRaw_iff _ hT, distances_iff hT he hd, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, Option.some.inj hn, Option.some.inj hk, Option.some.inj ht,
    and_assoc]

/-! ### Certificate size and membership -/

-- Every table entry uses at most the bit width of n in each field. Every distance and the
-- total use at most the bit width of K. Both widths are bounded even on noncanonical input.
private theorem short {x : Bits} {n K : ℕ} {E T : Table} {D : List ℕ}
    (hx : bitDecode x = some (n, E, K)) (hv : Valid n T) (ht : T.length ≤ 2 * E.length)
    (hd : D.length = E.length) (hs : D.sum ≤ K) :
    (bitEncode (T, D.sum, D)).length ≤ 50 * (x.length + 1) ^ 2 := by
  have he := decoded_middle_list_length_le hx
  have hb : n.size ≤ x.length + 1 ∧ K.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts hx
    obtain ⟨u, v, rfl, _, hv'⟩ := decoded_pair_parts hr
    have h₁ := size_decodeNat_le p
    have h₂ := size_decodeNat_le v
    rw [Option.some.inj hp] at h₁
    rw [Option.some.inj hv'] at h₂
    simp only [List.length_append, length_delimit]
    omega
  have hT := ConjunctiveBooleanQuery.length_encode_pairs_le T n.size n.size fun p hp =>
    ⟨Nat.size_le_size (hv.1 p hp).1.le, Nat.size_le_size (hv.1 p hp).2.le⟩
  have hD := list_nat_encode_length_le D K.size fun d hd' =>
    Nat.size_le_size ((List.le_sum_of_mem hd').trans hs)
  have h₁ := hT.trans (Nat.mul_le_mul (show T.length ≤ 2 * x.length by omega)
    (show 4 * n.size + 2 * n.size + 3 ≤ 6 * (x.length + 1) + 3 by omega))
  have h₂ := hD.trans (Nat.mul_le_mul (show D.length ≤ x.length by omega)
    (show 2 * K.size + 1 ≤ 2 * (x.length + 1) + 1 by omega))
  have h₃ := Nat.size_le_size hs
  change (delimit (bitEncode T) ++ (delimit (bitEncode D.sum) ++ bitEncode D)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  ring_nf at h₁ h₂ ⊢
  omega

/-- **MINIMUM LINEAR ARRANGEMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumLinearArrangement_mem_NP :
    minimumLinearArrangementDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 50 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumLinearArrangementInstance) x with
  | none => simp [minimumLinearArrangementDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [minimumLinearArrangementDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, l, hl, hs⟩
      let T := tableOf l E
      let D := E.map (costs l)
      have ht : Valid n T := tableOf_valid hw hl
      have hlen : T.length ≤ 2 * E.length := by simp [T, tableOf, two_mul]
      have hd : D.length = E.length := List.length_map _
      have hb : D.sum ≤ K := hs
      refine ⟨bitEncode (T, D.sum, D), by simpa using short hx ht hlen hd hb, ?_⟩
      apply (verify_iff hx (bitDecode_bitEncode _)).mpr
      refine ⟨hw, ht, hd.symm, tableOf_fits l E, hb, ?_⟩
      rw [show afterFrame (bitEncode (T, D.sum, D)) = bitEncode (D.sum, D) from
        afterFrame_delimit _ _, totalRaw_iff]
    · rintro ⟨w, _, h⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at h
      | some c =>
        obtain ⟨T, t, D⟩ := c
        obtain ⟨hg, ht, hl, hf, hb, hs⟩ := (verify_iff hx hw).mp h
        have he := totalRaw_sound (decode_pair_fields hw).2 hs
        exact ⟨hg, feasible_of_table ht hl hf (he.le.trans hb)⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumLinearArrangement
