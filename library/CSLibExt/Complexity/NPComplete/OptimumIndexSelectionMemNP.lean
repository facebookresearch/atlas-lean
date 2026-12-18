/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OptimumIndexSelectionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# OPTIMUM INDEX SELECTION belongs to NP

A certificate is a pair `(C, T)`: a list `C` of attributes and, for each record, the list of its
values at the attributes of `C`, in order. The check `check i (C, T)` asks that the instance is
well formed (every record has `k` components and no record occurs twice), that every attribute of
`C` is below `k` and `C` has at most `p` entries, that `T` lists the values of the records at the
attributes of `C`, and that no two entries of `T` are equal. Two records have different entries in
`T` exactly when they differ at some attribute of `C`, so the entries of `T` are pairwise distinct
exactly when the attributes of `C` form an indexing set.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance whose
  attributes in `C` form an indexing set of size at most `p`; a well-formed instance with an
  indexing set `I` of size at most `p` passes the certificate `certificateOf` of `I`, the
  attributes of `I` (none when there are no records) with the values of the records at them,
  which has at most `16 (|x| + 1)³` bits on an encoding `x` (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` and, for the two distinctness tests,
  with the frame-multiplicity test `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on
  the tables with their entries normalized; `checkRaw_eq` relates it to `check`.
* `optimumIndexSelection_mem_NP`: OPTIMUM INDEX SELECTION belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OptimumIndexSelection

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameStep frameMap_frames polyFrameMap)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyPair)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### The check on decoded instances -/

/-- The certificate: a list of attributes and, for each record, its values at those attributes. -/
private abbrev Certificate := List ℕ × List (List ℕ)

/-- The values of the record `r` at the attributes listed in `C`. -/
private def proj (C r : List ℕ) : List ℕ := C.map fun a => r.getD a 0

/-- The list `t` holds the values of the record `r` at the attributes listed in `C`. -/
private def projOk (C t r : List ℕ) : Bool :=
  decide (t.length = C.length) && (t.zip C).all fun e => decide (e.1 = r.getD e.2 0)

/-- The table `T` holds, for each record of `rows`, its values at the attributes listed in `C`. -/
private def tableOk (C : List ℕ) (T rows : List (List ℕ)) : Bool :=
  decide (T.length = rows.length) && (T.zip rows).all fun q => projOk C q.1 q.2

/-- The check of a certificate against a decoded instance. -/
private def check (i : OptimumIndexSelectionInstance) (w : Certificate) : Bool :=
  (i.2.1.all fun r => decide (r.length = i.1)) && decide i.2.1.Nodup &&
    (w.1.all fun a => decide (a < i.1)) && decide (w.1.length ≤ i.2.2) &&
    tableOk w.1 w.2 i.2.1 && decide w.2.Nodup

private theorem zip_all_iff {α β : Type} (P : α → β → Bool) : ∀ (t : List α) (l : List β),
    (decide (t.length = l.length) && (t.zip l).all fun q => P q.1 q.2) = true ↔
      List.Forall₂ (fun a b => P a b = true) t l
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | a :: t, b :: l => by
    have ih := zip_all_iff P t l
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_cons, Nat.add_right_cancel_iff,
      List.zip_cons_cons, List.all_cons, List.forall₂_cons] at ih ⊢
    tauto

private theorem forall₂_iff_eq_map {α β : Type} {R : α → β → Prop} (f : β → α)
    (hR : ∀ a b, R a b ↔ a = f b) : ∀ (t : List α) (l : List β),
    List.Forall₂ R t l ↔ t = l.map f
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | a :: t, b :: l => by simp [hR, forall₂_iff_eq_map f hR t l]

private theorem projOk_iff (C t r : List ℕ) : projOk C t r = true ↔ t = proj C r :=
  (zip_all_iff (fun e a => decide (e = r.getD a 0)) t C).trans
    (forall₂_iff_eq_map _ (fun _ _ => decide_eq_true_iff) t C)

private theorem tableOk_iff (C : List ℕ) (T rows : List (List ℕ)) :
    tableOk C T rows = true ↔ T = rows.map (proj C) :=
  (zip_all_iff (projOk C) T rows).trans (forall₂_iff_eq_map _ (projOk_iff C) T rows)

/-- **Soundness.** A passing certificate gives a well-formed instance with an indexing set of size
at most `p`: the attributes of the certificate's list. -/
private theorem check_sound {i : OptimumIndexSelectionInstance} {w : Certificate}
    (h : check i w = true) : WellFormed i ∧ OptimumIndexSelectionFeasible i := by
  obtain ⟨k, rows, p⟩ := i
  obtain ⟨C, T⟩ := w
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hlen, hnd⟩, hC⟩, hCp⟩, hT⟩, hTnd⟩ := h
  have hT' := (tableOk_iff C T rows).1 hT
  subst hT'
  refine ⟨⟨hlen, hnd⟩, Finset.univ.filter (fun a : Fin k => a.val ∈ C), fun r s hrs => ?_, ?_⟩
  · have hne : proj C (rows.get r) ≠ proj C (rows.get s) := by
      intro heq
      apply hrs
      have h1 : (rows.map (proj C))[r.val]'(by simp) = (rows.map (proj C))[s.val]'(by simp) := by
        simpa using heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hTnd).1 h1)
    have hex : ∃ a ∈ C, (rows.get r).getD a 0 ≠ (rows.get s).getD a 0 := by
      by_contra hall
      exact hne (List.map_congr_left fun a ha => not_not.1 fun h => hall ⟨a, ha, h⟩)
    obtain ⟨a, haC, hdiff⟩ := hex
    exact ⟨⟨a, hC a haC⟩, by simp [haC], hdiff⟩
  · calc (Finset.univ.filter fun a : Fin k => a.val ∈ C).card ≤ C.toFinset.card := by
          refine Finset.card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn
          intro a ha
          simpa using (Finset.mem_filter.1 ha).2
      _ ≤ C.length := List.toFinset_card_le C
      _ ≤ p := hCp

/-! #### Completeness -/

/-- The attributes of `I`, in increasing order. -/
private def indexList {k : ℕ} (I : Finset (Fin k)) : List ℕ :=
  ((List.finRange k).filter fun a => decide (a ∈ I)).map Fin.val

private theorem length_indexList {k : ℕ} (I : Finset (Fin k)) : (indexList I).length = I.card := by
  rw [indexList, List.length_map]
  have hnd : ((List.finRange k).filter fun a => decide (a ∈ I)).Nodup :=
    (List.nodup_finRange k).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext a
  simp

private theorem mem_indexList {k : ℕ} {I : Finset (Fin k)} {a : ℕ} :
    a ∈ indexList I ↔ ∃ b ∈ I, b.val = a := by
  simp [indexList, List.mem_finRange]

/-- The certificate of an indexing set `I`: its attributes (none when there are no records) and
the values of the records at them. -/
private def certificateOf (i : OptimumIndexSelectionInstance) (I : Finset (Fin i.1)) :
    Certificate :=
  let C := if i.2.1 = [] then [] else indexList I
  (C, i.2.1.map (proj C))

/-- **Completeness.** A well-formed instance with an indexing set `I` of size at most `p` passes
the certificate of `I`. -/
private theorem check_complete {i : OptimumIndexSelectionInstance} (hw : WellFormed i)
    {I : Finset (Fin i.1)} (hI : IsIndexingSet i I) (hcard : I.card ≤ i.2.2) :
    check i (certificateOf i I) = true := by
  obtain ⟨k, rows, p⟩ := i
  obtain ⟨hlen, hnd⟩ := hw
  simp only [check, certificateOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  by_cases hr : rows = []
  · subst hr
    simp [tableOk]
  · simp only [hr, ite_false]
    refine ⟨⟨⟨⟨⟨hlen, hnd⟩, fun a ha => ?_⟩, ?_⟩, (tableOk_iff _ _ _).2 rfl⟩, ?_⟩
    · obtain ⟨b, -, rfl⟩ := mem_indexList.1 ha
      exact b.isLt
    · rw [length_indexList]
      exact hcard
    · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hnd
      by_contra hne
      obtain ⟨r, rfl⟩ := List.mem_iff_get.1 hx
      obtain ⟨s, rfl⟩ := List.mem_iff_get.1 hy
      have hrs : r ≠ s := fun h => hne (h ▸ rfl)
      obtain ⟨a, haI, hdiff⟩ := hI r s hrs
      apply hdiff
      exact List.map_inj_left.1 hxy a.val (mem_indexList.2 ⟨a, haI, rfl⟩)

/-! ### Normalizing the entries of a table

The scan below copies a natural-number payload and appends `true` to one that ends in `false`,
which gives the canonical encoding of its value; on the frames of the frames of a table it
normalizes every entry. The same scan is private to
`CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
-/

private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

private theorem scan_nat (p : List Bool) : scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

/-- The raw form of a table of payloads: the frames of its rows, each row the frames of its
entries. -/
private def enc2 (pss : List (List (List Bool))) : List Bool :=
  (pss.map fun ps => delimit (ps.map delimit).flatten).flatten

/-- A raw table with its entries normalized. -/
private def canonRows : List Bool → List Bool :=
  frameMap (frameStep natStep natFinish none) (fun _ => []) (false, none)

private theorem enc2_eq (pss : List (List (List Bool))) :
    enc2 pss = ((pss.map fun ps => (ps.map delimit).flatten).map delimit).flatten := by
  rw [enc2, List.map_map]
  rfl

private theorem canonRows_enc2 (pss : List (List (List Bool))) :
    canonRows (enc2 pss) = enc2 (pss.map (·.map normalizeNat)) := by
  unfold canonRows
  rw [enc2_eq, frameMap_frames]
  simp only [List.map_map, enc2]
  congr 1
  apply List.map_congr_left
  intro ps _
  change delimit (frameMap natStep natFinish none (ps.map delimit).flatten) = _
  rw [frameMap_frames]
  simp only [Function.comp_apply, List.map_map, scan_nat]
  rfl

private theorem countCheck_frames (dir : Bool) (L : List (List Bool)) (u : List Bool) :
    countCheck dir (L.map delimit).flatten u =
      L.all fun s => decide (u.length ≤ L.count s) == dir := by
  simp [countCheck, undelimitBlocks_flatten_delimit]

private theorem bitDecode_list_iff {α : Type} [BitstringEncoding α] (x : List Bool)
    (l : List α) : bitDecode x = some l ↔ ∃ bs : List (List Bool),
      x = (bs.map delimit).flatten ∧ List.Forall₂ (fun b a => bitDecode b = some a) bs l := by
  constructor
  · intro h
    change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at h
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
      List.mapM_eq_some_iff_forall₂.mp hm⟩
  · rintro ⟨bs, rfl, hf⟩
    change (undelimitBlocks _).bind (List.mapM bitDecode) = some l
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    exact List.mapM_eq_some_iff_forall₂.mpr hf

private theorem forall₂_nat_iff (bs : List (List Bool)) (l : List ℕ) :
    List.Forall₂ (fun b a => bitDecode (α := ℕ) b = some a) bs l ↔ l = bs.map decodeNat := by
  induction bs generalizing l with
  | nil => cases l <;> simp
  | cons b bs ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.forall₂_cons, ih, show bitDecode (α := ℕ) b = some (decodeNat b) from rfl]
      simp [eq_comm]

private theorem decode_rows_iff (R : List Bool) (rows : List (List ℕ)) :
    bitDecode R = some rows ↔ ∃ pss, R = enc2 pss ∧ rows = pss.map (·.map decodeNat) := by
  rw [bitDecode_list_iff]
  constructor
  · rintro ⟨bs, rfl, hf⟩
    induction hf with
    | nil => exact ⟨[], rfl, rfl⟩
    | @cons b row bs rows hb _ ih =>
      obtain ⟨ps, rfl, hps⟩ := (bitDecode_list_iff b row).mp hb
      obtain ⟨pss, he, rfl⟩ := ih
      refine ⟨ps :: pss, ?_, ?_⟩
      · simp only [List.map_cons, List.flatten_cons, he, enc2]
      · simp [(forall₂_nat_iff ps row).mp hps]
  · rintro ⟨pss, rfl, rfl⟩
    refine ⟨pss.map fun ps => (ps.map delimit).flatten, enc2_eq pss, ?_⟩
    induction pss with
    | nil => exact List.Forall₂.nil
    | cons ps pss ih =>
      exact List.Forall₂.cons ((bitDecode_list_iff _ _).mpr ⟨ps, rfl,
        (forall₂_nat_iff ps _).mpr rfl⟩) ih

/-- On a decoded table, the frame-multiplicity test on the normalized table says that its rows
are pairwise distinct. -/
private theorem countCheck_canonRows {R : List Bool} {rows : List (List ℕ)}
    (h : bitDecode R = some rows) :
    countCheck false (canonRows R) [true, true] = decide rows.Nodup := by
  obtain ⟨pss, rfl, rfl⟩ := (decode_rows_iff R rows).1 h
  have he : canonRows (enc2 pss) =
      (((pss.map (·.map decodeNat)).map bitEncode).map delimit).flatten := by
    rw [canonRows_enc2, enc2_eq]
    simp only [List.map_map]
    congr 2
    funext ps
    have he (l : List ℕ) : bitEncode l = (l.map fun n => delimit (encodeNat n)).flatten := by
      change ((l.map bitEncode).map delimit).flatten = _
      simp only [List.map_map]
      rfl
    simp [he, normalizeNat_eq_encode_decode, Function.comp_def]
  rw [he, countCheck_frames]
  have hinj : Function.Injective (bitEncode : List ℕ → List Bool) := fun a b h => by
    simpa using congrArg (bitDecode (α := List ℕ)) h
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← List.nodup_map_iff hinj,
    List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ (pss.map (·.map decodeNat)).map bitEncode
    · have := h a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    omega

/-! ### The check on raw bit strings -/

/-- The record `r` has as many components as the number `c`. -/
private def lenRaw (c r : List Bool) : Bool := frameCountEq c r

/-- The attribute `a` is below the number `c`. -/
private def idxRaw (c a : List Bool) : Bool := decide (decodeNat a < decodeNat c)

/-- The entry `e` is the value of the record `r` at the attribute `a`. -/
private def entryRaw (r e a : List Bool) : Bool := decide (decodeNat e = decodeNat (frameAt a r))

/-- The row `t` holds the values of the record `r` at the attributes listed in `c`. -/
private def projRaw (c t r : List Bool) : Bool := all2 entryRaw r t c

/-- The number of attributes of a raw instance `x`. -/
private def kRaw (x : List Bool) : List Bool := firstFrame x

/-- The records of a raw instance `x`. -/
private def rowsRaw (x : List Bool) : List Bool := firstFrame (afterFrame x)

/-- The bound of a raw instance `x`. -/
private def pRaw (x : List Bool) : List Bool := afterFrame (afterFrame x)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF lenRaw (kRaw x) (rowsRaw x) && countCheck false (canonRows (rowsRaw x)) [true, true] &&
    allF idxRaw (kRaw x) (firstFrame w) && !frameLt (pRaw x) (firstFrame w) &&
    all2 projRaw (firstFrame w) (afterFrame w) (rowsRaw x) &&
    countCheck false (canonRows (afterFrame w)) [true, true]

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := OptimumIndexSelectionInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem not_decide_lt (a b : ℕ) : (!decide (b < a)) = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · simp [h, Nat.not_lt.2 h]
  · simp [h, Nat.lt_of_not_le h]

private theorem decodeNat_frameAt {r : List Bool} {row : List ℕ} (hr : bitDecode r = some row)
    (j : List Bool) : decodeNat (frameAt j r) = row.getD (decodeNat j) 0 := by
  by_cases hj : decodeNat j < row.length
  · rw [decodeNat_eq_of_decode (frameAt_decode hr hj), List.getD_eq_getElem _ _ hj]
  · rw [List.getD_eq_default _ _ (by omega)]
    obtain ⟨bs, hbs, hf⟩ := (bitDecode_list_iff r row).1 hr
    subst hbs
    simp only [frameAt, undelimitBlocks_flatten_delimit]
    rw [List.getD_eq_default _ _ (by rw [hf.length_eq]; omega)]
    exact (decodeNat_eq_zero_iff []).2 rfl

private theorem projRaw_eq {c t r : List Bool} {C a b : List ℕ} (hc : bitDecode c = some C)
    (ht : bitDecode t = some a) (hr : bitDecode r = some b) : projRaw c t r = projOk C a b := by
  rw [projRaw, all2_decode ht hc (fun e j v n he hj => by
    rw [entryRaw, decodeNat_frameAt hr, decodeNat_eq_of_decode he, decodeNat_eq_of_decode hj])]
  rfl

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : OptimumIndexSelectionInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨k, rows, p⟩ := i
  obtain ⟨C, T⟩ := c
  obtain ⟨hk, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hrows, hp⟩ := decode_pair_fields hx₁
  obtain ⟨hC, hT⟩ := decode_pair_fields hw
  simp only [checkRaw, check, kRaw, rowsRaw, pRaw]
  rw [allF_decode hrows (fun b r hb => by
      rw [lenRaw, frameCountEq_decode hb, decodeNat_eq_of_decode hk]),
    countCheck_canonRows hrows,
    allF_decode hC (fun b a hb => by
      rw [idxRaw, decodeNat_eq_of_decode hb, decodeNat_eq_of_decode hk]),
    frameLt_decode hC, decodeNat_eq_of_decode hp, not_decide_lt,
    all2_decode hT hrows (fun t r a b ht hr => projRaw_eq hC ht hr),
    countCheck_canonRows hT]
  rfl

private theorem verify_of_decode {x w : List Bool} {i : OptimumIndexSelectionInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := OptimumIndexSelectionInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCanonRows : IsPolyTime canonRows := polyFrameMap _ _ _

private theorem polyCount {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => countCheck false (canonRows (f s)) [true, true] :=
  (polyPair (hf.comp polyCanonRows) (polyConst [true, true])).comp (isPolyTime_countCheck false)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hk := hX.comp hF
  have hrows := (hX.comp hA).comp hF
  have hp := (hX.comp hA).comp hA
  have hC := hW.comp hF
  have hT := hW.comp hA
  have hLen : IsPolyTime fun s => lenRaw (firstFrame s) (afterFrame s) := polyFrameCountEq hF hA
  have hIdx : IsPolyTime fun s => idxRaw (firstFrame s) (afterFrame s) := polyNatLt hA hF
  have hEntry : IsPolyTime fun s => entryRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyNatEq (hA.comp hF) (polyFrameAt (hA.comp hA) hF)
  have hProj : IsPolyTime fun s => projRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyAll2 hEntry (hA.comp hA) (hA.comp hF) hF
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyAllF hLen hk hrows) (polyCount hrows)) (polyAllF hIdx hk hC))
    (polyNotB (polyFrameLt hp hC))) (polyAll2 hProj hC hT hrows)) (polyCount hT)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable OptimumIndexSelectionInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem length_encode_nats_le (l : List ℕ) (a : ℕ) (h : ∀ v ∈ l, v.size ≤ a) :
    (bitEncode l).length ≤ l.length * (2 * a + 1) := by
  induction l with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons v l ih =>
    have hv := h v (by simp)
    have hl := ih fun u hu => h u (by simp [hu])
    change (delimit (bitEncode v) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem length_encode_table_le (T : List (List ℕ)) (m a : ℕ)
    (h : ∀ t ∈ T, t.length ≤ m ∧ ∀ v ∈ t, v.size ≤ a) :
    (bitEncode T).length ≤ T.length * (2 * (m * (2 * a + 1)) + 1) := by
  induction T with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons t T ih =>
    obtain ⟨htm, hts⟩ := h t (by simp)
    have hT := ih fun u hu => h u (by simp [hu])
    have ht := length_encode_nats_le t a hts
    have htm' : t.length * (2 * a + 1) ≤ m * (2 * a + 1) := Nat.mul_le_mul_right _ htm
    change (delimit (bitEncode t) ++ bitEncode T).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- **The certificate is short.** The certificate of an indexing set of a well-formed instance is
at most `16 (|x| + 1)³` bits long on an encoding `x`. -/
private theorem length_certificateOf_le {x : List Bool} {i : OptimumIndexSelectionInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (I : Finset (Fin i.1)) :
    (bitEncode (certificateOf i I)).length ≤ 16 * (x.length + 1) ^ 3 := by
  obtain ⟨k, rows, p⟩ := i
  obtain ⟨kw, x₁, rfl, hk, hx₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨rowsw, pw, rfl, hrows, hp⟩ :=
    Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx₁
  set y := (delimit kw ++ (delimit rowsw ++ pw)).length + 1 with hy_def
  have hy : y = 2 * kw.length + 2 * rowsw.length + pw.length + 3 := by
    simp only [hy_def, List.length_append, length_delimit]
    omega
  set L := rowsw.length + 1 with hL
  have hsum := sum_le_of_decode (fun r : List ℕ => (r.map fun v => v.size - 1).sum)
    (fun b r hb => sum_le_of_decode (fun v : ℕ => v.size - 1) (fun q v hq => by
      have := size_decodeNat_le q
      rw [decodeNat_eq_of_decode hq] at this
      omega) hb) hrows
  have hlsum := sum_le_of_decode (fun r : List ℕ => r.length)
    (fun b r hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hrows
  have hsize : ∀ r ∈ rows, ∀ v ∈ r, v.size ≤ L := by
    intro r hr v hv
    have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun v : ℕ => v.size - 1) hv)
    have h2 := List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun r : List ℕ => (r.map fun v => v.size - 1).sum) hr)
    omega
  have hn : rows.length ≤ rowsw.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hrows
  by_cases hr : rows = []
  · subst hr
    have h0 : (bitEncode (certificateOf (k, [], p) I)).length = 1 := rfl
    rw [h0]
    have : 1 ≤ y ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  · obtain ⟨hlen, -⟩ := hw
    obtain ⟨r₀, hr₀⟩ := List.exists_mem_of_ne_nil rows hr
    have hkL : k ≤ rowsw.length := by
      have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun r : List ℕ => r.length) hr₀)
      have h2 := hlen r₀ hr₀
      dsimp only at h1 h2
      omega
    set C := indexList I with hC_def
    have hcert : certificateOf (k, rows, p) I = (C, rows.map (proj C)) := by
      simp [certificateOf, hr, hC_def]
    have hCk : C.length ≤ k := by
      rw [hC_def, length_indexList]
      exact (Finset.card_le_univ I).trans (by simp)
    have hCsize : ∀ a ∈ C, a.size ≤ L := by
      intro a ha
      obtain ⟨b, -, rfl⟩ := mem_indexList.1 ha
      have h1 : b.val.size ≤ b.val := Nat.size_le.2 Nat.lt_two_pow_self
      have h2 := b.isLt
      omega
    have hTrows : ∀ t ∈ rows.map (proj C), t.length ≤ C.length ∧ ∀ v ∈ t, v.size ≤ L := by
      intro t ht
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ht
      refine ⟨by simp [proj], fun v hv => ?_⟩
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hv
      by_cases ha : a < r.length
      · rw [List.getD_eq_getElem _ _ ha]
        exact hsize r hr _ (List.getElem_mem ha)
      · rw [List.getD_eq_default _ _ (by omega)]
        simp
    have hencC := length_encode_nats_le C L hCsize
    have hencT := length_encode_table_le (rows.map (proj C)) C.length L hTrows
    rw [List.length_map] at hencT
    rw [hcert]
    change (delimit (bitEncode C) ++ bitEncode (rows.map (proj C))).length ≤ _
    simp only [List.length_append, length_delimit]
    have hCy : C.length ≤ y := by omega
    have hny : rows.length ≤ y := by omega
    have hLy : L ≤ y := by omega
    have hy1 : 1 ≤ y := by omega
    have e1 : C.length * (2 * L + 1) ≤ y * (2 * y + 1) := Nat.mul_le_mul hCy (by omega)
    have e2 : rows.length * (2 * (C.length * (2 * L + 1)) + 1) ≤ y * (2 * (y * (2 * y + 1)) + 1) :=
      Nat.mul_le_mul hny (by omega)
    have e3 : y ≤ y * y := Nat.le_mul_of_pos_right _ hy1
    have e4 : y * y ≤ y * y * y := Nat.le_mul_of_pos_right _ hy1
    nlinarith

/-- **OPTIMUM INDEX SELECTION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem optimumIndexSelection_mem_NP :
    optimumIndexSelectionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := OptimumIndexSelectionInstance) x with
  | none =>
    simp [optimumIndexSelectionDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [optimumIndexSelectionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, I, hI, hcard⟩
      refine ⟨bitEncode (certificateOf i I), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hw I
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hI hcard
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.OptimumIndexSelection
