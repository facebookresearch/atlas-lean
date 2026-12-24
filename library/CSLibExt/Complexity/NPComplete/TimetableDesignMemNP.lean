/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TIMETABLE DESIGN belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS19] TIMETABLE
DESIGN;
S. Even, A. Itai, and A. Shamir, "On the complexity of timetable and
multicommodity flow problems", SIAM Journal on Computing 5 (1976), 691-703,
doi:10.1137/0205048.
-/
module

public import CSLibExt.Complexity.NPComplete.TimetableDesignDefs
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
# TIMETABLE DESIGN belongs to NP

A certificate is a triple `(I, J, W)`: a list `I` of labels for the craftsmen, a list `J` of labels
for the tasks, and, for each craftsman `c` and task `t`, the list `W[c][t]` of the periods in which
`c` works on `t`. The check `check i (I, J, W)` asks that the instance is well formed, that the
labels in `I` and in `J` and the periods in each `W[c][t]` are pairwise distinct, that
`W[c][t]` has `R(c, t)` entries, each available to both `c` and `t`, and that a period listed in
both `W[c][t]` and `W[c'][t']` has `c = c'` exactly when `t = t'`. The labels let the check
compare positions: two craftsmen are equal exactly when their labels are, and so are two tasks.
Periods are only compared, never enumerated, so the certificate stays short when `|H|` is large.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  timetable (`c` works on `t` in the periods of `W[c][t]`), and a well-formed instance with a
  timetable passes the certificate that lists, for each pair `(c, t)`, the periods in which `c`
  works on `t`, labelled by positions; that certificate has at most `16 (|x| + 1)⁴` bits on an
  encoding `x` (`length_certificateOf_le_of_decode`).
* `checkRaw`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` and, for distinctness, the
  frame-multiplicity check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on frames
  whose binary numbers are normalized (`polyCheckRaw`); `checkRaw_eq` relates it to `check`.
* `timetableDesign_mem_NP`: TIMETABLE DESIGN belongs to NP, with the verifier
  `verifyWith TimetableDesignInstance Certificate checkRaw`.

The first section collects the helpers copied or adapted from other modules' private code, each
with a note naming its source: `decodeNat_eq_of_decode` and `size_decodeNat_le` are copied from
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, whose `verify`,
`verify_of_decode`, `verify_of_decode_none_left`, `verify_of_decode_none_right` and `polyVerify`
the verifier layer `verifyWith` and its lemmas adapt for any raw check; the normalizing scan
(`natStep`, `natFinish`, `scan_nat_aux`, `scan_nat`) is copied from
`CSLibExt.Complexity.NPComplete.KAnonymityMemNP`. The final assembly follows
`ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TimetableDesign

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyPair)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Helpers copied or adapted from other modules' private code

Every declaration in this section copies or adapts a private helper of another module, as its note
says, so that one later change can replace them with shared public lemmas. -/

-- Copy of the private lemma `decodeNat_eq_of_decode` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

-- Copy of the private lemma `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- Copy of the private `natStep` of `KAnonymityMemNP.lean`.
/-- One step of the scan that normalizes a binary number. -/
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

-- Copy of the private `natFinish` of `KAnonymityMemNP.lean`.
/-- The final output of the scan that normalizes a binary number. -/
private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

-- Copy of the private lemma `scan_nat_aux` of `KAnonymityMemNP.lean`.
private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [Cslib.Complexity.PolynomialEncoding.StreamScan.scan, natStep, ih,
      List.cons_append]
    cases p <;> simp [List.getLast?_cons]

-- Copy of the private lemma `scan_nat` of `KAnonymityMemNP.lean`.
private theorem scan_nat (p : List Bool) : scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`, for any raw check.
/-- **The verifier.** The instance decodes as an `α`, the certificate as a `β`, and the raw check
`chk` passes. -/
private def verifyWith (α β : Type) [BitstringEncoding α] [BitstringEncoding β]
    (chk : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := α) q.1).isSome && (bitDecode (α := β) q.2).isSome && chk q.1 q.2

-- Adapted from the private lemma `verify_of_decode` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem verifyWith_of_decode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {chk : List Bool → List Bool → Bool} {x w : List Bool} {i : α} {z : β}
    (hx : bitDecode x = some i) (hw : bitDecode w = some z) :
    verifyWith α β chk (x, w) = chk x w := by
  simp [verifyWith, hx, hw]

-- Adapted from the private lemma `verify_of_decode_none_left` of
-- `ConjunctiveBooleanQueryMemNP.lean`.
private theorem verifyWith_of_decode_none_left {α β : Type} [BitstringEncoding α]
    [BitstringEncoding β] {chk : List Bool → List Bool → Bool} {x : List Bool}
    (hx : bitDecode (α := α) x = none) (w : List Bool) : verifyWith α β chk (x, w) = false := by
  simp [verifyWith, hx]

-- Adapted from the private lemma `verify_of_decode_none_right` of
-- `ConjunctiveBooleanQueryMemNP.lean`.
private theorem verifyWith_of_decode_none_right {α β : Type} [BitstringEncoding α]
    [BitstringEncoding β] {chk : List Bool → List Bool → Bool} {w : List Bool}
    (hw : bitDecode (α := β) w = none) (x : List Bool) : verifyWith α β chk (x, w) = false := by
  simp [verifyWith, hw]

-- Adapted from the private lemma `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyVerifyWith {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {chk : List Bool → List Bool → Bool} (hα : PolyDecodable α) (hβ : PolyDecodable β)
    (hchk : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => chk (X s) (W s)) : IsPolyTime (verifyWith α β chk) := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have h := combine Bool.and (combine Bool.and (hα _ hX) (hβ _ hW)) (hchk hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verifyWith]

/-! ### The check on decoded instances -/

/-- The certificate: labels `I` for the craftsmen and `J` for the tasks, and the lists `W[c][t]`
of the periods in which craftsman `c` works on task `t`. -/
private abbrev Certificate := List ℕ × List ℕ × List (List (List ℕ))

/-- Every period listed in `a` lies below `n`. -/
private def hoursBelow (n : ℕ) (a : List ℕ) : Bool := a.all fun h => decide (h < n)

/-- Well-formedness of an instance, as a Boolean. -/
private def wellFormedB (i : TimetableDesignInstance) : Bool :=
  decide (i.2.2.2.1.length = i.2.1) && i.2.2.2.1.all (hoursBelow i.1) &&
    decide (i.2.2.2.2.1.length = i.2.2.1) && i.2.2.2.2.1.all (hoursBelow i.1) &&
    decide (i.2.2.2.2.2.length = i.2.1) &&
    i.2.2.2.2.2.all fun row => decide (row.length = i.2.2.1)

/-- The lists `W[c][t]` have the required lengths `R(c, t)`. -/
private def countsOk (R : List (List ℕ)) (W : List (List (List ℕ))) : Bool :=
  decide (R.length = W.length) && (R.zip W).all fun p =>
    decide (p.1.length = p.2.length) && (p.1.zip p.2).all fun q => decide (q.2.length = q.1)

/-- Every period of `W[c][t]` is available to the craftsman `c` and to the task `t`. -/
private def availOk (AC AT : List (List ℕ)) (W : List (List (List ℕ))) : Bool :=
  decide (AC.length = W.length) && (AC.zip W).all fun p =>
    decide (AT.length = p.2.length) && (AT.zip p.2).all fun q =>
      q.2.all fun h => p.1.contains h && q.1.contains h

/-- A period `h` of `W[c][t]` that is also a period of `W[c'][t']` has `c = c'` exactly when
`t = t'`, comparing craftsmen and tasks by their labels in `I` and `J`. -/
private def uniqueOk (I J : List ℕ) (W : List (List (List ℕ))) : Bool :=
  decide (I.length = W.length) && (I.zip W).all fun p =>
    decide (J.length = p.2.length) && (J.zip p.2).all fun q =>
      q.2.all fun h =>
        decide (I.length = W.length) && (I.zip W).all fun p' =>
          decide (J.length = p'.2.length) && (J.zip p'.2).all fun q' =>
            !q'.2.contains h || (decide (p'.1 = p.1) == decide (q'.1 = q.1))

/-- The check of a certificate against a decoded instance. -/
private def check (i : TimetableDesignInstance) (z : Certificate) : Bool :=
  wellFormedB i && decide z.1.Nodup && decide z.2.1.Nodup &&
    (z.2.2.all fun row => row.all fun cell => decide cell.Nodup) &&
    countsOk i.2.2.2.2.2 z.2.2 && availOk i.2.2.2.1 i.2.2.2.2.1 z.2.2 && uniqueOk z.1 z.2.1 z.2.2

private theorem wellFormedB_iff (i : TimetableDesignInstance) :
    wellFormedB i = true ↔ WellFormed i := by
  obtain ⟨H, C, T, AC, AT, R⟩ := i
  simp [wellFormedB, WellFormed, hoursBelow, and_assoc]

/-- A check over the pairs of two zipped lists, read position by position. -/
private theorem zip_all_iff {α β : Type} (Q : α × β → Bool) (as : List α) (bs : List β) :
    (decide (as.length = bs.length) && (as.zip bs).all Q) = true ↔
      ∃ h : as.length = bs.length, ∀ k (hk : k < bs.length), Q (as[k]'(h ▸ hk), bs[k]) = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun k hk => ?_⟩
    have hk' : k < (as.zip bs).length := by simp [List.length_zip, hl, hk]
    simpa [List.getElem_zip] using h _ (List.getElem_mem hk')
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun p hp => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    have hk2 : k < bs.length := by simp only [List.length_zip] at hk; omega
    simpa [List.getElem_zip] using h k hk2

/-- A list of distinct periods below `n` lists exactly as many periods as the finite set of
periods `h < n` that it contains. -/
private theorem card_filter_contains {n : ℕ} {l : List ℕ} (hl : l.Nodup) (hn : ∀ h ∈ l, h < n) :
    (Finset.univ.filter fun h : Fin n => l.contains h = true).card = l.length := by
  rw [← List.toFinset_card_of_nodup hl, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext h
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, List.contains_iff_mem,
    Fin.valEmbedding_apply, List.mem_toFinset]
  constructor
  · rintro ⟨h', hh', rfl⟩
    exact hh'
  · intro hh
    exact ⟨⟨h, hn h hh⟩, hh, rfl⟩

/-- **Soundness.** A passing certificate gives a well-formed instance with a timetable. -/
private theorem check_sound {i : TimetableDesignInstance} {z : Certificate}
    (h : check i z = true) : WellFormed i ∧ TimetableDesignFeasible i := by
  obtain ⟨H, C, T, AC, AT, R⟩ := i
  obtain ⟨I, J, W⟩ := z
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hwf, hI⟩, hJ⟩, hcells⟩, hcounts⟩, havail⟩, huniq⟩ := h
  have hw := (wellFormedB_iff _).mp hwf
  obtain ⟨hAC, hACH, hAT, hATH, hR, hRT⟩ := hw
  dsimp only at hAC hACH hAT hATH hR hRT
  rw [countsOk] at hcounts
  rw [availOk] at havail
  rw [uniqueOk] at huniq
  obtain ⟨hRW, hcounts⟩ := (zip_all_iff _ _ _).mp hcounts
  obtain ⟨hACW, havail⟩ := (zip_all_iff _ _ _).mp havail
  obtain ⟨hIW, huniq⟩ := (zip_all_iff _ _ _).mp huniq
  simp only at hcounts havail huniq
  -- The rows of `W` have `|T|` entries.
  have hrow : ∀ c (hc : c < W.length), W[c].length = T := by
    intro c hc
    obtain ⟨hl, _⟩ := (zip_all_iff _ _ _).mp (havail c hc)
    omega
  have hCW : C = W.length := by omega
  refine ⟨⟨hAC, hACH, hAT, hATH, hR, hRT⟩, fun c t h => ((W.getD c []).getD t []).contains h,
    ?_, ?_, ?_, ?_⟩
  · intro c t p hp
    dsimp only at hp ⊢
    have hc0 : (c : ℕ) < C := c.2
    have ht0 : (t : ℕ) < T := t.2
    have hc : (c : ℕ) < W.length := hCW ▸ c.2
    have ht : (t : ℕ) < W[(c : ℕ)].length := (hrow c hc).symm ▸ t.2
    rw [List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ ht] at hp
    obtain ⟨_, hv⟩ := (zip_all_iff _ _ _).mp (havail c hc)
    have := (List.all_eq_true.mp (hv t ht)) (p : ℕ) (List.contains_iff_mem.mp hp)
    simp only [Bool.and_eq_true, List.contains_iff_mem] at this
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact this
  · intro p c t t' hp hp'
    dsimp only at hp hp'
    have hc : (c : ℕ) < W.length := hCW ▸ c.2
    have ht : (t : ℕ) < W[(c : ℕ)].length := (hrow c hc).symm ▸ t.2
    have ht' : (t' : ℕ) < W[(c : ℕ)].length := (hrow c hc).symm ▸ t'.2
    rw [List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ ht] at hp
    rw [List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ ht'] at hp'
    obtain ⟨hJl, hu⟩ := (zip_all_iff _ _ _).mp (huniq c hc)
    have h1 := List.all_eq_true.mp (hu t ht) (p : ℕ) (List.contains_iff_mem.mp hp)
    obtain ⟨_, h2⟩ := (zip_all_iff _ _ _).mp h1
    simp only at h2
    obtain ⟨_, h3⟩ := (zip_all_iff _ _ _).mp (h2 c hc)
    simp only at h3
    have h4 := h3 t' ht'
    simp only [hp', Bool.not_true, Bool.false_or, beq_iff_eq, decide_true, true_eq_decide_iff]
      at h4
    exact Fin.ext ((hJ.getElem_inj_iff).mp h4.symm)
  · intro p t c c' hp hp'
    dsimp only at hp hp'
    have hc : (c : ℕ) < W.length := hCW ▸ c.2
    have hc' : (c' : ℕ) < W.length := hCW ▸ c'.2
    have ht : (t : ℕ) < W[(c : ℕ)].length := (hrow c hc).symm ▸ t.2
    have ht' : (t : ℕ) < W[(c' : ℕ)].length := (hrow c' hc').symm ▸ t.2
    rw [List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ ht] at hp
    rw [List.getD_eq_getElem _ _ hc', List.getD_eq_getElem _ _ ht'] at hp'
    obtain ⟨_, hu⟩ := (zip_all_iff _ _ _).mp (huniq c hc)
    have h1 := List.all_eq_true.mp (hu t ht) (p : ℕ) (List.contains_iff_mem.mp hp)
    obtain ⟨_, h2⟩ := (zip_all_iff _ _ _).mp h1
    simp only at h2
    obtain ⟨_, h3⟩ := (zip_all_iff _ _ _).mp (h2 c' hc')
    simp only at h3
    have h4 := h3 t ht'
    simp only [hp', Bool.not_true, Bool.false_or, beq_iff_eq, decide_true, decide_eq_true_eq]
      at h4
    exact (Fin.ext ((hI.getElem_inj_iff).mp h4)).symm
  · intro c t
    dsimp only
    have hc0 : (c : ℕ) < C := c.2
    have ht0 : (t : ℕ) < T := t.2
    have hc : (c : ℕ) < W.length := hCW ▸ c.2
    have ht : (t : ℕ) < W[(c : ℕ)].length := (hrow c hc).symm ▸ t.2
    obtain ⟨_, hn⟩ := (zip_all_iff _ _ _).mp (hcounts c hc)
    have hlen := hn t ht
    simp only [decide_eq_true_eq] at hlen
    obtain ⟨_, hv⟩ := (zip_all_iff _ _ _).mp (havail c hc)
    simp only [List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ ht]
    have hcR : (c : ℕ) < R.length := by omega
    rw [List.getD_eq_getElem R [] hcR,
      List.getD_eq_getElem _ 0 (show (t : ℕ) < R[(c : ℕ)].length by
        rw [hRT _ (List.getElem_mem hcR)]; exact ht0)]
    rw [card_filter_contains (hcells _ (List.getElem_mem hc) _ (List.getElem_mem ht)), hlen]
    intro p hp
    have := (List.all_eq_true.mp (hv t ht)) p hp
    simp only [Bool.and_eq_true, List.contains_iff_mem] at this
    exact hACH _ (List.getElem_mem (by omega)) p this.1

/-- The periods in which the timetable `f` has the craftsman `c` work on the task `t`, in
increasing order. -/
private def cellOf {C T H : ℕ} (f : Fin C → Fin T → Fin H → Bool) (c : Fin C) (t : Fin T) :
    List ℕ :=
  ((Finset.univ.filter fun h => f c t h = true).map Fin.valEmbedding).sort (· ≤ ·)

private theorem mem_cellOf {C T H : ℕ} {f : Fin C → Fin T → Fin H → Bool} {c : Fin C}
    {t : Fin T} {h : ℕ} : h ∈ cellOf f c t ↔ ∃ hh : h < H, f c t ⟨h, hh⟩ = true := by
  simp only [cellOf, Finset.mem_sort, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨h', hh', rfl⟩
    exact ⟨h'.2, hh'⟩
  · rintro ⟨hh, hf⟩
    exact ⟨⟨h, hh⟩, hf, rfl⟩

/-- The certificate of a timetable `f`: the positions as labels, and the periods of each pair. -/
private def certificateOf {C T H : ℕ} (f : Fin C → Fin T → Fin H → Bool) : Certificate :=
  (List.range C, List.range T,
    (List.finRange C).map fun c => (List.finRange T).map fun t => cellOf f c t)

/-- **Completeness.** A well-formed instance with a timetable passes the certificate of that
timetable. -/
private theorem check_complete {i : TimetableDesignInstance} (hw : WellFormed i)
    {f : Fin i.2.1 → Fin i.2.2.1 → Fin i.1 → Bool}
    (h1 : ∀ c t h, f c t h = true →
      (h : ℕ) ∈ i.2.2.2.1.getD c [] ∧ (h : ℕ) ∈ i.2.2.2.2.1.getD t [])
    (h2 : ∀ h c t t', f c t h = true → f c t' h = true → t = t')
    (h3 : ∀ h t c c', f c t h = true → f c' t h = true → c = c')
    (h4 : ∀ c t, (Finset.univ.filter fun h => f c t h = true).card =
      (i.2.2.2.2.2.getD c []).getD t 0) :
    check i (certificateOf f) = true := by
  obtain ⟨H, C, T, AC, AT, R⟩ := i
  have hw' := hw
  obtain ⟨hAC, hACH, hAT, hATH, hR, hRT⟩ := hw
  dsimp only at hAC hACH hAT hATH hR hRT h1 h2 h3 h4 f
  simp only [check, certificateOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨(wellFormedB_iff _).mpr hw', decide_eq_true List.nodup_range⟩,
    decide_eq_true List.nodup_range⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro row hrow cell hcell
    simp only [List.mem_map, List.mem_finRange, true_and] at hrow
    obtain ⟨c, rfl⟩ := hrow
    simp only [List.mem_map, List.mem_finRange, true_and] at hcell
    obtain ⟨t, rfl⟩ := hcell
    exact Finset.sort_nodup _ _
  · rw [countsOk, zip_all_iff]
    refine ⟨by simp [hR], fun c hc => ?_⟩
    simp only [List.length_map, List.length_finRange] at hc
    simp only [List.getElem_map, List.getElem_finRange]
    rw [zip_all_iff]
    have hcR : c < R.length := by omega
    have hRc : R[c].length = T := hRT _ (List.getElem_mem hcR)
    refine ⟨by simp [hRc], fun t ht => ?_⟩
    simp only [List.length_map, List.length_finRange] at ht
    simp only [List.getElem_map, List.getElem_finRange, decide_eq_true_eq, cellOf,
      Finset.length_sort, Finset.card_map]
    have := h4 ⟨c, by omega⟩ ⟨t, ht⟩
    rw [List.getD_eq_getElem _ _ hcR, List.getD_eq_getElem _ _ (by omega)] at this
    exact this
  · rw [availOk, zip_all_iff]
    refine ⟨by simp [hAC], fun c hc => ?_⟩
    simp only [List.length_map, List.length_finRange] at hc
    simp only [List.getElem_map, List.getElem_finRange]
    rw [zip_all_iff]
    refine ⟨by simp [hAT], fun t ht => ?_⟩
    simp only [List.length_map, List.length_finRange] at ht
    simp only [List.getElem_map, List.getElem_finRange, List.all_eq_true, Bool.and_eq_true,
      List.contains_iff_mem]
    intro h hh
    obtain ⟨hhH, hf⟩ := mem_cellOf.mp hh
    have := h1 _ _ _ hf
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
    exact this
  · rw [uniqueOk, zip_all_iff]
    refine ⟨by simp, fun c hc => ?_⟩
    simp only [List.length_map, List.length_finRange] at hc
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    rw [zip_all_iff]
    refine ⟨by simp, fun t ht => ?_⟩
    simp only [List.length_map, List.length_finRange] at ht
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, List.all_eq_true]
    intro h hh
    obtain ⟨hhH, hf⟩ := mem_cellOf.mp hh
    rw [zip_all_iff]
    refine ⟨by simp, fun c' hc' => ?_⟩
    simp only [List.length_map, List.length_finRange] at hc'
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    rw [zip_all_iff]
    refine ⟨by simp, fun t' ht' => ?_⟩
    simp only [List.length_map, List.length_finRange] at ht'
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, Bool.or_eq_true,
      Bool.not_eq_true', beq_iff_eq, decide_eq_decide]
    by_cases hh' : (cellOf f ⟨c', by omega⟩ ⟨t', ht'⟩).contains h = true
    · right
      obtain ⟨hhH', hf'⟩ := mem_cellOf.mp (List.contains_iff_mem.mp hh')
      constructor
      · rintro rfl
        exact congrArg Fin.val (h2 _ _ _ _ hf' hf)
      · rintro rfl
        exact congrArg Fin.val (h3 _ _ _ _ hf' hf)
    · left
      simpa using hh'

/-! ### The check on raw bit strings -/

/-- A binary number `e` equal to the binary number `h`, read on `delimit h ++ e`. -/
private def natEqRaw (h e : List Bool) : Bool := decide (decodeNat e = decodeNat h)

/-- Every period of a list `a` lies below `N`, read on `delimit N ++ a`. -/
private def hoursBelowRaw (N a : List Bool) : Bool :=
  allF (fun N h => decide (decodeNat h < decodeNat N)) N a

/-- Well-formedness, read on a raw instance `x`. -/
private def wellFormedRaw (x : List Bool) : Bool :=
  frameCountEq (firstFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame (afterFrame x)))) &&
    allF hoursBelowRaw (firstFrame x) (firstFrame (afterFrame (afterFrame (afterFrame x)))) &&
    frameCountEq (firstFrame (afterFrame (afterFrame x)))
      (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame x))))) &&
    allF hoursBelowRaw (firstFrame x)
      (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame x))))) &&
    frameCountEq (firstFrame (afterFrame x))
      (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame x))))) &&
    allF frameCountEq (firstFrame (afterFrame (afterFrame x)))
      (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame x)))))

/-- A list of binary numbers without repetitions, read on its raw encoding: the numbers are
normalized, and then no frame may occur twice. -/
private def nodupRaw (l : List Bool) : Bool :=
  countCheck false (frameMap natStep natFinish none l) [true, true]

/-- The periods of every list `W[c][t]` are distinct, read on the raw `W`. -/
private def cellsNodupRaw (W : List Bool) : Bool :=
  allF (fun _ row => allF (fun _ cell => nodupRaw cell) [] row) [] W

/-- A row of `R` and a row of `W`: the lists of `W` have the required lengths, read on
`delimit c ++ delimit r ++ row` for any `c`. -/
private def countsRowRaw (_ r row : List Bool) : Bool :=
  all2 (fun _ n cell => frameCountEq n cell) [] r row

/-- A period `h` listed in both `a` and `b`, read on `delimit (delimit a ++ b) ++ h`. -/
private def availHourRaw (c h : List Bool) : Bool :=
  anyF natEqRaw h (firstFrame c) && anyF natEqRaw h (afterFrame c)

/-- The periods of a cell available to the craftsman's list `a` and the task's list `b`, read on
`delimit a ++ delimit b ++ cell`. -/
private def availCellRaw (a b cell : List Bool) : Bool := allF availHourRaw (delimit a ++ b) cell

/-- A row of `W` against the craftsman's list `a` and the task lists `AT`, read on
`delimit AT ++ delimit a ++ row`. -/
private def availRowRaw (AT a row : List Bool) : Bool := all2 availCellRaw a AT row

/-- Innermost step of the uniqueness check, read on
`delimit (delimit a ++ delimit b ++ delimit h ++ a') ++ delimit b' ++ cell'`: the period `h` is
not in `cell'`, or the labels satisfy `a' = a` exactly when `b' = b`. -/
private def uniq5 (c b' cell' : List Bool) : Bool :=
  !anyF natEqRaw (firstFrame (afterFrame (afterFrame c))) cell' ||
    (decide (decodeNat (afterFrame (afterFrame (afterFrame c))) = decodeNat (firstFrame c)) ==
      decide (decodeNat b' = decodeNat (firstFrame (afterFrame c))))

/-- The uniqueness check against a row `row'` labelled `a'`, read on
`delimit (delimit a ++ delimit b ++ delimit h ++ J) ++ delimit a' ++ row'`. -/
private def uniq4 (c a' row' : List Bool) : Bool :=
  all2 uniq5 (delimit (firstFrame c) ++ (delimit (firstFrame (afterFrame c)) ++
    (delimit (firstFrame (afterFrame (afterFrame c))) ++ a')))
    (afterFrame (afterFrame (afterFrame c))) row'

/-- The uniqueness check for a period `h` of the cell labelled `(a, b)`, read on
`delimit (delimit a ++ delimit b ++ delimit I ++ delimit J ++ W) ++ h`. -/
private def uniq3 (c h : List Bool) : Bool :=
  all2 uniq4 (delimit (firstFrame c) ++ (delimit (firstFrame (afterFrame c)) ++
    (delimit h ++ firstFrame (afterFrame (afterFrame (afterFrame c))))))
    (firstFrame (afterFrame (afterFrame c))) (afterFrame (afterFrame (afterFrame (afterFrame c))))

/-- The uniqueness check for a cell `cell` labelled `b` of the row labelled `a`, read on
`delimit (delimit a ++ delimit I ++ delimit J ++ W) ++ delimit b ++ cell`. -/
private def uniq2 (c b cell : List Bool) : Bool :=
  allF uniq3 (delimit (firstFrame c) ++ (delimit b ++ afterFrame c)) cell

/-- The uniqueness check for a row `row` labelled `a`, read on
`delimit (delimit I ++ delimit J ++ W) ++ delimit a ++ row`. -/
private def uniq1 (c a row : List Bool) : Bool :=
  all2 uniq2 (delimit a ++ c) (firstFrame (afterFrame c)) row

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  wellFormedRaw x && nodupRaw (firstFrame w) && nodupRaw (firstFrame (afterFrame w)) &&
    cellsNodupRaw (afterFrame (afterFrame w)) &&
    all2 countsRowRaw [] (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame x)))))
      (afterFrame (afterFrame w)) &&
    all2 availRowRaw (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame x)))))
      (firstFrame (afterFrame (afterFrame (afterFrame x)))) (afterFrame (afterFrame w)) &&
    all2 uniq1 w (firstFrame w) (afterFrame (afterFrame w))

/-! ### The raw check reads the decoded instance -/

private theorem memRaw_eq (h : List Bool) {l : List Bool} {L : List ℕ}
    (hl : bitDecode l = some L) : anyF natEqRaw h l = L.contains (decodeNat h) := by
  rw [anyF_decode (Q := fun v => decide (v = decodeNat h)) hl
    (fun e v he => by rw [natEqRaw, decodeNat_eq_of_decode he])]
  rw [Bool.eq_iff_iff]
  simp [List.any_eq_true]

private theorem hoursBelowRaw_eq (N a : List Bool) {l : List ℕ} (ha : bitDecode a = some l) :
    hoursBelowRaw N a = hoursBelow (decodeNat N) l :=
  allF_decode ha fun e v he => by rw [decodeNat_eq_of_decode he]

private theorem wellFormedRaw_eq {x : List Bool} {i : TimetableDesignInstance}
    (hx : bitDecode x = some i) : wellFormedRaw x = wellFormedB i := by
  obtain ⟨H, C, T, AC, AT, R⟩ := i
  obtain ⟨hH, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hC, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hT, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hAC, hx₄⟩ := decode_pair_fields hx₃
  obtain ⟨hAT, hR⟩ := decode_pair_fields hx₄
  simp only [wellFormedRaw, wellFormedB, frameCountEq_decode hAC, frameCountEq_decode hAT,
    frameCountEq_decode hR, decodeNat_eq_of_decode hC, decodeNat_eq_of_decode hT]
  rw [allF_decode hAC (fun a l ha => hoursBelowRaw_eq _ a ha),
    allF_decode hAT (fun a l ha => hoursBelowRaw_eq _ a ha),
    allF_decode hR (fun r row hr => frameCountEq_decode hr _), decodeNat_eq_of_decode hH,
    decodeNat_eq_of_decode hT]

-- Private glue: the distinctness of decoded binary numbers through `countCheck` on normalized
-- frames. Sibling membership proofs, such as `KAnonymityMemNP` for the rows of its table, use the
-- same glue.
private theorem nodupRaw_eq {l : List Bool} {L : List ℕ} (h : bitDecode l = some L) :
    nodupRaw l = decide L.Nodup := by
  change (undelimitBlocks l).bind (List.mapM bitDecode) = some L at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  have hn : bs.map normalizeNat = L.map encodeNat := by
    clear h hb hm
    induction hf with
    | nil => rfl
    | cons hba _ ih =>
      simp only [List.map_cons, ih, normalizeNat_eq_encode_decode,
        decodeNat_eq_of_decode hba]
  rw [nodupRaw, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, frameMap_frames]
  simp only [scan_nat]
  have hinj : Function.Injective encodeNat := encodingNatBool.encode_injective
  rw [show (bs.map fun p => delimit (normalizeNat p)) = (bs.map normalizeNat).map delimit by
    simp, hn, Bool.eq_iff_iff, decide_eq_true_eq, ← List.nodup_map_iff hinj]
  simp only [countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true, beq_iff_eq,
    decide_eq_false_iff_not, List.length_cons, List.length_nil, not_le,
    List.nodup_iff_count_le_one]
  constructor
  · intro h a
    by_cases ha : a ∈ L.map encodeNat
    · have := h a ha
      omega
    · simp [List.count_eq_zero_of_not_mem ha]
  · intro h s _
    have := h s
    omega

private theorem cellsNodupRaw_eq {Wr : List Bool} {W : List (List (List ℕ))}
    (hW : bitDecode Wr = some W) :
    cellsNodupRaw Wr = W.all fun row => row.all fun cell => decide cell.Nodup :=
  allF_decode hW fun _ _ hr => allF_decode hr fun _ _ hc => nodupRaw_eq hc

private theorem countsRaw_eq {Rr Wr : List Bool} {R : List (List ℕ)} {W : List (List (List ℕ))}
    (hR : bitDecode Rr = some R) (hW : bitDecode Wr = some W) :
    all2 countsRowRaw [] Rr Wr = countsOk R W := by
  rw [countsOk]
  refine all2_decode (Q := fun rl wl => decide (rl.length = wl.length) &&
    (rl.zip wl).all fun q => decide (q.2.length = q.1)) hR hW fun r row rl wl hr hw => ?_
  rw [countsRowRaw]
  refine all2_decode (Q := fun n cell => decide (cell.length = n)) hr hw ?_
  intro _ _ _ _ hn hc
  rw [frameCountEq_decode hc, decodeNat_eq_of_decode hn]

private theorem availRaw_eq {ATr ACr Wr : List Bool} {AT AC : List (List ℕ)}
    {W : List (List (List ℕ))} (hAT : bitDecode ATr = some AT) (hAC : bitDecode ACr = some AC)
    (hW : bitDecode Wr = some W) : all2 availRowRaw ATr ACr Wr = availOk AC AT W := by
  rw [availOk]
  refine all2_decode (Q := fun al rl => decide (AT.length = rl.length) &&
    (AT.zip rl).all fun q => q.2.all fun h => al.contains h && q.1.contains h) hAC hW
    fun a row al rl ha hr => ?_
  rw [availRowRaw]
  refine all2_decode (Q := fun bl cl => cl.all fun h => al.contains h && bl.contains h) hAT hr
    fun b cell bl cl hb hc => ?_
  rw [availCellRaw]
  refine allF_decode hc ?_
  intro _ v hv
  simp only [availHourRaw, firstFrame_delimit, afterFrame_delimit, memRaw_eq _ ha,
    memRaw_eq _ hb, decodeNat_eq_of_decode hv]

private theorem uniq5_eq (a b h a' b' cell' : List Bool) {L : List ℕ}
    (hL : bitDecode cell' = some L) :
    uniq5 (delimit a ++ (delimit b ++ (delimit h ++ a'))) b' cell' =
      (!L.contains (decodeNat h) ||
        (decide (decodeNat a' = decodeNat a) == decide (decodeNat b' = decodeNat b))) := by
  simp only [uniq5, firstFrame_delimit, afterFrame_delimit, memRaw_eq _ hL]

private theorem uniq4_eq (a b h J a' row' : List Bool) {Jl : List ℕ} {rl : List (List ℕ)}
    (hJ : bitDecode J = some Jl) (hr : bitDecode row' = some rl) :
    uniq4 (delimit a ++ (delimit b ++ (delimit h ++ J))) a' row' =
      (decide (Jl.length = rl.length) && (Jl.zip rl).all fun q' =>
        !q'.2.contains (decodeNat h) ||
          (decide (decodeNat a' = decodeNat a) == decide (q'.1 = decodeNat b))) := by
  simp only [uniq4, firstFrame_delimit, afterFrame_delimit]
  refine all2_decode (Q := fun v L => !L.contains (decodeNat h) ||
    (decide (decodeNat a' = decodeNat a) == decide (v = decodeNat b))) hJ hr ?_
  intro _ _ _ _ hb hL
  rw [uniq5_eq _ _ _ _ _ _ hL, decodeNat_eq_of_decode hb]

private theorem uniq3_eq (a b I J W h : List Bool) {Il Jl : List ℕ} {Wl : List (List (List ℕ))}
    (hI : bitDecode I = some Il) (hJ : bitDecode J = some Jl) (hW : bitDecode W = some Wl) :
    uniq3 (delimit a ++ (delimit b ++ (delimit I ++ (delimit J ++ W)))) h =
      (decide (Il.length = Wl.length) && (Il.zip Wl).all fun p' =>
        decide (Jl.length = p'.2.length) && (Jl.zip p'.2).all fun q' =>
          !q'.2.contains (decodeNat h) ||
            (decide (p'.1 = decodeNat a) == decide (q'.1 = decodeNat b))) := by
  simp only [uniq3, firstFrame_delimit, afterFrame_delimit]
  refine all2_decode (Q := fun v rl => decide (Jl.length = rl.length) && (Jl.zip rl).all fun q' =>
    !q'.2.contains (decodeNat h) || (decide (v = decodeNat a) == decide (q'.1 = decodeNat b)))
    hI hW ?_
  intro _ _ _ _ ha hr
  rw [uniq4_eq _ _ _ _ _ _ hJ hr, decodeNat_eq_of_decode ha]

private theorem uniq2_eq (a I J W b cell : List Bool) {Il Jl : List ℕ}
    {Wl : List (List (List ℕ))} {L : List ℕ} (hI : bitDecode I = some Il)
    (hJ : bitDecode J = some Jl) (hW : bitDecode W = some Wl) (hL : bitDecode cell = some L) :
    uniq2 (delimit a ++ (delimit I ++ (delimit J ++ W))) b cell =
      L.all fun h => decide (Il.length = Wl.length) && (Il.zip Wl).all fun p' =>
        decide (Jl.length = p'.2.length) && (Jl.zip p'.2).all fun q' =>
          !q'.2.contains h || (decide (p'.1 = decodeNat a) == decide (q'.1 = decodeNat b)) := by
  simp only [uniq2, firstFrame_delimit, afterFrame_delimit]
  refine allF_decode (Q := fun h => decide (Il.length = Wl.length) && (Il.zip Wl).all fun p' =>
    decide (Jl.length = p'.2.length) && (Jl.zip p'.2).all fun q' =>
      !q'.2.contains h || (decide (p'.1 = decodeNat a) == decide (q'.1 = decodeNat b))) hL
    ?_
  intro _ _ hv
  rw [uniq3_eq _ _ _ _ _ _ hI hJ hW, decodeNat_eq_of_decode hv]

private theorem uniq1_eq (I J W a row : List Bool) {Il Jl : List ℕ}
    {Wl : List (List (List ℕ))} {rl : List (List ℕ)} (hI : bitDecode I = some Il)
    (hJ : bitDecode J = some Jl) (hW : bitDecode W = some Wl) (hr : bitDecode row = some rl) :
    uniq1 (delimit I ++ (delimit J ++ W)) a row =
      (decide (Jl.length = rl.length) && (Jl.zip rl).all fun q =>
        q.2.all fun h => decide (Il.length = Wl.length) && (Il.zip Wl).all fun p' =>
          decide (Jl.length = p'.2.length) && (Jl.zip p'.2).all fun q' =>
            !q'.2.contains h || (decide (p'.1 = decodeNat a) == decide (q'.1 = q.1))) := by
  simp only [uniq1, firstFrame_delimit, afterFrame_delimit]
  refine all2_decode (Q := fun v L => L.all fun h => decide (Il.length = Wl.length) &&
    (Il.zip Wl).all fun p' => decide (Jl.length = p'.2.length) && (Jl.zip p'.2).all fun q' =>
      !q'.2.contains h || (decide (p'.1 = decodeNat a) == decide (q'.1 = v))) hJ hr
    ?_
  intro _ _ _ _ hb hL
  rw [uniq2_eq _ _ _ _ _ _ hI hJ hW hL, decodeNat_eq_of_decode hb]

private theorem uniqRaw_eq (I J W : List Bool) {Il Jl : List ℕ} {Wl : List (List (List ℕ))}
    (hI : bitDecode I = some Il) (hJ : bitDecode J = some Jl) (hW : bitDecode W = some Wl) :
    all2 uniq1 (delimit I ++ (delimit J ++ W)) I W = uniqueOk Il Jl Wl := by
  rw [uniqueOk]
  refine all2_decode (Q := fun v rl => decide (Jl.length = rl.length) && (Jl.zip rl).all fun q =>
    q.2.all fun h => decide (Il.length = Wl.length) && (Il.zip Wl).all fun p' =>
      decide (Jl.length = p'.2.length) && (Jl.zip p'.2).all fun q' =>
        !q'.2.contains h || (decide (p'.1 = v) == decide (q'.1 = q.1))) hI hW
    ?_
  intro _ _ _ _ ha hr
  rw [uniq1_eq _ _ _ _ _ hI hJ hW hr, decodeNat_eq_of_decode ha]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : TimetableDesignInstance} {z : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some z) : checkRaw x w = check i z := by
  obtain ⟨H, C, T, AC, AT, R⟩ := i
  obtain ⟨I, J, W⟩ := z
  obtain ⟨-, hx₁⟩ := decode_pair_fields hx
  obtain ⟨-, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨-, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hAC, hx₄⟩ := decode_pair_fields hx₃
  obtain ⟨hAT, hR⟩ := decode_pair_fields hx₄
  obtain ⟨Ip, r, rfl, hI, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hw
  obtain ⟨Jp, Wp, rfl, hJ, hW⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  simp only [checkRaw, check, firstFrame_delimit, afterFrame_delimit]
  rw [wellFormedRaw_eq hx, nodupRaw_eq hI, nodupRaw_eq hJ, cellsNodupRaw_eq hW,
    countsRaw_eq hR hW, availRaw_eq hAT hAC hW, uniqRaw_eq Ip Jp Wp hI hJ hW]

/-! ### The verifier is polynomial-time -/

private theorem polyNodupRaw : IsPolyTime nodupRaw :=
  (polyPair (polyFrameMap natStep natFinish none) (polyConst [true, true])).comp
    (isPolyTime_countCheck false)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hNil := polyConst []
  have hNatEq : IsPolyTime fun s => natEqRaw (firstFrame s) (afterFrame s) := polyNatEq hA hF
  -- well-formedness
  have hHB : IsPolyTime fun s => hoursBelowRaw (firstFrame s) (afterFrame s) :=
    polyAllF (P := fun N h => decide (decodeNat h < decodeNat N)) (polyNatLt hA hF) hF hA
  have hFC : IsPolyTime fun s => frameCountEq (firstFrame s) (afterFrame s) :=
    polyFrameCountEq hF hA
  have hHx := hX.comp hF
  have hCx := (hX.comp hA).comp hF
  have hTx := ((hX.comp hA).comp hA).comp hF
  have hACx := (((hX.comp hA).comp hA).comp hA).comp hF
  have hATx := ((((hX.comp hA).comp hA).comp hA).comp hA).comp hF
  have hRx := ((((hX.comp hA).comp hA).comp hA).comp hA).comp hA
  have hwf : IsPolyTime fun s => wellFormedRaw (X s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyFrameCountEq hCx hACx) (polyAllF hHB hHx hACx)) (polyFrameCountEq hTx hATx))
      (polyAllF hHB hHx hATx)) (polyFrameCountEq hCx hRx)) (polyAllF hFC hTx hRx)
  -- the certificate's fields
  have hIw := hW.comp hF
  have hJw := (hW.comp hA).comp hF
  have hWw := (hW.comp hA).comp hA
  -- distinctness
  have hCell : IsPolyTime fun s => (fun (_ cell : List Bool) => nodupRaw cell) (firstFrame s)
      (afterFrame s) := hA.comp polyNodupRaw
  have hRow : IsPolyTime fun s => (fun (_ row : List Bool) =>
      allF (fun _ cell => nodupRaw cell) [] row) (firstFrame s) (afterFrame s) :=
    polyAllF hCell hNil hA
  have hcells : IsPolyTime fun s => cellsNodupRaw (afterFrame (afterFrame (W s))) :=
    polyAllF hRow hNil hWw
  -- lengths
  have hCnt : IsPolyTime fun s => (fun (_ n cell : List Bool) => frameCountEq n cell)
      (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyFrameCountEq (hA.comp hF) (hA.comp hA)
  have hCntR : IsPolyTime fun s => countsRowRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyAll2 hCnt hNil (hA.comp hF) (hA.comp hA)
  have hcounts := polyAll2 hCntR hNil hRx hWw
  -- availability
  have hAvH : IsPolyTime fun s => availHourRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAnyF hNatEq hA (hF.comp hF)) (polyAnyF hNatEq hA (hF.comp hA))
  have hAvC : IsPolyTime fun s => availCellRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyAllF hAvH (polyPack hF (hA.comp hF)) (hA.comp hA)
  have hAvR : IsPolyTime fun s => availRowRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyAll2 hAvC (hA.comp hF) hF (hA.comp hA)
  have havail := polyAll2 hAvR hATx hACx hWw
  -- uniqueness
  have hU5 : IsPolyTime fun s => uniq5 (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNotB (polyAnyF hNatEq (((hF.comp hA).comp hA).comp hF) (hA.comp hA)))
      (combine (· == ·) (polyNatEq (((hF.comp hA).comp hA).comp hA) (hF.comp hF))
        (polyNatEq (hA.comp hF) ((hF.comp hA).comp hF)))
  have hU4 : IsPolyTime fun s => uniq4 (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAll2 hU5 (polyPack (hF.comp hF) (polyPack ((hF.comp hA).comp hF)
      (polyPack (((hF.comp hA).comp hA).comp hF) (hA.comp hF))))
      (((hF.comp hA).comp hA).comp hA) (hA.comp hA)
  have hU3 : IsPolyTime fun s => uniq3 (firstFrame s) (afterFrame s) :=
    polyAll2 hU4 (polyPack (hF.comp hF) (polyPack ((hF.comp hA).comp hF)
      (polyPack hA ((((hF.comp hA).comp hA).comp hA).comp hF))))
      (((hF.comp hA).comp hA).comp hF) ((((hF.comp hA).comp hA).comp hA).comp hA)
  have hU2 : IsPolyTime fun s => uniq2 (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAllF hU3 (polyPack (hF.comp hF) (polyPack (hA.comp hF) (hF.comp hA))) (hA.comp hA)
  have hU1 : IsPolyTime fun s => uniq1 (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAll2 hU2 (polyPack (hA.comp hF) hF) ((hF.comp hA).comp hF) (hA.comp hA)
  have huniq := polyAll2 hU1 hW hIw hWw
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hwf (hIw.comp polyNodupRaw)) (hJw.comp polyNodupRaw)) hcells) hcounts)
    havail) huniq

/-- **The verifier is polynomial-time.** -/
private theorem polyVerify :
    IsPolyTime (verifyWith TimetableDesignInstance Certificate checkRaw) := by
  have hL : PolyDecodable (List ℕ) := polyDecodable_list polyDecodable_nat
  have hLL : PolyDecodable (List (List ℕ)) := polyDecodable_list hL
  exact polyVerifyWith (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    polyDecodable_nat (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hLL
      (polyDecodable_prod hLL hLL))))) (polyDecodable_prod hL (polyDecodable_prod hL
        (polyDecodable_list hLL))) polyCheckRaw

/-! ### The certificate is short -/

-- Same statement and proof as the private lemma `list_encode_le` of
-- `CSLibExt/Complexity/Parameterized/PermutationConsensusBlockMedian/Internal/Certificate.lean`;
-- the `nil` case follows the private lemma `length_encode_pairs_le` of
-- `ConjunctiveBooleanQueryMemNP.lean`.
/-- A list whose entries have encodings of at most `B` bits has an encoding of at most
`|L| (2 B + 1)` bits. -/
private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (L : List α) (B : ℕ)
    (h : ∀ a ∈ L, (bitEncode a).length ≤ B) :
    (bitEncode L).length ≤ L.length * (2 * B + 1) := by
  induction L with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons a L ih =>
    have ha := h a (by simp)
    have hL := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode L).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

/-- **The certificate is short.** The certificate of a timetable of a well-formed instance is at
most `16 (|x| + 1)⁴` bits long on an encoding `x`. -/
private theorem length_certificateOf_le_of_decode {x : List Bool} {i : TimetableDesignInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i)
    {f : Fin i.2.1 → Fin i.2.2.1 → Fin i.1 → Bool}
    (h1 : ∀ c t h, f c t h = true →
      (h : ℕ) ∈ i.2.2.2.1.getD c [] ∧ (h : ℕ) ∈ i.2.2.2.2.1.getD t []) :
    (bitEncode (certificateOf f)).length ≤ 16 * (x.length + 1) ^ 4 := by
  obtain ⟨H, C, T, AC, AT, R⟩ := i
  obtain ⟨hAC, -, hAT, -, -, -⟩ := hw
  dsimp only at hAC hAT h1 f
  obtain ⟨Hp, r₁, e₁, hHp, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Cp, r₂, e₂, -, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨Tp, r₃, e₃, -, hr₃⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  obtain ⟨ACp, r₄, e₄, hACp, hr₄⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₃
  obtain ⟨ATp, Rp, e₅, hATp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₄
  set n := x.length with hn
  have hlen : Hp.length + ACp.length + ATp.length ≤ n := by
    rw [hn, e₁, e₂, e₃, e₄, e₅]
    simp only [List.length_append, length_delimit]
    omega
  have hHs : H.size ≤ n + 1 := by
    have := size_decodeNat_le Hp
    rw [decodeNat_eq_of_decode hHp] at this
    omega
  have hC : C ≤ n := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hACp
    omega
  have hT : T ≤ n := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hATp
    omega
  have hsum := sum_le_of_decode List.length
    (fun _ _ hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hACp
  have hrow : ∀ c, (AC.getD c []).length ≤ n := by
    intro c
    by_cases hc : c < AC.length
    · rw [List.getD_eq_getElem _ _ hc]
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (List.getElem_mem hc))
      omega
    · rw [List.getD_eq_default _ _ (by omega)]
      simp
  have hcell : ∀ c t, (bitEncode (cellOf f c t)).length ≤ n * (2 * (n + 1) + 1) := by
    intro c t
    have hsub : cellOf f c t ⊆ AC.getD c [] := fun h hh => by
      obtain ⟨_, hf⟩ := mem_cellOf.mp hh
      exact (h1 _ _ _ hf).1
    have hl : (cellOf f c t).length ≤ n :=
      ((Finset.sort_nodup _ _).subperm hsub).length_le.trans (hrow c)
    refine (Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ (n + 1)
      fun h hh => ?_).trans (Nat.mul_le_mul_right _ hl)
    obtain ⟨hhH, -⟩ := mem_cellOf.mp hh
    exact (Nat.size_le_size hhH.le).trans hHs
  have hrowW : ∀ c, (bitEncode ((List.finRange T).map fun t => cellOf f c t)).length ≤
      n * (2 * (n * (2 * (n + 1) + 1)) + 1) := by
    intro c
    refine (length_encode_list_le _ _ fun a ha => ?_).trans
      (Nat.mul_le_mul_right _ (by simp only [List.length_map, List.length_finRange]; omega))
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp ha
    exact hcell c t
  have hW : (bitEncode ((List.finRange C).map fun c =>
      (List.finRange T).map fun t => cellOf f c t)).length ≤
      n * (2 * (n * (2 * (n * (2 * (n + 1) + 1)) + 1)) + 1) := by
    refine (length_encode_list_le _ _ fun a ha => ?_).trans
      (Nat.mul_le_mul_right _ (by simp only [List.length_map, List.length_finRange]; omega))
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp ha
    exact hrowW c
  have hI := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le
    (List.range C) n (by simp only [List.length_range]; omega)
    (fun a ha => by simp only [List.mem_range] at ha; omega)
  have hJ := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le
    (List.range T) n (by simp only [List.length_range]; omega)
    (fun a ha => by simp only [List.mem_range] at ha; omega)
  change (delimit (bitEncode (List.range C)) ++ (delimit (bitEncode (List.range T)) ++
    bitEncode ((List.finRange C).map fun c =>
      (List.finRange T).map fun t => cellOf f c t))).length ≤ 16 * (n + 1) ^ 4
  simp only [List.length_append, length_delimit]
  nlinarith

/-- **TIMETABLE DESIGN belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem timetableDesign_mem_NP :
    timetableDesignDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 4,
    verifyWith TimetableDesignInstance Certificate checkRaw, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TimetableDesignInstance) x with
  | none =>
    simp [timetableDesignDec, hx, verifyWith_of_decode_none_left hx]
  | some i =>
    simp only [timetableDesignDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, f, h1, h2, h3, h4⟩
      refine ⟨bitEncode (certificateOf f), ?_, ?_⟩
      · simpa using length_certificateOf_le_of_decode hx hw h1
      · rw [verifyWith_of_decode hx (bitDecode_bitEncode _), checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw h1 h2 h3 h4
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verifyWith_of_decode_none_right hw] at hv
      | some z =>
        rw [verifyWith_of_decode hx hw, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.TimetableDesign
