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
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# TIMETABLE DESIGN belongs to NP

A certificate is a triple `(I, J, W)`: a list `I` of labels for the craftsmen, a list `J` of labels
for the tasks, and, for each craftsman `c` and task `t`, the list `W[c][t]` of the periods in which
`c` works on `t`. The check `check i (I, J, W)` asks that the instance is well formed, that `I`
labels the rows of `W` and `J` labels the cells of each row, and that neither label list contains
duplicates. Each `W[c][t]` must have `R(c, t)` distinct entries, each available to both `c` and
`t`. For a period listed in both `W[c][t]` and `W[c'][t']`, the labels must agree on the craftsmen
exactly when they agree on the tasks. The check compares listed periods without iterating over
all of `H`.

* `check_sound`: a passing certificate gives a well-formed instance with a timetable.
* `check_complete`: for a well-formed instance and a timetable satisfying availability, both
  uniqueness conditions and all required counts, `certificateOf` uses positions as labels and lists
  the periods worked by each pair. This certificate passes and its encoding has at most
  `16 (n + 1)⁴` bits, where `n` is the length of the canonical instance encoding.
* `timetableDesign_mem_NP` applies `mem_NP_of_polyRaw` to `check`. The shared verifier handles
  decoding and canonicalization; `polyCheck` proves polynomial time for the check on decoded data.

The earlier bit-string proof followed `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`
for its final assembly. The following credits refer to the original helpers, not the shared lemmas.
-/

-- Decoding and verification, replaced by `mem_NP_of_polyRaw`:
-- Copy of the private lemma `decodeNat_eq_of_decode` of `ConjunctiveBooleanQueryMemNP.lean`.
-- Copy of the private lemma `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`.
-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`, for any raw check.
-- Adapted from the private lemma `verify_of_decode` of `ConjunctiveBooleanQueryMemNP.lean`.
-- Adapted from the private lemma `verify_of_decode_none_left` of
-- `ConjunctiveBooleanQueryMemNP.lean`.
-- Adapted from the private lemma `verify_of_decode_none_right` of
-- `ConjunctiveBooleanQueryMemNP.lean`.
-- Adapted from the private lemma `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.

-- Distinctness, replaced by `List.dedup_eq_self` and `PolyRaw.dedup_comp`:
-- Private glue: the distinctness of decoded binary numbers through `countCheck` on normalized
-- frames. Sibling membership proofs, such as `KAnonymityMemNP` for the rows of its table, use the
-- same glue.

-- List bound, replaced by `PolyRaw.length_encode_list_le`:
-- Same statement and proof as the private lemma `list_encode_le` of
-- `CSLibExt/Complexity/Parameterized/PermutationConsensusBlockMedian/Internal/Certificate.lean`;
-- the `nil` case follows the private lemma `length_encode_pairs_le` of
-- `ConjunctiveBooleanQueryMemNP.lean`.

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TimetableDesign

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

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

/-! ### Polynomial time and the size of the constructed witness -/

attribute [local fun_prop] PolyRaw.zip

private theorem polyCheck :
    PolyRaw (fun p : TimetableDesignInstance × Certificate => check p.1 p.2) := by
  unfold check wellFormedB hoursBelow countsOk availOk uniqueOk
  simp only [← List.dedup_eq_self, List.contains_eq_mem, Bool.beq_eq_decide_eq]
  fun_prop

/-- For a well-formed instance, if every period worked by `f` is available to both the craftsman
and the task, the encoding of `certificateOf f` has at most `16 (n + 1)⁴` bits, where `n` is the
length of the canonical instance encoding. -/
private theorem length_certificateOf_le {i : TimetableDesignInstance} (hw : WellFormed i)
    {f : Fin i.2.1 → Fin i.2.2.1 → Fin i.1 → Bool}
    (h1 : ∀ c t h, f c t h = true →
      (h : ℕ) ∈ i.2.2.2.1.getD c [] ∧ (h : ℕ) ∈ i.2.2.2.2.1.getD t []) :
    (bitEncode (certificateOf f)).length ≤ 16 * ((bitEncode i).length + 1) ^ 4 := by
  obtain ⟨H, C, T, AC, AT, R⟩ := i
  obtain ⟨hAC, -, hAT, -, -, -⟩ := hw
  dsimp only at hAC hAT h1 f
  set n := (bitEncode (H, C, T, AC, AT, R)).length with hn
  have hlen : (bitEncode AC).length + (bitEncode AT).length ≤ n := by
    rw [hn]
    simp only [PolyRaw.length_encode_prod]
    omega
  have hC : C ≤ n := by
    have := PolyRaw.length_le_encode_list AC
    omega
  have hT : T ≤ n := by
    have := PolyRaw.length_le_encode_list AT
    omega
  have hcell : ∀ c t, (bitEncode (cellOf f c t)).length ≤ n * (2 * n + 1) := by
    intro c t
    have hsub : cellOf f c t ⊆ AC.getD c [] := fun h hh => by
      obtain ⟨_, hf⟩ := mem_cellOf.mp hh
      exact (h1 _ _ _ hf).1
    have hrow : (bitEncode (AC.getD c [])).length ≤ n := by
      have := PolyRaw.length_encode_getD_le AC c []
      simp only [PolyRaw.encode_nil, List.length_nil, Nat.add_zero] at this
      omega
    have hl := ((Finset.sort_nodup _ _).subperm hsub).length_le.trans
      ((PolyRaw.length_le_encode_list _).trans hrow)
    exact (PolyRaw.length_encode_list_le _ n fun _ hh =>
      (PolyRaw.length_encode_mem_le (hsub hh)).trans hrow).trans (Nat.mul_le_mul_right _ hl)
  have hW : (bitEncode ((List.finRange C).map fun c =>
      (List.finRange T).map fun t => cellOf f c t)).length ≤
      n * (2 * (n * (2 * (n * (2 * n + 1)) + 1)) + 1) := by
    refine (PolyRaw.length_encode_list_le _ _ fun row hr => ?_).trans
      (Nat.mul_le_mul_right _ (by simpa only [List.length_map, List.length_finRange] using hC))
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hr
    refine (PolyRaw.length_encode_list_le _ _ fun cell hc => ?_).trans
      (Nat.mul_le_mul_right _ (by simpa only [List.length_map, List.length_finRange] using hT))
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hc
    exact hcell c t
  have hI := bounded_nat_list_encode_length_le (List.range C) n (by simpa using hC)
    (fun _ ha => (List.mem_range.mp ha).trans_le hC)
  have hJ := bounded_nat_list_encode_length_le (List.range T) n (by simpa using hT)
    (fun _ ha => (List.mem_range.mp ha).trans_le hT)
  simp only [certificateOf, PolyRaw.length_encode_prod]
  nlinarith only [hI, hJ, hW]

/-- **TIMETABLE DESIGN belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem timetableDesign_mem_NP :
    timetableDesignDec ∈ Cslib.Complexity.NP := by
  classical
  have cL := polyCanonical_list polyCanonical_nat
  have cLL := polyCanonical_list cL
  have dL := polyDecodable_list polyDecodable_nat
  have dLL := polyDecodable_list dL
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ TimetableDesignFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod cLL (polyCanonical_prod cLL cLL)))))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod dLL (polyDecodable_prod dLL dLL)))))
    (polyCanonical_prod cL (polyCanonical_prod cL (polyCanonical_list cLL)))
    (polyDecodable_prod dL (polyDecodable_prod dL (polyDecodable_list dLL)))
    ?_ polyCheck (fun _ _ => check_sound) (Polynomial.C 16 * (Polynomial.X + 1) ^ 4) ?_
  · intro x
    cases hx : bitDecode (α := TimetableDesignInstance) x <;> simp [timetableDesignDec, hx]
  · rintro i ⟨hw, f, h1, h2, h3, h4⟩
    refine ⟨certificateOf f, check_complete hw h1 h2 h3 h4, ?_⟩
    simpa using length_certificateOf_le hw h1

end MetaMathlibExt.Complexity.NPComplete.TimetableDesign
