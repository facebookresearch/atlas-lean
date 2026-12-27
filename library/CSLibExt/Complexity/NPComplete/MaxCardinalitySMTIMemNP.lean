/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MaxCardinalitySMTIDefs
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
import Mathlib.Tactic.Linarith

/-!
# MAX CARDINALITY SMTI belongs to NP

A certificate is a tuple `(U, R, S, k, Z)`: the index list `U = [0, ..., n - 1]`; a record
`(p, t, T)` for every man (`R`) and for every woman (`S`), with the partner `p` (`n` when
unmatched), the tie index `t` of the partner on the person's own list and the tie indices `T` of
all `n` people of the other sex on that list; and the increasing list `Z` of the matched men with
its length `k`. The check `check i c` asks that the instance is well formed; that `U` has `n`
entries, each below the next and the last below `n`, so that `U` is the index list; that every
entry of `T` is the index of a tie containing that person, or the length of the list when no tie
contains them, which is the tie index because no entry of a list occurs twice; that a partner
`p < n` has the person as their own partner and stands at tie index `t` below the length of the
list, and that otherwise `t` is that length; that no woman forms a blocking pair with any man,
that is, the man does not rank her before the tie index of his partner while she ranks him before
hers; and that `Z` increases below `n`, its men are matched, and `K ≤ k = |Z|`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance and the
  stable matching of the men and their partners, with at least `K` pairs. A well-formed instance
  with a stable matching of at least `K` pairs passes the certificate of that matching; on an
  encoding `x` of the instance it has at most `128 (|x| + 1)³` bits (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); distinct entries are
  checked with `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on the canonical codes
  of the entries. `checkRaw_eq` relates it to `check`.
* `maxCardinalitySMTI_mem_NP`: MAX CARDINALITY SMTI belongs to NP.

The layout of the check and the verifier, the bit-string wrappers `verify`, `verify_of_decode`,
`verify_of_decode_none_left` and `verify_of_decode_none_right`, `polyVerify` and the proof of
`maxCardinalitySMTI_mem_NP` are adapted from the private declarations of the same names
(`conjunctiveBooleanQuery_mem_NP` for the last) in
`CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`, and `decodeNat_eq_of_decode`
is a copy of its private lemma of the same name. From
`CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`: `normStep` and `normFinish` are its private
`natStep` and `natFinish`, renamed; `scan_norm` and `scan_norm_none` are adapted from its
`scan_nat_aux` and `scan_nat`; `unframeBits_frames` is a copy of its private lemma of the same
name; `blocks_of_decode'` is the forward half of its private `bitDecode_list_iff` (and a variant
of the private `blocks_of_decode` of
`CSLibExt/Computability/Complexity/PolynomialEncoding/FrameLoop.lean`); and `nodupR` with
`nodupR_eq` follow the argument of its `canon_iff`. `getD_map_range` is a copy of the private
lemma of the same name of `MathlibExt/Combinatorics/SimpleGraph/EulerianTurningCost.lean`, and
`length_encode_list_le` has the statement of the private `list_encode_le` of
`CSLibExt/Complexity/Parameterized/PermutationConsensusBlockMedian/Internal/Certificate.lean`, with
the cons step of the private `rows_encode_length_le` of
`CSLibExt/Complexity/NPComplete/EnsembleComputation/Membership.lean`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxCardinalitySMTI

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (unframeBits scan polyAppend polyDelimit)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### The check on decoded instances -/

/-- A person's record: the partner (`n` when unmatched), the tie index of the partner on the
person's list, and the tie indices of all `n` people of the other sex. -/
private abbrev PRec := ℕ × ℕ × List ℕ

/-- The certificate: the index list, the men's records, the women's records, the number of
listed matched men and their list. -/
private abbrev Certificate := List ℕ × List PRec × List PRec × ℕ × List ℕ

/-- The record read outside a list of records. -/
private def dRec : PRec := (0, 0, [])

/-- Every entry of the list `L` of ties is below `n`, and no entry occurs twice. -/
private def listOk (n : ℕ) (L : List (List ℕ)) : Bool :=
  L.all (fun t => t.all fun p => decide (p < n)) && decide L.flatten.Nodup

/-- `t` is the index of a tie of `L` containing `p`, or `t` is the length of `L` and no tie
contains `p`. -/
private def tieOk (L : List (List ℕ)) (p t : ℕ) : Bool :=
  if t < L.length then decide (p ∈ L.getD t [])
  else decide (t = L.length) && !(L.any fun s => decide (p ∈ s))

/-- The record `r` of person `m`, whose list is `Ls`'s entry `m`: its tie indices are those of the
`n` people `U`; a partner `w < n` has `m` as its own partner in the records `O`, and the second
field is the tie index of `w`, below the length of the list; otherwise the second field is that
length. -/
private def personOk (n : ℕ) (Ls : List (List (List ℕ))) (O : List PRec) (U : List ℕ) (m : ℕ)
    (r : PRec) : Bool :=
  decide (r.2.2.length = n) &&
    (decide (U.length = r.2.2.length) &&
      (U.zip r.2.2).all fun q => tieOk (Ls.getD m []) q.1 q.2) &&
    if r.1 < n then
      decide ((O.getD r.1 dRec).1 = m) && decide (r.2.1 = r.2.2.getD r.1 0) &&
        decide (r.2.1 < (Ls.getD m []).length)
    else decide (r.2.1 = (Ls.getD m []).length)

/-- No woman forms a blocking pair with man `m` of record `r`: for every woman, with her record,
`m` does not rank her before his partner while she ranks `m` before hers. -/
private def stabOk (W : List PRec) (m : ℕ) (r : PRec) : Bool :=
  decide (r.2.2.length = W.length) &&
    (r.2.2.zip W).all fun q => !(decide (q.1 < r.2.1) && decide (q.2.2.2.getD m 0 < q.2.2.1))

/-- `U` is not empty, every entry of `U` is below the next, and the last is below `n`. -/
private def rangeOk (n : ℕ) (U : List ℕ) : Bool := decide (U ≠ [] ∧ (U ++ [n]).IsChain (· < ·))

/-- The check of a certificate against a decoded instance. -/
private def check (i : MaxCardinalitySMTIInstance) (c : Certificate) : Bool :=
  decide (i.2.1.length = i.1) && decide (i.2.2.1.length = i.1) &&
    i.2.1.all (listOk i.1) && i.2.2.1.all (listOk i.1) && decide (0 < i.2.2.2) &&
    decide (c.1.length = i.1) && rangeOk i.1 c.1 &&
    (decide (c.1.length = c.2.1.length) &&
      (c.1.zip c.2.1).all fun q => personOk i.1 i.2.1 c.2.2.1 c.1 q.1 q.2) &&
    (decide (c.1.length = c.2.2.1.length) &&
      (c.1.zip c.2.2.1).all fun q => personOk i.1 i.2.2.1 c.2.1 c.1 q.1 q.2) &&
    (decide (c.1.length = c.2.1.length) &&
      (c.1.zip c.2.1).all fun q => stabOk c.2.2.1 q.1 q.2) &&
    rangeOk i.1 c.2.2.2.2 && c.2.2.2.2.all (fun z => decide ((c.2.1.getD z dRec).1 < i.1)) &&
    decide (c.2.2.2.2.length = c.2.2.2.1) && decide (i.2.2.2 ≤ c.2.2.2.1)

/-! ### Lists, chains and tie indices -/

private theorem all_zip_getElem {α β : Type} {g : α × β → Bool} {xs : List α} {ys : List β}
    (h : (xs.zip ys).all g = true) (hl : xs.length = ys.length) (k : ℕ) (hk : k < xs.length) :
    g (xs[k], ys[k]'(hl ▸ hk)) = true := by
  have hk' : k < (xs.zip ys).length := by simp; omega
  have := List.all_eq_true.mp h _ (List.getElem_mem hk')
  simpa [List.getElem_zip] using this

private theorem all_zip_of_getElem {α β : Type} {g : α × β → Bool} {xs : List α} {ys : List β}
    (hl : xs.length = ys.length)
    (h : ∀ k (hk : k < xs.length), g (xs[k], ys[k]'(hl ▸ hk)) = true) :
    (xs.zip ys).all g = true := by
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
  have hkx : k < xs.length := by simp at hk; omega
  simpa [List.getElem_zip] using h k hkx

private theorem rangeOk_spec {n : ℕ} {U : List ℕ} (h : rangeOk n U = true) :
    U.Pairwise (· < ·) ∧ ∀ u ∈ U, u < n := by
  simp only [rangeOk, decide_eq_true_eq] at h
  have hp : (U ++ [n]).Pairwise (· < ·) := List.isChain_iff_pairwise.mp h.2
  obtain ⟨hU, -, hlt⟩ := List.pairwise_append.mp hp
  exact ⟨hU, fun u hu => hlt u hu n (by simp)⟩

private theorem rangeOk_eq {n : ℕ} {U : List ℕ} (h : rangeOk n U = true) (hn : U.length = n) :
    U = List.range n := by
  obtain ⟨hU, hlt⟩ := rangeOk_spec h
  have hnd : U.Nodup := hU.imp ne_of_lt
  have hsub : U.Subperm (List.range n) :=
    hnd.subperm fun u hu => List.mem_range.mpr (hlt u hu)
  exact List.Perm.eq_of_pairwise (fun a _ _ _ h₁ h₂ => absurd (h₁.trans h₂) (lt_irrefl a)) hU
    List.pairwise_lt_range (hsub.perm_of_length_le (by simp [hn]))

private theorem rangeOk_of_pairwise {n : ℕ} {U : List ℕ} (hne : U ≠ [])
    (hU : U.Pairwise (· < ·)) (hlt : ∀ u ∈ U, u < n) : rangeOk n U = true := by
  refine decide_eq_true ⟨hne, List.Pairwise.isChain ?_⟩
  exact List.pairwise_append.mpr ⟨hU, List.pairwise_singleton _ _, fun a ha b hb => by
    rw [List.mem_singleton.mp hb]; exact hlt a ha⟩

private theorem acceptable_iff (L : List (List ℕ)) (p : ℕ) :
    Acceptable L p ↔ tieIndex L p < L.length := by
  unfold Acceptable tieIndex
  rw [List.findIdx_lt_length]
  simp

/-- When no entry of `L` occurs twice, the tie index of an entry of a tie is the index of that
tie. -/
private theorem tieIndex_of_mem {L : List (List ℕ)} (hL : L.flatten.Nodup) {p t : ℕ}
    (ht : t < L.length) (hp : p ∈ L[t]) : tieIndex L p = t := by
  unfold tieIndex
  rw [List.findIdx_eq ht]
  refine ⟨by simpa using hp, fun j hj => ?_⟩
  simp only [decide_eq_false_iff_not]
  intro hpj
  exact List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hL).2 j t (by omega) ht hj hpj hp

private theorem tieIndex_eq_length {L : List (List ℕ)} {p : ℕ} (h : ∀ s ∈ L, p ∉ s) :
    tieIndex L p = L.length := by
  unfold tieIndex
  rw [List.findIdx_eq_length]
  intro s hs
  simpa using h s hs

private theorem tieOk_spec {L : List (List ℕ)} (hL : L.flatten.Nodup) {p t : ℕ}
    (h : tieOk L p t = true) : t = tieIndex L p := by
  unfold tieOk at h
  split_ifs at h with ht
  · rw [List.getD_eq_getElem _ _ ht] at h
    exact (tieIndex_of_mem hL ht (by simpa using h)).symm
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false] at h
    obtain ⟨rfl, hno⟩ := h
    exact (tieIndex_eq_length fun s hs hp => by simpa [hp] using hno s hs).symm

private theorem tieOk_tieIndex (L : List (List ℕ)) (p : ℕ) : tieOk L p (tieIndex L p) = true := by
  unfold tieOk
  split_ifs with ht
  · have := List.findIdx_getElem (p := fun t => decide (p ∈ t)) (w := ht)
    rw [List.getD_eq_getElem _ _ ht]
    exact this
  · have he : tieIndex L p = L.length := le_antisymm List.findIdx_le_length (not_lt.mp ht)
    simp only [he, decide_true, Bool.true_and, Bool.not_eq_true', List.any_eq_false]
    intro s hs
    have := List.findIdx_eq_length.mp he s hs
    simpa using this

/-! ### The records -/

private theorem personOk_spec {n : ℕ} {Ls : List (List (List ℕ))} {O : List PRec} {m : ℕ}
    {r : PRec} (h : personOk n Ls O (List.range n) m r = true)
    (hL : (Ls.getD m []).flatten.Nodup) :
    r.2.2.length = n ∧ (∀ p < n, r.2.2.getD p 0 = tieIndex (Ls.getD m []) p) ∧
      (r.1 < n → (O.getD r.1 dRec).1 = m ∧ r.2.1 = tieIndex (Ls.getD m []) r.1 ∧
        r.2.1 < (Ls.getD m []).length) ∧
      (¬ r.1 < n → r.2.1 = (Ls.getD m []).length) := by
  unfold personOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlen, hl2, hz⟩, hb⟩ := h
  have hrow : ∀ p < n, r.2.2.getD p 0 = tieIndex (Ls.getD m []) p := by
    intro p hp
    have hp' : p < (List.range n).length := by simpa using hp
    have := all_zip_getElem hz hl2 p hp'
    simp only [List.getElem_range] at this
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact tieOk_spec hL this
  refine ⟨hlen, hrow, fun hp => ?_, fun hp => ?_⟩
  · simp only [hp, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨h1, h2⟩, h3⟩ := hb
    exact ⟨h1, h2.trans (hrow _ hp), h3⟩
  · simpa [hp] using hb

private theorem stabOk_spec {W : List PRec} {m : ℕ} {r : PRec} (h : stabOk W m r = true) (w : ℕ)
    (hw : w < W.length) :
    ¬ (r.2.2.getD w 0 < r.2.1 ∧ (W.getD w dRec).2.2.getD m 0 < (W.getD w dRec).2.1) := by
  unfold stabOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, hz⟩ := h
  have := all_zip_getElem hz hl w (by omega)
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hw]
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt] at this
  rintro ⟨h1, h2⟩
  rcases this with h | h <;> omega

private theorem nodup_getD {n : ℕ} {Ls : List (List (List ℕ))} (h : ∀ L ∈ Ls, listOk n L = true)
    (m : ℕ) : (Ls.getD m []).flatten.Nodup := by
  by_cases hm : m < Ls.length
  · rw [List.getD_eq_getElem _ _ hm]
    have := h _ (List.getElem_mem hm)
    simp only [listOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  · rw [List.getD_eq_default _ _ (not_lt.mp hm)]
    simp

/-! ### Soundness -/

/-- **Soundness.** A passing certificate gives a well-formed instance and a stable matching of at
least `K` pairs: the pairs of each man with the partner his record names. -/
private theorem check_sound {i : MaxCardinalitySMTIInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ MaxCardinalitySMTIFeasible i := by
  obtain ⟨n, ML, WL, K⟩ := i
  obtain ⟨U, MR, WR, kz, Z⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hML, hWL⟩, hlM⟩, hlW⟩, hK⟩, hUl⟩, hU⟩, hMRl, hMR⟩, hWRl, hWR⟩, -, hS⟩,
    hZ⟩, hZall⟩, hkz⟩, hKkz⟩ := h
  have hU' : U = List.range n := rangeOk_eq hU hUl
  subst hU'
  have hMRn : MR.length = n := by simpa using hMRl.symm
  have hWRn : WR.length = n := by simpa using hWRl.symm
  have hlM' := List.all_eq_true.mp hlM
  have hlW' := List.all_eq_true.mp hlW
  have hndM := nodup_getD hlM'
  have hndW := nodup_getD hlW'
  have hpm : ∀ m < n, personOk n ML WR (List.range n) m (MR.getD m dRec) = true := by
    intro m hm
    have := all_zip_getElem hMR hMRl m (by simpa using hm)
    rw [List.getD_eq_getElem _ _ (show m < MR.length by omega)]
    simpa using this
  have hpw : ∀ w < n, personOk n WL MR (List.range n) w (WR.getD w dRec) = true := by
    intro w hw
    have := all_zip_getElem hWR hWRl w (by simpa using hw)
    rw [List.getD_eq_getElem _ _ (show w < WR.length by omega)]
    simpa using this
  have hsm : ∀ m < n, stabOk WR m (MR.getD m dRec) = true := by
    intro m hm
    have := all_zip_getElem hS hMRl m (by simpa using hm)
    rw [List.getD_eq_getElem _ _ (show m < MR.length by omega)]
    simpa using this
  refine ⟨⟨hML, hWL, fun L hL => ?_, hK⟩, ?_⟩
  · have hok : listOk n L = true := by
      rcases List.mem_append.mp hL with hL | hL
      · exact hlM' L hL
      · exact hlW' L hL
    simp only [listOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
    refine ⟨hok.2, fun p hp => ?_⟩
    obtain ⟨t, ht, hpt⟩ := List.mem_flatten.mp hp
    exact hok.1 t ht p hpt
  let M : Finset (Fin n × Fin n) := Finset.univ.filter fun q => (MR.getD q.1 dRec).1 = q.2
  have hmem : ∀ q : Fin n × Fin n, q ∈ M ↔ (MR.getD q.1 dRec).1 = q.2 := fun q => by simp [M]
  refine ⟨M, ⟨fun q hq => ?_, fun p hp q hq he => ?_, fun p hp q hq he => ?_⟩, fun m w hb => ?_, ?_⟩
  · -- the pairs are mutually acceptable
    have hq' := (hmem q).mp hq
    have hw : (MR.getD q.1 dRec).1 < n := by rw [hq']; exact q.2.2
    obtain ⟨hpw', hr, hrl⟩ := (personOk_spec (hpm q.1 q.1.2) (hndM q.1)).2.2.1 hw
    rw [hq'] at hpw' hr
    have hm : (WR.getD q.2 dRec).1 < n := by rw [hpw']; exact q.1.2
    obtain ⟨-, hrw, hrwl⟩ := (personOk_spec (hpw q.2 q.2.2) (hndW q.2)).2.2.1 hm
    rw [hpw'] at hrw
    exact ⟨(acceptable_iff _ _).mpr (hr ▸ hrl), (acceptable_iff _ _).mpr (hrw ▸ hrwl)⟩
  · -- each man is in at most one pair
    have h1 := (hmem p).mp hp
    have h2 := (hmem q).mp hq
    rw [he] at h1
    exact Prod.ext he (Fin.ext (h1.symm.trans h2))
  · -- each woman is in at most one pair
    have h1 := (hmem p).mp hp
    have h2 := (hmem q).mp hq
    have hw1 : (MR.getD p.1 dRec).1 < n := by rw [h1]; exact p.2.2
    have hw2 : (MR.getD q.1 dRec).1 < n := by rw [h2]; exact q.2.2
    have e1 := ((personOk_spec (hpm p.1 p.1.2) (hndM p.1)).2.2.1 hw1).1
    have e2 := ((personOk_spec (hpm q.1 q.1.2) (hndM q.1)).2.2.1 hw2).1
    rw [h1] at e1
    rw [h2, ← he] at e2
    exact Prod.ext (Fin.ext (e1.symm.trans e2)) he
  · -- no blocking pair
    obtain ⟨-, hrowm, hmatm, hunm⟩ := personOk_spec (hpm m m.2) (hndM m)
    obtain ⟨-, hroww, hmatw, hunw⟩ := personOk_spec (hpw w w.2) (hndW w)
    have hman : (MR.getD m dRec).2.2.getD w 0 < (MR.getD m dRec).2.1 := by
      rw [hrowm w w.2]
      rcases hb.1 with ⟨hun, hacc⟩ | ⟨w', hw', hpref⟩
      · have hnot : ¬ (MR.getD m dRec).1 < n := fun hlt => hun ⟨_, hlt⟩ ((hmem _).mpr rfl)
        rw [hunm hnot]
        exact (acceptable_iff _ _).mp hacc
      · have h1 := (hmem _).mp hw'
        have hlt : (MR.getD m dRec).1 < n := by rw [h1]; exact w'.2
        rw [(hmatm hlt).2.1, h1]
        exact hpref.2
    have hwom : (WR.getD w dRec).2.2.getD m 0 < (WR.getD w dRec).2.1 := by
      rw [hroww m m.2]
      rcases hb.2 with ⟨hun, hacc⟩ | ⟨m', hm', hpref⟩
      · have hnot : ¬ (WR.getD w dRec).1 < n := fun hlt =>
          hun ⟨_, hlt⟩ ((hmem _).mpr (hmatw hlt).1)
        rw [hunw hnot]
        exact (acceptable_iff _ _).mp hacc
      · have h1 := (hmem _).mp hm'
        have hlt' : (MR.getD m' dRec).1 < n := by rw [h1]; exact w.2
        have e := ((personOk_spec (hpm m' m'.2) (hndM m')).2.2.1 hlt').1
        rw [h1] at e
        have hlt : (WR.getD w dRec).1 < n := by rw [e]; exact m'.2
        rw [(hmatw hlt).2.1, e]
        exact hpref.2
    exact stabOk_spec (hsm m m.2) w (by omega) ⟨hman, hwom⟩
  · -- at least `K` pairs
    obtain ⟨hZp, hZlt⟩ := rangeOk_spec hZ
    have hZnd : Z.Nodup := hZp.imp ne_of_lt
    have hsub : Z.toFinset ⊆ M.image fun q => (q.1 : ℕ) := by
      intro z hz
      rw [List.mem_toFinset] at hz
      have hpz := of_decide_eq_true (List.all_eq_true.mp hZall z hz)
      exact Finset.mem_image.mpr ⟨(⟨z, hZlt z hz⟩, ⟨_, hpz⟩), (hmem _).mpr rfl, rfl⟩
    calc K ≤ kz := hKkz
      _ = Z.length := hkz.symm
      _ = Z.toFinset.card := (List.toFinset_card_of_nodup hZnd).symm
      _ ≤ (M.image fun q => (q.1 : ℕ)).card := Finset.card_le_card hsub
      _ ≤ M.card := Finset.card_image_le

/-! ### Completeness -/

open Classical in
/-- The partner of man `m` in `M`, or `n` when `m` is in no pair of `M`. -/
private noncomputable def manPartner {n : ℕ} (M : Finset (Fin n × Fin n)) (m : ℕ) : ℕ :=
  if h : ∃ q ∈ M, (q.1 : ℕ) = m then ((Classical.choose h).2 : ℕ) else n

open Classical in
/-- The partner of woman `w` in `M`, or `n` when `w` is in no pair of `M`. -/
private noncomputable def womanPartner {n : ℕ} (M : Finset (Fin n × Fin n)) (w : ℕ) : ℕ :=
  if h : ∃ q ∈ M, (q.2 : ℕ) = w then ((Classical.choose h).1 : ℕ) else n

private theorem manPartner_of_mem {n : ℕ} {M : Finset (Fin n × Fin n)}
    (hu : ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) {q : Fin n × Fin n} (hq : q ∈ M) :
    manPartner M q.1 = q.2 := by
  unfold manPartner
  split_ifs with h
  · obtain ⟨hm, he⟩ := Classical.choose_spec h
    rw [hu _ hm q hq (Fin.ext he)]
  · exact absurd ⟨q, hq, rfl⟩ h

private theorem womanPartner_of_mem {n : ℕ} {M : Finset (Fin n × Fin n)}
    (hu : ∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q) {q : Fin n × Fin n} (hq : q ∈ M) :
    womanPartner M q.2 = q.1 := by
  unfold womanPartner
  split_ifs with h
  · obtain ⟨hm, he⟩ := Classical.choose_spec h
    rw [hu _ hm q hq (Fin.ext he)]
  · exact absurd ⟨q, hq, rfl⟩ h

private theorem manPartner_lt {n : ℕ} {M : Finset (Fin n × Fin n)}
    (hu : ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) {m : ℕ} (h : manPartner M m < n) (hm : m < n) :
    ((⟨m, hm⟩, ⟨manPartner M m, h⟩) : Fin n × Fin n) ∈ M := by
  by_cases hex : ∃ q ∈ M, (q.1 : ℕ) = m
  · obtain ⟨q, hq, rfl⟩ := hex
    have he := manPartner_of_mem hu hq
    convert hq using 1
    exact Prod.ext rfl (Fin.ext he)
  · simp only [manPartner, hex, ↓reduceDIte] at h
    exact absurd h (lt_irrefl n)

private theorem womanPartner_lt {n : ℕ} {M : Finset (Fin n × Fin n)}
    (hu : ∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q) {w : ℕ} (h : womanPartner M w < n) (hw : w < n) :
    ((⟨womanPartner M w, h⟩, ⟨w, hw⟩) : Fin n × Fin n) ∈ M := by
  by_cases hex : ∃ q ∈ M, (q.2 : ℕ) = w
  · obtain ⟨q, hq, rfl⟩ := hex
    have he := womanPartner_of_mem hu hq
    convert hq using 1
    exact Prod.ext (Fin.ext he) rfl
  · simp only [womanPartner, hex, ↓reduceDIte] at h
    exact absurd h (lt_irrefl n)

private theorem manPartner_eq_of_not {n : ℕ} {M : Finset (Fin n × Fin n)} {m : ℕ}
    (h : ¬ manPartner M m < n) : manPartner M m = n := by
  unfold manPartner at h ⊢
  split_ifs at h ⊢ with hex
  · exact absurd (Classical.choose hex).2.2 h
  · rfl

private theorem womanPartner_eq_of_not {n : ℕ} {M : Finset (Fin n × Fin n)} {w : ℕ}
    (h : ¬ womanPartner M w < n) : womanPartner M w = n := by
  unfold womanPartner at h ⊢
  split_ifs at h ⊢ with hex
  · exact absurd (Classical.choose hex).1.2 h
  · rfl

/-- The record of a person with list `L` and partner `p`. -/
private def recOf (n : ℕ) (L : List (List ℕ)) (p : ℕ) : PRec :=
  (p, tieIndex L p, (List.range n).map (tieIndex L))

/-- The certificate of a matching `M`: the records of its partners, and the list of the men in a
pair of `M`. -/
private noncomputable def certificateOf (i : MaxCardinalitySMTIInstance)
    (M : Finset (Fin i.1 × Fin i.1)) : Certificate :=
  (List.range i.1, (List.range i.1).map (fun m => recOf i.1 (i.2.1.getD m []) (manPartner M m)),
    (List.range i.1).map (fun w => recOf i.1 (i.2.2.1.getD w []) (womanPartner M w)),
    ((List.range i.1).filter fun m => decide (manPartner M m < i.1)).length,
    (List.range i.1).filter fun m => decide (manPartner M m < i.1))

private theorem getD_map_range {α : Type} {n : ℕ} (f : ℕ → α) (d : α) {m : ℕ} (hm : m < n) :
    ((List.range n).map f).getD m d = f m := by
  rw [List.getD_eq_getElem _ _ (by simpa using hm)]
  simp

private theorem personOk_recOf {n : ℕ} {Ls : List (List (List ℕ))} {O : List PRec} {m p : ℕ}
    (hn : ∀ s ∈ Ls.getD m [], n ∉ s) (hp : p ≤ n)
    (hO : p < n → (O.getD p dRec).1 = m) (hacc : p < n → Acceptable (Ls.getD m []) p) :
    personOk n Ls O (List.range n) m (recOf n (Ls.getD m []) p) = true := by
  unfold personOk recOf
  simp only [List.length_map, List.length_range, decide_true, Bool.true_and]
  refine Bool.and_eq_true_iff.mpr ⟨all_zip_of_getElem (by simp) fun k hk => ?_, ?_⟩
  · simpa using tieOk_tieIndex (Ls.getD m []) k
  · split_ifs with hpn
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hO hpn, (getD_map_range _ _ hpn).symm⟩, (acceptable_iff _ _).mp (hacc hpn)⟩
    · have hpe : p = n := le_antisymm hp (not_lt.mp hpn)
      subst hpe
      exact decide_eq_true (tieIndex_eq_length hn)

private theorem manPartner_le {n : ℕ} (M : Finset (Fin n × Fin n)) (m : ℕ) :
    manPartner M m ≤ n := by
  by_cases h : manPartner M m < n
  · exact h.le
  · exact (manPartner_eq_of_not h).le

private theorem womanPartner_le {n : ℕ} (M : Finset (Fin n × Fin n)) (w : ℕ) :
    womanPartner M w ≤ n := by
  by_cases h : womanPartner M w < n
  · exact h.le
  · exact (womanPartner_eq_of_not h).le

/-- **Completeness.** A well-formed instance with a stable matching of at least `K` pairs passes
the certificate of that matching. -/
private theorem check_complete {i : MaxCardinalitySMTIInstance} (hw : WellFormed i)
    {M : Finset (Fin i.1 × Fin i.1)} (hM : IsMatching i M) (hst : ∀ m w, ¬ Blocks i M m w)
    (hK : i.2.2.2 ≤ M.card) : check i (certificateOf i M) = true := by
  obtain ⟨n, ML, WL, K⟩ := i
  obtain ⟨hML, hWL, hL, hKpos⟩ := hw
  obtain ⟨hacc, hu1, hu2⟩ := hM
  dsimp only at hML hWL hL hKpos hK hacc hu1 hu2 hst M
  -- nobody lists `n`
  have hnM : ∀ m, ∀ s ∈ ML.getD m [], n ∉ s := by
    intro m s hs hns
    by_cases hm : m < ML.length
    · rw [List.getD_eq_getElem _ _ hm] at hs
      have := (hL _ (List.mem_append_left _ (List.getElem_mem hm))).2 n
        (List.mem_flatten.mpr ⟨s, hs, hns⟩)
      omega
    · rw [List.getD_eq_default _ _ (not_lt.mp hm)] at hs
      simp at hs
  have hnW : ∀ w, ∀ s ∈ WL.getD w [], n ∉ s := by
    intro w s hs hns
    by_cases hw : w < WL.length
    · rw [List.getD_eq_getElem _ _ hw] at hs
      have := (hL _ (List.mem_append_right _ (List.getElem_mem hw))).2 n
        (List.mem_flatten.mpr ⟨s, hs, hns⟩)
      omega
    · rw [List.getD_eq_default _ _ (not_lt.mp hw)] at hs
      simp at hs
  -- the matching is not empty, so neither is the index list
  have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q₀, hq₀⟩ := hMne
  have hnpos : 0 < n := q₀.1.pos
  have hZ : ((List.range n).filter fun m => decide (manPartner M m < n)) ≠ [] := by
    have h₀ := manPartner_of_mem hu1 hq₀
    refine List.ne_nil_of_mem (a := (q₀.1 : ℕ)) (List.mem_filter.mpr ⟨?_, ?_⟩)
    · exact List.mem_range.mpr q₀.1.2
    · rw [h₀]; exact decide_eq_true q₀.2.2
  have hlM : ML.all (listOk n) = true := List.all_eq_true.mpr fun L hL' => by
    have := hL L (List.mem_append_left _ hL')
    simp only [listOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun t ht p hp => this.2 p (List.mem_flatten.mpr ⟨t, ht, hp⟩), this.1⟩
  have hlW : WL.all (listOk n) = true := List.all_eq_true.mpr fun L hL' => by
    have := hL L (List.mem_append_right _ hL')
    simp only [listOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun t ht p hp => this.2 p (List.mem_flatten.mpr ⟨t, ht, hp⟩), this.1⟩
  have hU := rangeOk_of_pairwise (n := n) (by simpa using hnpos.ne') List.pairwise_lt_range
    (fun u hu => List.mem_range.mp hu)
  have hpm : ((List.range n).zip ((List.range n).map fun m =>
      recOf n (ML.getD m []) (manPartner M m))).all (fun q => personOk n ML
        ((List.range n).map fun w => recOf n (WL.getD w []) (womanPartner M w))
        (List.range n) q.1 q.2) = true := by
    refine all_zip_of_getElem (by simp) fun m hm => ?_
    simp only [List.getElem_range, List.getElem_map]
    have hm' : m < n := by simpa using hm
    refine personOk_recOf (hnM m) (manPartner_le M m) (fun hp => ?_) (fun hp => ?_)
    · rw [getD_map_range _ _ hp]
      exact womanPartner_of_mem hu2 (manPartner_lt hu1 hp hm')
    · exact (hacc _ (manPartner_lt hu1 hp hm')).1
  have hpw : ((List.range n).zip ((List.range n).map fun w =>
      recOf n (WL.getD w []) (womanPartner M w))).all (fun q => personOk n WL
        ((List.range n).map fun m => recOf n (ML.getD m []) (manPartner M m))
        (List.range n) q.1 q.2) = true := by
    refine all_zip_of_getElem (by simp) fun w hw => ?_
    simp only [List.getElem_range, List.getElem_map]
    have hw' : w < n := by simpa using hw
    refine personOk_recOf (hnW w) (womanPartner_le M w) (fun hp => ?_) (fun hp => ?_)
    · rw [getD_map_range _ _ hp]
      exact manPartner_of_mem hu1 (womanPartner_lt hu2 hp hw')
    · exact (hacc _ (womanPartner_lt hu2 hp hw')).2
  have hsm : ((List.range n).zip ((List.range n).map fun m =>
      recOf n (ML.getD m []) (manPartner M m))).all (fun q => stabOk
        ((List.range n).map fun w => recOf n (WL.getD w []) (womanPartner M w)) q.1 q.2) =
        true := by
    refine all_zip_of_getElem (by simp) fun m hm => ?_
    simp only [List.getElem_range, List.getElem_map]
    have hm' : m < n := by simpa using hm
    unfold stabOk
    refine Bool.and_eq_true_iff.mpr ⟨by simp [recOf], all_zip_of_getElem (by simp [recOf])
      fun w hw => ?_⟩
    have hw' : w < n := by simpa [recOf] using hw
    simp only [recOf, List.getElem_map, List.getElem_range, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
    rw [getD_map_range _ _ hm']
    by_contra hcon
    simp only [not_or, not_le] at hcon
    obtain ⟨h1, h2⟩ := hcon
    apply hst ⟨m, hm'⟩ ⟨w, hw'⟩
    refine ⟨?_, ?_⟩
    · by_cases hp : manPartner M m < n
      · exact Or.inr ⟨⟨_, hp⟩, manPartner_lt hu1 hp hm',
          (acceptable_iff _ _).mpr (lt_of_lt_of_le h1 List.findIdx_le_length), h1⟩
      · refine Or.inl ⟨fun w' hw'M => hp ?_, ?_⟩
        · have := manPartner_of_mem hu1 hw'M
          simp only at this
          rw [this]; exact w'.2
        · rw [manPartner_eq_of_not hp, tieIndex_eq_length (hnM m)] at h1
          exact (acceptable_iff _ _).mpr h1
    · by_cases hp : womanPartner M w < n
      · exact Or.inr ⟨⟨_, hp⟩, womanPartner_lt hu2 hp hw',
          (acceptable_iff _ _).mpr (lt_of_lt_of_le h2 List.findIdx_le_length), h2⟩
      · refine Or.inl ⟨fun m' hm'M => hp ?_, ?_⟩
        · have := womanPartner_of_mem hu2 hm'M
          simp only at this
          rw [this]; exact m'.2
        · rw [womanPartner_eq_of_not hp, tieIndex_eq_length (hnW w)] at h2
          exact (acceptable_iff _ _).mpr h2
  have hZr := rangeOk_of_pairwise hZ (List.pairwise_lt_range.filter _)
    (fun u hu => List.mem_range.mp (List.mem_filter.mp hu).1)
  have hZall : (((List.range n).filter fun m => decide (manPartner M m < n)).all fun z =>
      decide ((((List.range n).map fun m => recOf n (ML.getD m []) (manPartner M m)).getD z
        dRec).1 < n)) = true := by
    refine List.all_eq_true.mpr fun z hz => ?_
    obtain ⟨hzr, hzp⟩ := List.mem_filter.mp hz
    rw [getD_map_range _ _ (List.mem_range.mp hzr)]
    simpa [recOf] using hzp
  have hcard : K ≤ ((List.range n).filter fun m => decide (manPartner M m < n)).length := by
    have hnd : ((List.range n).filter fun m => decide (manPartner M m < n)).Nodup :=
      List.nodup_range.filter _
    have himg : ((List.range n).filter fun m => decide (manPartner M m < n)).toFinset =
        M.image fun q => (q.1 : ℕ) := by
      ext z
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
        Finset.mem_image]
      constructor
      · rintro ⟨hz, hp⟩
        exact ⟨_, manPartner_lt hu1 hp hz, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        refine ⟨q.1.2, ?_⟩
        rw [manPartner_of_mem hu1 hq]
        exact q.2.2
    have hinj : Set.InjOn (fun q : Fin n × Fin n => (q.1 : ℕ)) M := fun p hp q hq he =>
      hu1 p hp q hq (Fin.ext he)
    rw [← List.toFinset_card_of_nodup hnd, himg, Finset.card_image_of_injOn hinj]
    exact hK
  unfold check certificateOf
  dsimp only
  simp only [hML, hWL, hlM, hlW, hKpos, hU, hpm, hpw, hsm, hZr, hZall, hcard, List.length_range,
    List.length_map, decide_true, Bool.and_true]

/-! ### The check on raw bit strings -/

/-- One binary number is below another. -/
private def ltR (a b : List Bool) : Bool := decide (decodeNat a < decodeNat b)

/-- Two binary numbers are equal. -/
private def eqR (a b : List Bool) : Bool := decide (decodeNat a = decodeNat b)

/-- The entry `p` occurs in the tie `t`. -/
private def occR (p t : List Bool) : Bool := anyF (fun c b => eqR b c) p t

/-- Every entry of the tie `t` is below `n`. -/
private def tieLtR (n t : List Bool) : Bool := allF (fun c b => ltR b c) n t

/-- The step of the scan that copies a binary number and appends `true` after a last `false`,
the canonical code of its value; the state is the last bit read. -/
private def normStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

/-- The end of that scan. -/
private def normFinish (l : Option Bool) : List Bool := if l = some false then [true] else []

/-- No entry occurs twice in the list `L` of ties: the canonical codes of its entries are
distinct. -/
private def nodupR (L : List Bool) : Bool :=
  countCheck false (frameMap normStep normFinish none (unframeBits L)) [true, true]

/-- The list `L` of ties: its entries are below `n`, and none occurs twice. -/
private def listOkR (n L : List Bool) : Bool := allF tieLtR n L && nodupR L

/-- `t` is the index of a tie of `L` containing `p`, or the length of `L` when no tie does. -/
private def tieOkR (L p t : List Bool) : Bool :=
  if frameLt t L then occR p (frameAt t L) else frameCountEq t L && !(anyF occR p L)

/-- The record `r` of person `m`, read with the context `c`, which holds `n`, the lists of the
person's side, the records of the other side and the index list. -/
private def personOkR (c m r : List Bool) : Bool :=
  frameCountEq (firstFrame c) (afterFrame (afterFrame r)) &&
    all2 tieOkR (frameAt m (firstFrame (afterFrame c))) (afterFrame (afterFrame (afterFrame c)))
      (afterFrame (afterFrame r)) &&
    if ltR (firstFrame r) (firstFrame c) then
      eqR (firstFrame (frameAt (firstFrame r) (firstFrame (afterFrame (afterFrame c))))) m &&
        eqR (firstFrame (afterFrame r)) (frameAt (firstFrame r) (afterFrame (afterFrame r))) &&
        frameLt (firstFrame (afterFrame r)) (frameAt m (firstFrame (afterFrame c)))
    else frameCountEq (firstFrame (afterFrame r)) (frameAt m (firstFrame (afterFrame c)))

/-- One woman of record `r` and the man's tie index `t` of her, read with the context
`delimit m ++ k` of the man `m` and the tie index `k` of his partner. -/
private def stabPtR (c t r : List Bool) : Bool :=
  !(ltR t (afterFrame c) &&
    ltR (frameAt (firstFrame c) (afterFrame (afterFrame r))) (firstFrame (afterFrame r)))

/-- No woman forms a blocking pair with man `m` of record `r`; `W` holds the women's records. -/
private def stabOkR (W m r : List Bool) : Bool :=
  all2 stabPtR (delimit m ++ firstFrame (afterFrame r)) (afterFrame (afterFrame r)) W

/-- A consecutive pair of entries increases. -/
private def ltR3 (_ x y : List Bool) : Bool := ltR x y

/-- The man `z` has a partner, read with the context `delimit n ++ R` of the men's records. -/
private def zPR (c z : List Bool) : Bool :=
  ltR (firstFrame (frameAt z (afterFrame c))) (firstFrame c)

/-- **The check on raw bit strings.** The instance is `x`, the certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  frameCountEq (firstFrame x) (firstFrame (afterFrame x)) &&
    frameCountEq (firstFrame x) (firstFrame (afterFrame (afterFrame x))) &&
    allF listOkR (firstFrame x) (firstFrame (afterFrame x)) &&
    allF listOkR (firstFrame x) (firstFrame (afterFrame (afterFrame x))) &&
    ltR [] (afterFrame (afterFrame (afterFrame x))) &&
    frameCountEq (firstFrame x) (firstFrame w) &&
    all2 ltR3 [] (firstFrame w) (afterFrame (firstFrame w) ++ delimit (firstFrame x)) &&
    all2 personOkR (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++
        (delimit (firstFrame (afterFrame (afterFrame w))) ++ firstFrame w)))
      (firstFrame w) (firstFrame (afterFrame w)) &&
    all2 personOkR (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame (afterFrame x))) ++
        (delimit (firstFrame (afterFrame w)) ++ firstFrame w)))
      (firstFrame w) (firstFrame (afterFrame (afterFrame w))) &&
    all2 stabOkR (firstFrame (afterFrame (afterFrame w))) (firstFrame w)
      (firstFrame (afterFrame w)) &&
    all2 ltR3 [] (afterFrame (afterFrame (afterFrame (afterFrame w))))
      (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame w)))) ++
        delimit (firstFrame x)) &&
    allF zPR (delimit (firstFrame x) ++ firstFrame (afterFrame w))
      (afterFrame (afterFrame (afterFrame (afterFrame w)))) &&
    frameCountEq (firstFrame (afterFrame (afterFrame (afterFrame w))))
      (afterFrame (afterFrame (afterFrame (afterFrame w)))) &&
    !(ltR (firstFrame (afterFrame (afterFrame (afterFrame w))))
      (afterFrame (afterFrame (afterFrame x))))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MaxCardinalitySMTIInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem blocks_of_decode' {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs, x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem map_decodeNat {bs : List (List Bool)} {as : List ℕ}
    (h : List.Forall₂ (fun b a => bitDecode (α := ℕ) b = some a) bs as) :
    bs.map decodeNat = as := by
  induction h with
  | nil => rfl
  | cons hba _ ih => simp [decodeNat_eq_of_decode hba, ih]

/-- Past the last frame, `frameAt` is empty. -/
private theorem frameAt_out {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) {j : List Bool} (hj : as.length ≤ decodeNat j) :
    frameAt j x = [] := by
  obtain ⟨bs, rfl, hf⟩ := blocks_of_decode' h
  rw [frameAt, undelimitBlocks_flatten_delimit]
  exact List.getD_eq_default _ _ (hf.length_eq ▸ hj)

private theorem frameAt_list {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List (List α)} (h : bitDecode (α := List (List α)) x = some as) (j : List Bool) :
    bitDecode (α := List α) (frameAt j x) = some (as.getD (decodeNat j) []) := by
  by_cases hj : decodeNat j < as.length
  · rw [frameAt_decode h hj, List.getD_eq_getElem _ _ hj]
  · rw [frameAt_out h (not_lt.mp hj), List.getD_eq_default _ _ (not_lt.mp hj)]
    rfl

private theorem frameAt_nat {x : List Bool} {as : List ℕ} (h : bitDecode (α := List ℕ) x = some as)
    (j : List Bool) : decodeNat (frameAt j x) = as.getD (decodeNat j) 0 := by
  by_cases hj : decodeNat j < as.length
  · rw [decodeNat_eq_of_decode (frameAt_decode h hj), List.getD_eq_getElem _ _ hj]
  · rw [frameAt_out h (not_lt.mp hj), List.getD_eq_default _ _ (not_lt.mp hj)]
    rfl

private theorem frameAt_rec {x : List Bool} {R : List PRec}
    (h : bitDecode (α := List PRec) x = some R) (j : List Bool) :
    decodeNat (firstFrame (frameAt j x)) = (R.getD (decodeNat j) dRec).1 ∧
      decodeNat (firstFrame (afterFrame (frameAt j x))) = (R.getD (decodeNat j) dRec).2.1 ∧
      bitDecode (afterFrame (afterFrame (frameAt j x))) =
        some (R.getD (decodeNat j) dRec).2.2 := by
  by_cases hj : decodeNat j < R.length
  · have hd := frameAt_decode h hj
    rw [List.getD_eq_getElem _ _ hj]
    obtain ⟨h1, h2⟩ := decode_pair_fields hd
    obtain ⟨h3, h4⟩ := decode_pair_fields h2
    exact ⟨decodeNat_eq_of_decode h1, decodeNat_eq_of_decode h3, h4⟩
  · rw [frameAt_out h (not_lt.mp hj), List.getD_eq_default _ _ (not_lt.mp hj)]
    exact ⟨rfl, rfl, rfl⟩

/-- Removing one level of frames from a sequence of frames concatenates their payloads. -/
private theorem unframeBits_frames (ps : List (List Bool)) :
    unframeBits (ps.map delimit).flatten = ps.flatten := by
  induction ps with
  | nil => simp [unframeBits]
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold unframeBits at ih ⊢
    rw [Cslib.Complexity.PolynomialEncoding.StreamScan.blocks_frame, ih]
    simp

private theorem scan_norm (p : List Bool) (l : Option Bool) :
    scan normStep normFinish l p =
      p ++ if (p.getLast?.or l) = some false then [true] else [] := by
  induction p generalizing l with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, normStep, ih, List.cons_append, List.nil_append, List.getLast?_cons,
      Option.or_some]
    cases p.getLast? <;> rfl

private theorem scan_norm_none (p : List Bool) :
    scan normStep normFinish none p = encodeNat (decodeNat p) := by
  rw [scan_norm, ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    Cslib.Complexity.FramedCNF.normalizeNat, Option.or_none]
  split_ifs <;> simp

/-- The raw payloads of the ties of a decoded list of ties, concatenated, are the frames of raw
codes of its entries. -/
private theorem flatten_blocks {bs : List (List Bool)} {L : List (List ℕ)}
    (hf : List.Forall₂ (fun b a => bitDecode (α := List ℕ) b = some a) bs L) :
    ∃ cs : List (List Bool), bs.flatten = (cs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := ℕ) b = some a) cs L.flatten := by
  induction hf with
  | nil => exact ⟨[], rfl, List.Forall₂.nil⟩
  | @cons b t bs L hbt _ ih =>
    obtain ⟨cs, hcs, hf⟩ := ih
    obtain ⟨ds, rfl, hd⟩ := blocks_of_decode' hbt
    refine ⟨ds ++ cs, ?_, ?_⟩
    · simp [hcs]
    · rw [List.flatten_cons]
      exact List.rel_append hd hf

private theorem nodupR_eq {LR : List Bool} {L : List (List ℕ)}
    (h : bitDecode (α := List (List ℕ)) LR = some L) : nodupR LR = decide L.flatten.Nodup := by
  obtain ⟨bs, rfl, hf⟩ := blocks_of_decode' h
  obtain ⟨cs, hcs, hcf⟩ := flatten_blocks hf
  have hmap : (cs.map fun p => delimit (scan normStep normFinish none p)) =
      ((L.flatten.map encodeNat).map delimit) := by
    rw [← map_decodeNat hcf]
    simp [scan_norm_none]
  have hinj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  rw [nodupR, unframeBits_frames, hcs, Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap_frames,
    hmap, countCheck, undelimitBlocks_flatten_delimit]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, decide_eq_true_iff, ← List.nodup_map_iff hinj, List.nodup_iff_count_le_one]
  simp only [beq_iff_eq, decide_eq_false_iff_not, not_le, List.length_cons, List.length_nil]
  constructor
  · intro hc a
    by_cases ha : a ∈ L.flatten.map encodeNat
    · have := hc a ha; omega
    · rw [List.count_eq_zero_of_not_mem ha]; omega
  · intro hc a _
    have := hc a; omega

private theorem occR_eq {pR tR : List Bool} {p : ℕ} {t : List ℕ}
    (hp : bitDecode pR = some p) (ht : bitDecode tR = some t) : occR pR tR = decide (p ∈ t) := by
  rw [occR, anyF_decode ht (Q := fun a => decide (a = p)) fun b a hb => by
    simp [eqR, decodeNat_eq_of_decode hb, decodeNat_eq_of_decode hp]]
  cases h : decide (p ∈ t) with
  | true => exact List.any_eq_true.mpr ⟨p, of_decide_eq_true h, by simp⟩
  | false =>
    refine List.any_eq_false.mpr fun a ha hap => ?_
    rw [of_decide_eq_true hap] at ha
    simp [ha] at h

private theorem tieLtR_eq {nR tR : List Bool} {n : ℕ} {t : List ℕ}
    (hn : bitDecode nR = some n) (ht : bitDecode tR = some t) :
    tieLtR nR tR = t.all fun p => decide (p < n) :=
  allF_decode ht fun b a hb => by simp [ltR, decodeNat_eq_of_decode hb, decodeNat_eq_of_decode hn]

private theorem listOkR_eq {nR LR : List Bool} {n : ℕ} {L : List (List ℕ)}
    (hn : bitDecode nR = some n) (hL : bitDecode LR = some L) : listOkR nR LR = listOk n L := by
  rw [listOkR, listOk, nodupR_eq hL, allF_decode hL fun b a hb => tieLtR_eq hn hb]

private theorem tieOkR_eq {LR pR tR : List Bool} {L : List (List ℕ)} {p t : ℕ}
    (hL : bitDecode LR = some L) (hp : bitDecode pR = some p) (ht : bitDecode tR = some t) :
    tieOkR LR pR tR = tieOk L p t := by
  have htn := decodeNat_eq_of_decode ht
  subst htn
  rw [tieOkR, tieOk, frameLt_decode hL]
  by_cases hlt : decodeNat tR < L.length
  · simp only [hlt, decide_true, ↓reduceIte]
    rw [occR_eq hp (frameAt_decode hL hlt), List.getD_eq_getElem _ _ hlt]
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [frameCountEq_decode hL,
      anyF_decode hL (Q := fun s => decide (p ∈ s)) fun b a hb => occR_eq hp hb]
    congr 1
    exact decide_eq_decide.mpr eq_comm

private theorem personOkR_eq {nR LsR OR UR mR rR : List Bool} {n m : ℕ}
    {Ls : List (List (List ℕ))} {O : List PRec} {U : List ℕ} {r : PRec}
    (hn : bitDecode nR = some n) (hLs : bitDecode LsR = some Ls) (hO : bitDecode OR = some O)
    (hU : bitDecode UR = some U) (hm : bitDecode mR = some m) (hr : bitDecode rR = some r) :
    personOkR (delimit nR ++ (delimit LsR ++ (delimit OR ++ UR))) mR rR =
      personOk n Ls O U m r := by
  obtain ⟨p, k, row⟩ := r
  obtain ⟨hp, hkr⟩ := decode_pair_fields hr
  obtain ⟨hk, hrow⟩ := decode_pair_fields hkr
  have hnn := decodeNat_eq_of_decode hn
  have hmn := decodeNat_eq_of_decode hm
  have hpn := decodeNat_eq_of_decode hp
  have hkn := decodeNat_eq_of_decode hk
  have hLd := frameAt_list hLs mR
  rw [hmn] at hLd
  have e1 : decodeNat (firstFrame (frameAt (firstFrame rR) OR)) = (O.getD p dRec).1 := by
    rw [(frameAt_rec hO _).1, hpn]
  have e2 : decodeNat (frameAt (firstFrame rR) (afterFrame (afterFrame rR))) = row.getD p 0 := by
    rw [frameAt_nat hrow, hpn]
  have e3 : frameCountEq (firstFrame (afterFrame rR)) (frameAt mR LsR) =
      decide (k = (Ls.getD m []).length) := by
    rw [frameCountEq_decode hLd, hkn]
    exact decide_eq_decide.mpr eq_comm
  simp only [personOkR, personOk, firstFrame_delimit, afterFrame_delimit,
    frameCountEq_decode hrow, frameLt_decode hLd, ltR, eqR, hnn, hpn, hkn, hmn, e1, e2, e3,
    all2_decode hU hrow (fun x y a b hx hy => tieOkR_eq hLd hx hy), decide_eq_true_eq]

private theorem stabOkR_eq {WR mR rR : List Bool} {W : List PRec} {m : ℕ} {r : PRec}
    (hW : bitDecode WR = some W) (hm : bitDecode mR = some m) (hr : bitDecode rR = some r) :
    stabOkR WR mR rR = stabOk W m r := by
  obtain ⟨p, k, row⟩ := r
  obtain ⟨-, hkr⟩ := decode_pair_fields hr
  obtain ⟨hk, hrow⟩ := decode_pair_fields hkr
  rw [stabOkR, stabOk, all2_decode hrow hW
    (Q := fun a b => !(decide (a < k) && decide (b.2.2.getD m 0 < b.2.1))) fun x y a b hx hy => ?_]
  obtain ⟨q, k', row'⟩ := b
  obtain ⟨-, hyk⟩ := decode_pair_fields hy
  obtain ⟨hk', hrow'⟩ := decode_pair_fields hyk
  simp only [stabPtR, ltR, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode hx,
    decodeNat_eq_of_decode hk, decodeNat_eq_of_decode hk', frameAt_nat hrow',
    decodeNat_eq_of_decode hm]

private theorem zip_tail_all {α : Type} (f : α → α → Bool) (c : α) : ∀ l : List α, l ≠ [] →
    ((l.zip (l.tail ++ [c])).all fun p => f p.1 p.2) =
      decide ((l ++ [c]).IsChain fun a b => f a b = true)
  | [], h => absurd rfl h
  | [a], _ => by simp
  | a :: b :: l, _ => by
    have ih := zip_tail_all f c (b :: l) (List.cons_ne_nil _ _)
    have hz : (a :: b :: l).zip ((a :: b :: l).tail ++ [c]) =
        (a, b) :: (b :: l).zip ((b :: l).tail ++ [c]) := by simp
    rw [hz, List.all_cons, ih]
    simp only [List.cons_append, List.isChain_cons_cons, Bool.decide_and, Bool.decide_eq_true]

private theorem rangeRaw_eq {NR UR : List Bool} {n : ℕ} {U : List ℕ}
    (hN : bitDecode NR = some n) (hU : bitDecode UR = some U) :
    all2 ltR3 [] UR (afterFrame UR ++ delimit NR) = rangeOk n U := by
  obtain ⟨bs, rfl, hf⟩ := blocks_of_decode' hU
  have hmap := map_decodeNat hf
  have hafter : afterFrame (bs.map delimit).flatten = (bs.tail.map delimit).flatten := by
    cases bs <;> simp
  have hys : (bs.tail.map delimit).flatten ++ delimit NR =
      ((bs.tail ++ [NR]).map delimit).flatten := by simp
  rw [hafter, hys, all2_frames, rangeOk, ← hmap]
  by_cases hne : bs = []
  · subst hne; simp
  · have hlen : decide (bs.length = (bs.tail ++ [NR]).length) = true := by
      have := List.length_pos_of_ne_nil hne
      simp; omega
    rw [hlen, Bool.true_and, zip_tail_all (fun a b => ltR3 [] a b) NR bs hne]
    have hn : [n] = [NR].map decodeNat := by simp [decodeNat_eq_of_decode hN]
    rw [hn, ← List.map_append]
    have hiff : List.IsChain (fun a b => ltR3 [] a b = true) (bs ++ [NR]) ↔
        List.IsChain (· < ·) ((bs ++ [NR]).map decodeNat) := by
      rw [List.isChain_map]
      exact List.IsChain.iff fun a b => by simp [ltR3, ltR]
    refine decide_eq_decide.mpr ⟨fun h => ⟨by simpa using hne, hiff.mp h⟩, fun h => hiff.mpr h.2⟩

private theorem checkRaw_eq {x w : List Bool} {i : MaxCardinalitySMTIInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, ML, WL, K⟩ := i
  obtain ⟨U, MR, WR, kz, Z⟩ := c
  obtain ⟨hn, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hML, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hWL, hK⟩ := decode_pair_fields hx₂
  obtain ⟨hU, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hMR, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hWR, hw₃⟩ := decode_pair_fields hw₂
  obtain ⟨hkz, hZ⟩ := decode_pair_fields hw₃
  have hnn := decodeNat_eq_of_decode hn
  have h0 : decodeNat [] = 0 := rfl
  have hlast : (!ltR (firstFrame (afterFrame (afterFrame (afterFrame w))))
      (afterFrame (afterFrame (afterFrame x)))) = decide (K ≤ kz) := by
    simp only [ltR, decodeNat_eq_of_decode hkz, decodeNat_eq_of_decode hK]
    by_cases h : K ≤ kz
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_le h]
  have hzp : allF zPR (delimit (firstFrame x) ++ firstFrame (afterFrame w))
      (afterFrame (afterFrame (afterFrame (afterFrame w)))) =
        Z.all fun z => decide ((MR.getD z dRec).1 < n) :=
    allF_decode hZ fun b a hb => by
      simp [zPR, ltR, (frameAt_rec hMR b).1, decodeNat_eq_of_decode hb, hnn]
  rw [checkRaw, hlast, hzp, frameCountEq_decode hML, frameCountEq_decode hWL,
    allF_decode hML (fun b a hb => listOkR_eq hn hb),
    allF_decode hWL (fun b a hb => listOkR_eq hn hb),
    ltR, h0, decodeNat_eq_of_decode hK, frameCountEq_decode hU, rangeRaw_eq hn hU,
    all2_decode hU hMR (fun x y a b hx hy => personOkR_eq hn hML hWR hU hx hy),
    all2_decode hU hWR (fun x y a b hx hy => personOkR_eq hn hWL hMR hU hx hy),
    all2_decode hU hMR (fun x y a b hx hy => stabOkR_eq hWR hx hy), rangeRaw_eq hn hZ,
    frameCountEq_decode hZ, decodeNat_eq_of_decode hkz, hnn]
  rfl

private theorem verify_of_decode {x w : List Bool} {i : MaxCardinalitySMTIInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := MaxCardinalitySMTIInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyLtR {A B : List Bool → List Bool} (hA : IsPolyTime A) (hB : IsPolyTime B) :
    IsPolyTime fun s => ltR (A s) (B s) := polyNatLt hA hB

private theorem polyEqR {A B : List Bool → List Bool} (hA : IsPolyTime A) (hB : IsPolyTime B) :
    IsPolyTime fun s => eqR (A s) (B s) := polyNatEq hA hB

private theorem polyOccR {P T : List Bool → List Bool} (hP : IsPolyTime P) (hT : IsPolyTime T) :
    IsPolyTime fun s => occR (P s) (T s) :=
  polyAnyF (P := fun c b => eqR b c) (polyEqR polyAfterFrame polyFirstFrame) hP hT

private theorem polyNodupR {G : List Bool → List Bool} (hG : IsPolyTime G) :
    IsPolyTime fun s => nodupR (G s) := by
  have hu : IsPolyTime unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hm := (hG.comp hu).comp
    (Cslib.Complexity.PolynomialEncoding.FrameMap.polyFrameMap normStep normFinish none)
  exact (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hm (polyConst [true, true])).comp
    (Cslib.Complexity.PolynomialEncoding.FrameCount.isPolyTime_countCheck false)

private theorem polyListOkR : IsPolyTime fun s => listOkR (firstFrame s) (afterFrame s) := by
  have hTie : IsPolyTime fun s => tieLtR (firstFrame s) (afterFrame s) :=
    polyAllF (P := fun c b => ltR b c) (polyLtR polyAfterFrame polyFirstFrame) polyFirstFrame
      polyAfterFrame
  exact combine Bool.and (polyAllF hTie polyFirstFrame polyAfterFrame) (polyNodupR polyAfterFrame)

private theorem polyTieOkR : IsPolyTime fun s =>
    tieOkR (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hL := polyFirstFrame
  have hp := polyAfterFrame.comp polyFirstFrame
  have ht := polyAfterFrame.comp polyAfterFrame
  exact polyIteB (polyFrameLt ht hL) (polyOccR hp (polyFrameAt ht hL))
    (combine Bool.and (polyFrameCountEq ht hL)
      (polyNotB (polyAnyF (polyOccR polyFirstFrame polyAfterFrame) hp hL)))

private theorem polyPersonOkR : IsPolyTime fun s =>
    personOkR (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hm := hA.comp hF
  have hr := hA.comp hA
  have hn := hF.comp hF
  have hLs := (hF.comp hA).comp hF
  have hO := ((hF.comp hA).comp hA).comp hF
  have hU := ((hF.comp hA).comp hA).comp hA
  have hp := hr.comp hF
  have hk := (hr.comp hA).comp hF
  have hrow := (hr.comp hA).comp hA
  have hL := polyFrameAt hm hLs
  exact combine Bool.and (combine Bool.and (polyFrameCountEq hn hrow)
      (polyAll2 polyTieOkR hL hU hrow))
    (polyIteB (polyLtR hp hn)
      (combine Bool.and (combine Bool.and (polyEqR ((polyFrameAt hp hO).comp hF) hm)
        (polyEqR hk (polyFrameAt hp hrow))) (polyFrameLt hk hL))
      (polyFrameCountEq hk hL))

private theorem polyStabOkR : IsPolyTime fun s =>
    stabOkR (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hPt : IsPolyTime fun s =>
      stabPtR (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have hr := hA.comp hA
    exact polyNotB (combine Bool.and (polyLtR (hA.comp hF) (hF.comp hA))
      (polyLtR (polyFrameAt (hF.comp hF) ((hr.comp hA).comp hA)) ((hr.comp hA).comp hF)))
  have hr := hA.comp hA
  exact polyAll2 hPt (polyPack (hA.comp hF) ((hr.comp hA).comp hF)) ((hr.comp hA).comp hA) hF

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hLt3 : IsPolyTime fun s =>
      ltR3 (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyLtR (hA.comp hF) (hA.comp hA)
  have hZP : IsPolyTime fun s => zPR (firstFrame s) (afterFrame s) :=
    polyLtR ((polyFrameAt hA (hF.comp hA)).comp hF) (hF.comp hF)
  have hn := hX.comp hF
  have hML := (hX.comp hA).comp hF
  have hWL := ((hX.comp hA).comp hA).comp hF
  have hK := ((hX.comp hA).comp hA).comp hA
  have hU := hW.comp hF
  have hMR := (hW.comp hA).comp hF
  have hWR := ((hW.comp hA).comp hA).comp hF
  have hkz := (((hW.comp hA).comp hA).comp hA).comp hF
  have hZ := (((hW.comp hA).comp hA).comp hA).comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
        (combine Bool.and (polyFrameCountEq hn hML) (polyFrameCountEq hn hWL))
        (polyAllF polyListOkR hn hML)) (polyAllF polyListOkR hn hWL))
        (polyLtR (polyConst []) hK)) (polyFrameCountEq hn hU))
        (polyAll2 hLt3 (polyConst []) hU (polyAppend (hU.comp hA) (hn.comp polyDelimit))))
        (polyAll2 polyPersonOkR (polyPack hn (polyPack hML (polyPack hWR hU))) hU hMR))
        (polyAll2 polyPersonOkR (polyPack hn (polyPack hWL (polyPack hMR hU))) hU hWR))
        (polyAll2 polyStabOkR hWR hU hMR))
        (polyAll2 hLt3 (polyConst []) hZ (polyAppend (hZ.comp hA) (hn.comp polyDelimit))))
        (polyAllF hZP (polyPack hn hMR) hZ)) (polyFrameCountEq hkz hZ))
    (polyNotB (polyLtR hkz hK))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hLN := polyDecodable_list polyDecodable_nat
  have hLLLN := polyDecodable_list (polyDecodable_list hLN)
  have hRec := polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat hLN)
  have hinst : PolyDecodable MaxCardinalitySMTIInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hLLLN
      (polyDecodable_prod hLLLN polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod hLN (polyDecodable_prod (polyDecodable_list hRec)
      (polyDecodable_prod (polyDecodable_list hRec) (polyDecodable_prod polyDecodable_nat hLN)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

-- Like the public `Cslib.Complexity.DepthFirst.Typed.frames_length_le`, whose module would add
-- about 626 modules to the imports.
private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (R : List α) (B : ℕ)
    (h : ∀ r ∈ R, (bitEncode r).length ≤ B) : (bitEncode R).length ≤ R.length * (2 * B + 1) := by
  induction R with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons r R ih =>
    have hr := h r (by simp)
    have hR := ih fun q hq => h q (by simp [hq])
    change (delimit (bitEncode r) ++ bitEncode R).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem length_recOf_le {n Y : ℕ} {L : List (List ℕ)} {p : ℕ} (hn : n < Y)
    (hL : L.length < Y) (hp : p < Y) :
    (bitEncode (recOf n L p)).length ≤ 2 * Y + 1 + (2 * Y + 1) + Y * (2 * Y + 1) := by
  have ht : tieIndex L p < Y := lt_of_le_of_lt List.findIdx_le_length hL
  have hrow := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le
    ((List.range n).map (tieIndex L)) Y (by simp; omega)
    (fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
      exact lt_of_le_of_lt List.findIdx_le_length hL)
  change (delimit (bitEncode p) ++ (delimit (bitEncode (tieIndex L p)) ++
    bitEncode ((List.range n).map (tieIndex L)))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have : p.size ≤ p := Nat.size_le.mpr Nat.lt_two_pow_self
  have : (tieIndex L p).size ≤ tieIndex L p := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

private theorem length_getD_le {LsR : List Bool} {Ls : List (List (List ℕ))}
    (h : bitDecode LsR = some Ls) (m : ℕ) : (Ls.getD m []).length ≤ LsR.length := by
  have hs := sum_le_of_decode List.length
    (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) h
  by_cases hm : m < Ls.length
  · rw [List.getD_eq_getElem _ _ hm]
    exact le_trans (List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hm))) hs
  · rw [List.getD_eq_default _ _ (not_lt.mp hm)]
    exact Nat.zero_le _

/-- **The certificate is short.** On an encoding `x` of a well-formed instance, the certificate of
a matching is at most `128 (|x| + 1)³` bits long. -/
private theorem length_certificateOf_le {x : List Bool} {i : MaxCardinalitySMTIInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (M : Finset (Fin i.1 × Fin i.1)) :
    (bitEncode (certificateOf i M)).length ≤ 128 * (x.length + 1) ^ 3 := by
  obtain ⟨n, ML, WL, K⟩ := i
  obtain ⟨hML, hWL, -, -⟩ := hw
  dsimp only at hML hWL M ⊢
  obtain ⟨p₁, r₁, rfl, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨p₂, r₂, rfl, hp₂, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨p₃, r₃, rfl, hp₃, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  have hX : (delimit p₁ ++ (delimit p₂ ++ (delimit p₃ ++ r₃))).length =
      2 * p₁.length + 1 + (2 * p₂.length + 1 + (2 * p₃.length + 1 + r₃.length)) := by
    simp [length_delimit]
  rw [hX]
  have hnp : n ≤ p₂.length :=
    hML ▸ Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hp₂
  generalize hY : 2 * p₁.length + 1 + (2 * p₂.length + 1 + (2 * p₃.length + 1 + r₃.length)) = X
  have hnX : n < X + 1 := by omega
  have hLM : ∀ m, (ML.getD m []).length < X + 1 := fun m => by
    have := length_getD_le hp₂ m; omega
  have hLW : ∀ w, (WL.getD w []).length < X + 1 := fun w => by
    have := length_getD_le hp₃ w; omega
  have hR : ∀ m < n, ∀ (L : List (List ℕ)) (p : ℕ), L.length < X + 1 → p ≤ n →
      (bitEncode (recOf n L p)).length ≤
        2 * (X + 1) + 1 + (2 * (X + 1) + 1) + (X + 1) * (2 * (X + 1) + 1) :=
    fun _ _ L p hL hp => length_recOf_le hnX hL (by omega)
  have hMR := length_encode_list_le ((List.range n).map fun m =>
      recOf n (ML.getD m []) (manPartner M m)) _ (fun r hr => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
    exact hR m (List.mem_range.mp hm) _ _ (hLM m) (manPartner_le M m))
  have hWR := length_encode_list_le ((List.range n).map fun w =>
      recOf n (WL.getD w []) (womanPartner M w)) _ (fun r hr => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
    exact hR w (List.mem_range.mp hw) _ _ (hLW w) (womanPartner_le M w))
  have hU := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le
    (List.range n) (X + 1) (by simp; omega) (fun a ha => by have := List.mem_range.mp ha; omega)
  have hZ := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le
    ((List.range n).filter fun m => decide (manPartner M m < n)) (X + 1)
    (le_trans (List.length_filter_le _ _) (by simp; omega))
    (fun a ha => by have := List.mem_range.mp (List.mem_filter.mp ha).1; omega)
  have hkz : ((List.range n).filter fun m => decide (manPartner M m < n)).length ≤ n :=
    le_trans (List.length_filter_le _ _) (by simp)
  simp only [List.length_map, List.length_range] at hMR hWR
  change (delimit (bitEncode (List.range n)) ++ (delimit (bitEncode ((List.range n).map fun m =>
      recOf n (ML.getD m []) (manPartner M m))) ++ (delimit (bitEncode ((List.range n).map fun w =>
      recOf n (WL.getD w []) (womanPartner M w))) ++ (delimit (bitEncode
      ((List.range n).filter fun m => decide (manPartner M m < n)).length) ++
      bitEncode ((List.range n).filter fun m => decide (manPartner M m < n)))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hks : ((List.range n).filter fun m => decide (manPartner M m < n)).length.size ≤
      ((List.range n).filter fun m => decide (manPartner M m < n)).length :=
    Nat.size_le.mpr Nat.lt_two_pow_self
  have hnX' : n ≤ X := by omega
  have h1 : n * (2 * (2 * (X + 1) + 1 + (2 * (X + 1) + 1) + (X + 1) * (2 * (X + 1) + 1)) + 1) ≤
      (X + 1) * (2 * (2 * (X + 1) + 1 + (2 * (X + 1) + 1) + (X + 1) * (2 * (X + 1) + 1)) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- **MAX CARDINALITY SMTI belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem maxCardinalitySMTI_mem_NP :
    maxCardinalitySMTIDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 128 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaxCardinalitySMTIInstance) x with
  | none =>
    simp [maxCardinalitySMTIDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [maxCardinalitySMTIDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, M, hM, hst, hK⟩
      refine ⟨bitEncode (certificateOf i M), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hw M
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hM hst hK
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MaxCardinalitySMTI
