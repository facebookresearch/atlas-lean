/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MaxCardinalitySMTIDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Tactic.Linarith

/-!
# MAX CARDINALITY SMTI belongs to NP

For a well-formed instance and a stable matching, `certificateOf` builds a tuple `(U, R, S, k, Z)`.
Here `U = [0, ..., n - 1]`, `R` and `S` list the men's and women's records, and `Z` lists the
matched men in increasing order, with `k = |Z|`. A record `(p, t, T)` gives the partner `p` (`n`
when unmatched), the partner's tie index `t` and the tie indices `T` of all `n` possible partners.
An absent person's tie index is the length of the preference list.

`check i c` tests well-formedness, checks the index list and tie indices against the preference
lists, and checks that partners below `n` are mutually acceptable and name each other. It treats
any partner index at least `n` as unmatched. It rules out blocking pairs and checks that `Z` is
strictly increasing, lists only matched men below `n` and satisfies `K ≤ k = |Z|`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance and a
  stable matching with at least `K` pairs. Conversely, for a well-formed instance with a stable
  matching of at least `K` pairs, `certificateOf` constructs an accepted certificate from that
  matching. Its encoding has at most `128 (X + 1)³` bits, where `X` is the length of the canonical
  instance encoding (`length_certificateOf_le`).
* `polyCheck`: the decoded check is raw polynomial-time. The proof expresses strict increase
  using `zip_tail_all` and tests for duplicates by comparison with `List.dedup`.
* `maxCardinalitySMTI_mem_NP`: `mem_NP_of_polyRaw` handles decoding and canonicalization for
  both the instance and the certificate.

The layout of the check and the original bit-string verifier and NP membership proof were
adapted from `conjunctiveBooleanQuery_mem_NP` and its helpers in
`CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`. The original verifier used
`natStep`, `natFinish` and `scan_nat` from `CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`,
copied its unframing lemma and followed its `canon_iff` argument for duplicate detection.
`getD_map_range` is a copy of the private
lemma of the same name of `MathlibExt/Combinatorics/SimpleGraph/EulerianTurningCost.lean`.
The original list encoding bound, now supplied by `PolyRaw.length_encode_list_le`, was analogous
to `Cslib.Complexity.DepthFirst.Typed.frames_length_le`. It had the statement of the private
`list_encode_le` of
`CSLibExt/Complexity/Parameterized/PermutationConsensusBlockMedian/Internal/Certificate.lean`, with
the cons step of the private `rows_encode_length_le` of
`CSLibExt/Complexity/NPComplete/EnsembleComputation/Membership.lean`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxCardinalitySMTI

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop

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

/-! ### Binary comparison and decoding -/

-- One binary number is below another.
def ltR (a b : List Bool) : Bool := decide (decodeNat a < decodeNat b)

-- The `Forall₂` form of `Cslib.Complexity.PolynomialEncoding.mapM_decode_nat`.
theorem map_decodeNat {bs : List (List Bool)} {as : List ℕ}
    (h : List.Forall₂ (fun b a => bitDecode (α := ℕ) b = some a) bs as) :
    bs.map decodeNat = as :=
  Option.some.inj ((Cslib.Complexity.PolynomialEncoding.mapM_decode_nat bs).symm.trans
    (List.mapM_eq_some_iff_forall₂.mpr h))

/-! ### Polynomial time for the decoded check -/

theorem zip_tail_all {α : Type} (f : α → α → Bool) (c : α) : ∀ l : List α, l ≠ [] →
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

attribute [local fun_prop] PolyRaw.le PolyRaw.zip PolyRaw.tail

private theorem polyCheck :
    PolyRaw (fun z : MaxCardinalitySMTIInstance × Certificate => check z.1 z.2) := by
  have hRange (n : ℕ) (U : List ℕ) : rangeOk n U =
      (!decide (U = []) && (U.zip (U.tail ++ [n])).all fun q => decide (q.1 < q.2)) := by
    by_cases h : U = []
    · simp [rangeOk, h]
    rw [zip_tail_all (fun a b => decide (a < b)) n U h]
    simp [rangeOk, h]
  unfold check listOk personOk tieOk stabOk
  simp only [hRange, ← List.dedup_eq_self]
  fun_prop

/-! ### Encoding length of the witness constructed from a matching -/

open Cslib.Complexity.PolyTimeKit (length_bitEncode_sublist size_le_self)

private theorem length_recOf_le {n X : ℕ} {L : List (List ℕ)} {p : ℕ} (hn : n ≤ X)
    (hL : L.length ≤ X) (hp : p ≤ X) : (bitEncode (recOf n L p)).length ≤ 9 * (X + 1) ^ 2 := by
  have ht : tieIndex L p ≤ X := le_trans List.findIdx_le_length hL
  have hrow := bounded_nat_list_encode_length_le ((List.range n).map (tieIndex L)) (X + 1)
    (by simpa using hn.trans (Nat.le_succ X)) (fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
      exact lt_of_le_of_lt List.findIdx_le_length (Nat.lt_succ_of_le hL))
  simp only [recOf, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  nlinarith only [hrow, (size_le_self p).trans hp, (size_le_self _).trans ht]

/-- For a well-formed instance `i` and any set of pairs `M` of its men and women, the witness
`certificateOf i M` has encoded length at most `128 (X + 1)³`, where `X` is the length of the
canonical encoding of `i`. -/
private theorem length_certificateOf_le {i : MaxCardinalitySMTIInstance} (hw : WellFormed i)
    (M : Finset (Fin i.1 × Fin i.1)) :
    (bitEncode (certificateOf i M)).length ≤ 128 * ((bitEncode i).length + 1) ^ 3 := by
  let X := (bitEncode i).length
  have hML : (bitEncode i.2.1).length ≤ X :=
    (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
  have hWL : (bitEncode i.2.2.1).length ≤ X :=
    (PolyRaw.length_encode_fst_le i.2.2).trans
      ((PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i))
  have hn : i.1 ≤ X := hw.1 ▸ (PolyRaw.length_le_encode_list i.2.1).trans hML
  have hRange : (List.range i.1).length ≤ X + 1 := by simpa using hn.trans (Nat.le_succ X)
  have hRecords (Ls : List (List (List ℕ))) (p : ℕ → ℕ) (hL : (bitEncode Ls).length ≤ X)
      (hp : ∀ m, p m ≤ i.1) :
      (bitEncode ((List.range i.1).map fun m => recOf i.1 (Ls.getD m []) (p m))).length ≤
        (X + 1) * (2 * (9 * (X + 1) ^ 2) + 1) := by
    refine (PolyRaw.length_encode_list_le _ _ ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro r hr
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp hr
      have hl := (PolyRaw.length_le_encode_list (Ls.getD m [])).trans
        (PolyRaw.length_encode_getD_le Ls m [])
      simp only [PolyRaw.encode_nil, List.length_nil, Nat.add_zero] at hl
      exact length_recOf_le hn (hl.trans hL) ((hp m).trans hn)
    · simpa only [List.length_map] using hRange
  have hMR := hRecords i.2.1 _ hML (manPartner_le M)
  have hWR := hRecords i.2.2.1 _ hWL (womanPartner_le M)
  have hU := bounded_nat_list_encode_length_le (List.range i.1) (X + 1) hRange
    (fun a ha => Nat.lt_succ_of_le ((List.mem_range.mp ha).le.trans hn))
  let Z := (List.range i.1).filter fun m => decide (manPartner M m < i.1)
  have hsub : Z.Sublist (List.range i.1) := List.filter_sublist
  have hZ := (length_bitEncode_sublist hsub).trans hU
  have hk : Z.length.size ≤ X :=
    (size_le_self Z.length).trans (hsub.length_le.trans (by simpa using hn))
  change _ ≤ 128 * (X + 1) ^ 3
  simp only [certificateOf, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  dsimp only [Z] at hZ hk
  linarith only [hU, hMR, hWR, hZ, hk, Nat.zero_le X, Nat.zero_le (X ^ 2), Nat.zero_le (X ^ 3)]

/-- **MAX CARDINALITY SMTI belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem maxCardinalitySMTI_mem_NP :
    maxCardinalitySMTIDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (α := MaxCardinalitySMTIInstance) (β := Certificate)
    (P := fun i => WellFormed i ∧ MaxCardinalitySMTIFeasible i)
    ?ci ?di ?cc ?dc ?_ polyCheck (fun _ _ h => check_sound h)
    (Polynomial.C 128 * (Polynomial.X + 1) ^ 3) ?_
  case ci | cc =>
    repeat' first | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
  case di | dc =>
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  · intro x
    cases hx : bitDecode (α := MaxCardinalitySMTIInstance) x <;> simp [maxCardinalitySMTIDec, hx]
  · rintro i ⟨hw, M, hM, hst, hK⟩
    refine ⟨certificateOf i M, check_complete hw hM hst hK, ?_⟩
    simpa using length_certificateOf_le hw M

end MetaMathlibExt.Complexity.NPComplete.MaxCardinalitySMTI
