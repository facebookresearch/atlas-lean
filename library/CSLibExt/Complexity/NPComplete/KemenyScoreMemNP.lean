/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KemenyScoreDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# KEMENY SCORE belongs to NP

An instance `(m, votes, k)` has the candidates `0, …, m - 1`, the ballots `votes` and the bound
`k`. An instance without ballots is a yes-instance, which the check accepts with any certificate.
Otherwise a certificate is a tuple `(E, π, ρ, R, D)`: a list `E` of the candidates, a ranking `π`,
the positions `ρ` of the candidates in `π`, and for each ballot the positions of the candidates in
it (in `R`) and a list of pairs of candidates (in `D`). The check `check i c` asks that

* `E` has `m` distinct entries, all below `m`, so that it lists every candidate;
* `π` and every ballot have `m` entries and hold each candidate of `E` at the position that their
  table gives, so that they are rankings and the tables give the indices of the candidates
  (`tableOk_sound`);
* for each ballot, its list holds every pair `(a, b)` of candidates with `a` before `b` in the
  ballot and `b` before `a` in `π`, so that the number of inversions of the ballot against `π` is
  at most the length of the list (`inv_le_of_coverOk`);
* the lists of pairs have total length at most `k`.

Candidates are looked up by index and compared, never enumerated from `m`, and on a well-formed
instance with a ballot, `m` is the length of that ballot.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  ranking of total inversion count at most `k`, and such an instance passes the certificate of
  that ranking (`certificateOf`), whose lists of pairs are the inversion sets. On an encoding `x`
  with a ballot this certificate has at most `64 (|x| + 1)⁴` bits (`length_certificateOf_le`).
* `checkRaw`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyCheckRaw`); `check_of_checkRaw`
  and `checkRaw_of_check` relate it to `check`. The candidates of `E` are compared by their
  numerals with the frame multiplicity check of
  `Cslib.Complexity.PolynomialEncoding.FrameCount`, so the raw check asks for canonical numerals
  there (`canonRaw`, `countCheck_eq`), which canonical encodings have (`canonRaw_bitEncode`). The
  total length of the lists of pairs is the number of frames left once one level of frame bits is
  dropped (`frameLt_unframeBits`).
* `kemenyScore_mem_NP`: KEMENY SCORE belongs to NP.

The generic helpers of the section on helpers adapted from other modules follow private
declarations of `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`,
`CSLibExt.Complexity.NPComplete.KAnonymityMemNP` and
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KemenyScore

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Algorithms.Lean.Online.ListUpdate (inv invSet mem_invSet mem_of_mem_invSet)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding.StreamScan
  (scan polyScan unframeBits unframeBits_encode blocks_frame polyBlocks polyPair)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.Karp.SSVerify (lastF encodeNat_decodeNat_iff lastF_encodeNat)

/-! ### Rankings of the candidates -/

/-- A list of length `m` that contains every number below `m` is a ranking of `0, …, m - 1`. -/
private theorem perm_range_of_forall_mem {l : List ℕ} {m : ℕ} (hl : l.length = m)
    (h : ∀ c < m, c ∈ l) : l.Perm (List.range m) :=
  ((List.nodup_range.subperm fun c hc => h c (List.mem_range.mp hc)).perm_of_length_le
    (by rw [hl, List.length_range])).symm

/-- In a list without repeated entries, the entry at position `j` has index `j`. -/
private theorem idxOf_eq_of_getD {l : List ℕ} (hl : l.Nodup) {j c : ℕ} (hj : j < l.length)
    (hc : l.getD j 0 = c) : l.idxOf c = j :=
  (List.getD_eq_getElem l 0 hj ▸ hc) ▸ hl.idxOf_getElem j hj

/-! ### The check on decoded instances -/

/-- The certificate `(E, π, ρ, R, D)`: the list `E` of the candidates, a ranking `π`, the
positions `ρ` of the candidates in `π`, and for each ballot the positions of the candidates in it
(in `R`) and the pairs that it and `π` order differently (in `D`). -/
private abbrev Certificate := List ℕ × List ℕ × List ℕ × List (List ℕ) × List (List (ℕ × ℕ))

/-- The list `l` has `m` entries, and for each candidate `c` of `E` the entry of `l` at position
`ρl.getD c 0` is `c`. -/
private def tableOk (m : ℕ) (E l ρl : List ℕ) : Bool :=
  decide (l.length = m) && E.all fun c =>
    decide (ρl.getD c 0 < l.length) && decide (l.getD (ρl.getD c 0) 0 = c)

/-- Every pair `(a, b)` of candidates of `E` with `a` before `b` in a ballot (positions `ρv`) and
`b` before `a` in the ranking (positions `ρ`) is listed in `D`. -/
private def coverOk (E ρ ρv : List ℕ) (D : List (ℕ × ℕ)) : Bool :=
  E.all fun a => E.all fun b =>
    !(decide (ρv.getD a 0 < ρv.getD b 0) && decide (ρ.getD b 0 < ρ.getD a 0)) ||
      D.any fun p => decide (p.1 = a) && decide (p.2 = b)

/-- The check of a certificate against an instance with at least one ballot. -/
private def checkVotes (i : KemenyScoreInstance) (c : Certificate) : Bool :=
  decide c.1.Nodup && decide (c.1.length = i.1) && c.1.all (fun e => decide (e < i.1)) &&
    tableOk i.1 c.1 c.2.1 c.2.2.1 &&
    (decide (i.2.1.length = c.2.2.2.1.length) &&
      (i.2.1.zip c.2.2.2.1).all fun p => tableOk i.1 c.1 p.1 p.2) &&
    (decide (c.2.2.2.1.length = c.2.2.2.2.length) &&
      (c.2.2.2.1.zip c.2.2.2.2).all fun p => coverOk c.1 c.2.2.1 p.1 p.2) &&
    !decide (i.2.2 < (c.2.2.2.2.map List.length).sum)

/-- The check: the instance has no ballot, or the certificate passes `checkVotes`. -/
private def check (i : KemenyScoreInstance) (c : Certificate) : Bool :=
  decide (i.2.1.length = 0) || checkVotes i c

/-! ### Soundness -/

/-- A passing table makes `l` a ranking of the candidates and gives the index in `l` of each
candidate. -/
private theorem tableOk_sound {m : ℕ} {E l ρl : List ℕ} (hE : ∀ c < m, c ∈ E)
    (h : tableOk m E l ρl = true) :
    l.Perm (List.range m) ∧ ∀ c < m, l.idxOf c = ρl.getD c 0 := by
  simp only [tableOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hl, hc⟩ := h
  have hp : l.Perm (List.range m) := by
    refine perm_range_of_forall_mem hl fun c hcm => ?_
    obtain ⟨hlt, heq⟩ := hc c (hE c hcm)
    rw [← heq, List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  refine ⟨hp, fun c hcm => ?_⟩
  obtain ⟨hlt, heq⟩ := hc c (hE c hcm)
  exact idxOf_eq_of_getD (hp.nodup_iff.mpr List.nodup_range) hlt heq

/-- A passing cover lists every pair that a ballot and the ranking order differently, so their
number of inversions is at most the length of the list. -/
private theorem inv_le_of_coverOk {m : ℕ} {E ρ ρv : List ℕ} {D : List (ℕ × ℕ)} {v π : List ℕ}
    (hE : ∀ c < m, c ∈ E) (hv : v.Perm (List.range m))
    (hρv : ∀ c < m, v.idxOf c = ρv.getD c 0) (hρ : ∀ c < m, π.idxOf c = ρ.getD c 0)
    (h : coverOk E ρ ρv D = true) : inv v π ≤ D.length := by
  have hsub : invSet v π ⊆ D.toFinset := by
    intro ab hab
    obtain ⟨ha, hb, h₁, h₂⟩ := mem_of_mem_invSet hab
    have ham : ab.1 < m := List.mem_range.mp (hv.subset ha)
    have hbm : ab.2 < m := List.mem_range.mp (hv.subset hb)
    simp only [coverOk, List.all_eq_true] at h
    have hab' := h ab.1 (hE _ ham) ab.2 (hE _ hbm)
    rw [← hρv _ ham, ← hρv _ hbm, ← hρ _ ham, ← hρ _ hbm] at hab'
    simp only [h₁, h₂, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
      List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab'
    obtain ⟨p, hp, hp₁, hp₂⟩ := hab'
    rw [List.mem_toFinset, ← Prod.ext hp₁ hp₂]
    exact hp
  exact (Finset.card_le_card hsub).trans (List.toFinset_card_le D)

/-- Summed over the ballots, the inversions are at most the total length of the passing covers. -/
private theorem sum_inv_le {m : ℕ} {E ρ π : List ℕ} (hE : ∀ c < m, c ∈ E)
    (hρ : ∀ c < m, π.idxOf c = ρ.getD c 0) {votes R : List (List ℕ)}
    (h₁ : List.Forall₂ (fun v ρv => tableOk m E v ρv = true) votes R) :
    ∀ {D : List (List (ℕ × ℕ))}, List.Forall₂ (fun ρv d => coverOk E ρ ρv d = true) R D →
      (votes.map fun v => inv v π).sum ≤ (D.map List.length).sum := by
  induction h₁ with
  | nil =>
    intro D h₂
    cases h₂
    simp
  | cons ht _ ih =>
    intro D h₂
    cases h₂ with
    | cons hc h₂ =>
      obtain ⟨hv, hρv⟩ := tableOk_sound hE ht
      have h₃ := inv_le_of_coverOk hE hv hρv hρ hc
      have h₄ := ih h₂
      simp only [List.map_cons, List.sum_cons]
      omega

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : KemenyScoreInstance} {c : Certificate} (h : check i c = true) :
    WellFormed i ∧ KemenyScoreFeasible i := by
  obtain ⟨m, votes, k⟩ := i
  obtain ⟨E, π, ρ, R, D⟩ := c
  simp only [check, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · rw [List.length_eq_zero_iff] at h
    subst h
    exact ⟨fun v hv => by simp at hv, List.range m, List.Perm.refl _, by simp⟩
  · simp only [checkVotes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h
    obtain ⟨⟨⟨⟨⟨⟨hnd, hlen⟩, hlt⟩, hπ⟩, hRl, hR⟩, hDl, hD⟩, hk⟩ := h
    have hE : ∀ c < m, c ∈ E := by
      have hs : E.Subperm (List.range m) :=
        hnd.subperm fun e he => List.mem_range.mpr (hlt e he)
      have hp := hs.perm_of_length_le (by simp [hlen])
      exact fun c hc => hp.mem_iff.mpr (List.mem_range.mpr hc)
    obtain ⟨hπp, hρ⟩ := tableOk_sound hE hπ
    have f₁ : List.Forall₂ (fun v ρv => tableOk m E v ρv = true) votes R :=
      List.forall₂_iff_zip.mpr ⟨hRl, fun hp => hR _ hp⟩
    have f₂ : List.Forall₂ (fun ρv d => coverOk E ρ ρv d = true) R D :=
      List.forall₂_iff_zip.mpr ⟨hDl, fun hp => hD _ hp⟩
    refine ⟨fun v hv => ?_, π, hπp, (sum_inv_le hE hρ f₁ f₂).trans hk⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    have hjR : j < R.length := hRl ▸ hj
    have hmem : (votes[j], R[j]) ∈ votes.zip R :=
      List.mem_iff_getElem.mpr ⟨j, by simp [hj, hjR], by simp⟩
    exact (tableOk_sound hE (hR _ hmem)).1

/-! ### Completeness -/

/-- The certificate of a ranking `π` of the candidates: the candidates `0, …, m - 1`, `π`, the
indices of the candidates in `π`, the indices of the candidates in each ballot, and for each
ballot the pairs that it and `π` order differently. -/
private noncomputable def certificateOf (i : KemenyScoreInstance) (π : List ℕ) : Certificate :=
  (List.range i.1, π, (List.range i.1).map fun c => π.idxOf c,
    i.2.1.map (fun v => (List.range i.1).map fun c => v.idxOf c),
    i.2.1.map fun v => (invSet v π).toList)

/-- The table of indices of a ranking of the candidates passes. -/
private theorem tableOk_of_perm {m : ℕ} {l : List ℕ} (hl : l.Perm (List.range m)) :
    tableOk m (List.range m) l ((List.range m).map fun c => l.idxOf c) = true := by
  simp only [tableOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨by simpa using hl.length_eq, fun c hc => ?_⟩
  have hcl : c ∈ l := hl.mem_iff.mpr (List.mem_range.mpr hc)
  have hlt := List.idxOf_lt_length_of_mem hcl
  rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_range,
    List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]
  exact ⟨hlt, rfl⟩

/-- The cover listing the inversions of a ballot against a ranking passes. -/
private theorem coverOk_of_perm {m : ℕ} {v π : List ℕ} (hv : v.Perm (List.range m)) :
    coverOk (List.range m) ((List.range m).map fun c => π.idxOf c)
      ((List.range m).map fun c => v.idxOf c) (invSet v π).toList = true := by
  simp only [coverOk, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  intro a ha b hb
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha,
    List.getElem?_range hb, Option.map_some, Option.getD_some]
  by_cases h₁ : v.idxOf a < v.idxOf b
  · by_cases h₂ : π.idxOf b < π.idxOf a
    · refine Or.inr ⟨(a, b), Finset.mem_toList.mpr ?_, rfl, rfl⟩
      exact mem_invSet (hv.mem_iff.mpr (List.mem_range.mpr ha))
        (hv.mem_iff.mpr (List.mem_range.mpr hb)) h₁ h₂
    · exact Or.inl (Or.inr h₂)
  · exact Or.inl (Or.inl h₁)

/-- **Completeness.** A well-formed instance with a ranking of total inversion count at most `k`
passes the certificate of that ranking. -/
private theorem check_complete {i : KemenyScoreInstance} (hw : WellFormed i) {π : List ℕ}
    (hπ : π.Perm (List.range i.1)) (hk : (i.2.1.map fun v => inv v π).sum ≤ i.2.2) :
    check i (certificateOf i π) = true := by
  obtain ⟨m, votes, k⟩ := i
  simp only [check, checkVotes, certificateOf, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', List.length_map, List.length_range,
    List.mem_range, List.nodup_range]
  refine Or.inr ⟨⟨⟨⟨⟨⟨trivial, trivial⟩, fun e he => he⟩, tableOk_of_perm hπ⟩, trivial, ?_⟩,
    trivial, ?_⟩, ?_⟩
  · intro p hp
    have he : votes.zip (votes.map fun v => (List.range m).map fun c => v.idxOf c) =
        votes.map fun v => (v, (List.range m).map fun c => v.idxOf c) := by
      simpa using List.zip_map' (f := id)
        (g := fun v : List ℕ => (List.range m).map fun c => v.idxOf c) (l := votes)
    rw [he, List.mem_map] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    exact tableOk_of_perm (hw v hv)
  · intro p hp
    rw [List.zip_map', List.mem_map] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    exact coverOk_of_perm (hw v hv)
  · simpa [List.map_map, Function.comp_def, Finset.length_toList, inv] using hk

/-! ### Helpers adapted from other modules

Generic helpers that follow private declarations of other modules. -/

/-- A bit string that decodes to a list is a sequence of frames whose payloads decode to its
entries (adapted from the private `blocks_of_decode` of `FrameLoop.lean`). -/
private theorem blocks_of_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs, undelimitBlocks x = some bs ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, List.mapM_eq_some_iff_forall₂.mp hm⟩

/-- Dropping the frame bits of a sequence of frames concatenates their payloads (adapted from
the private `unframeBits_frames` of `KAnonymityMemNP.lean`). -/
private theorem unframeBits_frames (zs : List (List Bool)) :
    unframeBits (zs.map delimit).flatten = zs.flatten := by
  induction zs with
  | nil => simp [unframeBits]
  | cons z zs ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold unframeBits at ih ⊢
    rw [blocks_frame, ih]
    simp

/-- The verifier of a raw check `R`: the instance and the certificate decode, and `R` accepts
them (adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`). -/
private def verify (R : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := KemenyScoreInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && R q.1 q.2

/-- The verifier is polynomial-time when its raw check is (adapted from the private `polyVerify`
of `ConjunctiveBooleanQueryMemNP.lean`). -/
private theorem polyVerify {R : List Bool → List Bool → Bool}
    (hR : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => R (X s) (W s)) : IsPolyTime (verify R) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable KemenyScoreInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
        polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
          (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
            (polyDecodable_list (polyDecodable_list
              (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (hR hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### The check on raw bit strings -/

/-- One step of a scan that computes `lastF`: the state records whether the bits read so far end
in `false`. -/
private def lastFStep (_ : Bool) (b : Bool) : Bool × List Bool := (!b, [])

/-- The scan writes `lastF`. -/
private theorem scan_lastFStep :
    ∀ (z : Bool) (p : List Bool), scan lastFStep (fun q => [q]) z p = [lastF z p]
  | _, [] => rfl
  | _, b :: p => scan_lastFStep (!b) p

/-- No payload of `E` ends in `false`: each is the canonical binary numeral of its value. -/
private def canonRaw (E : List Bool) : Bool :=
  allF (fun _ p => !(scan lastFStep (fun q => [q]) false p).headD false) [] E

/-- The table check `tableOk`, read on the numeral `M`, the candidates `E`, a list `l` and its
table `r`. -/
private def tableRaw (M E l r : List Bool) : Bool :=
  frameCountEq M l && allF (fun c e => frameLt (frameAt e (afterFrame c)) (firstFrame c) &&
    decide (decodeNat (frameAt (frameAt e (afterFrame c)) (firstFrame c)) = decodeNat e))
    (delimit l ++ r) E

/-- The condition of `coverOk` for the candidates `a` and `b`, read on
`delimit a ++ delimit ρ ++ delimit r ++ D` and `b`. -/
private def pairRaw (c b : List Bool) : Bool :=
  !(decide (decodeNat (frameAt (firstFrame c) (firstFrame (afterFrame (afterFrame c)))) <
        decodeNat (frameAt b (firstFrame (afterFrame (afterFrame c))))) &&
      decide (decodeNat (frameAt b (firstFrame (afterFrame c))) <
        decodeNat (frameAt (firstFrame c) (firstFrame (afterFrame c))))) ||
    anyF (fun k p => decide (decodeNat (firstFrame p) = decodeNat (firstFrame k)) &&
        decide (decodeNat (afterFrame p) = decodeNat (afterFrame k)))
      (delimit (firstFrame c) ++ b) (afterFrame (afterFrame (afterFrame c)))

/-- The cover check `coverOk`, read on the candidates `E`, the table `ρ` of the ranking, the
table `r` of a ballot and its list `D` of pairs. -/
private def coverRaw (E ρ r D : List Bool) : Bool :=
  allF (fun c a => allF pairRaw (delimit a ++ afterFrame c) (firstFrame c))
    (delimit E ++ (delimit ρ ++ (delimit r ++ D))) E

/-- The check `checkVotes`, read on a raw instance `x` and a raw certificate `w`; the candidates
are distinct when their numerals are, if those are canonical. -/
private def checkVotesRaw (x w : List Bool) : Bool :=
  countCheck false (firstFrame w) [true, true] &&
    frameCountEq (firstFrame x) (firstFrame w) &&
    allF (fun M e => decide (decodeNat e < decodeNat M)) (firstFrame x) (firstFrame w) &&
    tableRaw (firstFrame x) (firstFrame w) (firstFrame (afterFrame w))
      (firstFrame (afterFrame (afterFrame w))) &&
    all2 (fun c v r => tableRaw (firstFrame c) (afterFrame c) v r)
      (delimit (firstFrame x) ++ firstFrame w) (firstFrame (afterFrame x))
      (firstFrame (afterFrame (afterFrame (afterFrame w)))) &&
    all2 (fun c r d => coverRaw (firstFrame c) (afterFrame c) r d)
      (delimit (firstFrame w) ++ firstFrame (afterFrame (afterFrame w)))
      (firstFrame (afterFrame (afterFrame (afterFrame w))))
      (afterFrame (afterFrame (afterFrame (afterFrame w)))) &&
    !frameLt (afterFrame (afterFrame x))
      (unframeBits (afterFrame (afterFrame (afterFrame (afterFrame w)))))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  frameCountEq [] (firstFrame (afterFrame x)) || (canonRaw (firstFrame w) && checkVotesRaw x w)

/-! ### The raw check reads the decoded instance -/

/-- The value read at a binary index of a raw list of numerals: the entry at that index, or `0`
past the end. -/
private theorem decodeNat_frameAt {R : List Bool} {r : List ℕ} (h : bitDecode R = some r)
    (j : List Bool) : decodeNat (frameAt j R) = r.getD (decodeNat j) 0 := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  cases hb : undelimitBlocks R with
  | none => simp [hb] at h
  | some bs =>
    simp only [hb, Option.map_some, Option.some.injEq] at h
    subst h
    simp only [frameAt, hb, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases bs[decodeNat j]? <;> rfl

/-- On canonical numerals, the multiplicity check accepts exactly when their values are
distinct. -/
private theorem countCheck_eq {Er : List Bool} {E : List ℕ} (h : bitDecode Er = some E)
    (hc : canonRaw Er = true) : countCheck false Er [true, true] = decide E.Nodup := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
  have hcan : ∀ p ∈ bs, lastF false p = false := by
    simpa [canonRaw, allF, hbs, scan_lastFStep] using hc
  have hnd : (bs.map decodeNat).Nodup ↔ bs.Nodup :=
    ⟨List.Nodup.of_map _, List.Nodup.map_on fun p hp q hq hpq => by
      rw [← (encodeNat_decodeNat_iff p).mpr (hcan p hp), hpq,
        (encodeNat_decodeNat_iff q).mpr (hcan q hq)]⟩
  simp only [countCheck, hbs]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, hnd, List.nodup_iff_count_eq_one, List.all_eq_true]
  refine forall₂_congr fun s hs => ?_
  have := List.count_pos_iff.mpr hs
  simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le]
  omega

/-- The canonical encoding of a list of numbers passes `canonRaw`. -/
private theorem canonRaw_bitEncode (E : List ℕ) : canonRaw (bitEncode E) = true := by
  change canonRaw ((E.map bitEncode).map delimit).flatten = true
  rw [canonRaw, allF, undelimitBlocks_flatten_delimit]
  simp [scan_lastFStep, BinaryNatEncoding.bitEncode_nat, lastF_encodeNat]

/-- On decoded lists, the raw table check is `tableOk`. -/
private theorem tableRaw_eq (M : List Bool) {Er l r : List Bool} {E lv rv : List ℕ}
    (hE : bitDecode Er = some E) (hl : bitDecode l = some lv) (hr : bitDecode r = some rv) :
    tableRaw M Er l r = tableOk (decodeNat M) E lv rv := by
  rw [tableRaw, tableOk, frameCountEq_decode hl, allF_decode hE]
  intro e c he
  rw [firstFrame_delimit, afterFrame_delimit, frameLt_decode hl, decodeNat_frameAt hl,
    decodeNat_frameAt hr, Option.some.inj he]

/-- On decoded lists, the raw cover check is `coverOk`. -/
private theorem coverRaw_eq {Er ρr r Dr : List Bool} {E ρ ρv : List ℕ} {D : List (ℕ × ℕ)}
    (hE : bitDecode Er = some E) (hρ : bitDecode ρr = some ρ) (hr : bitDecode r = some ρv)
    (hD : bitDecode Dr = some D) : coverRaw Er ρr r Dr = coverOk E ρ ρv D := by
  rw [coverRaw, coverOk, allF_decode hE]
  intro a a' ha
  simp only [firstFrame_delimit, afterFrame_delimit]
  rw [allF_decode hE]
  intro b b' hb
  simp only [pairRaw, firstFrame_delimit, afterFrame_delimit]
  rw [decodeNat_frameAt hr, decodeNat_frameAt hr, decodeNat_frameAt hρ, decodeNat_frameAt hρ,
    Option.some.inj ha, Option.some.inj hb, anyF_decode hD]
  intro p q hp
  obtain ⟨q₁, q₂⟩ := q
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
  simp only [firstFrame_delimit, afterFrame_delimit]
  rw [Option.some.inj hp₁, Option.some.inj hp₂, Option.some.inj ha, Option.some.inj hb]

/-- The number of frames left after dropping the frame bits of a raw list of lists is the total
length of the lists. -/
private theorem frameLt_unframeBits (K : List Bool) {Dr : List Bool} {D : List (List (ℕ × ℕ))}
    (h : bitDecode Dr = some D) :
    frameLt K (unframeBits Dr) = decide (decodeNat K < (D.map List.length).sum) := by
  obtain ⟨bs, hbs, hf⟩ := blocks_of_decode h
  have key : ∀ {bs : List (List Bool)} {D : List (List (ℕ × ℕ))},
      List.Forall₂ (fun b d => bitDecode b = some d) bs D →
      ∃ L : List (List Bool), bs.flatten = (L.map delimit).flatten ∧
        L.length = (D.map List.length).sum := by
    intro bs D hf
    induction hf with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons hb _ ih =>
      obtain ⟨L, hL, hlen⟩ := ih
      obtain ⟨cs, hcs, hf'⟩ := blocks_of_decode hb
      refine ⟨cs ++ L, ?_, ?_⟩
      · rw [List.flatten_cons, hL, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hcs]
        simp
      · simp [hf'.length_eq, hlen]
  obtain ⟨L, hL, hlen⟩ := key hf
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs, unframeBits_frames, hL]
  simp [frameLt, undelimitBlocks_flatten_delimit, hlen]

/-- On a decoded instance and certificate whose candidates have canonical numerals, the raw
check `checkVotesRaw` is `checkVotes`. -/
private theorem checkVotesRaw_eq {x w : List Bool} {i : KemenyScoreInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c)
    (hc : canonRaw (firstFrame w) = true) : checkVotesRaw x w = checkVotes i c := by
  obtain ⟨m, votes, k⟩ := i
  obtain ⟨E, π, ρ, R, D⟩ := c
  obtain ⟨hM, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hV, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hE, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hπ, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hρ, hw₃⟩ := decode_pair_fields hw₂
  obtain ⟨hR, hD⟩ := decode_pair_fields hw₃
  have em : decodeNat (firstFrame x) = m := Option.some.inj hM
  have ek : decodeNat (afterFrame (afterFrame x)) = k := Option.some.inj hK
  have h₁ : allF (fun M e => decide (decodeNat e < decodeNat M)) (firstFrame x) (firstFrame w) =
      E.all fun e => decide (e < m) := by
    rw [allF_decode hE]
    intro e c he
    rw [Option.some.inj he, em]
  have h₂ : all2 (fun c v r => tableRaw (firstFrame c) (afterFrame c) v r)
      (delimit (firstFrame x) ++ firstFrame w) (firstFrame (afterFrame x))
      (firstFrame (afterFrame (afterFrame (afterFrame w)))) =
      (decide (votes.length = R.length) && (votes.zip R).all fun p => tableOk m E p.1 p.2) := by
    rw [all2_decode hV hR]
    intro v r lv rv hv hr
    rw [firstFrame_delimit, afterFrame_delimit, tableRaw_eq _ hE hv hr, em]
  have h₃ : all2 (fun c r d => coverRaw (firstFrame c) (afterFrame c) r d)
      (delimit (firstFrame w) ++ firstFrame (afterFrame (afterFrame w)))
      (firstFrame (afterFrame (afterFrame (afterFrame w))))
      (afterFrame (afterFrame (afterFrame (afterFrame w)))) =
      (decide (R.length = D.length) && (R.zip D).all fun p => coverOk E ρ p.1 p.2) := by
    rw [all2_decode hR hD]
    intro r d rv dv hr hd
    rw [firstFrame_delimit, afterFrame_delimit, coverRaw_eq hE hρ hr hd]
  rw [checkVotesRaw, checkVotes, countCheck_eq hE hc, frameCountEq_decode hE, em, h₁,
    tableRaw_eq _ hE hπ hρ, em, h₂, h₃, frameLt_unframeBits _ hD, ek]

/-- **The raw check is sound.** On a decoded instance and certificate, a passing raw check makes
the check pass. -/
private theorem check_of_checkRaw {x w : List Bool} {i : KemenyScoreInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) (h : checkRaw x w = true) :
    check i c = true := by
  obtain ⟨hV, -⟩ := decode_pair_fields (decode_pair_fields hx).2
  simp only [checkRaw, Bool.or_eq_true, Bool.and_eq_true, frameCountEq_decode hV] at h
  rcases h with h | ⟨hc, h⟩
  · simp only [check, Bool.or_eq_true]
    exact Or.inl h
  · rw [checkVotesRaw_eq hx hw hc] at h
    simp [check, h]

/-- **The raw check is complete.** A certificate that passes the check passes the raw check in
its canonical encoding. -/
private theorem checkRaw_of_check {x : List Bool} {i : KemenyScoreInstance} {c : Certificate}
    (hx : bitDecode x = some i) (h : check i c = true) : checkRaw x (bitEncode c) = true := by
  obtain ⟨hV, -⟩ := decode_pair_fields (decode_pair_fields hx).2
  have hc : canonRaw (firstFrame (bitEncode c)) = true := by
    change canonRaw (firstFrame (delimit (bitEncode c.1) ++ bitEncode c.2)) = true
    rw [firstFrame_delimit]
    exact canonRaw_bitEncode c.1
  simp only [check, Bool.or_eq_true] at h
  simp only [checkRaw, Bool.or_eq_true, Bool.and_eq_true, frameCountEq_decode hV, hc,
    checkVotesRaw_eq hx (bitDecode_bitEncode c) hc, true_and]
  exact h

/-! ### The verifier is polynomial-time -/

/-- The canonical-numeral test is polynomial-time. -/
private theorem polyCanonRaw {E : List Bool → List Bool} (hE : IsPolyTime E) :
    IsPolyTime fun s => canonRaw (E s) :=
  polyAllF (P := fun _ p => !(scan lastFStep (fun q => [q]) false p).headD false)
    (polyNotB (polyHead (polyAfterFrame.comp (polyScan lastFStep (fun q => [q]) false))))
    (polyConst []) hE

/-- The raw table check is polynomial-time. -/
private theorem polyTableRaw {M E l r : List Bool → List Bool} (hM : IsPolyTime M)
    (hE : IsPolyTime E) (hl : IsPolyTime l) (hr : IsPolyTime r) :
    IsPolyTime fun s => tableRaw (M s) (E s) (l s) (r s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hJ : IsPolyTime fun s => frameAt (afterFrame s) (afterFrame (firstFrame s)) :=
    polyFrameAt hA (hF.comp hA)
  have hQ := combine Bool.and (polyFrameLt hJ (hF.comp hF))
    (polyNatEq (polyFrameAt hJ (hF.comp hF)) hA)
  exact combine Bool.and (polyFrameCountEq hM hl) (polyAllF hQ (polyPack hl hr) hE)

/-- The raw condition for a pair of candidates is polynomial-time. -/
private theorem polyPairRaw : IsPolyTime fun s => pairRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := hF.comp hF
  have hρ := (hF.comp hA).comp hF
  have hr := ((hF.comp hA).comp hA).comp hF
  have hD := ((hF.comp hA).comp hA).comp hA
  have hEq := combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
    (polyNatEq (hA.comp hA) (hF.comp hA))
  exact combine Bool.or (polyNotB (combine Bool.and
      (polyNatLt (polyFrameAt ha hr) (polyFrameAt hA hr))
      (polyNatLt (polyFrameAt hA hρ) (polyFrameAt ha hρ))))
    (polyAnyF hEq (polyPack ha hA) hD)

/-- The raw cover check is polynomial-time. -/
private theorem polyCoverRaw {E ρ r D : List Bool → List Bool} (hE : IsPolyTime E)
    (hρ : IsPolyTime ρ) (hr : IsPolyTime r) (hD : IsPolyTime D) :
    IsPolyTime fun s => coverRaw (E s) (ρ s) (r s) (D s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hQ : IsPolyTime fun s => allF pairRaw (delimit (afterFrame s) ++ afterFrame (firstFrame s))
      (firstFrame (firstFrame s)) :=
    polyAllF polyPairRaw (polyPack hA (hF.comp hA)) (hF.comp hF)
  exact polyAllF hQ (polyPack hE (polyPack hρ (polyPack hr hD))) hE

/-- The raw check is polynomial-time. -/
private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hM := hX.comp hF
  have hV := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hE := hW.comp hF
  have hπ := (hW.comp hA).comp hF
  have hρ := ((hW.comp hA).comp hA).comp hF
  have hR := (((hW.comp hA).comp hA).comp hA).comp hF
  have hD := (((hW.comp hA).comp hA).comp hA).comp hA
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hcount := (polyPair hE (polyConst [true, true])).comp (isPolyTime_countCheck false)
  have hlt := polyAllF (P := fun M e => decide (decodeNat e < decodeNat M)) (polyNatLt hA hF) hM hE
  have hvotes := polyAll2 (P := fun c v r => tableRaw (firstFrame c) (afterFrame c) v r)
    (polyTableRaw (hF.comp hF) (hF.comp hA) (hA.comp hF) (hA.comp hA)) (polyPack hM hE) hV hR
  have hcover := polyAll2 (P := fun c r d => coverRaw (firstFrame c) (afterFrame c) r d)
    (polyCoverRaw (hF.comp hF) (hF.comp hA) (hA.comp hF) (hA.comp hA)) (polyPack hE hρ) hR hD
  have hvr : IsPolyTime fun s => checkVotesRaw (X s) (W s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and hcount (polyFrameCountEq hM hE)) hlt) (polyTableRaw hM hE hπ hρ))
      hvotes) hcover) (polyNotB (polyFrameLt hK (hD.comp hu)))
  exact combine Bool.or (polyFrameCountEq (polyConst []) hV)
    (combine Bool.and (polyCanonRaw hE) hvr)

/-! ### The certificate is short -/

/-- A list whose entries have encodings of at most `B` bits has an encoding of at most
`|l| (2B + 1)` bits. -/
private theorem length_bitEncode_list_le {α : Type} [BitstringEncoding α] (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ B) :
    (bitEncode l).length ≤ l.length * (2 * B + 1) := by
  have he : (bitEncode l).length = (l.map fun a => 2 * (bitEncode a).length + 1).sum := by
    change (((l.map bitEncode).map delimit).flatten).length = _
    simp [List.length_flatten, List.map_map, Function.comp_def]
  rw [he]
  have hs := List.sum_le_length_nsmul (l.map fun a => 2 * (bitEncode a).length + 1)
    (2 * B + 1) (by
      simp only [List.mem_map]
      rintro _ ⟨a, ha, rfl⟩
      have := h a ha
      omega)
  simpa using hs

/-- **The certificate is short.** For a well-formed instance with at least one ballot, encoded as
`x`, the certificate of a ranking has at most `64 (|x| + 1)⁴` bits. -/
private theorem length_certificateOf_le {x : List Bool} {i : KemenyScoreInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hne : i.2.1 ≠ []) {π : List ℕ}
    (hπ : π.Perm (List.range i.1)) :
    (bitEncode (certificateOf i π)).length ≤ 64 * (x.length + 1) ^ 4 := by
  obtain ⟨m, votes, k⟩ := i
  obtain ⟨Mp, r₁, rfl, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Vp, Kp, rfl, hVp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  dsimp only at hw hne hπ
  have hlen : ∀ v ∈ votes, v.length = m := fun v hv => by simpa using (hw v hv).length_eq
  have hnm : votes.length * m ≤ Vp.length := by
    have hs := sum_le_of_decode List.length
      (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hVp
    rw [List.map_congr_left hlen] at hs
    simpa [mul_comm] using hs
  have hn : votes.length ≤ Vp.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hVp
  have hm : m ≤ Vp.length := by
    have := List.length_pos_iff.mpr hne
    nlinarith
  set A := (delimit Mp ++ (delimit Vp ++ Kp)).length + 1 with hA
  have hVA : Vp.length + 1 ≤ A := by simp [hA]; omega
  have hmA : m ≤ A := by omega
  have hnA : votes.length ≤ A := by omega
  have hsize : ∀ a < m, a.size ≤ m := fun a ha =>
    Nat.size_le.mpr (ha.trans Nat.lt_two_pow_self)
  have hEb : (bitEncode (List.range m)).length ≤ m * (2 * m + 1) :=
    Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le _ m (by simp)
      (by simp)
  have hπb : (bitEncode π).length ≤ m * (2 * m + 1) :=
    Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le _ m
      (by simp [hπ.length_eq]) fun a ha => List.mem_range.mp (hπ.subset ha)
  have hidx : ∀ {l : List ℕ}, l.Perm (List.range m) →
      (bitEncode ((List.range m).map fun c => l.idxOf c)).length ≤ m * (2 * m + 1) := by
    intro l hl
    refine Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le _ m
      (by simp) fun a ha => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    have := List.idxOf_lt_length_of_mem (hl.mem_iff.mpr hc)
    rwa [hl.length_eq, List.length_range] at this
  have hRb : (bitEncode (votes.map fun v => (List.range m).map fun c => v.idxOf c)).length ≤
      votes.length * (2 * (m * (2 * m + 1)) + 1) := by
    have := length_bitEncode_list_le (votes.map fun v => (List.range m).map fun c => v.idxOf c)
      (m * (2 * m + 1)) (by
        simp only [List.mem_map]
        rintro _ ⟨v, hv, rfl⟩
        exact hidx (hw v hv))
    simpa using this
  have hDb : (bitEncode (votes.map fun v => (invSet v π).toList)).length ≤
      votes.length * (2 * (m * m * (2 * (3 * m + 1) + 1)) + 1) := by
    have := length_bitEncode_list_le (votes.map fun v => (invSet v π).toList)
      (m * m * (2 * (3 * m + 1) + 1)) (by
        simp only [List.mem_map]
        rintro _ ⟨v, hv, rfl⟩
        have hl := length_bitEncode_list_le (invSet v π).toList (3 * m + 1) (by
          intro p hp
          obtain ⟨hp₁, hp₂, -, -⟩ := mem_of_mem_invSet (Finset.mem_toList.mp hp)
          have h₁ := List.mem_range.mp ((hw v hv).subset hp₁)
          have h₂ := List.mem_range.mp ((hw v hv).subset hp₂)
          rw [BinaryNatEncoding.bitEncode_pair_nat_length]
          have := hsize _ h₁
          have := hsize _ h₂
          omega)
        have hinv : (invSet v π).toList.length ≤ m * m := by
          rw [Finset.length_toList]
          have := Cslib.Algorithms.Lean.Online.ListUpdate.inv_le_sq v π
          rwa [hlen v hv] at this
        exact hl.trans (Nat.mul_le_mul_right _ hinv))
    simpa using this
  have htot : (bitEncode (certificateOf (m, votes, k) π)).length =
      2 * (bitEncode (List.range m)).length + 1 + (2 * (bitEncode π).length + 1 +
        (2 * (bitEncode ((List.range m).map fun c => π.idxOf c)).length + 1 +
        (2 * (bitEncode (votes.map fun v => (List.range m).map fun c => v.idxOf c)).length + 1 +
        (bitEncode (votes.map fun v => (invSet v π).toList)).length))) := by
    change (delimit _ ++ (delimit _ ++ (delimit _ ++ (delimit _ ++ _)))).length = _
    simp only [List.length_append, length_delimit, certificateOf]
  rw [htot]
  have hρb := hidx hπ
  have hpoly : 2 * (m * (2 * m + 1)) + 1 + (2 * (m * (2 * m + 1)) + 1 +
      (2 * (m * (2 * m + 1)) + 1 + (2 * (votes.length * (2 * (m * (2 * m + 1)) + 1)) + 1 +
      votes.length * (2 * (m * m * (2 * (3 * m + 1) + 1)) + 1)))) ≤
      2 * (A * (2 * A + 1)) + 1 + (2 * (A * (2 * A + 1)) + 1 +
      (2 * (A * (2 * A + 1)) + 1 + (2 * (A * (2 * (A * (2 * A + 1)) + 1)) + 1 +
      A * (2 * (A * A * (2 * (3 * A + 1) + 1)) + 1)))) := by
    gcongr
  have hA1 : 1 ≤ A := by omega
  have hfin : 2 * (A * (2 * A + 1)) + 1 + (2 * (A * (2 * A + 1)) + 1 +
      (2 * (A * (2 * A + 1)) + 1 + (2 * (A * (2 * (A * (2 * A + 1)) + 1)) + 1 +
      A * (2 * (A * A * (2 * (3 * A + 1) + 1)) + 1)))) ≤ 64 * A ^ 4 := by
    have h₂ : A ≤ A ^ 2 := by nlinarith
    have h₃ : A ^ 2 ≤ A ^ 3 := by nlinarith
    have h₄ : A ^ 3 ≤ A ^ 4 := by nlinarith
    nlinarith
  omega

/-- **KEMENY SCORE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem kemenyScore_mem_NP :
    kemenyScoreDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 4, verify checkRaw, polyVerify polyCheckRaw,
    fun x => ?_⟩
  cases hx : bitDecode (α := KemenyScoreInstance) x with
  | none => simp [kemenyScoreDec, hx, verify]
  | some i =>
    simp only [kemenyScoreDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, π, hπ, hk⟩
      by_cases hne : i.2.1 = []
      · refine ⟨bitEncode (([], [], [], [], []) : Certificate), ?_, ?_⟩
        · have h4 : (bitEncode (([], [], [], [], []) : Certificate)).length = 4 := rfl
          simp only [h4, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
          have := Nat.one_le_pow 4 (x.length + 1) (Nat.succ_pos _)
          omega
        · have hc : check i (([], [], [], [], []) : Certificate) = true := by
            simp [check, hne]
          simp [verify, hx, checkRaw_of_check hx hc]
      · refine ⟨bitEncode (certificateOf i π), ?_, ?_⟩
        · simpa using length_certificateOf_le hx hw hne hπ
        · simp [verify, hx, checkRaw_of_check hx (check_complete hw hπ hk)]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at hv
        exact check_sound (check_of_checkRaw hx hw hv)

end MetaMathlibExt.Complexity.NPComplete.KemenyScore
