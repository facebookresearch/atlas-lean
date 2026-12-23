/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KMedianDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.SSVerifierSum
import Mathlib.Tactic.Linarith

/-!
# k-MEDIAN (GENERALIZED, NONMETRIC) belongs to NP

A certificate for an instance `(d, K, B)` with rows `d₀, …, d_{n-1}` is a triple `(F, P, s)` of
a list `F` of locations, a list `P` of pairs `(a_c, D_c)` of natural numbers, and a natural number
`s`. The check `check i T` asks that

* all rows of `d` have the same length;
* `F` has at most `K` entries;
* `P` has one pair per row, and for each client `c` the location `a_c` is an entry of `F`, it is
  less than the length of `d_c`, and the entry of `d_c` at `a_c` is `D_c`;
* `D₀ + ⋯ + D_{n-1} + s = B`.

The proof has these parts.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed, feasible instance,
  with the locations `a_c` open and client `c` assigned to `a_c`; a well-formed, feasible instance
  passes the certificate of a feasible choice of open locations and assignment, which has at most
  `16 (|x| + 1)²` bits on a bit string `x` that decodes as the instance
  (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` and the scans mapped over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameMap`; the sum is decided by the SUBSET-SUM
  verifier `Cslib.Complexity.Karp.SSVerify.ssCheck` on the costs, the slack and the budget, with
  every number chosen (`polyVerify`). `checkRaw_eq` relates it to `check`.
* `kMedian_mem_NP`: k-MEDIAN (generalized, nonmetric) belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KMedian

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- Certificates: a list of natural numbers, a list of pairs of natural numbers and a natural
number. -/
private abbrev Certificate := List ℕ × List (ℕ × ℕ) × ℕ

/-- The test on one client with row `row` and pair `p`, given a list `F`: `p.1` is an entry of
`F` and is less than the length of `row`, and the entry of `row` at `p.1` is `p.2`. -/
private def clientOk (F row : List ℕ) (p : ℕ × ℕ) : Bool :=
  F.any (fun f => decide (f = p.1)) && decide (p.1 < row.length) &&
    decide (row.getD p.1 0 = p.2)

/-- The check of a certificate `(F, P, s)` against an instance `(d, K, B)`: all rows of `d` have
the same length, `F` has at most `K` entries, `P` has as many entries as `d` and each row of `d`
passes `clientOk F` with the pair of `P` at its position, and the second components of the pairs
of `P` plus `s` sum to `B`. -/
private def check (i : KMedianInstance) (T : Certificate) : Bool :=
  i.1.all (fun r => i.1.all fun r' => decide (r.length = r'.length)) &&
    decide (T.1.length ≤ i.2.1) &&
    (decide (i.1.length = T.2.1.length) && (i.1.zip T.2.1).all fun q => clientOk T.1 q.1 q.2) &&
    decide ((T.2.1.map Prod.snd).sum + T.2.2 = i.2.2)

/-- **Soundness.** A passing certificate gives a well-formed, feasible instance. -/
private theorem check_sound {i : KMedianInstance} {T : Certificate} (h : check i T = true) :
    WellFormed i ∧ KMedianFeasible i := by
  obtain ⟨d, K, B⟩ := i
  obtain ⟨F, P, s⟩ := T
  unfold WellFormed KMedianFeasible
  dsimp only
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hwf, hK⟩, hlen, hcl⟩, hsum⟩ := h
  have hc (c : ℕ) (hc : c < d.length) :
      P[c].1 ∈ F ∧ P[c].1 < d[c].length ∧ d[c].getD P[c].1 0 = P[c].2 := by
    have hz : c < (d.zip P).length := by simp [hc, ← hlen]
    have := hcl _ (List.getElem_mem hz)
    simp only [List.getElem_zip, clientOk, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true] at this
    obtain ⟨⟨⟨f, hf, hfe⟩, hlt⟩, hget⟩ := this
    exact ⟨hfe ▸ hf, hlt, hget⟩
  refine ⟨fun r hr r' hr' => hwf r hr r' hr', (P.map Prod.fst).dedup, List.nodup_dedup _, ?_,
    ?_, P.map Prod.fst, by simp [hlen], ?_, ?_⟩
  · refine le_trans (List.subperm_of_subset (List.nodup_dedup _) fun a ha => ?_).length_le hK
    obtain ⟨c, hcP, rfl⟩ := List.mem_iff_getElem.mp (List.mem_dedup.mp ha)
    rw [List.length_map] at hcP
    rw [List.getElem_map]
    exact (hc c (by rw [hlen]; exact hcP)).1
  · intro f hf
    obtain ⟨c, hcP, rfl⟩ := List.mem_iff_getElem.mp (List.mem_dedup.mp hf)
    rw [List.length_map] at hcP
    have hcd : c < d.length := by rw [hlen]; exact hcP
    have h0 : 0 < d.length := by omega
    rw [List.getD_eq_getElem _ _ h0, List.getElem_map,
      hwf d[0] (List.getElem_mem h0) d[c] (List.getElem_mem hcd)]
    exact (hc c hcd).2.1
  · intro c hcd
    rw [List.getD_eq_getElem _ _ (by simpa [hlen] using hcd)]
    exact List.mem_dedup.mpr (List.getElem_mem _)
  · have hterm : ∀ c ∈ Finset.range d.length,
        (d.getD c []).getD ((P.map Prod.fst).getD c 0) 0 = (P.map Prod.snd).getD c 0 := by
      intro c hcd
      rw [Finset.mem_range] at hcd
      have hcP : c < P.length := by rw [← hlen]; exact hcd
      rw [List.getD_eq_getElem d [] hcd,
        List.getD_eq_getElem (P.map Prod.fst) 0 (by simpa using hcP),
        List.getD_eq_getElem (P.map Prod.snd) 0 (by simpa using hcP), List.getElem_map,
        List.getElem_map]
      exact (hc c hcd).2.2
    have hP : ∑ c ∈ Finset.range (P.map Prod.snd).length, (P.map Prod.snd).getD c 0 =
        (P.map Prod.snd).sum := by
      simp only [List.getD_eq_getElem?_getD, Finset.sum_range, Fin.is_lt, getElem?_pos,
        Option.getD_some, Fin.sum_univ_getElem]
    rw [Finset.sum_congr rfl hterm, hlen, ← List.length_map (f := Prod.snd), hP]
    omega

/-- The certificate of lists `F` and `a` for an instance `(d, K, B)` with rows `d₀, …, d_{n-1}`:
the list `F`, the pairs `(a(c), d_c(a(c)))` for `c < n`, and `B - ∑_{c < n} d_c(a(c))` (truncated
subtraction), where `a(c)` is the entry of `a` at `c` and `d_c(j)` the entry of `d_c` at `j`, each
read as `0` past the end of its list. -/
private def certificateOf (i : KMedianInstance) (F a : List ℕ) : Certificate :=
  (F, List.ofFn (fun c : Fin i.1.length => (a.getD c 0, (i.1.getD c []).getD (a.getD c 0) 0)),
    i.2.2 - (Finset.range i.1.length).sum fun c => (i.1.getD c []).getD (a.getD c 0) 0)

/-- **Completeness.** A well-formed instance with a list `F` of at most `K` locations, all below
the length of the first row (read as `0` when there are no rows), and an assignment `a` of every
client to a location of `F` whose total cost is at most `B` passes the certificate of `F` and
`a`. -/
private theorem check_complete {i : KMedianInstance} (hw : WellFormed i) {F a : List ℕ}
    (hK : F.length ≤ i.2.1) (hF : ∀ f ∈ F, f < (i.1.getD 0 []).length)
    (ha : ∀ c < i.1.length, a.getD c 0 ∈ F)
    (hB : (Finset.range i.1.length).sum
      (fun c => (i.1.getD c []).getD (a.getD c 0) 0) ≤ i.2.2) :
    check i (certificateOf i F a) = true := by
  obtain ⟨d, K, B⟩ := i
  unfold WellFormed at hw
  dsimp only at hw hK hF ha hB ⊢
  simp only [check, certificateOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.length_ofFn]
  refine ⟨⟨⟨fun r hr r' hr' => hw r hr r' hr', hK⟩, trivial, fun q hq => ?_⟩, ?_⟩
  · obtain ⟨c, hcz, rfl⟩ := List.mem_iff_getElem.mp hq
    have hcd : c < d.length := by simpa using hcz
    simp only [List.getElem_zip, List.getElem_ofFn, clientOk, Bool.and_eq_true,
      decide_eq_true_eq, List.any_eq_true, List.getD_eq_getElem _ _ hcd]
    refine ⟨⟨⟨_, ha c hcd, rfl⟩, ?_⟩, trivial⟩
    have h0 : 0 < d.length := by omega
    have := hF _ (ha c hcd)
    rwa [List.getD_eq_getElem _ _ h0, hw d[0] (List.getElem_mem h0) d[c] (List.getElem_mem hcd)]
      at this
  · rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_apply]
    rw [← Finset.sum_range (fun c => (d.getD c []).getD (a.getD c 0) 0)]
    omega

/-! ### Frames of decoded lists -/

-- The forward direction of the private `bitDecode_list_iff` of `KAnonymityMemNP`, with the same
-- proof; the private `blocks_of_decode` of `FrameLoop` takes the same decoding step.
/-- A raw bit string that decodes as a list is the concatenation of the frames of payloads that
decode as its entries. -/
private theorem frames_of_decode {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) :
    ∃ bs : List (List Bool), x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, blocks_decode_sound hb, List.mapM_eq_some_iff_forall₂.mp hm⟩

/-- Each entry of a decoded list is decoded from a payload `b` with `2 |b| + 1` at most the length
of the raw list. -/
private theorem exists_frame {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) {a : α} (ha : a ∈ as) :
    ∃ b, bitDecode (α := α) b = some a ∧ 2 * b.length + 1 ≤ x.length := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  clear h
  induction hf with
  | nil => simp at ha
  | @cons b a' bs as' hba _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨b, hba, by omega⟩
    · obtain ⟨b', hb', hl⟩ := ih ha'
      exact ⟨b', hb', by omega⟩

-- Copy of the private `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact length_normalizeNat_le p

/-- On a raw row that decodes as `r`, the payload at a binary index `j` has the value of the entry
of `r` at the value of `j`, read as `0` past the end of `r`. -/
private theorem decodeNat_frameAt {row : List Bool} {r : List ℕ}
    (h : bitDecode (α := List ℕ) row = some r) (j : List Bool) :
    decodeNat (frameAt j row) = r.getD (decodeNat j) 0 := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [frameAt, hb]
  rw [show (0 : ℕ) = decodeNat [] from rfl, List.getD_map]

private theorem frameMarks_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    frameMarks x = List.replicate as.length true := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  rw [frameMarks_frames, hf.length_eq]

/-! ### The costs on raw bit strings -/

-- `sndStep`, `sndFinish`, `scan_snd_rest` and `scan_snd` are adapted from the private `natStep`,
-- `natFinish`, `scan_nat_aux` and `scan_nat` of `KAnonymityMemNP`, whose scan normalizes a whole
-- payload; this scan first skips the payload's first frame.
-- One transition of the scan that keeps the bits after the first frame of a payload: the state
-- `inl false` expects a marker bit of the first frame, `inl true` one of its payload bits, and
-- `inr q` comes after the first frame, `q` being the last bit kept so far.
private def sndStep : Bool ⊕ Option Bool → Bool → (Bool ⊕ Option Bool) × List Bool
  | .inl false, b => (if b then .inl true else .inr none, [])
  | .inl true, _ => (.inl false, [])
  | .inr _, b => (.inr (some b), [b])

-- The final output of that scan: one bit `true` after a last kept bit `false`.
private def sndFinish : Bool ⊕ Option Bool → List Bool
  | .inr (some false) => [true]
  | _ => []

private theorem scan_snd_rest (r : List Bool) (q : Option Bool) :
    scan sndStep sndFinish (.inr q) r = r ++ sndFinish (.inr (r.getLast?.or q)) := by
  induction r generalizing q with
  | nil => simp [scan]
  | cons b r ih =>
    have hl : (b :: r).getLast?.or q = r.getLast?.or (some b) := by
      cases r with
      | nil => rfl
      | cons c r =>
        rw [List.getLast?_cons_cons]
        cases h : (c :: r).getLast? with
        | none => simp at h
        | some v => rfl
    simp only [scan, sndStep, ih, List.cons_append, List.nil_append, hl]

private theorem scan_snd (a r : List Bool) :
    scan sndStep sndFinish (.inl false) (delimit a ++ r) = normalizeNat r := by
  induction a with
  | nil =>
    simp only [delimit, List.cons_append, List.nil_append, scan, sndStep, Bool.false_eq_true,
      ↓reduceIte, scan_snd_rest, Option.or_none]
    unfold normalizeNat
    cases h : r.getLast? with
    | none => simp [sndFinish]
    | some c => cases c <;> simp [sndFinish]
  | cons b a ih => simp [delimit, scan, sndStep, ih]

/-- The scan `sndStep` mapped over frames: it sends each frame `delimit (delimit a ++ D)` to the
frame `delimit (normalizeNat D)`, so it sends a bit string that decodes as a list of pairs of
natural numbers to the canonical encoding of the list of their second components
(`costsRaw_eq`). -/
private def costsRaw : List Bool → List Bool := frameMap sndStep sndFinish (.inl false)

private theorem costsRaw_eq {Pw : List Bool} {P : List (ℕ × ℕ)}
    (h : bitDecode (α := List (ℕ × ℕ)) Pw = some P) :
    costsRaw Pw = (P.map Prod.snd).flatMap fun D => delimit (encodeNat D) := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  rw [costsRaw, frameMap_frames]
  clear h
  induction hf with
  | nil => rfl
  | @cons b p bs P hb _ ih =>
    obtain ⟨a, D⟩ := p
    obtain ⟨aR, DR, rfl, -, hD⟩ := decoded_pair_parts hb
    have eD : decodeNat DR = D := Option.some.inj hD
    simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, scan_snd, ih,
      normalizeNat_eq_encode_decode, eD]

-- `sumSS`, `sumSS_eq` and the step `hsum` of `checkRaw_eq` follow the private `guardSS` and
-- `guard_iff` of `KAnonymityMemNP`.
/-- The bit string `delimit (normalizeNat Bw) ++ costsRaw Pw ++ delimit (normalizeNat sw)`. When
`Pw` decodes as a list of pairs of natural numbers, it is the encoding of the SUBSET-SUM instance
whose target is the value of `Bw` and whose numbers are the second components of the pairs
followed by the value of `sw` (`sumSS_eq`). -/
private def sumSS (Bw Pw sw : List Bool) : List Bool :=
  delimit (normalizeNat Bw) ++ (costsRaw Pw ++ delimit (normalizeNat sw))

private theorem sumSS_eq {Bw Pw sw : List Bool} {P : List (ℕ × ℕ)}
    (hP : bitDecode (α := List (ℕ × ℕ)) Pw = some P) :
    sumSS Bw Pw sw = Karp.encodeSS (P.map Prod.snd ++ [decodeNat sw]) (decodeNat Bw) := by
  simp only [sumSS, Karp.encodeSS, costsRaw_eq hP, normalizeNat_eq_encode_decode,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-! ### The check on raw bit strings -/

/-- Whether `r` and `r'` are sequences of complete frames with equally many frames. -/
private def sameLenRaw (r r' : List Bool) : Bool := all2 (fun _ _ _ => true) [] r r'

/-- Whether `D` is a sequence of complete frames such that, for each payload `p` of `D`, `r` and
`p` are sequences of complete frames with equally many frames, read on `delimit D ++ r`. -/
private def rowRaw (D r : List Bool) : Bool := allF sameLenRaw r D

/-- Whether bit strings `a` and `f` have the same value under the binary decoding of natural
numbers, read on `delimit a ++ f`. -/
private def eqRaw (a f : List Bool) : Bool := decide (decodeNat f = decodeNat a)

/-- The test on one client, read on `delimit Fw ++ delimit row ++ p`, with `a = firstFrame p` and
`D = afterFrame p`: `Fw` is a sequence of complete frames one of whose payloads has the value of
`a`, `row` is a sequence of complete frames with more frames than the value of `a`, and the payload
of `row` at that index has the value of `D`, values being those of the binary decoding of natural
numbers. -/
private def clientRaw (Fw row p : List Bool) : Bool :=
  anyF eqRaw (firstFrame p) Fw && frameLt (firstFrame p) row &&
    decide (decodeNat (frameAt (firstFrame p) row) = decodeNat (afterFrame p))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF rowRaw (firstFrame x) (firstFrame x) &&
    !frameLt (firstFrame (afterFrame x)) (firstFrame w) &&
    all2 clientRaw (firstFrame w) (firstFrame x) (firstFrame (afterFrame w)) &&
    Karp.SSVerify.ssCheck
      (sumSS (afterFrame (afterFrame x)) (firstFrame (afterFrame w)) (afterFrame (afterFrame w)))
      (frameMarks (firstFrame (afterFrame w)) ++ [true])

-- `verify`, `verify_of_decode`, `polyVerify` and the proof of `kMedian_mem_NP` are adapted from the
-- private declarations of the same names and from `conjunctiveBooleanQuery_mem_NP` in
-- `ConjunctiveBooleanQueryMemNP`.
/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := KMedianInstance) q.1).isSome && (bitDecode (α := Certificate) q.2).isSome &&
    checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : KMedianInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) : checkRaw x w = check i T := by
  obtain ⟨d, K, B⟩ := i
  obtain ⟨F, P, s⟩ := T
  obtain ⟨hd, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hK, hB⟩ := decode_pair_fields hx₁
  obtain ⟨hF, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hP, hs⟩ := decode_pair_fields hw₁
  have eK : decodeNat (firstFrame (afterFrame x)) = K := Option.some.inj hK
  have eB : decodeNat (afterFrame (afterFrame x)) = B := Option.some.inj hB
  have es : decodeNat (afterFrame (afterFrame w)) = s := Option.some.inj hs
  have hrows : allF rowRaw (firstFrame x) (firstFrame x) =
      d.all (fun r => d.all fun r' => decide (r.length = r'.length)) := by
    rw [allF_decode hd]
    intro b r hb
    rw [rowRaw, allF_decode hd]
    intro b' r' hb'
    rw [sameLenRaw, all2_decode hb hb' (Q := fun _ _ => true) (fun _ _ _ _ _ _ => rfl)]
    simp
  have hsize : (!frameLt (firstFrame (afterFrame x)) (firstFrame w)) = decide (F.length ≤ K) := by
    rw [frameLt_decode hF, eK]
    by_cases h : F.length ≤ K
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_le h]
  have hclients : all2 clientRaw (firstFrame w) (firstFrame x) (firstFrame (afterFrame w)) =
      (decide (d.length = P.length) && (d.zip P).all fun q => clientOk F q.1 q.2) := by
    apply all2_decode hd hP
    intro row p r pr hrow hp
    obtain ⟨a, D⟩ := pr
    obtain ⟨ha, hD⟩ := decode_pair_fields hp
    have ea : decodeNat (firstFrame p) = a := Option.some.inj ha
    have eD : decodeNat (afterFrame p) = D := Option.some.inj hD
    simp only [clientRaw, clientOk, frameLt_decode hrow, decodeNat_frameAt hrow, ea, eD]
    rw [anyF_decode hF (Q := fun f => decide (f = a))]
    intro b f hb
    have ef : decodeNat b = f := Option.some.inj hb
    simp only [eqRaw, ef, ea]
  have hsum : Karp.SSVerify.ssCheck (sumSS (afterFrame (afterFrame x))
      (firstFrame (afterFrame w)) (afterFrame (afterFrame w)))
      (frameMarks (firstFrame (afterFrame w)) ++ [true]) =
      decide ((P.map Prod.snd).sum + s = B) := by
    rw [sumSS_eq hP, frameMarks_decode hP, es, eB,
      ← List.replicate_succ', Bool.eq_iff_iff, Karp.SSVerify.ssCheck_encode, decide_eq_true_iff,
      SSVerifierSum.pick_all _ _ (by simp), List.sum_append, List.sum_singleton]
  simp only [checkRaw, check, hrows, hsize, hclients, hsum]

private theorem verify_of_decode {x w : List Bool} {i : KMedianInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) : verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hTrue : IsPolyTime fun _ : List Bool => true :=
    polyHead (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true])
  have hSame : IsPolyTime fun s => sameLenRaw (firstFrame s) (afterFrame s) :=
    polyAll2 (P := fun _ _ _ => true) hTrue
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hF hA
  have hRow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) :=
    polyAllF hSame hA hF
  have hEq : IsPolyTime fun s => eqRaw (firstFrame s) (afterFrame s) := polyNatEq hA hF
  have hClient : IsPolyTime fun s => clientRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have hp := hA.comp hA
    have ha := hp.comp hF
    have hrow := hA.comp hF
    exact combine Bool.and (combine Bool.and (polyAnyF hEq ha hF) (polyFrameLt ha hrow))
      (polyNatEq (polyFrameAt ha hrow) (hp.comp hA))
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hd := hX.comp hF
  have hK := (hX.comp hA).comp hF
  have hB := (hX.comp hA).comp hA
  have hFw := hW.comp hF
  have hP := (hW.comp hA).comp hF
  have hs := (hW.comp hA).comp hA
  have hSS : IsPolyTime fun t => sumSS (afterFrame (afterFrame (X t)))
      (firstFrame (afterFrame (W t))) (afterFrame (afterFrame (W t))) :=
    polyPack (hB.comp hN) (polyAppend (hP.comp (polyFrameMap sndStep sndFinish (.inl false)))
      ((hs.comp hN).comp polyDelimit))
  have hMask : IsPolyTime fun t => frameMarks (firstFrame (afterFrame (W t))) ++ [true] :=
    polyAppend (hP.comp (polyScan marksStep (fun _ => []) false))
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true])
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyAllF hRow hd hd)
    (polyNotB (polyFrameLt hK hFw))) (polyAll2 hClient hFw hd hP))
    ((polyPair hSS hMask).comp Karp.isPolyTime_ssCheck)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable KMedianInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat)) polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

-- Adapted from the private `list_encode_le` of
-- `CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Certificate`, with
-- the same statement, proved by the same induction.
private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) (L : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ L) : (bitEncode l).length ≤ l.length * (2 * L + 1) := by
  induction l with
  | nil => change ([] : List Bool).length ≤ _; simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons]
    have e : (l.length + 1) * (2 * L + 1) = l.length * (2 * L + 1) + (2 * L + 1) :=
      Nat.add_one_mul _ _
    omega

/-- **The certificate is short.** On a bit string `x` that decodes as an instance `i`, the
certificate of a duplicate-free list `F` of numbers below the length of the first row of `i` (read
as `0` when `i` has no rows) and of a list `a` whose entry at each client is in `F` has at most
`16 (|x| + 1)²` bits. -/
private theorem length_certificateOf_le {x : List Bool} {i : KMedianInstance}
    (hx : bitDecode x = some i) {F a : List ℕ} (hnd : F.Nodup)
    (hF : ∀ f ∈ F, f < (i.1.getD 0 []).length) (ha : ∀ c < i.1.length, a.getD c 0 ∈ F) :
    (bitEncode (certificateOf i F a)).length ≤ 16 * (x.length + 1) ^ 2 := by
  obtain ⟨d, K, B⟩ := i
  obtain ⟨dR, r₁, rfl, hd, hr₁⟩ := decoded_pair_parts hx
  obtain ⟨KR, BR, rfl, -, hB⟩ := decoded_pair_parts hr₁
  dsimp only at hF ha ⊢
  have hn : d.length ≤ dR.length := decoded_list_length_le hd
  have hm : (d.getD 0 []).length ≤ dR.length := by
    rcases d with _ | ⟨r₀, d'⟩
    · simp
    · obtain ⟨b, hb, hl⟩ := exists_frame hd List.mem_cons_self
      have := decoded_list_length_le hb
      simp only [List.getD_cons_zero]
      omega
  have hentry (c j : ℕ) : ((d.getD c []).getD j 0).size ≤ dR.length := by
    by_cases hc : c < d.length
    · rw [List.getD_eq_getElem _ _ hc]
      by_cases hj : j < d[c].length
      · rw [List.getD_eq_getElem _ _ hj]
        obtain ⟨b, hb, hl⟩ := exists_frame hd (List.getElem_mem hc)
        obtain ⟨e, he, hle⟩ := exists_frame hb (List.getElem_mem hj)
        rw [← (Option.some.inj he : decodeNat e = _)]
        have := size_decodeNat_le e
        omega
      · rw [List.getD_eq_default _ _ (not_lt.mp hj)]
        simp
    · rw [List.getD_eq_default _ _ (not_lt.mp hc)]
      simp
  have hFlen : F.length ≤ (d.getD 0 []).length := by
    have := (List.subperm_of_subset hnd fun f hf => List.mem_range.mpr (hF f hf)).length_le
    simpa using this
  have hFenc := bounded_nat_list_encode_length_le F _ hFlen hF
  have hPenc := length_encode_list_le (List.ofFn fun c : Fin d.length =>
      (a.getD c 0, (d.getD c []).getD (a.getD c 0) 0)) (2 * (d.getD 0 []).length + dR.length + 1)
    (by
      intro p hp
      obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hp
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      have h₁ : (a.getD c 0).size ≤ (d.getD 0 []).length :=
        Nat.size_le.mpr ((hF _ (ha c c.2)).trans Nat.lt_two_pow_self)
      have h₂ := hentry c (a.getD c 0)
      dsimp only
      omega)
  rw [List.length_ofFn] at hPenc
  have hs : (B - (Finset.range d.length).sum fun c => (d.getD c []).getD (a.getD c 0) 0).size ≤
      BR.length + 1 :=
    (Nat.size_le_size (Nat.sub_le _ _)).trans
      ((Option.some.inj hB : decodeNat BR = B) ▸ size_decodeNat_le BR)
  have h₁ : (d.getD 0 []).length * (2 * (d.getD 0 []).length + 1) ≤
      dR.length * (2 * dR.length + 1) := Nat.mul_le_mul hm (by omega)
  have h₂ : d.length * (2 * (2 * (d.getD 0 []).length + dR.length + 1) + 1) ≤
      dR.length * (6 * dR.length + 3) := Nat.mul_le_mul hn (by omega)
  change (delimit (bitEncode F) ++ (delimit (bitEncode (List.ofFn fun c : Fin d.length =>
      (a.getD c 0, (d.getD c []).getD (a.getD c 0) 0))) ++ bitEncode (B -
      (Finset.range d.length).sum fun c => (d.getD c []).getD (a.getD c 0) 0))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have e₁ : dR.length * (2 * dR.length + 1) = 2 * (dR.length * dR.length) + dR.length := by ring
  have e₂ : dR.length * (6 * dR.length + 3) = 6 * (dR.length * dR.length) + 3 * dR.length := by
    ring
  have hS : 4 * (dR.length * dR.length) + (2 * dR.length + 1 + (2 * KR.length + 1 + BR.length) + 1)
      ≤ (2 * dR.length + 1 + (2 * KR.length + 1 + BR.length) + 1) ^ 2 := by nlinarith
  omega

/-! ### Membership in NP -/

/-- **k-MEDIAN (GENERALIZED, NONMETRIC) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem kMedian_mem_NP :
    kMedianDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := KMedianInstance) x with
  | none => simp [kMedianDec, hx, verify]
  | some i =>
    simp only [kMedianDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, F, hnd, hK, hF, a, -, ha, hB⟩
      refine ⟨bitEncode (certificateOf i F a), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hnd hF ha
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hK hF ha hB
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.KMedian
