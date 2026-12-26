/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MAXIMUM INDUCED MATCHING belongs to NP

Source:
L. J. Stockmeyer and V. V. Vazirani, "NP-completeness of some generalizations of the maximum
matching problem", Information Processing Letters 15 (1982), 14-19; K. Cameron, "Induced
matchings", Discrete Applied Mathematics 24 (1989), 97-102 (NP-completeness for bipartite
graphs, polynomial for chordal graphs).
-/
module

public import CSLibExt.Complexity.NPComplete.MaximumInducedMatchingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatPair
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Flatten

/-!
# MAXIMUM INDUCED MATCHING belongs to NP

A certificate is a list `M` of edges, the matching. The check `check i M` asks that the instance
`(n, E, K)` is well formed, that `M` has no repeated entries and lists only edges of `E`, that
`K ≤ |M|`, and that no edge of `E` joins an endpoint of one edge of `M` to an endpoint of a
different edge of `M`. Applied to an edge of `M` itself, the last condition also says that two
different edges of `M` share no endpoint, so the check does not test that separately.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance and an
  induced matching of at least `K` edges, the edges of `E` that `M` lists, in the order of `E`;
  and a well-formed instance with such a matching passes the certificate of the matching, which
  has at most `8 |x|` bits on an encoding `x` of the instance (`length_certificate_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`. The test that a list of edges has no repeated entries is the frame-multiplicity
  check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`, run on the list with the two
  numbers of every edge written canonically by a finite-state scan
  (`Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap`), since one number has several binary
  payloads.
* `maximumInducedMatching_mem_NP`: MAXIMUM INDUCED MATCHING belongs to NP.

The frame of the verifier is adapted from the declarations of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`: `Certificate`, `pairEqRaw`,
`decodeNat_eq_of_decode`, `verify`, `verify_of_decode`, `verify_of_decode_none_left` and
`verify_of_decode_none_right` are copies of its private declarations of these names, with this
problem's types, and `polyVerify` and the proof of `maximumInducedMatching_mem_NP` are adapted from
its `polyVerify` and `conjunctiveBooleanQuery_mem_NP`. `frames_of_decodeList` is adapted from the
private `blocks_of_decode` of `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`.
`scan_canon_tail` is adapted from the private `scan_nat_aux` of
`CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, whose `natStep` and `natFinish` are the last phase
of `canonStep` and `canonFinish`, and `countCheck_encode` from the end of the proof of its private
`canon_iff`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatching

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyPair scan)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.FramedCNF (normalizeNat)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### The check on decoded instances -/

/-- The certificate: the edges of an induced matching. -/
private abbrev Certificate := List (ℕ × ℕ)

-- The edge `e` joins an endpoint of `e₁` to an endpoint of `e₂`.
private def joins (e e₁ e₂ : ℕ × ℕ) : Bool :=
  (decide (e.1 = e₁.1) || decide (e.1 = e₁.2)) && (decide (e.2 = e₂.1) || decide (e.2 = e₂.2)) ||
    (decide (e.2 = e₁.1) || decide (e.2 = e₁.2)) && (decide (e.1 = e₂.1) || decide (e.1 = e₂.2))

/-- The check of a certificate against a decoded instance `(n, E, K)`: every edge of `E` has
endpoints below `n` that differ and does not occur reversed in `E`, neither `E` nor `M` has
repeated entries, every edge of `M` is an edge of `E`, `K ≤ |M|`, and no edge of `E` joins an
endpoint of one edge of `M` to an endpoint of a different edge of `M`. -/
private def check (i : MaximumInducedMatchingInstance) (M : Certificate) : Bool :=
  (i.2.1.all fun e => decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ i.2.1)) &&
    decide i.2.1.Nodup && decide M.Nodup && (M.all fun e => decide (e ∈ i.2.1)) &&
    decide (i.2.2 ≤ M.length) &&
    i.2.1.all fun e => M.all fun e₁ => M.all fun e₂ => decide (e₁ = e₂) || !joins e e₁ e₂

private theorem joins_iff {e e₁ e₂ : ℕ × ℕ} : joins e e₁ e₂ = true ↔
    ((e.1 = e₁.1 ∨ e.1 = e₁.2) ∧ (e.2 = e₂.1 ∨ e.2 = e₂.2) ∨
      (e.2 = e₁.1 ∨ e.2 = e₁.2) ∧ (e.1 = e₂.1 ∨ e.1 = e₂.2)) := by
  simp [joins]

/-- **Soundness.** A passing certificate gives a well-formed instance with an induced matching of
at least `K` edges: the edges of `E` that `M` lists, in the order of `E`. -/
private theorem check_sound {i : MaximumInducedMatchingInstance} {M : Certificate}
    (h : check i M = true) : WellFormed i ∧ MaximumInducedMatchingFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨hedge, hE⟩, hM⟩, hsub⟩, hK⟩, hind⟩ := h
  refine ⟨⟨hE, fun e he => ?_⟩, E.filter (fun f => decide (f ∈ M)), List.filter_sublist, ?_, ?_,
    ?_⟩
  · obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hedge e he
    exact ⟨h₁, h₂, h₃, h₄⟩
  · -- the filtered list has the elements of `M`, without repetitions, so its length is `|M|`
    have hperm : (E.filter fun f => decide (f ∈ M)).Perm M := by
      refine (List.perm_ext_iff_of_nodup (hE.sublist List.filter_sublist) hM).mpr fun a => ?_
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hsub a h, h⟩⟩
    rw [hperm.length_eq]
    exact hK
  · -- the induced condition at the edge `e₁` itself: `e₁` meets `e₂` in no endpoint
    intro e₁ he₁ e₂ he₂ hne
    simp only [List.mem_filter, decide_eq_true_eq] at he₁ he₂
    rcases hind e₁ he₁.1 e₁ he₁.2 e₂ he₂.2 with h | h
    · exact absurd h hne
    · have hj : ¬ ((e₁.1 = e₁.1 ∨ e₁.1 = e₁.2) ∧ (e₁.2 = e₂.1 ∨ e₁.2 = e₂.2) ∨
          (e₁.2 = e₁.1 ∨ e₁.2 = e₁.2) ∧ (e₁.1 = e₂.1 ∨ e₁.1 = e₂.2)) := fun hj =>
        absurd (joins_iff.mpr hj) (by simp [h])
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> exact hj (by tauto)
  · intro e he e₁ he₁ e₂ he₂ hne
    simp only [List.mem_filter, decide_eq_true_eq] at he₁ he₂
    rcases hind e he e₁ he₁.2 e₂ he₂.2 with h | h
    · exact absurd h hne
    · exact fun hj => absurd (joins_iff.mpr hj) (by simp [h])

/-- **Completeness.** A well-formed instance with an induced matching of at least `K` edges passes
the certificate of the matching. -/
private theorem check_complete {i : MaximumInducedMatchingInstance} (hw : WellFormed i)
    {M : List (ℕ × ℕ)} (hsub : M.Sublist i.2.1) (hK : i.2.2 ≤ M.length)
    (hind : ∀ e ∈ i.2.1, ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
      ¬ ((e.1 = e₁.1 ∨ e.1 = e₁.2) ∧ (e.2 = e₂.1 ∨ e.2 = e₂.2) ∨
        (e.2 = e₁.1 ∨ e.2 = e₁.2) ∧ (e.1 = e₂.1 ∨ e.1 = e₂.2))) :
    check i M = true := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hE, hedge⟩ := hw
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨fun e he => ?_, hE⟩, hE.sublist hsub⟩, fun e he => hsub.subset he⟩, hK⟩,
    fun e he e₁ he₁ e₂ he₂ => ?_⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hedge e he
    exact ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  · by_cases hne : e₁ = e₂
    · exact Or.inl hne
    · right
      cases hj : joins e e₁ e₂
      · rfl
      · exact absurd (joins_iff.mp hj) (hind e he e₁ he₁ e₂ he₂ hne)

/-! ### The check on raw bit strings -/

-- A raw pair `delimit u ++ v` is read through its two fields, the payloads `u` and `v`.

-- The raw pairs `a` and `b` are equal.
private def pairEqRaw (a b : List Bool) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
    decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))

-- The raw pair `f` is the reverse of the raw pair `e`.
private def revEqRaw (e f : List Bool) : Bool :=
  decide (decodeNat (afterFrame e) = decodeNat (firstFrame f)) &&
    decide (decodeNat (firstFrame e) = decodeNat (afterFrame f))

-- An edge `e`, read on `delimit N ++ E`: its endpoints are below `n`, they differ, and its reverse
-- is not in `E`.
private def edgeOkRaw (c e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame e) < decodeNat (firstFrame c)) &&
    !decide (decodeNat (firstFrame e) = decodeNat (afterFrame e)) &&
    !anyF revEqRaw e (afterFrame c)

-- The raw edge `e` joins an endpoint of `e₁` to an endpoint of `e₂`.
private def joinsRaw (e e₁ e₂ : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame e₁)) ||
      decide (decodeNat (firstFrame e) = decodeNat (afterFrame e₁))) &&
    (decide (decodeNat (afterFrame e) = decodeNat (firstFrame e₂)) ||
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame e₂))) ||
  (decide (decodeNat (afterFrame e) = decodeNat (firstFrame e₁)) ||
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame e₁))) &&
    (decide (decodeNat (firstFrame e) = decodeNat (firstFrame e₂)) ||
      decide (decodeNat (firstFrame e) = decodeNat (afterFrame e₂)))

-- An edge `m` of the certificate is an edge of `E`, read on `delimit E ++ m`.
private def memRaw (E m : List Bool) : Bool := anyF pairEqRaw m E

-- The innermost test of the induced condition, on `delimit (delimit e ++ e₁) ++ e₂`.
private def ind₃ (c e₂ : List Bool) : Bool :=
  pairEqRaw (afterFrame c) e₂ || !joinsRaw (firstFrame c) (afterFrame c) e₂

-- The induced condition for `e` and `e₁` and every edge of the certificate `M`, on
-- `delimit (delimit e ++ M) ++ e₁`.
private def ind₂ (c e₁ : List Bool) : Bool :=
  allF ind₃ (delimit (firstFrame c) ++ e₁) (afterFrame c)

-- The induced condition for `e` and every two edges of `M`, on `delimit M ++ e`.
private def ind₁ (M e : List Bool) : Bool := allF ind₂ (delimit e ++ M) M

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

-- A raw list that decodes is the list of the frames of its entries.
private theorem frames_of_decodeList {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs : List (List Bool), x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

/-! ### Testing a raw list for repeated entries -/

-- One step of the scan that writes a raw pair `delimit a ++ b` as
-- `delimit (normalizeNat a) ++ normalizeNat b`. The phase is `some false` before a marker bit of
-- the frame of `a`, `some true` before one of its payload bits and `none` on `b`; the second
-- component is the last payload bit read in the current part.
private def canonStep :
    Option Bool × Option Bool → Bool → (Option Bool × Option Bool) × List Bool
  | (some false, some false), false => ((none, none), [true, true, false])
  | (some false, _), false => ((none, none), [false])
  | (some false, l), true => ((some true, l), [])
  | (some true, _), b => ((some false, some b), [true, b])
  | (none, _), b => ((none, some b), [b])

private def canonFinish : Option Bool × Option Bool → List Bool
  | (none, some false) => [true]
  | _ => []

-- A raw list of pairs with both numbers of every entry written canonically.
private def canonPairs : List Bool → List Bool :=
  frameMap canonStep canonFinish (some false, none)

private theorem scan_canon_tail (r : List Bool) (l : Option Bool) :
    scan canonStep canonFinish (none, l) r = r ++ canonFinish (none, r.getLast?.or l) := by
  induction r generalizing l with
  | nil => rfl
  | cons b r ih =>
    simp only [scan, canonStep, ih, List.cons_append]
    simp [List.getLast?_cons]

private theorem scan_canon_frame (p r : List Bool) (l : Option Bool) :
    scan canonStep canonFinish (some false, l) (delimit p ++ r) =
      p.flatMap (fun b => [true, b]) ++
        ((canonStep (some false, p.getLast?.or l) false).2 ++
          (r ++ canonFinish (none, r.getLast?))) := by
  induction p generalizing l with
  | nil =>
    rcases l with _ | _ | _ <;>
      simp [delimit, scan, canonStep, scan_canon_tail]
  | cons b p ih =>
    simp only [delimit, List.cons_append, scan, canonStep, ih, List.flatMap_cons,
      List.nil_append]
    simp [List.getLast?_cons]

private theorem scan_canon (p r : List Bool) :
    scan canonStep canonFinish (some false, none) (delimit p ++ r) =
      delimit (normalizeNat p) ++ normalizeNat r := by
  have hd (q : List Bool) : delimit q = q.flatMap (fun b => [true, b]) ++ [false] := by
    simpa [delimit] using Cslib.Complexity.PolynomialEncoding.FrameMap.delimit_append q []
  rw [scan_canon_frame, normalizeNat, normalizeNat]
  rcases hp : p.getLast? with _ | _ | _ <;> rcases hr : r.getLast? with _ | _ | _ <;>
    simp [hd, canonStep, canonFinish]

private theorem countCheck_encode (l : List (ℕ × ℕ)) :
    countCheck false (bitEncode l) [true, true] = decide l.Nodup := by
  have hinj : Function.Injective (bitEncode (α := ℕ × ℕ)) :=
    Computability.Encoding.encode_injective _
  change countCheck false ((l.map bitEncode).map delimit).flatten [true, true] = _
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← List.nodup_map_iff hinj,
    List.nodup_iff_count_le_one]
  simp only [countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true, beq_iff_eq,
    decide_eq_false_iff_not, List.length_cons, List.length_nil, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ l.map bitEncode
    · have := h a ha
      omega
    · simp [List.count_eq_zero_of_not_mem ha]
  · intro h a _
    have := h a
    omega

private theorem canonPairs_frames {bs : List (List Bool)} {l : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun b a => bitDecode (α := ℕ × ℕ) b = some a) bs l) :
    canonPairs (bs.map delimit).flatten = bitEncode l := by
  rw [canonPairs, frameMap_frames]
  change _ = ((l.map bitEncode).map delimit).flatten
  induction h with
  | nil => rfl
  | @cons b a bs l hba _ ih =>
    obtain ⟨p, r, rfl, hp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hba
    simp only [List.map_cons, List.flatten_cons, ih, scan_canon,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      decodeNat_eq_of_decode hp, decodeNat_eq_of_decode hr]
    rfl

private theorem countCheck_canonPairs {S : List Bool} {l : List (ℕ × ℕ)}
    (h : bitDecode S = some l) : countCheck false (canonPairs S) [true, true] = decide l.Nodup := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decodeList h
  rw [canonPairs_frames hf, countCheck_encode]

/-! ### The raw check reads the decoded instance -/

-- Testing a pair against each entry of a list tests membership.
private theorem any_decide_eq_eq (a : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    (l.any fun f => decide (a = f)) = decide (a ∈ l) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [ih]

private theorem pairEqRaw_eq {a b : List Bool} {x y : ℕ × ℕ} (ha : bitDecode a = some x)
    (hb : bitDecode b = some y) : pairEqRaw a b = decide (x = y) := by
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
  simp only [pairEqRaw, decodeNat_eq_of_decode ha₁, decodeNat_eq_of_decode ha₂,
    decodeNat_eq_of_decode hb₁, decodeNat_eq_of_decode hb₂, Prod.ext_iff, Bool.decide_and]

private theorem edgeOkRaw_eq {N Er b : List Bool} {n : ℕ} {E : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (hN : bitDecode (α := ℕ) N = some n) (hE : bitDecode Er = some E) (hb : bitDecode b = some e) :
    edgeOkRaw (delimit N ++ Er) b = (decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ E)) := by
  obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
  simp only [edgeOkRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode hN,
    decodeNat_eq_of_decode hb₁, decodeNat_eq_of_decode hb₂]
  rw [anyF_decode (Q := fun f => decide ((e.2, e.1) = f)) hE, any_decide_eq_eq]
  intro f y hf
  obtain ⟨hf₁, hf₂⟩ := decode_pair_fields hf
  simp only [revEqRaw, decodeNat_eq_of_decode hf₁, decodeNat_eq_of_decode hf₂,
    decodeNat_eq_of_decode hb₁, decodeNat_eq_of_decode hb₂, Prod.ext_iff, Bool.decide_and]

private theorem joinsRaw_eq {a b c : List Bool} {e e₁ e₂ : ℕ × ℕ} (ha : bitDecode a = some e)
    (hb : bitDecode b = some e₁) (hc : bitDecode c = some e₂) : joinsRaw a b c = joins e e₁ e₂ := by
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
  obtain ⟨hc₁, hc₂⟩ := decode_pair_fields hc
  simp only [joinsRaw, joins, decodeNat_eq_of_decode ha₁, decodeNat_eq_of_decode ha₂,
    decodeNat_eq_of_decode hb₁, decodeNat_eq_of_decode hb₂, decodeNat_eq_of_decode hc₁,
    decodeNat_eq_of_decode hc₂]

private theorem ind₂_eq {a Mr b : List Bool} {e e₁ : ℕ × ℕ} {M : List (ℕ × ℕ)}
    (ha : bitDecode a = some e) (hM : bitDecode Mr = some M) (hb : bitDecode b = some e₁) :
    ind₂ (delimit a ++ Mr) b = M.all fun e₂ => decide (e₁ = e₂) || !joins e e₁ e₂ := by
  rw [ind₂, firstFrame_delimit, afterFrame_delimit, allF_decode hM]
  intro c e₂ hc
  rw [ind₃, firstFrame_delimit, afterFrame_delimit, pairEqRaw_eq hb hc, joinsRaw_eq ha hb hc]

private theorem ind₁_eq {Mr a : List Bool} {e : ℕ × ℕ} {M : List (ℕ × ℕ)}
    (hM : bitDecode Mr = some M) (ha : bitDecode a = some e) :
    ind₁ Mr a = M.all fun e₁ => M.all fun e₂ => decide (e₁ = e₂) || !joins e e₁ e₂ := by
  rw [ind₁, allF_decode hM]
  intro b e₁ hb
  exact ind₂_eq ha hM hb

-- The check on a raw instance `x = delimit N ++ delimit E ++ K` and a raw certificate `w`. The
-- frame `delimit [false]` put in front of `w` encodes the pair `(0, 0)`, so that `K` is compared
-- with the number of edges of `w` plus one.
private def checkRaw (x w : List Bool) : Bool :=
  allF edgeOkRaw (delimit (firstFrame x) ++ firstFrame (afterFrame x))
      (firstFrame (afterFrame x)) &&
    countCheck false (canonPairs (firstFrame (afterFrame x))) [true, true] &&
    countCheck false (canonPairs w) [true, true] &&
    allF memRaw (firstFrame (afterFrame x)) w &&
    frameLt (afterFrame (afterFrame x)) (delimit [false] ++ w) &&
    allF ind₁ w (firstFrame (afterFrame x))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MaximumInducedMatchingInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MaximumInducedMatchingInstance}
    {M : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some M) :
    checkRaw x w = check i M := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  have h₁ : allF edgeOkRaw (delimit (firstFrame x) ++ firstFrame (afterFrame x))
      (firstFrame (afterFrame x)) = E.all fun e => decide (e.1 < n) && decide (e.2 < n) &&
        !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ E) := by
    rw [allF_decode hE]
    intro b e hb
    exact edgeOkRaw_eq hN hE hb
  have h₄ : allF memRaw (firstFrame (afterFrame x)) w = M.all fun e => decide (e ∈ E) := by
    rw [allF_decode hw]
    intro b e hb
    rw [memRaw, anyF_decode hE (Q := fun f => decide (e = f)), any_decide_eq_eq]
    intro c f hc
    exact pairEqRaw_eq hb hc
  have h₅ : frameLt (afterFrame (afterFrame x)) (delimit [false] ++ w) = decide (K ≤ M.length) := by
    obtain ⟨bs, hbs, hf⟩ := frames_of_decodeList hw
    have he : delimit [false] ++ w = (([false] :: bs).map delimit).flatten := by
      rw [hbs]
      rfl
    rw [he]
    simp only [frameLt, undelimitBlocks_flatten_delimit, decodeNat_eq_of_decode hK,
      List.length_cons, hf.length_eq]
    simp
  have h₆ : allF ind₁ w (firstFrame (afterFrame x)) =
      E.all fun e => M.all fun e₁ => M.all fun e₂ => decide (e₁ = e₂) || !joins e e₁ e₂ := by
    rw [allF_decode hE]
    intro b e hb
    exact ind₁_eq hw hb
  simp only [checkRaw, check, h₁, countCheck_canonPairs hE, countCheck_canonPairs hw, h₄, h₅, h₆]

private theorem verify_of_decode {x w : List Bool} {i : MaximumInducedMatchingInstance}
    {M : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some M) :
    verify (x, w) = check i M := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := MaximumInducedMatchingInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyPairEqRaw {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => pairEqRaw (a s) (b s) :=
  combine Bool.and (polyNatEq (ha.comp polyFirstFrame) (hb.comp polyFirstFrame))
    (polyNatEq (ha.comp polyAfterFrame) (hb.comp polyAfterFrame))

private theorem polyCanonNodup {S : List Bool → List Bool} (hS : IsPolyTime S) :
    IsPolyTime fun s => countCheck false (canonPairs (S s)) [true, true] :=
  (polyPair (hS.comp (polyFrameMap _ _ _)) (polyConst [true, true])).comp
    (isPolyTime_countCheck false)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hRev : IsPolyTime fun s => revEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hF.comp hA) (hA.comp hF)) (polyNatEq (hF.comp hF) (hA.comp hA))
  have hEdge : IsPolyTime fun s => edgeOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt (hA.comp hF) (hF.comp hF)) (polyNatLt (hA.comp hA) (hF.comp hF)))
      (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA))))
      (polyNotB (polyAnyF hRev hA (hF.comp hA)))
  have hMem : IsPolyTime fun s => memRaw (firstFrame s) (afterFrame s) :=
    polyAnyF (polyPairEqRaw hF hA) hA hF
  have hJoins {a b c : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
      (hc : IsPolyTime c) : IsPolyTime fun s => joinsRaw (a s) (b s) (c s) :=
    combine Bool.or
      (combine Bool.and
        (combine Bool.or (polyNatEq (ha.comp hF) (hb.comp hF))
          (polyNatEq (ha.comp hF) (hb.comp hA)))
        (combine Bool.or (polyNatEq (ha.comp hA) (hc.comp hF))
          (polyNatEq (ha.comp hA) (hc.comp hA))))
      (combine Bool.and
        (combine Bool.or (polyNatEq (ha.comp hA) (hb.comp hF))
          (polyNatEq (ha.comp hA) (hb.comp hA)))
        (combine Bool.or (polyNatEq (ha.comp hF) (hc.comp hF))
          (polyNatEq (ha.comp hF) (hc.comp hA))))
  have hInd₃ : IsPolyTime fun s => ind₃ (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyPairEqRaw (hF.comp hA) hA)
      (polyNotB (hJoins (hF.comp hF) (hF.comp hA) hA))
  have hInd₂ : IsPolyTime fun s => ind₂ (firstFrame s) (afterFrame s) :=
    polyAllF hInd₃ (polyPack (hF.comp hF) hA) (hF.comp hA)
  have hInd₁ : IsPolyTime fun s => ind₁ (firstFrame s) (afterFrame s) :=
    polyAllF hInd₂ (polyPack hA hF) hF
  have hN := hX.comp hF
  have hE := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyAllF hEdge (polyPack hN hE) hE) (polyCanonNodup hE))
    (polyCanonNodup hW))
    (polyAllF hMem hE hW)) (polyFrameLt hK (polyAppend (polyConst (delimit [false])) hW)))
    (polyAllF hInd₁ hW hE)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MaximumInducedMatchingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

-- A list of pairs is encoded in twice as many bits as its first components and once as many as
-- its second components.
private theorem length_encode_pairs (l : List (ℕ × ℕ)) :
    (bitEncode l).length =
      2 * (bitEncode (l.map Prod.fst)).length + (bitEncode (l.map Prod.snd)).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (delimit (delimit (bitEncode a.1) ++ bitEncode a.2) ++ bitEncode l).length =
      2 * (delimit (bitEncode a.1) ++ bitEncode (l.map Prod.fst)).length +
        (delimit (bitEncode a.2) ++ bitEncode (l.map Prod.snd)).length
    simp only [List.length_append, length_delimit] at ih ⊢
    omega

private theorem length_encode_le_of_sublist {l₁ l₂ : List (ℕ × ℕ)} (h : l₁.Sublist l₂) :
    (bitEncode l₁).length ≤ (bitEncode l₂).length := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
    Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  exact (h.flatMap _).length_le

/-- **The certificate is short.** An induced matching, a sublist of the edge list, is encoded in at
most `8 |x|` bits on an encoding `x` of the instance. -/
private theorem length_certificate_le {x : List Bool} {i : MaximumInducedMatchingInstance}
    (hx : bitDecode x = some i) {M : List (ℕ × ℕ)} (hsub : M.Sublist i.2.1) :
    (bitEncode M).length ≤ 8 * x.length := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨-, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, -⟩ := decode_pair_fields hx₁
  have hp := Cslib.Complexity.PolynomialEncoding.ListNatPair.projection_length_le hE
  have h₁ := length_frames (afterFrame x)
  have h₂ := length_afterFrame_le x
  have h₃ := length_encode_le_of_sublist hsub
  rw [length_encode_pairs E] at h₃
  omega

/-- **MAXIMUM INDUCED MATCHING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem maximumInducedMatching_mem_NP :
    maximumInducedMatchingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 8 * Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaximumInducedMatchingInstance) x with
  | none =>
    simp [maximumInducedMatchingDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [maximumInducedMatchingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, M, hsub, hK, -, hind⟩
      refine ⟨bitEncode M, ?_, ?_⟩
      · simpa using length_certificate_le hx hsub
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hsub hK hind
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some M =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatching

