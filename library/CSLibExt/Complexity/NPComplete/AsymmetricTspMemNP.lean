/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AsymmetricTspDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.CliqueEmit
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum

/-!
# TRAVELING SALESPERSON (ASYMMETRIC) belongs to NP

A certificate is a pair `(P, s)`: the list `P` of the cities of a tour in order, each paired with
the weight of the edge from it to the next city of the tour (from the last city back to the
first), and the unused part `s` of the bound. The check `check i (P, s)` asks that the instance is
well formed (`0 < n`, `n` rows of `n` entries each, and a zero diagonal at the cities of `P`),
that `P` has `n` entries, its cities are below `n` and pairwise distinct, that each weight of `P`
is the entry of the weight matrix at its city and the next city of `P`, and that the weights of
`P` and `s` add up to the bound `B`. A list of `n` distinct cities below `n` lists every city, so
the zero diagonal at the cities of `P` is the zero diagonal of the instance, and the weights of `P`
add up to the length of the tour.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance whose tour,
  the cities of `P`, visits every city once and has length at most `B`; a well-formed instance
  with such a tour passes the certificate `certificateOf` of the tour, which has at most
  `20 (|x| + 1)²` bits on an encoding `x` (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (the edges are read on the frames of
  `P` against the same frames shifted by one, `afterFrame P ++ delimit (firstFrame P)`), the
  frame-multiplicity test `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on the
  normalized cities for their distinctness, and the SUBSET-SUM verifier
  `Cslib.Complexity.Karp.SSVerify.ssCheck` for the sum (`listSum`); `checkRaw_eq` relates it to
  `check`.
* `asymmetricTsp_mem_NP`: TRAVELING SALESPERSON (ASYMMETRIC) belongs to NP.

The normalizing scan (`natStep`, `natFinish`, `scan_nat_aux` and `scan_nat`), `bitDecode_list_iff`
and `countCheck_frames` are copied from the private declarations of the same names in
`CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, the sum test (`listSum`, `listSum_eq`, `mask_eq`
and `polyListSum`) is adapted from its `guard`, `guard_iff` and `polyGuard`, and
`countCheck_fstMap` from its `canon_iff`. The decoding and polynomial-time frame of the verifier
(`verify` and its three decoding lemmas, `polyVerify`, `decodeNat_eq_of_decode`,
`size_decodeNat_le` and the proof of `asymmetricTsp_mem_NP`) is adapted from the private
declarations of `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, and
`length_encode_cells_le` from its private `length_encode_pairs_le`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.AsymmetricTsp

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan polyPair)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### The check on decoded instances -/

/-- The certificate: the cities of a tour in order, each with the weight of the edge to the next
city of the tour, and the unused part of the bound. -/
private abbrev Certificate := List (ℕ × ℕ) × ℕ

/-- `P` is nonempty, and each weight of `P` is the entry of `w` at its city and the next city of
`P`, the last city being followed by the first: `P` against `P.rotate 1`. -/
private def edgesOk (w : List (List ℕ)) (P : List (ℕ × ℕ)) : Bool :=
  !P.isEmpty && (decide (P.length = (P.rotate 1).length) &&
    (P.zip (P.rotate 1)).all fun e => decide (e.1.2 = (w.getD e.1.1 []).getD e.2.1 0))

/-- The check of a certificate against a decoded instance. -/
private def check (i : AsymmetricTspInstance) (c : Certificate) : Bool :=
  decide (0 < i.1) && decide (i.2.1.length = i.1) &&
    i.2.1.all (fun row => decide (row.length = i.1)) &&
    decide (c.1.length = i.1) && c.1.all (fun p => decide (p.1 < i.1)) &&
    decide (c.1.map Prod.fst).Nodup &&
    c.1.all (fun p => decide ((i.2.1.getD p.1 []).getD p.1 0 = 0)) && edgesOk i.2.1 c.1 &&
    decide ((c.1.map Prod.snd).sum + c.2 = i.2.2)

/-! #### Tours and permutations -/

/-- A list of `n` distinct entries below `n` contains every number below `n`. -/
private theorem mem_of_nodup {t : List ℕ} {n : ℕ} (hnd : t.Nodup) (hlen : t.length = n)
    (hlt : ∀ x ∈ t, x < n) : ∀ v < n, v ∈ t := by
  have hsub : t.toFinset ⊆ Finset.range n := fun x hx =>
    Finset.mem_range.2 (hlt x (List.mem_toFinset.1 hx))
  have hcard : (Finset.range n).card ≤ t.toFinset.card := by
    rw [Finset.card_range, List.toFinset_card_of_nodup hnd, hlen]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  intro v hv
  rw [← List.mem_toFinset, heq]
  exact Finset.mem_range.2 hv

/-- A list of `n` distinct entries that contains every number below `n` has only entries below
`n`. -/
private theorem lt_of_nodup {t : List ℕ} {n : ℕ} (hnd : t.Nodup) (hlen : t.length = n)
    (hall : ∀ v < n, v ∈ t) : ∀ x ∈ t, x < n := by
  have hsub : Finset.range n ⊆ t.toFinset := fun v hv =>
    List.mem_toFinset.2 (hall v (Finset.mem_range.1 hv))
  have hcard : t.toFinset.card ≤ (Finset.range n).card := by
    rw [Finset.card_range, List.toFinset_card_of_nodup hnd, hlen]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  intro x hx
  rw [← Finset.mem_range, heq]
  exact List.mem_toFinset.2 hx

private theorem forall_mem_zip {α β : Type} {Q : α × β → Prop} {l₁ : List α} {l₂ : List β}
    (h : l₁.length = l₂.length) (d₁ : α) (d₂ : β) :
    (∀ e ∈ l₁.zip l₂, Q e) ↔ ∀ j < l₁.length, Q (l₁.getD j d₁, l₂.getD j d₂) := by
  constructor
  · intro hQ j hj
    have hj' : j < (l₁.zip l₂).length := by simp [hj, ← h]
    have := hQ _ (List.getElem_mem hj')
    rwa [List.getElem_zip, ← List.getD_eq_getElem _ d₁, ← List.getD_eq_getElem _ d₂] at this
  · intro hQ e he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hj₁ : j < l₁.length := by simp at hj; omega
    have := hQ j hj₁
    rwa [List.getD_eq_getElem _ _ hj₁, List.getD_eq_getElem _ _ (by omega), ← List.getElem_zip]
      at this

/-- **The edge test.** On a nonempty list `P`, the edge test says that the weight at each index is
the entry of `w` at the city of that index and the city of the next index, cyclically. -/
private theorem edgesOk_iff (w : List (List ℕ)) {P : List (ℕ × ℕ)} (hP : P ≠ []) :
    edgesOk w P = true ↔ ∀ j < P.length, (P.getD j (0, 0)).2 =
      (w.getD (P.getD j (0, 0)).1 []).getD (P.getD ((j + 1) % P.length) (0, 0)).1 0 := by
  have hne : P.isEmpty = false := List.isEmpty_eq_false_iff.2 hP
  have hl : P.length = (P.rotate 1).length := (List.length_rotate P 1).symm
  have hrot : ∀ j < P.length, (P.rotate 1).getD j (0, 0) = P.getD ((j + 1) % P.length) (0, 0) :=
    fun j hj => by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_rotate]; exact hj), List.getElem_rotate,
        List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]
  simp only [edgesOk, hne, Bool.not_false, Bool.true_and]
  rw [decide_eq_true hl, Bool.true_and, List.all_eq_true]
  simp only [decide_eq_true_eq]
  rw [forall_mem_zip (Q := fun e => e.1.2 = (w.getD e.1.1 []).getD e.2.1 0) hl (0, 0) (0, 0)]
  constructor
  · intro h j hj
    rw [h j hj, hrot j hj]
  · intro h j hj
    rw [h j hj, hrot j hj]

private theorem sum_map_eq_range {α : Type} (g : α → ℕ) (d : α) (l : List α) :
    (l.map g).sum = ((List.range l.length).map fun j => g (l.getD j d)).sum := by
  conv_lhs => rw [← Cslib.Complexity.Karp.EmitClique.map_getD_range l d, List.map_map]
  rfl

private theorem getD_map_fst (P : List (ℕ × ℕ)) (k : ℕ) :
    (P.map Prod.fst).getD k 0 = (P.getD k (0, 0)).1 :=
  List.getD_map P (0, 0) Prod.fst

/-- **The weights add up to the tour length.** If `P` passes the edge test, the weights of `P` add
up to the length of the tour of its cities. -/
private theorem tourLength_eq {w : List (List ℕ)} {P : List (ℕ × ℕ)} (h : edgesOk w P = true) :
    TourLength w (P.map Prod.fst) = (P.map Prod.snd).sum := by
  have hP : P ≠ [] := by rintro rfl; simp [edgesOk] at h
  have hE := (edgesOk_iff w hP).1 h
  rw [TourLength, sum_map_eq_range Prod.snd (0, 0) P, List.length_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [getD_map_fst, getD_map_fst, hE j (List.mem_range.1 hj)]

/-! #### Soundness and completeness -/

/-- **Soundness.** A passing certificate gives a well-formed instance with a tour of length at most
the bound. -/
private theorem check_sound {i : AsymmetricTspInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ AsymmetricTspFeasible i := by
  obtain ⟨n, w, B⟩ := i
  obtain ⟨P, s⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hw⟩, hrows⟩, hlen⟩, hlt⟩, hnd⟩, hdiag⟩, hedges⟩, hsum⟩ := h
  have hlt' : ∀ x ∈ P.map Prod.fst, x < n := List.forall_mem_map.2 hlt
  have hall := mem_of_nodup hnd (by rw [List.length_map, hlen]) hlt'
  refine ⟨⟨hn, hw, hrows, fun a ha => ?_⟩, P.map Prod.fst, hnd, by rw [List.length_map, hlen],
    hall, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hall a ha)
    exact hdiag p hp
  · dsimp only
    rw [tourLength_eq hedges]
    omega

/-- The certificate of a tour: its cities with the weights of its edges, and the unused part of
the bound. -/
private def certificateOf (i : AsymmetricTspInstance) (tour : List ℕ) : Certificate :=
  ((List.range tour.length).map (fun j => (tour.getD j 0,
    (i.2.1.getD (tour.getD j 0) []).getD (tour.getD ((j + 1) % tour.length) 0) 0)),
    i.2.2 - TourLength i.2.1 tour)

private theorem map_fst_certificateOf (i : AsymmetricTspInstance) (tour : List ℕ) :
    (certificateOf i tour).1.map Prod.fst = tour := by
  refine List.ext_getElem (by simp [certificateOf]) fun j h₁ h₂ => ?_
  simp only [certificateOf, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ h₂]

/-- **Completeness.** A well-formed instance with a tour of length at most the bound passes the
certificate of the tour. -/
private theorem check_complete {i : AsymmetricTspInstance} (hw : WellFormed i) {tour : List ℕ}
    (hnd : tour.Nodup) (hlen : tour.length = i.1) (hall : ∀ v < i.1, v ∈ tour)
    (hB : TourLength i.2.1 tour ≤ i.2.2) : check i (certificateOf i tour) = true := by
  obtain ⟨hn, hwl, hrows, hdiag⟩ := hw
  have hlt := lt_of_nodup hnd hlen hall
  have hfst := map_fst_certificateOf i tour
  have hne : (certificateOf i tour).1 ≠ [] := by
    intro h0
    have := congrArg List.length hfst
    rw [h0] at this
    simp at this
    omega
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hn, hwl⟩, hrows⟩, by simp [certificateOf, hlen]⟩, fun p hp => ?_⟩,
    by rw [hfst]; exact hnd⟩, fun p hp => ?_⟩, ?_⟩, ?_⟩
  · have : p.1 ∈ (certificateOf i tour).1.map Prod.fst := List.mem_map_of_mem hp
    rw [hfst] at this
    exact hlt _ this
  · have : p.1 ∈ (certificateOf i tour).1.map Prod.fst := List.mem_map_of_mem hp
    rw [hfst] at this
    exact hdiag _ (hlt _ this)
  · refine (edgesOk_iff i.2.1 hne).2 fun j hj => ?_
    have hl : (certificateOf i tour).1.length = tour.length := by simp [certificateOf]
    have hget : ∀ k < tour.length, (certificateOf i tour).1.getD k (0, 0) = (tour.getD k 0,
        (i.2.1.getD (tour.getD k 0) []).getD (tour.getD ((k + 1) % tour.length) 0) 0) :=
      fun k hk => by
        rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hk)]
        simp [certificateOf]
    rw [hl] at hj ⊢
    rw [hget j hj, hget _ (Nat.mod_lt _ (by omega))]
  · have hs : ((certificateOf i tour).1.map Prod.snd).sum = TourLength i.2.1 tour := by
      simp [certificateOf, TourLength, Function.comp_def]
    rw [hs]
    simp only [certificateOf]
    omega

/-! ### Scans that normalize numbers -/

/-- Copies the bits of a payload, remembering the last one. -/
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

/-- Appends `true` after a final `false`, which normalizes a binary payload. -/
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

/-- Copies the payload of the first subframe of a frame and skips the rest. The state holds the
phase (`some false` before a tag bit, `some true` before a payload bit, `none` after the
subframe) and the last copied bit. -/
private def fstStep : Option Bool × Option Bool → Bool → (Option Bool × Option Bool) × List Bool
  | (some false, l), true => ((some true, l), [])
  | (some false, l), false => ((none, l), [])
  | (some true, _), b => ((some false, some b), [b])
  | (none, l), _ => ((none, l), [])

/-- Skips the first subframe of a frame and copies the rest, with the states of `fstStep`. -/
private def sndStep : Option Bool × Option Bool → Bool → (Option Bool × Option Bool) × List Bool
  | (some false, l), true => ((some true, l), [])
  | (some false, l), false => ((none, l), [])
  | (some true, l), _ => ((some false, l), [])
  | (none, _), b => ((none, some b), [b])

/-- Normalizes the copied payload. -/
private def pairFinish (q : Option Bool × Option Bool) : List Bool := natFinish q.2

private theorem scan_fst_done (l : Option Bool) : ∀ r : List Bool,
    scan fstStep pairFinish (none, l) r = natFinish l
  | [] => rfl
  | b :: r => by
    simp only [scan, fstStep, List.nil_append]
    exact scan_fst_done l r

private theorem scan_fst_aux (r : List Bool) : ∀ (a : List Bool) (l : Option Bool),
    scan fstStep pairFinish (some false, l) (delimit a ++ r) = a ++ natFinish (a.getLast?.or l)
  | [], l => by
    simp only [delimit, List.cons_append, List.nil_append, scan, fstStep]
    exact scan_fst_done l r
  | b :: a, l => by
    simp only [delimit, List.cons_append, scan, fstStep, List.nil_append,
      scan_fst_aux r a (some b)]
    cases a <;> simp [List.getLast?_cons]

private theorem scan_fst (a r : List Bool) :
    scan fstStep pairFinish (some false, none) (delimit a ++ r) = normalizeNat a := by
  rw [scan_fst_aux, ← scan_nat, scan_nat_aux]

private theorem scan_snd_copy : ∀ (r : List Bool) (l : Option Bool),
    scan sndStep pairFinish (none, l) r = scan natStep natFinish l r
  | [], _ => rfl
  | b :: r, _ => by
    simp only [scan, sndStep, natStep]
    rw [scan_snd_copy r (some b)]

private theorem scan_snd_skip (r : List Bool) : ∀ a : List Bool,
    scan sndStep pairFinish (some false, none) (delimit a ++ r) =
      scan sndStep pairFinish (none, none) r
  | [] => by simp only [delimit, List.cons_append, List.nil_append, scan, sndStep]
  | b :: a => by
    simp only [delimit, List.cons_append, scan, sndStep, List.nil_append]
    exact scan_snd_skip r a

private theorem scan_snd (a r : List Bool) :
    scan sndStep pairFinish (some false, none) (delimit a ++ r) = normalizeNat r := by
  rw [scan_snd_skip, scan_snd_copy, scan_nat]

/-- The first numbers of a raw list of pairs of numbers, normalized. -/
private def fstMap : List Bool → List Bool := frameMap fstStep pairFinish (some false, none)

/-- The second numbers of a raw list of pairs of numbers, normalized. -/
private def sndMap : List Bool → List Bool := frameMap sndStep pairFinish (some false, none)

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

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

private theorem fstMap_eq {R : List Bool} {cs : List (ℕ × ℕ)} (h : bitDecode R = some cs) :
    fstMap R = bitEncode (cs.map Prod.fst) := by
  obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff R cs).1 h
  clear h
  rw [fstMap, frameMap_frames]
  induction hf with
  | nil => rfl
  | @cons b c bs cs hb _ ih =>
    rw [List.map_cons, List.flatten_cons, ih]
    obtain ⟨p, r, rfl, hp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hb
    change _ = delimit (bitEncode c.1) ++ bitEncode (cs.map Prod.fst)
    rw [scan_fst, normalizeNat_eq_encode_decode, decodeNat_eq_of_decode hp]
    rfl

private theorem sndMap_eq {R : List Bool} {cs : List (ℕ × ℕ)} (h : bitDecode R = some cs) :
    sndMap R = bitEncode (cs.map Prod.snd) := by
  obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff R cs).1 h
  clear h
  rw [sndMap, frameMap_frames]
  induction hf with
  | nil => rfl
  | @cons b c bs cs hb _ ih =>
    rw [List.map_cons, List.flatten_cons, ih]
    obtain ⟨p, r, rfl, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hb
    change _ = delimit (bitEncode c.2) ++ bitEncode (cs.map Prod.snd)
    rw [scan_snd, normalizeNat_eq_encode_decode, decodeNat_eq_of_decode hr]
    rfl

/-! ### Testing sums with the SUBSET-SUM verifier -/

/-- **The sum test.** The SUBSET-SUM verifier on the numbers of the frames `items` and of `slack`,
with the target `target` and the full mask: on the encoding of a list `as` of numbers, it says
that the sum of `as` and the number of `slack` is the number of `target` (`listSum_eq`). -/
private def listSum (items slack target : List Bool) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck
    (delimit (normalizeNat target) ++ (items ++ delimit (normalizeNat slack)))
    (items.map (fun _ => true) ++ [true])

private theorem listSum_eq (as : List ℕ) (slack target : List Bool) :
    listSum (bitEncode as) slack target =
      decide (as.sum + decodeNat slack = decodeNat target) := by
  have hb : bitEncode as = as.flatMap fun a => delimit (encodeNat a) := by
    simpa [BinaryNatEncoding.bitEncode_nat] using
      Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap as
  have he : delimit (normalizeNat target) ++ (bitEncode as ++ delimit (normalizeNat slack)) =
      Cslib.Complexity.Karp.encodeSS (as ++ [decodeNat slack]) (decodeNat target) := by
    simp [hb, Cslib.Complexity.Karp.encodeSS, normalizeNat_eq_encode_decode]
  have hm : (bitEncode as).map (fun _ => true) ++ [true] =
      List.replicate ((bitEncode as).length + 1) true := by
    rw [List.map_const', List.replicate_succ']
  have hl : (as ++ [decodeNat slack]).length ≤ (bitEncode as).length + 1 := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le (bitDecode_bitEncode as)
    simp only [List.length_append, List.length_singleton]
    omega
  rw [listSum, he, hm, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    Cslib.Complexity.SSVerifierSum.pick_all _ _ hl]
  simp

/-! ### The check on raw bit strings -/

/-- The city of the raw pair `p` is below the number `c`. -/
private def idxRaw (c p : List Bool) : Bool := decide (decodeNat (firstFrame p) < decodeNat c)

/-- The raw weight matrix `W` has a zero entry on the diagonal at the city of the raw pair `p`. -/
private def diagRaw (W p : List Bool) : Bool :=
  (frameAt (firstFrame p) (frameAt (firstFrame p) W)).isEmpty

/-- The weight of the raw pair `p` is the entry of the raw weight matrix `W` at its city and the
city of the raw pair `q`. -/
private def edgeRaw (W p q : List Bool) : Bool :=
  decide (decodeNat (afterFrame p) = decodeNat (frameAt (firstFrame q) (frameAt (firstFrame p) W)))

/-- The check on a raw instance `x` and a raw certificate `c`. -/
private def checkRaw (x c : List Bool) : Bool :=
  !(firstFrame x).isEmpty && frameCountEq (firstFrame x) (firstFrame (afterFrame x)) &&
    allF frameCountEq (firstFrame x) (firstFrame (afterFrame x)) &&
    frameCountEq (firstFrame x) (firstFrame c) && allF idxRaw (firstFrame x) (firstFrame c) &&
    countCheck false (fstMap (firstFrame c)) [true, true] &&
    allF diagRaw (firstFrame (afterFrame x)) (firstFrame c) &&
    all2 edgeRaw (firstFrame (afterFrame x)) (firstFrame c)
      (afterFrame (firstFrame c) ++ delimit (firstFrame (firstFrame c))) &&
    listSum (sndMap (firstFrame c)) (afterFrame c) (afterFrame (afterFrame x))

/-- The verifier: both components decode and pass the raw check. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := AsymmetricTspInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem notEmpty_eq (p : List Bool) : (!p.isEmpty) = decide (0 < decodeNat p) := by
  have h := decodeNat_eq_zero_iff p
  cases p with
  | nil => simp [h.2 rfl]
  | cons b p =>
    have : decodeNat (b :: p) ≠ 0 := fun h0 => by simpa using h.1 h0
    simp only [List.isEmpty_cons, Bool.not_false]
    exact (decide_eq_true (Nat.pos_of_ne_zero this)).symm

private theorem isEmpty_eq (p : List Bool) : p.isEmpty = decide (decodeNat p = 0) := by
  have h := decodeNat_eq_zero_iff p
  cases p with
  | nil => simp [h.2 rfl]
  | cons b p =>
    have : decodeNat (b :: p) ≠ 0 := fun h0 => by simpa using h.1 h0
    simp [this]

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

/-- An entry of a raw matrix, read with two indices, is the entry of the decoded matrix (`0` out of
range). -/
private theorem decodeNat_frameAt_frameAt {W : List Bool} {w : List (List ℕ)}
    (hW : bitDecode W = some w) (a b : List Bool) :
    decodeNat (frameAt b (frameAt a W)) = (w.getD (decodeNat a) []).getD (decodeNat b) 0 := by
  by_cases ha : decodeNat a < w.length
  · rw [decodeNat_frameAt (frameAt_decode hW ha) b, List.getD_eq_getElem _ _ ha]
  · have hfa : frameAt a W = [] := by
      obtain ⟨bs, hbs, hf⟩ := (bitDecode_list_iff W w).1 hW
      subst hbs
      simp only [frameAt, undelimitBlocks_flatten_delimit]
      exact List.getD_eq_default _ _ (by rw [hf.length_eq]; omega)
    have h0 : frameAt b [] = [] := by
      have : undelimitBlocks [] = some [] := undelimitBlocks_flatten_delimit []
      simp [frameAt, this]
    rw [hfa, h0, List.getD_eq_default w [] (by omega)]
    simpa using (decodeNat_eq_zero_iff []).2 rfl

private theorem countCheck_frames (dir : Bool) (L : List (List Bool)) (u : List Bool) :
    countCheck dir (L.map delimit).flatten u =
      L.all fun s => decide (u.length ≤ L.count s) == dir := by
  simp [countCheck, undelimitBlocks_flatten_delimit]

/-- On a decoded list of pairs, the frame-multiplicity test on the normalized first numbers says
that the first numbers are pairwise distinct. -/
private theorem countCheck_fstMap {Pw : List Bool} {P : List (ℕ × ℕ)} (h : bitDecode Pw = some P) :
    countCheck false (fstMap Pw) [true, true] = decide (P.map Prod.fst).Nodup := by
  rw [fstMap_eq h]
  change countCheck false ((((P.map Prod.fst).map bitEncode).map delimit).flatten) [true, true] = _
  rw [countCheck_frames]
  have hinj : Function.Injective (bitEncode : ℕ → List Bool) :=
    (BitstringEncoding.toEncoding (α := ℕ)).encode_injective
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← List.nodup_map_iff hinj,
    List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ (P.map Prod.fst).map bitEncode
    · have := h a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    omega

/-- The frames of a raw list, shifted by one, decode to the list shifted by one. -/
private theorem decode_rotate {Pw : List Bool} {p : ℕ × ℕ} {P : List (ℕ × ℕ)}
    (h : bitDecode Pw = some (p :: P)) :
    bitDecode (afterFrame Pw ++ delimit (firstFrame Pw)) = some ((p :: P).rotate 1) := by
  rw [List.rotate_cons_succ, List.rotate_zero]
  obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff Pw (p :: P)).1 h
  cases hf with
  | cons hb hbs =>
    rename_i b bs'
    simp only [List.map_cons, List.flatten_cons, firstFrame_delimit, afterFrame_delimit]
    refine (bitDecode_list_iff _ _).2 ⟨bs' ++ [b], by simp, ?_⟩
    exact List.rel_append hbs (List.Forall₂.cons hb List.Forall₂.nil)

private theorem edgesRaw_eq {Ww Pw : List Bool} {w : List (List ℕ)} {P : List (ℕ × ℕ)}
    (hW : bitDecode Ww = some w) (hP : bitDecode Pw = some P) :
    all2 edgeRaw Ww Pw (afterFrame Pw ++ delimit (firstFrame Pw)) = edgesOk w P := by
  cases P with
  | nil =>
    obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff Pw []).1 hP
    cases hf
    have h₁ : ([] : List Bool) = (([] : List (List Bool)).map delimit).flatten := rfl
    have h₂ : afterFrame [] ++ delimit (firstFrame []) = ([[]].map delimit).flatten := rfl
    simp only [List.map_nil, List.flatten_nil]
    rw [h₂, h₁, all2_frames]
    rfl
  | cons p P =>
    rw [all2_decode hP (decode_rotate hP) (fun x y a b hx hy => by
      obtain ⟨hx₁, hx₂⟩ := decode_pair_fields hx
      obtain ⟨hy₁, -⟩ := decode_pair_fields hy
      rw [edgeRaw, decodeNat_eq_of_decode hx₂, decodeNat_frameAt_frameAt hW,
        decodeNat_eq_of_decode hx₁, decodeNat_eq_of_decode hy₁])]
    simp only [edgesOk, List.isEmpty_cons, Bool.not_false, Bool.true_and]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x c : List Bool} {i : AsymmetricTspInstance} {C : Certificate}
    (hx : bitDecode x = some i) (hc : bitDecode c = some C) : checkRaw x c = check i C := by
  obtain ⟨n, w, B⟩ := i
  obtain ⟨P, s⟩ := C
  obtain ⟨hn, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hW, hB⟩ := decode_pair_fields hx₁
  obtain ⟨hP, hs⟩ := decode_pair_fields hc
  simp only [checkRaw, check, notEmpty_eq, decodeNat_eq_of_decode hn, frameCountEq_decode hW,
    frameCountEq_decode hP, countCheck_fstMap hP, edgesRaw_eq hW hP, sndMap_eq hP, listSum_eq,
    decodeNat_eq_of_decode hs, decodeNat_eq_of_decode hB]
  rw [allF_decode hW (fun b row hb => by rw [frameCountEq_decode hb, decodeNat_eq_of_decode hn]),
    allF_decode hP (fun b p hb => by
      obtain ⟨hb₁, -⟩ := decode_pair_fields hb
      rw [idxRaw, decodeNat_eq_of_decode hb₁, decodeNat_eq_of_decode hn]),
    allF_decode hP (fun b p hb => by
      obtain ⟨hb₁, -⟩ := decode_pair_fields hb
      rw [diagRaw, isEmpty_eq, decodeNat_frameAt_frameAt hW, decodeNat_eq_of_decode hb₁])]

private theorem verify_of_decode {x c : List Bool} {i : AsymmetricTspInstance} {C : Certificate}
    (hx : bitDecode x = some i) (hc : bitDecode c = some C) : verify (x, c) = check i C := by
  simp [verify, hx, hc, checkRaw_eq hx hc]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := AsymmetricTspInstance) x = none) (c : List Bool) :
    verify (x, c) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {c : List Bool}
    (hc : bitDecode (α := Certificate) c = none) (x : List Bool) : verify (x, c) = false := by
  simp [verify, hc]

/-! ### The verifier is polynomial-time -/

private theorem mask_eq (u : List Bool) :
    scan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => [true]) () u =
      u.map (fun _ => true) ++ [true] := by
  induction u <;> simp_all [scan]

private theorem polyListSum {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) : IsPolyTime fun s => listSum (a s) (b s) (c s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hinst : IsPolyTime fun s =>
      delimit (normalizeNat (c s)) ++ (a s ++ delimit (normalizeNat (b s))) :=
    polyPack (hc.comp hn) (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend ha
      ((hb.comp hn).comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit))
  have hmask : IsPolyTime fun s => (a s).map (fun _ => true) ++ [true] := by
    have := ha.comp (polyScan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => [true]) ())
    simpa [Function.comp_def, mask_eq] using this
  have h := (polyPair hinst hmask).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  simpa [Function.comp_def, listSum] using h

private theorem polyCheckRaw {X C : List Bool → List Bool} (hX : IsPolyTime X)
    (hC : IsPolyTime C) : IsPolyTime fun s => checkRaw (X s) (C s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hE := polyIsEmpty
  have hFst : IsPolyTime fstMap := polyFrameMap _ _ _
  have hSnd : IsPolyTime sndMap := polyFrameMap _ _ _
  have hx := hA.comp hF
  have hy := hA.comp hA
  have hLen : IsPolyTime fun s => frameCountEq (firstFrame s) (afterFrame s) :=
    polyFrameCountEq hF hA
  have hIdx : IsPolyTime fun s => idxRaw (firstFrame s) (afterFrame s) := polyNatLt (hA.comp hF) hF
  have hDiag : IsPolyTime fun s => diagRaw (firstFrame s) (afterFrame s) :=
    (polyFrameAt (hA.comp hF) (polyFrameAt (hA.comp hF) hF)).comp hE
  have hEdge : IsPolyTime fun s => edgeRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatEq (hx.comp hA) (polyFrameAt (hy.comp hF) (polyFrameAt (hx.comp hF) hF))
  have hn := hX.comp hF
  have hW := (hX.comp hA).comp hF
  have hB := (hX.comp hA).comp hA
  have hP := hC.comp hF
  have hs := hC.comp hA
  have hcount : IsPolyTime fun s => countCheck false (fstMap (firstFrame (C s))) [true, true] :=
    (polyPair (hP.comp hFst) (polyConst [true, true])).comp (isPolyTime_countCheck false)
  have hrot : IsPolyTime fun s =>
      afterFrame (firstFrame (C s)) ++ delimit (firstFrame (firstFrame (C s))) :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend (hP.comp hA)
      ((hP.comp hF).comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (polyNotB (hn.comp hE))
      (polyFrameCountEq hn hW)) (polyAllF hLen hn hW)) (polyFrameCountEq hn hP))
      (polyAllF hIdx hn hP)) hcount) (polyAllF hDiag hW hP)) (polyAll2 hEdge hW hP hrot))
    (polyListSum (hP.comp hSnd) hs hB)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hC := polyAfterFrame.comp hu
  have hinst : PolyDecodable AsymmetricTspInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)) polyDecodable_nat
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hC)) (polyCheckRaw hX hC)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, c⟩ := q
  have he : bitEncode (x, c) = delimit (bitEncode x) ++ bitEncode c := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate of a tour is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem length_encode_cells_le (cells : List (ℕ × ℕ)) (a : ℕ)
    (h : ∀ q ∈ cells, q.1.size ≤ a ∧ q.2.size ≤ a) :
    (bitEncode cells).length ≤ cells.length * (6 * a + 3) := by
  induction cells with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons q cells ih =>
    have hq := h q (by simp)
    have hc := ih fun q' hq' => h q' (by simp [hq'])
    change (delimit (bitEncode q) ++ bitEncode cells).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul]
    omega

/-- **The certificate of a tour is short.** On an encoding `x` of a well-formed instance, the
certificate of a tour that visits every city once has at most `20 (|x| + 1)²` bits. -/
private theorem length_certificateOf_le {x : List Bool} {i : AsymmetricTspInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {tour : List ℕ} (hnd : tour.Nodup)
    (hlen : tour.length = i.1) (hall : ∀ v < i.1, v ∈ tour) :
    (bitEncode (certificateOf i tour)).length ≤ 20 * (x.length + 1) ^ 2 := by
  obtain ⟨n, w, B⟩ := i
  obtain ⟨nw, x₁, rfl, hn, hx₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Ww, Bw, rfl, hW, hB⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx₁
  set y := (delimit nw ++ (delimit Ww ++ Bw)).length + 1 with hy_def
  have hy : y = 2 * nw.length + 2 * Ww.length + Bw.length + 3 := by
    simp only [hy_def, List.length_append, length_delimit]
    omega
  obtain ⟨-, hwl, -, -⟩ := hw
  dsimp only at hwl hlen hall
  have hnW : n ≤ Ww.length := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hW
    omega
  -- Every entry of the weight matrix has at most `y` bits.
  have hsum := sum_le_of_decode (fun r : List ℕ => (r.map fun v => v.size - 1).sum)
    (fun b r hb => sum_le_of_decode (fun v : ℕ => v.size - 1) (fun q v hq => by
      have := size_decodeNat_le q
      rw [decodeNat_eq_of_decode hq] at this
      omega) hb) hW
  have hentry : ∀ a b : ℕ, ((w.getD a []).getD b 0).size ≤ y := by
    intro a b
    have hrow : ∀ v ∈ w.getD a [], v.size ≤ y := by
      intro v hv
      by_cases ha : a < w.length
      · rw [List.getD_eq_getElem _ _ ha] at hv
        have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun v : ℕ => v.size - 1) hv)
        have h2 := List.le_sum_of_mem (List.mem_map_of_mem
          (f := fun r : List ℕ => (r.map fun v => v.size - 1).sum) (List.getElem_mem ha))
        omega
      · rw [List.getD_eq_default _ _ (by omega)] at hv
        simp at hv
    by_cases hb : b < (w.getD a []).length
    · rw [List.getD_eq_getElem _ _ hb]
      exact hrow _ (List.getElem_mem hb)
    · rw [List.getD_eq_default _ _ (by omega)]
      simp
  have hlt := lt_of_nodup hnd hlen hall
  have hcells : ∀ q ∈ (certificateOf (n, w, B) tour).1, q.1.size ≤ y ∧ q.2.size ≤ y := by
    intro q hq
    simp only [certificateOf, List.mem_map, List.mem_range] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    refine ⟨?_, hentry _ _⟩
    change (tour.getD j 0).size ≤ y
    have h1 : (tour.getD j 0) < n := by
      rw [List.getD_eq_getElem _ _ hj]
      exact hlt _ (List.getElem_mem hj)
    have h2 : (tour.getD j 0).size ≤ tour.getD j 0 := Nat.size_le.2 Nat.lt_two_pow_self
    omega
  have hP := length_encode_cells_le _ y hcells
  have hPlen : (certificateOf (n, w, B) tour).1.length ≤ y := by
    simp only [certificateOf, List.length_map, List.length_range]
    omega
  have hsS : (certificateOf (n, w, B) tour).2.size ≤ y := by
    have h1 := size_decodeNat_le Bw
    rw [decodeNat_eq_of_decode hB] at h1
    have h2 : (certificateOf (n, w, B) tour).2.size ≤ B.size := Nat.size_le_size (Nat.sub_le _ _)
    omega
  change (delimit (bitEncode (certificateOf (n, w, B) tour).1) ++
    bitEncode (certificateOf (n, w, B) tour).2).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hy1 : 1 ≤ y := by omega
  have e1 : (certificateOf (n, w, B) tour).1.length * (6 * y + 3) ≤ y * (6 * y + 3) :=
    Nat.mul_le_mul_right _ hPlen
  have e2 : y ≤ y * y := Nat.le_mul_of_pos_right _ hy1
  nlinarith

/-- **TRAVELING SALESPERSON (ASYMMETRIC) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem asymmetricTsp_mem_NP :
    asymmetricTspDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := AsymmetricTspInstance) x with
  | none =>
    simp [asymmetricTspDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [asymmetricTspDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, tour, hnd, hlen, hall, hB⟩
      refine ⟨bitEncode (certificateOf i tour), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hw hnd hlen hall
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hnd hlen hall hB
    · rintro ⟨c, -, hv⟩
      cases hc : bitDecode (α := Certificate) c with
      | none => simp [verify_of_decode_none_right hc] at hv
      | some C =>
        rw [verify_of_decode hx hc] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.AsymmetricTsp
