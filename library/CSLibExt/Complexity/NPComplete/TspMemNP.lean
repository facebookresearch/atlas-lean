/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TspDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.SSVerifierSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# TRAVELING SALESPERSON (SYMMETRIC) belongs to NP

A certificate is a list `P` of pairs `(t, c)`, the cities `t` of a tour in order, each with the
weight `c` of the edge from it to the next city of the tour (from the last city back to the first),
and a slack `S`. The check `check i (P, S)` asks that the instance `(n, w, B)` has `n > 0` and a
matrix `w` of `n` rows of `n` entries, that `P` lists `n` distinct cities below `n`, that `w` is
symmetric and has zero diagonal at the listed cities, that the weight of each pair of `P` is the
entry of `w` at its city and the city of the next pair (the next pair of the last one being the
first one), and that the weights and the slack sum to `B`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a tour
  of length at most `B` (`n` distinct cities below `n` are all the cities below `n`, so the checks
  at the listed cities cover the whole matrix, and the weights of `P` sum to the length of the tour
  of its cities), and a well-formed instance passes the certificate of each tour of length at most
  `B`: the tour with the weights of its edges, and `B` minus the length of the tour.
* The certificate is short: on a bit string `x` that decodes to a well-formed instance, the
  canonical encoding of the certificate of a tour of length at most `B` has at most
  `20 (|x| + 1)²` bits (`length_encode_le`), since `n ≤ |x|` and every weight and the slack are at
  most `B`.
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`. Entries of the matrix are read with
  `frameAt` at binary cities, and the consecutive pairs by `all2` on the list of pairs and its
  rotation (the first frame moved to the end). Repeated cities are found by the frame-multiplicity
  check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` once every city is normalized
  (`Cslib.Complexity.FramedCNF.normalizeNat`) by a finite-state scan mapped over the frames
  (`Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap`). The sum is checked by the SUBSET-SUM
  verifier `Cslib.Complexity.Karp.SSVerify.ssCheck` with every number chosen. `checkRaw_eq`
  relates the raw check to `check`, and `polyVerify` says that `verify` is polynomial-time.
* `tsp_mem_NP`: TRAVELING SALESPERSON (SYMMETRIC) belongs to NP.

## Implementation notes

Several private declarations are copied or adapted from other modules.

* The decoded check, its raw form and the verifier (`check_sound`, `check_complete`,
  `checkRaw_eq`, `verify`, `verify_of_decode`, `verify_of_decode_none_left`,
  `verify_of_decode_none_right`, `polyCheckRaw`, `polyVerify`, `length_encode_le` and the proof of
  `tsp_mem_NP`) follow `ConjunctiveBooleanQueryMemNP.lean`; `size_decodeNat_le` is a copy of its
  private lemma of that name, and `length_encode_pairs_le` adapts the statement of its private
  lemma of that name.
* `natStep`, `natFinish`, `scan_nat_aux` and `scan_nat` are copies of the private declarations of
  those names in `KAnonymityMemNP.lean`; `sumRaw`, `sumRaw_eq`, `allTrue`, `allTrue_eq`,
  `ssCheck_allTrue` and `polySumRaw` are adapted from its private `guardSS`, `guard`, `guard_iff`
  and `polyGuard`, and `countCheck_encode` and `countCheck_fst` from its private `canon_iff` and
  `countCheck_frames`.
* The proofs that split a decoded raw list into its frames (in `frameMap_decode`, `frameAt_of_le`,
  `decode_rotRaw` and the empty case of `costRaw_eq`) follow the private `blocks_of_decode` of
  `FrameLoop.lean`, and `mem_of_nodup` and `lt_of_mem_of_length` adapt the permutation argument
  of `tour_four` in the tests of `TspDefs.lean`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tsp

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan polyAppend polyDelimit polyPair)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: a list of pairs of natural numbers, read as the cities of a tour, each with the
weight of the edge from it to the next city of the tour, and a natural number, read as a slack. -/
private abbrev Certificate := List (ℕ × ℕ) × ℕ

/-- Whether, in a nonempty list of pairs, the second entry of every pair is the entry of `w` at the
row given by the first entry of that pair and the column given by the first entry of the next pair
(read as `0` when `w` has no such entry), the next pair of the last one being the first one;
`false` on the empty list. -/
private def costsOk (w : List (List ℕ)) : List (ℕ × ℕ) → Bool
  | [] => false
  | a :: t => ((a :: t).zip (t ++ [a])).all fun pq =>
      decide (pq.1.2 = (w.getD pq.1.1 []).getD pq.2.1 0)

/-- The check of a certificate against a decoded instance. -/
private def check (i : TspInstance) (c : Certificate) : Bool :=
  decide (0 < i.1) && decide (i.2.1.length = i.1) &&
    i.2.1.all (fun row => decide (row.length = i.1)) && decide (c.1.length = i.1) &&
    c.1.all (fun p => decide (p.1 < i.1)) && decide (c.1.map Prod.fst).Nodup &&
    c.1.all (fun p => c.1.all fun q =>
      decide ((i.2.1.getD p.1 []).getD q.1 0 = (i.2.1.getD q.1 []).getD p.1 0)) &&
    c.1.all (fun p => decide ((i.2.1.getD p.1 []).getD p.1 0 = 0)) && costsOk i.2.1 c.1 &&
    decide ((c.1.map Prod.snd).sum + c.2 = i.2.2)

/-- On a nonempty list `P` of pairs, `costsOk` says that, for every index `j` of `P`, the second
entry of the pair at `j` is the entry of `w` (read as `0` when there is none) at the row and the
column given by the first entries of the pairs at `j` and at `(j + 1) mod |P|`. -/
private theorem costsOk_iff (w : List (List ℕ)) {P : List (ℕ × ℕ)} (hP : P ≠ []) :
    costsOk w P = true ↔ ∀ j < P.length, (P.map Prod.snd).getD j 0 =
      (w.getD ((P.map Prod.fst).getD j 0) []).getD ((P.map Prod.fst).getD ((j + 1) % P.length) 0)
        0 := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hP
  -- The entry of `t ++ [a]` at `j` follows the entry of `a :: t` at `j`, cyclically.
  have hnext (j : ℕ) (hj : j < (t ++ [a]).length) :
      (t ++ [a])[j] = (a :: t)[(j + 1) % (a :: t).length]'(Nat.mod_lt _ (by simp)) := by
    have hr : (a :: t).rotate 1 = t ++ [a] := by simp [List.rotate_cons_succ]
    have hj' : j < ((a :: t).rotate 1).length := by rwa [hr]
    rw [← List.getElem_rotate _ _ _ hj']
    exact List.getElem_of_eq hr.symm hj
  have hfst (j : ℕ) (hj : j < (a :: t).length) :
      ((a :: t).map Prod.fst).getD j 0 = ((a :: t)[j]).1 := by
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  have hsnd (j : ℕ) (hj : j < (a :: t).length) :
      ((a :: t).map Prod.snd).getD j 0 = ((a :: t)[j]).2 := by
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  have hmod (j : ℕ) : (j + 1) % (a :: t).length < (a :: t).length := Nat.mod_lt _ (by simp)
  simp only [costsOk, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h j hj
    have hj' : j < ((a :: t).zip (t ++ [a])).length := by simpa using hj
    have hp := h _ (List.getElem_mem hj')
    rw [List.getElem_zip] at hp
    rw [hsnd j hj, hfst j hj, hfst _ (hmod j), hp, hnext j (by simpa using hj)]
  · intro h p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hj' : j < (a :: t).length := by simp at hj ⊢; omega
    have hq := h j hj'
    rw [hsnd j hj', hfst j hj', hfst _ (hmod j)] at hq
    rw [List.getElem_zip, hq, hnext j (by simp at hj ⊢; omega)]

/-- When `costsOk w P` holds, the tour length with respect to `w` of the list of the first entries
of `P` is the sum of the second entries of `P`. -/
private theorem tourLength_eq_sum (w : List (List ℕ)) {P : List (ℕ × ℕ)}
    (h : costsOk w P = true) : TourLength w (P.map Prod.fst) = (P.map Prod.snd).sum := by
  have hP : P ≠ [] := by
    rintro rfl
    simp [costsOk] at h
  have hc := (costsOk_iff w hP).mp h
  rw [TourLength, List.length_map]
  conv_rhs => rw [← Cslib.Complexity.Karp.EmitClique.map_getD_range (P.map Prod.snd) 0,
    List.length_map]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  rw [hc j (List.mem_range.mp hj)]

/-- A list of `n` distinct numbers below `n` contains every number below `n`. -/
private theorem mem_of_nodup {t : List ℕ} {n : ℕ} (hnd : t.Nodup) (hlen : t.length = n)
    (hlt : ∀ v ∈ t, v < n) : ∀ v < n, v ∈ t := by
  have hperm : t.Perm (List.range n) :=
    (List.subperm_of_subset hnd fun u hu => List.mem_range.mpr (hlt u hu)).perm_of_length_le
      (by simp [hlen])
  exact fun v hv => hperm.mem_iff.mpr (List.mem_range.mpr hv)

/-- A list of `n` numbers that contains every number below `n` contains only numbers below
`n`. -/
private theorem lt_of_mem_of_length {t : List ℕ} {n : ℕ} (hlen : t.length = n)
    (hall : ∀ v < n, v ∈ t) : ∀ v ∈ t, v < n := by
  have hperm : (List.range n).Perm t :=
    (List.subperm_of_subset List.nodup_range fun v hv =>
      hall v (List.mem_range.mp hv)).perm_of_length_le (by simp [hlen])
  exact fun v hv => List.mem_range.mp (hperm.mem_iff.mpr hv)

/-- **Soundness.** A passing certificate gives a well-formed instance with a tour whose length is
at most the bound. -/
private theorem check_sound {i : TspInstance} {c : Certificate} (h : check i c = true) :
    WellFormed i ∧ TspFeasible i := by
  obtain ⟨n, w, B⟩ := i
  obtain ⟨P, S⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hw⟩, hrows⟩, hlen⟩, hlt⟩, hnd⟩, hsym⟩, hdiag⟩, hcost⟩, hsum⟩ := h
  have hlen' : (P.map Prod.fst).length = n := by rw [List.length_map, hlen]
  have hlt' : ∀ v ∈ P.map Prod.fst, v < n := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    exact hlt p hp
  have hcov := mem_of_nodup hnd hlen' hlt'
  -- Every city below `n` is the first entry of a pair of `P`.
  have hpair : ∀ v < n, ∃ p ∈ P, p.1 = v := fun v hv => List.mem_map.mp (hcov v hv)
  refine ⟨⟨hn, hw, hrows, fun a ha b hb => ?_, fun a ha => ?_⟩,
    P.map Prod.fst, hnd, hlen', hcov, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hpair a ha
    obtain ⟨q, hq, rfl⟩ := hpair b hb
    exact hsym p hp q hq
  · obtain ⟨p, hp, rfl⟩ := hpair a ha
    exact hdiag p hp
  · change TourLength w (P.map Prod.fst) ≤ B
    rw [tourLength_eq_sum w hcost]
    omega

/-- For a list `t` of cities, the entry of `w` (read as `0` when there is none) at the row given by
each city of `t` and the column given by the next city of `t`, in the order of `t`, the next city
of the last one being the first one: the weights of the edges of the tour `t`. -/
private def costList (w : List (List ℕ)) (t : List ℕ) : List ℕ :=
  (List.range t.length).map fun j =>
    (w.getD (t.getD j 0) []).getD (t.getD ((j + 1) % t.length) 0) 0

/-- The pairs of the certificate of a tour `t`: each city of `t` with the weight of the edge from
it to the next city. -/
private def certOf (w : List (List ℕ)) (t : List ℕ) : List (ℕ × ℕ) := t.zip (costList w t)

private theorem length_costList (w : List (List ℕ)) (t : List ℕ) :
    (costList w t).length = t.length := by
  simp [costList]

private theorem map_fst_certOf (w : List (List ℕ)) (t : List ℕ) :
    (certOf w t).map Prod.fst = t :=
  List.map_fst_zip (by rw [length_costList])

private theorem map_snd_certOf (w : List (List ℕ)) (t : List ℕ) :
    (certOf w t).map Prod.snd = costList w t :=
  List.map_snd_zip (by rw [length_costList])

/-- **Completeness.** A well-formed instance passes the certificate of each tour whose length is
at most the bound: the tour with the weights of its edges, and the bound minus the length of the
tour. -/
private theorem check_complete {i : TspInstance} (hw : WellFormed i) {t : List ℕ}
    (hnd : t.Nodup) (hlen : t.length = i.1) (hall : ∀ v < i.1, v ∈ t)
    (hle : TourLength i.2.1 t ≤ i.2.2) :
    check i (certOf i.2.1 t, i.2.2 - TourLength i.2.1 t) = true := by
  obtain ⟨n, w, B⟩ := i
  obtain ⟨hn, hwl, hrows, hsym, hdiag⟩ := hw
  dsimp only at hlen hall hle hn hwl hrows hsym hdiag ⊢
  have hlt := lt_of_mem_of_length hlen hall
  have hfst := map_fst_certOf w t
  have hcl : (certOf w t).length = t.length := by rw [← List.length_map Prod.fst, hfst]
  have hmem : ∀ p ∈ certOf w t, p.1 < n := fun p hp =>
    hlt _ (hfst ▸ List.mem_map_of_mem hp)
  have hne : certOf w t ≠ [] := by
    intro h0
    rw [h0, List.length_nil] at hcl
    omega
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hwl⟩, hrows⟩, hcl.trans hlen⟩, hmem⟩, by rw [hfst]; exact hnd⟩,
    fun p hp q hq => hsym _ (hmem p hp) _ (hmem q hq)⟩, fun p hp => hdiag _ (hmem p hp)⟩, ?_⟩, ?_⟩
  · rw [costsOk_iff w hne, map_snd_certOf, hfst, hcl]
    intro j hj
    rw [costList, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
      List.getElem_range]
  · rw [map_snd_certOf]
    change TourLength w t + (B - TourLength w t) = B
    omega

/-! ### Finite-state scans that normalize binary payloads -/

/-- The step of the scan that normalizes a binary payload: it copies the bit read and records it
as the last bit read. -/
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

/-- The final output of the scan that normalizes a binary payload: `true` when the last bit read
is `false`, and nothing otherwise. -/
private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

/-- Started in the state `q`, the normalizing scan copies a payload `p` and appends `true` when the
last bit of `p`, or the bit recorded in `q` when `p` is empty, is `false`. -/
private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

/-- The scan sends a binary payload to its normalization. -/
private theorem scan_nat (p : List Bool) : scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

/-- The step of the scan that keeps the normalized first field of a raw pair `delimit p ++ r`. The
state records whether the first frame is over, whether a payload bit of the first frame is due,
and the last payload bit read. -/
private def fstStep : Bool × Bool × Option Bool → Bool → (Bool × Bool × Option Bool) × List Bool
  | (true, s, l), _ => ((true, s, l), [])
  | (false, true, _), b => ((false, false, some b), [b])
  | (false, false, l), true => ((false, true, l), [])
  | (false, false, l), false => ((true, false, l), natFinish l)

/-- After the first frame, the scan that keeps the first field writes nothing. -/
private theorem scan_fst_after (s : Bool) (l : Option Bool) (r : List Bool) :
    scan fstStep (fun _ => []) (true, s, l) r = [] := by
  induction r with
  | nil => rfl
  | cons b r ih => simpa [scan, fstStep] using ih

/-- Started in the state `(false, false, l)` on `delimit p ++ r`, the scan that keeps the first
field writes the output of the normalizing scan of `p` started in the state `l`. -/
private theorem scan_fst_frame (p r : List Bool) (l : Option Bool) :
    scan fstStep (fun _ => []) (false, false, l) (delimit p ++ r) =
      scan natStep natFinish l p := by
  induction p generalizing l with
  | nil => simp [delimit, scan, fstStep, scan_fst_after]
  | cons b p ih =>
    simp only [delimit, List.cons_append, scan, fstStep, natStep, ih, List.nil_append]

/-- The scan that keeps the first field sends a raw pair that decodes to `a` to the canonical
encoding of the first entry of `a`. -/
private theorem scan_fst {e : List Bool} {a : ℕ × ℕ} (h : bitDecode e = some a) :
    scan fstStep (fun _ => []) (false, false, none) e = encodeNat a.1 := by
  obtain ⟨u, v⟩ := a
  obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts h
  rw [scan_fst_frame, scan_nat, normalizeNat_eq_encode_decode, Option.some.inj hp]

/-- The step of the scan that keeps the normalized second field of a raw pair `delimit p ++ r`. The
state records whether the first frame is over, whether a payload bit of the first frame is due,
and the last bit read of the second field. -/
private def sndStep : Bool × Bool × Option Bool → Bool → (Bool × Bool × Option Bool) × List Bool
  | (true, _, _), b => ((true, false, some b), [b])
  | (false, true, l), _ => ((false, false, l), [])
  | (false, false, l), true => ((false, true, l), [])
  | (false, false, _), false => ((true, false, none), [])

/-- The final output of the scan that keeps the second field: after the first frame, the final
output of the normalizing scan; nothing otherwise. -/
private def sndFinish : Bool × Bool × Option Bool → List Bool
  | (true, _, l) => natFinish l
  | (false, _, _) => []

/-- After the first frame, the scan that keeps the second field runs as the normalizing scan. -/
private theorem scan_snd_after (s : Bool) (l : Option Bool) (r : List Bool) :
    scan sndStep sndFinish (true, s, l) r = scan natStep natFinish l r := by
  induction r generalizing s l with
  | nil => rfl
  | cons b r ih => simp only [scan, sndStep, natStep, ih]

/-- Started in the state `(false, false, l)` on `delimit p ++ r`, the scan that keeps the second
field writes the output of the normalizing scan of `r`. -/
private theorem scan_snd_frame (p r : List Bool) (l : Option Bool) :
    scan sndStep sndFinish (false, false, l) (delimit p ++ r) = scan natStep natFinish none r := by
  induction p generalizing l with
  | nil => simp [delimit, scan, sndStep, scan_snd_after]
  | cons b p ih => simp only [delimit, List.cons_append, scan, sndStep, ih, List.nil_append]

/-- The scan that keeps the second field sends a raw pair that decodes to `a` to the canonical
encoding of the second entry of `a`. -/
private theorem scan_snd {e : List Bool} {a : ℕ × ℕ} (h : bitDecode e = some a) :
    scan sndStep sndFinish (false, false, none) e = encodeNat a.2 := by
  obtain ⟨u, v⟩ := a
  obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts h
  rw [scan_snd_frame, scan_nat, normalizeNat_eq_encode_decode, Option.some.inj hr]

/-- Mapping a scan over the frames of a raw list that decodes to `as`, when the scan sends every
payload that decodes to an element `a` to `g a`, gives the concatenated self-delimiting forms of
the `g a`, in order. -/
private theorem frameMap_decode {α Q : Type} [BitstringEncoding α]
    {step : Q → Bool → Q × List Bool} {finish : Q → List Bool} {q₀ : Q} {g : α → List Bool}
    (hs : ∀ p a, bitDecode (α := α) p = some a → scan step finish q₀ p = g a)
    {x : List Bool} {as : List α} (h : bitDecode x = some as) :
    FrameMap.frameMap step finish q₀ x = (as.map fun a => delimit (g a)).flatten := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hb, FrameMap.frameMap_frames]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hb hm
  induction hf with
  | nil => rfl
  | cons hba _ ih => simp only [List.map_cons, List.flatten_cons, hs _ _ hba, ih]

/-- On the canonical encoding of a list, the frame-multiplicity check that asks every frame to occur
fewer than two times accepts exactly when the list has no repetition. -/
private theorem countCheck_encode {α : Type} [BitstringEncoding α] (l : List α) :
    FrameCount.countCheck false (bitEncode l) [true, true] = true ↔ l.Nodup := by
  have hinj : Function.Injective (bitEncode : α → List Bool) :=
    (BitstringEncoding.toEncoding (α := α)).encode_injective
  change FrameCount.countCheck false ((l.map bitEncode).map delimit).flatten [true, true] = _ ↔ _
  simp only [FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  rw [← List.nodup_map_iff hinj, List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ l.map bitEncode
    · have := h a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    omega

/-- On a raw list `Pw` that decodes to `P`, the frame-multiplicity check on the normalized first
fields of the frames of `Pw` accepts exactly when the first entries of `P` have no repetition. -/
private theorem countCheck_fst {Pw : List Bool} {P : List (ℕ × ℕ)} (hP : bitDecode Pw = some P) :
    FrameCount.countCheck false (FrameMap.frameMap fstStep (fun _ => []) (false, false, none) Pw)
      [true, true] = decide (P.map Prod.fst).Nodup := by
  have he : FrameMap.frameMap fstStep (fun _ => []) (false, false, none) Pw =
      bitEncode (P.map Prod.fst) := by
    rw [frameMap_decode (fun _ _ => scan_fst) hP]
    change _ = (((P.map Prod.fst).map bitEncode).map delimit).flatten
    simp [List.map_map, Function.comp_def]
  rw [he, Bool.eq_iff_iff, countCheck_encode, decide_eq_true_iff]

/-! ### The sum of the weights -/

/-- The self-delimiting form of the normalized payload `B`, then the output of the scan that keeps
the normalized second field of a pair, run on the payload of each frame of `Pw` and framed again,
then the self-delimiting form of the normalized payload `S`: when `B`, the frames of `Pw` and `S`
decode, a raw SUBSET-SUM instance whose target is the number that `B` encodes. -/
private def sumRaw (B Pw S : List Bool) : List Bool :=
  delimit (normalizeNat B) ++ FrameMap.frameMap sndStep sndFinish (false, false, none) Pw ++
    delimit (normalizeNat S)

/-- On payloads that decode to `B`, `P` and `S`, the raw SUBSET-SUM instance is the canonical
encoding of the instance whose numbers are the second entries of `P` followed by `S`, with target
`B`. -/
private theorem sumRaw_eq {Bw Pw Sw : List Bool} {B S : ℕ} {P : List (ℕ × ℕ)}
    (hB : bitDecode (α := ℕ) Bw = some B) (hP : bitDecode Pw = some P)
    (hS : bitDecode (α := ℕ) Sw = some S) :
    sumRaw Bw Pw Sw = Cslib.Complexity.Karp.encodeSS (P.map Prod.snd ++ [S]) B := by
  rw [sumRaw, frameMap_decode (fun _ _ => scan_snd) hP, normalizeNat_eq_encode_decode,
    normalizeNat_eq_encode_decode, Option.some.inj hB, Option.some.inj hS,
    Cslib.Complexity.Karp.encodeSS]
  simp [List.flatMap_def, List.map_map, Function.comp_def]

/-- A mask of `true` bits, one for each bit of its input. -/
private def allTrue : List Bool → List Bool :=
  scan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => []) ()

private theorem allTrue_eq (u : List Bool) : allTrue u = List.replicate u.length true := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [List.length_cons, List.replicate_succ, ← ih]
    rfl

/-- On the canonical encoding of a SUBSET-SUM instance, the SUBSET-SUM verifier with every number
chosen accepts exactly when the numbers sum to the target. -/
private theorem ssCheck_allTrue (as : List ℕ) (B : ℕ) :
    Cslib.Complexity.Karp.SSVerify.ssCheck (Cslib.Complexity.Karp.encodeSS as B)
      (allTrue (Cslib.Complexity.Karp.encodeSS as B)) = decide (as.sum = B) := by
  have hl : as.length ≤ (Cslib.Complexity.Karp.encodeSS as B).length := by
    have := Cslib.Complexity.Karp.SSVerify.length_le_flatMap as
    rw [Cslib.Complexity.Karp.encodeSS, List.length_append]
    omega
  rw [allTrue_eq, Bool.eq_iff_iff, decide_eq_true_iff,
    Cslib.Complexity.Karp.SSVerify.ssCheck_encode, Cslib.Complexity.SSVerifierSum.pick_all _ _ hl]

/-! ### The check on raw bit strings -/

/-- The payload of the frame at the binary index `b` of the payload of the frame at the binary
index `a` of `W`, each empty when there is no such frame: the entry of a raw matrix `W` at row `a`
and column `b`. -/
private def entryRaw (W a b : List Bool) : List Bool := frameAt b (frameAt a W)

/-- On a raw list that decodes to `as`, the frame at a binary index that is not below the length of
`as` is empty. -/
private theorem frameAt_of_le {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) {j : List Bool} (hj : as.length ≤ decodeNat j) :
    frameAt j x = [] := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hl := length_eq_of_mapM_eq_some bitDecode hm
  simp only [frameAt, hb]
  exact List.getD_eq_default _ _ (by omega)

/-- On a raw matrix `W` that decodes to `w`, the raw entry at the binary numbers `a` and `b`
decodes to the entry of `w` at the row and the column given by their values, read as `0` when `w`
has no such entry. -/
private theorem decodeNat_entryRaw {W : List Bool} {w : List (List ℕ)} (hW : bitDecode W = some w)
    (a b : List Bool) :
    decodeNat (entryRaw W a b) = (w.getD (decodeNat a) []).getD (decodeNat b) 0 := by
  unfold entryRaw
  by_cases ha : decodeNat a < w.length
  · have hr := frameAt_decode hW ha
    rw [List.getD_eq_getElem _ _ ha]
    by_cases hb : decodeNat b < w[decodeNat a].length
    · rw [List.getD_eq_getElem _ _ hb]
      exact Option.some.inj (frameAt_decode hr hb)
    · rw [frameAt_of_le hr (by omega),
        List.getD_eq_default w[decodeNat a] 0 (show w[decodeNat a].length ≤ decodeNat b by omega)]
      rfl
  · rw [frameAt_of_le hW (by omega),
      List.getD_eq_default w [] (show w.length ≤ decodeNat a by omega)]
    rfl

/-- For `y = delimit p ++ r`, the bit string `r ++ delimit p`: the first frame of `y` moved to the
end. -/
private def rotRaw (y : List Bool) : List Bool := afterFrame y ++ delimit (firstFrame y)

/-- The rotation `rotRaw y` of a raw list `y` that decodes to `a :: t` decodes to `t ++ [a]`. -/
private theorem decode_rotRaw {α : Type} [BitstringEncoding α] {y : List Bool} {a : α}
    {t : List α} (hy : bitDecode (α := List α) y = some (a :: t)) :
    bitDecode (α := List α) (rotRaw y) = some (t ++ [a]) := by
  change (undelimitBlocks y).bind (List.mapM bitDecode) = some (a :: t) at hy
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hy
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  cases hf with
  | cons hpa hrest =>
    rename_i p ps
    have hr : rotRaw y = ((ps ++ [p]).map delimit).flatten := by
      rw [blocks_decode_sound hb]
      simp [rotRaw]
    change (undelimitBlocks (rotRaw y)).bind (List.mapM bitDecode) = _
    rw [hr, undelimitBlocks_flatten_delimit]
    exact List.mapM_eq_some_iff_forall₂.mpr
      (List.rel_append hrest (List.Forall₂.cons hpa List.Forall₂.nil))

/-- Whether the city of the pair `p` is below `N`, both read as binary numbers; read on
`delimit N ++ p`. -/
private def cityOkRaw (N p : List Bool) : Bool := decide (decodeNat (firstFrame p) < decodeNat N)

/-- Whether the entries of the raw matrix `W` at `(a, b)` and at `(b, a)` decode to the same
number, for `b` the city of the pair `q`; read on `delimit (delimit W ++ a) ++ q`. -/
private def symInnerRaw (c q : List Bool) : Bool :=
  decide (decodeNat (entryRaw (firstFrame c) (afterFrame c) (firstFrame q)) =
    decodeNat (entryRaw (firstFrame c) (firstFrame q) (afterFrame c)))

/-- Whether `Pw` is a sequence of complete frames and, for `a` the city of the pair `p` and `b` the
city of each frame of `Pw`, the entries of the raw matrix `W` at `(a, b)` and at `(b, a)` decode to
the same number; read on `delimit (delimit W ++ Pw) ++ p`. -/
private def symRaw (c p : List Bool) : Bool :=
  allF symInnerRaw (delimit (firstFrame c) ++ firstFrame p) (afterFrame c)

/-- Whether the entry of the raw matrix `W` at `(a, a)` decodes to `0`, for `a` the city of the
pair `p`; read on `delimit W ++ p`. -/
private def diagRaw (W p : List Bool) : Bool :=
  decide (decodeNat (entryRaw W (firstFrame p) (firstFrame p)) = decodeNat [])

/-- Whether the weight of the pair `p` and the entry of the raw matrix `W` at the city of `p` and
the city of the pair `q` decode to the same number; read on `delimit W ++ delimit p ++ q`. -/
private def costRaw (W p q : List Bool) : Bool :=
  decide (decodeNat (afterFrame p) = decodeNat (entryRaw W (firstFrame p) (firstFrame q)))

/-- The check on a raw instance `x` and a raw certificate `y`. -/
private def checkRaw (x y : List Bool) : Bool :=
  decide (decodeNat [] < decodeNat (firstFrame x)) &&
    frameCountEq (firstFrame x) (firstFrame (afterFrame x)) &&
    allF frameCountEq (firstFrame x) (firstFrame (afterFrame x)) &&
    frameCountEq (firstFrame x) (firstFrame y) && allF cityOkRaw (firstFrame x) (firstFrame y) &&
    FrameCount.countCheck false
      (FrameMap.frameMap fstStep (fun _ => []) (false, false, none) (firstFrame y)) [true, true] &&
    allF symRaw (delimit (firstFrame (afterFrame x)) ++ firstFrame y) (firstFrame y) &&
    allF diagRaw (firstFrame (afterFrame x)) (firstFrame y) &&
    all2 costRaw (firstFrame (afterFrame x)) (firstFrame y) (rotRaw (firstFrame y)) &&
    Cslib.Complexity.Karp.SSVerify.ssCheck
      (sumRaw (afterFrame (afterFrame x)) (firstFrame y) (afterFrame y))
      (allTrue (sumRaw (afterFrame (afterFrame x)) (firstFrame y) (afterFrame y)))

/-- **The verifier.** The instance and the certificate decode, and the raw check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := TspInstance) q.1).isSome && (bitDecode (α := Certificate) q.2).isSome &&
    checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

/-- On a raw list of pairs that decodes to `P` and a raw matrix that decodes to `w`, the raw check
of the weights is `costsOk w P`. -/
private theorem costRaw_eq {Ww Pw : List Bool} {w : List (List ℕ)} {P : List (ℕ × ℕ)}
    (hW : bitDecode Ww = some w) (hP : bitDecode Pw = some P) :
    all2 costRaw Ww Pw (rotRaw Pw) = costsOk w P := by
  cases P with
  | nil =>
    have hP0 : Pw = [] := by
      change (undelimitBlocks Pw).bind (List.mapM bitDecode) = some [] at hP
      obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hP
      have hl := length_eq_of_mapM_eq_some bitDecode hm
      have hbs : bs = [] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
      rw [blocks_decode_sound hb, hbs]
      rfl
    subst hP0
    rfl
  | cons a t =>
    rw [all2_decode (Q := fun p q => decide (p.2 = (w.getD p.1 []).getD q.1 0)) hP
      (decode_rotRaw hP) fun u v p q hu hv => ?_]
    · simp [costsOk]
    · obtain ⟨hu₁, hu₂⟩ := decode_pair_fields hu
      obtain ⟨hv₁, -⟩ := decode_pair_fields hv
      simp only [costRaw, decodeNat_entryRaw hW, Option.some.inj hu₁, Option.some.inj hu₂,
        Option.some.inj hv₁]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x y : List Bool} {i : TspInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hy : bitDecode y = some c) : checkRaw x y = check i c := by
  obtain ⟨n, w, B⟩ := i
  obtain ⟨P, S⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hW, hB⟩ := decode_pair_fields hx₁
  obtain ⟨hP, hS⟩ := decode_pair_fields hy
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have h0 : decodeNat [] = 0 := rfl
  have hrows : allF frameCountEq (firstFrame x) (firstFrame (afterFrame x)) =
      w.all fun row => decide (row.length = n) := by
    rw [allF_decode hW (Q := fun row => decide (row.length = n))]
    intro r row hr
    rw [frameCountEq_decode hr, en]
  have hcities : allF cityOkRaw (firstFrame x) (firstFrame y) =
      P.all fun p => decide (p.1 < n) := by
    rw [allF_decode hP (Q := fun p => decide (p.1 < n))]
    intro p a hp
    obtain ⟨hp₁, -⟩ := decode_pair_fields hp
    simp only [cityOkRaw, Option.some.inj hp₁, en]
  have hsym : allF symRaw (delimit (firstFrame (afterFrame x)) ++ firstFrame y) (firstFrame y) =
      P.all fun p => P.all fun q =>
        decide ((w.getD p.1 []).getD q.1 0 = (w.getD q.1 []).getD p.1 0) := by
    rw [allF_decode hP (Q := fun p => P.all fun q =>
      decide ((w.getD p.1 []).getD q.1 0 = (w.getD q.1 []).getD p.1 0))]
    intro p a hp
    obtain ⟨hp₁, -⟩ := decode_pair_fields hp
    simp only [symRaw, firstFrame_delimit, afterFrame_delimit]
    rw [allF_decode hP (Q := fun q =>
      decide ((w.getD a.1 []).getD q.1 0 = (w.getD q.1 []).getD a.1 0))]
    intro q b hq
    obtain ⟨hq₁, -⟩ := decode_pair_fields hq
    simp only [symInnerRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_entryRaw hW,
      Option.some.inj hp₁, Option.some.inj hq₁]
  have hdiag : allF diagRaw (firstFrame (afterFrame x)) (firstFrame y) =
      P.all fun p => decide ((w.getD p.1 []).getD p.1 0 = 0) := by
    rw [allF_decode hP (Q := fun p => decide ((w.getD p.1 []).getD p.1 0 = 0))]
    intro p a hp
    obtain ⟨hp₁, -⟩ := decode_pair_fields hp
    simp only [diagRaw, decodeNat_entryRaw hW, Option.some.inj hp₁, h0]
  have hss : Cslib.Complexity.Karp.SSVerify.ssCheck
      (sumRaw (afterFrame (afterFrame x)) (firstFrame y) (afterFrame y))
      (allTrue (sumRaw (afterFrame (afterFrame x)) (firstFrame y) (afterFrame y))) =
        decide ((P.map Prod.snd).sum + S = B) := by
    rw [sumRaw_eq hB hP hS, ssCheck_allTrue, List.sum_append, List.sum_singleton]
  simp only [checkRaw, check, h0, en, frameCountEq_decode hW, frameCountEq_decode hP, hrows,
    hcities, countCheck_fst hP, hsym, hdiag, costRaw_eq hW hP, hss]

private theorem verify_of_decode {x y : List Bool} {i : TspInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hy : bitDecode y = some c) : verify (x, y) = check i c := by
  simp [verify, hx, hy, checkRaw_eq hx hy]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := TspInstance) x = none) (y : List Bool) : verify (x, y) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {y : List Bool}
    (hy : bitDecode (α := Certificate) y = none) (x : List Bool) : verify (x, y) = false := by
  simp [verify, hy]

/-! ### The verifier is polynomial-time -/

private theorem polyEntryRaw {W a b : List Bool → List Bool} (hW : IsPolyTime W)
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime fun s => entryRaw (W s) (a s) (b s) :=
  polyFrameAt hb (polyFrameAt ha hW)

private theorem polySumRaw {B Pw S : List Bool → List Bool} (hB : IsPolyTime B)
    (hP : IsPolyTime Pw) (hS : IsPolyTime S) : IsPolyTime fun s => sumRaw (B s) (Pw s) (S s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  exact polyAppend (polyAppend ((hB.comp hn).comp polyDelimit)
    (hP.comp (FrameMap.polyFrameMap _ _ _))) ((hS.comp hn).comp polyDelimit)

private theorem polyCheckRaw {X Y : List Bool → List Bool} (hX : IsPolyTime X)
    (hY : IsPolyTime Y) : IsPolyTime fun s => checkRaw (X s) (Y s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hCity : IsPolyTime fun s => cityOkRaw (firstFrame s) (afterFrame s) :=
    polyNatLt (hA.comp hF) hF
  have hSymInner : IsPolyTime fun s => symInnerRaw (firstFrame s) (afterFrame s) :=
    polyNatEq (polyEntryRaw (hF.comp hF) (hF.comp hA) (hA.comp hF))
      (polyEntryRaw (hF.comp hF) (hA.comp hF) (hF.comp hA))
  have hSym : IsPolyTime fun s => symRaw (firstFrame s) (afterFrame s) :=
    polyAllF hSymInner (polyPack (hF.comp hF) (hA.comp hF)) (hF.comp hA)
  have hDiag : IsPolyTime fun s => diagRaw (firstFrame s) (afterFrame s) :=
    polyNatEq (polyEntryRaw hF (hA.comp hF) (hA.comp hF)) (polyConst [])
  have hCost : IsPolyTime fun s => costRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatEq ((hA.comp hF).comp hA)
      (polyEntryRaw hF ((hA.comp hF).comp hF) ((hA.comp hA).comp hF))
  have hN := hX.comp hF
  have hW := (hX.comp hA).comp hF
  have hB := (hX.comp hA).comp hA
  have hP := hY.comp hF
  have hS := hY.comp hA
  have hpos := polyNatLt (polyConst []) hN
  have hcountW := polyFrameCountEq hN hW
  have hrows := polyAllF (P := frameCountEq) (polyFrameCountEq hF hA) hN hW
  have hcountP := polyFrameCountEq hN hP
  have hcities := polyAllF hCity hN hP
  have hnodup : IsPolyTime fun s => FrameCount.countCheck false
      (FrameMap.frameMap fstStep (fun _ => []) (false, false, none) (firstFrame (Y s)))
        [true, true] :=
    (polyPair (hP.comp (FrameMap.polyFrameMap _ _ _)) (polyConst [true, true])).comp
      (FrameCount.isPolyTime_countCheck false)
  have hsym := polyAllF hSym (polyPack hW hP) hP
  have hdiag := polyAllF hDiag hW hP
  have hRot : IsPolyTime fun s => rotRaw (firstFrame (Y s)) :=
    polyAppend (hP.comp hA) ((hP.comp hF).comp polyDelimit)
  have hcost := polyAll2 hCost hW hP hRot
  have hsum := polySumRaw hB hP hS
  have hss : IsPolyTime fun s => Cslib.Complexity.Karp.SSVerify.ssCheck
      (sumRaw (afterFrame (afterFrame (X s))) (firstFrame (Y s)) (afterFrame (Y s)))
      (allTrue (sumRaw (afterFrame (afterFrame (X s))) (firstFrame (Y s)) (afterFrame (Y s)))) :=
    (polyPair hsum (hsum.comp (polyScan _ _ _))).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hpos hcountW) hrows)
      hcountP) hcities) hnodup) hsym) hdiag) hcost) hss

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hY := polyAfterFrame.comp hu
  have hinst : PolyDecodable TspInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
        polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hY)) (polyCheckRaw hX hY)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, y⟩ := q
  have he : bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

/-- A bit string decodes to a natural number with at most one more binary digit than the bit
string has bits. -/
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-- A list `T` of pairs of natural numbers with at most `m` binary digits each has a canonical
encoding of at most `|T| (6 m + 3)` bits. -/
private theorem length_encode_pairs_le (T : List (ℕ × ℕ)) (m : ℕ)
    (h : ∀ p ∈ T, p.1.size ≤ m ∧ p.2.size ≤ m) :
    (bitEncode T).length ≤ T.length * (6 * m + 3) := by
  rw [GraphColoring.Verification.encoded_pairs_length]
  have := List.sum_le_length_nsmul (T.map fun p => 4 * p.1.size + 2 * p.2.size + 3) (6 * m + 3)
    (by
      simp only [List.mem_map]
      rintro _ ⟨p, hp, rfl⟩
      have := h p hp
      omega)
  simpa using this

/-- **The certificate is short.** Let `x` be a bit string that decodes to a well-formed instance
`(n, w, B)`, and let `t` be a list of `n` numbers that contains every number below `n` and whose
tour length is at most `B`. Then the canonical encoding of the certificate of `t` has at most
`20 (|x| + 1)²` bits: `n ≤ |x|`, every city is below `n`, and every weight and the slack are at
most `B`, which has at most `|x| + 1` binary digits. -/
private theorem length_encode_le {x : List Bool} {i : TspInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) {t : List ℕ} (hlen : t.length = i.1) (hall : ∀ v < i.1, v ∈ t)
    (hle : TourLength i.2.1 t ≤ i.2.2) :
    (bitEncode (certOf i.2.1 t, i.2.2 - TourLength i.2.1 t)).length ≤
      20 * (x.length + 1) ^ 2 := by
  obtain ⟨n, w, B⟩ := i
  dsimp only at hlen hall hle hw ⊢
  have hwl : w.length = n := hw.2.1
  have hnx : n ≤ x.length := hwl ▸ decoded_middle_list_length_le hx
  have hBx : B.size ≤ x.length + 1 := by
    obtain ⟨Np, r, rfl, -, hr⟩ := decoded_pair_parts hx
    obtain ⟨Wp, Bp, rfl, -, hBp⟩ := decoded_pair_parts hr
    have := size_decodeNat_le Bp
    rw [Option.some.inj hBp] at this
    simp only [List.length_append, length_delimit]
    omega
  have hsn : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hlt := lt_of_mem_of_length hlen hall
  have hsizes : ∀ p ∈ certOf w t, p.1.size ≤ x.length + 1 ∧ p.2.size ≤ x.length + 1 := by
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := List.of_mem_zip hp
    have h₁ := Nat.size_le_size (hlt _ hp₁).le
    have h₂ := Nat.size_le_size ((List.le_sum_of_mem hp₂).trans hle)
    exact ⟨by omega, by omega⟩
  have hP := length_encode_pairs_le _ _ hsizes
  have hcl : (certOf w t).length = n := by
    rw [← List.length_map Prod.fst, map_fst_certOf, hlen]
  have hS := Nat.size_le_size (Nat.sub_le B (TourLength w t))
  change (delimit (bitEncode (certOf w t)) ++ bitEncode (B - TourLength w t)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  rw [hcl] at hP
  have h₁ : n * (6 * (x.length + 1) + 3) ≤ x.length * (6 * (x.length + 1) + 3) :=
    Nat.mul_le_mul_right _ hnx
  nlinarith

/-! ### Membership in NP -/

/-- **TRAVELING SALESPERSON (SYMMETRIC) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem tsp_mem_NP :
    tspDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TspInstance) x with
  | none =>
    simp [tspDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [tspDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, t, hnd, hlen, hall, hle⟩
      refine ⟨bitEncode (certOf i.2.1 t, i.2.2 - TourLength i.2.1 t), ?_, ?_⟩
      · simpa using length_encode_le hx hw hlen hall hle
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hnd hlen hall hle
    · rintro ⟨y, -, hv⟩
      cases hy : bitDecode (α := Certificate) y with
      | none => simp [verify_of_decode_none_right hy] at hv
      | some c =>
        rw [verify_of_decode hx hy] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.Tsp
