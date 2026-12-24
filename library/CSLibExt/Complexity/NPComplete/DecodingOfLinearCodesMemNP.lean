/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DecodingOfLinearCodesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# DECODING OF LINEAR CODES belongs to NP

A certificate is a triple `(S, J, B)`: a list `S` of row indices, a list `J` of column indices, and
for each column index `j` the list of the entries in column `j` of the rows listed in `S`. The
check `check i (S, J, B)` asks that the instance is well formed, that `S` has at most `K` entries,
that `J` has `m` entries, all below `m`, and that for each column index `j` with list `bs`, `bs`
lists the entries `a_{s j}` for `s` in `S`, in order, and the exclusive or of `bs` is `y_j`. The
verifier also asks that the entries of `J` are distinct (`distinctRaw`), so that `J` lists every
column. The vector `x` whose entry `r` is the number of occurrences of `r` in `S`, read in
`ZMod 2`, then has at most `K` nonzero entries and satisfies `x ᵥ* A = y`.

* `check_sound`, `check_complete`: a passing certificate with distinct column indices gives a
  well-formed feasible instance, and a well-formed instance with a vector `x` of at most `K`
  nonzero entries and `x ᵥ* A = y` passes the certificate built from `x` (`certificateOf`), which
  has at most `16 (|w| + 1)²` bits on an encoding `w` of the instance (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`, finite-state scans of
  `Cslib.Complexity.PolynomialEncoding.StreamScan` (the parity of a column in `parityRaw`, and the
  canonical-code test `Cslib.Complexity.Karp.SSVerify.lastF` written as a scan in `lastF_eq_scan`)
  and the frame-multiplicity check of `Cslib.Complexity.PolynomialEncoding.FrameCount`
  (`polyVerify`); `checkRaw_eq` relates it to `check`.
* `decodingOfLinearCodes_mem_NP`: DECODING OF LINEAR CODES belongs to NP.

## Implementation notes

The verifier follows `ConjunctiveBooleanQueryMemNP.lean`: `verify`, `verify_of_decode`,
`verify_of_decode_none_left`, `verify_of_decode_none_right` and `polyVerify` are adapted from its
declarations of the same names, `checkRaw_eq` and `polyCheckRaw` follow its declarations of the
same names for a different check, `length_encode_lists_le` follows its private
`length_encode_pairs_le`, and the proof of `decodingOfLinearCodes_mem_NP` follows that of its
`conjunctiveBooleanQuery_mem_NP`, with the distinctness of the column indices added. The first
steps of `eq_bitEncode_of_decode` follow the private `blocks_of_decode` of `FrameLoop.lean`; the
private `decoded_bools_eq` of `LongestCommonSubsequenceLongestCommonSubsequenceMemNP.lean` has the
same statement and the same first steps.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DecodingOfLinearCodes

open Matrix
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding (blocks_decode_sound bounded_nat_list_encode_length_le
  decode_list_nat decoded_fst_list_length_le decoded_middle_list_length_le)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyBlocks polyPair polyScan scan unframeBits
  unframeBits_encode)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.Karp.SSVerify (encodeNat_decodeNat_iff lastF lastF_encodeNat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate `(S, J, B)`: a list `S` of row indices, a list `J` of column indices, and a list
`B` of lists of bits. -/
private abbrev Certificate := List ℕ × List ℕ × List (List Bool)

/-- The exclusive or of a list of bits. -/
private def parity (bs : List Bool) : Bool := bs.foldr xor false

/-- Row `s` of the rows `rows` has an entry in column `j`, and that entry is `b`. -/
private def entryOk (rows : List (List Bool)) (j s : ℕ) (b : Bool) : Bool :=
  decide (s < rows.length) && decide (j < (rows.getD s []).length) &&
    (b == (rows.getD s []).getD j false)

/-- The list `bs` for the column index `j`: `j < |y|`; `S` and `bs` have the same length; for each
position `k`, row `S[k]` of `rows` has an entry in column `j`, equal to `bs[k]`; and the exclusive
or of `bs` is entry `j` of `y`. -/
private def columnOk (rows : List (List Bool)) (y : List Bool) (S : List ℕ) (j : ℕ)
    (bs : List Bool) : Bool :=
  decide (j < y.length) &&
    (decide (S.length = bs.length) && (S.zip bs).all fun p => entryOk rows j p.1 p.2) &&
    (parity bs == y.getD j false)

/-- The check of a certificate `(S, J, B)` against a decoded instance `(rows, y, K)`: every row has
`|y|` entries, `0 < K`, `|S| ≤ K`, `|J| = |y|`, and `J` and `B` have equally many entries, the
list of `B` at each position passing `columnOk` for the index of `J` at that position. -/
private def check (i : DecodingOfLinearCodesInstance) (c : Certificate) : Bool :=
  i.1.all (fun row => decide (row.length = i.2.1.length)) && decide (0 < i.2.2) &&
    decide (c.1.length ≤ i.2.2) && decide (c.2.1.length = i.2.1.length) &&
    (decide (c.2.1.length = c.2.2.length) &&
      (c.2.1.zip c.2.2).all fun p => columnOk i.1 i.2.1 c.1 p.1 p.2)

/-! ### Soundness -/

/-- The vector whose entry `r` is the number of occurrences of `r` in `S`, read in `ZMod 2`. -/
private def maskOf (n : ℕ) (S : List ℕ) : Fin n → ZMod 2 := fun r => (S.count r.val : ZMod 2)

private theorem parity_eq (bs : List Bool) :
    (if parity bs then 1 else 0 : ZMod 2) =
      (bs.map fun b => if b then (1 : ZMod 2) else 0).sum := by
  induction bs with
  | nil => simp [parity]
  | cons b bs ih =>
    have key : ∀ a c : Bool, (if (a ^^ c) = true then (1 : ZMod 2) else 0) =
        (if a = true then 1 else 0) + (if c = true then 1 else 0) := by decide
    rw [show parity (b :: bs) = (b ^^ parity bs) from rfl, List.map_cons, List.sum_cons, ← ih,
      key]

private theorem parity_map (S : List ℕ) (g : ℕ → Bool) :
    (if parity (S.map g) then 1 else 0 : ZMod 2) =
      (S.map fun s => if g s then (1 : ZMod 2) else 0).sum := by
  rw [parity_eq, List.map_map]
  rfl

/-- Entry `c` of `x ᵥ* A`, for `x` the vector `maskOf` of `S`, is the sum over the entries `s` of
`S` of `1` when row `s` has the entry `true` in column `c`, and `0` otherwise. -/
private theorem maskOf_vecMul (i : DecodingOfLinearCodesInstance) (S : List ℕ)
    (c : Fin i.2.1.length) :
    (maskOf i.1.length S ᵥ* coeffMatrix i) c =
      (S.map fun s => if (i.1.getD s []).getD c false then (1 : ZMod 2) else 0).sum := by
  induction S with
  | nil =>
    have h0 : maskOf i.1.length [] = 0 := by
      funext r
      simp [maskOf]
    simp [h0]
  | cons s S ih =>
    have hm : maskOf i.1.length (s :: S) =
        maskOf i.1.length S + fun r : Fin i.1.length => if (r : ℕ) = s then 1 else 0 := by
      funext r
      simp only [maskOf, List.count_cons, Pi.add_apply]
      by_cases h : (r : ℕ) = s
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hm, add_vecMul, Pi.add_apply, ih, List.map_cons, List.sum_cons, add_comm]
    congr 1
    simp only [vecMul, dotProduct, ite_mul, one_mul, zero_mul, coeffMatrix]
    by_cases hs : s < i.1.length
    · rw [Finset.sum_eq_single ⟨s, hs⟩]
      · simp
      · intro r _ hr
        simp [show (r : ℕ) ≠ s from fun h => hr (Fin.ext h)]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [List.getElem?_eq_none (not_lt.mp hs)]
      · intro r _
        have : (r : ℕ) ≠ s := by
          have := r.isLt
          omega
        simp [this]

private theorem hammingNorm_maskOf_le (n : ℕ) (S : List ℕ) :
    hammingNorm (maskOf n S) ≤ S.length := by
  refine le_trans ?_ (List.toFinset_card_le S)
  unfold hammingNorm
  refine Finset.card_le_card_of_injOn (fun r => (r : ℕ)) ?_ ?_
  · intro r hr
    have hr' : maskOf n S r ≠ 0 := by simpa using hr
    have hS : (r : ℕ) ∈ S := by
      by_contra h
      exact hr' (by simp [maskOf, List.count_eq_zero_of_not_mem h])
    simpa using hS
  · intro a _ b _ h
    exact Fin.ext h

private theorem mem_of_nodup {J : List ℕ} {m : ℕ} (hn : J.Nodup) (hl : J.length = m)
    (hlt : ∀ j ∈ J, j < m) {c : ℕ} (hc : c < m) : c ∈ J := by
  have hsub : J.toFinset ⊆ Finset.range m := fun j hj =>
    Finset.mem_range.mpr (hlt j (List.mem_toFinset.mp hj))
  have hcard : (Finset.range m).card ≤ J.toFinset.card := by
    rw [Finset.card_range, List.toFinset_card_of_nodup hn, hl]
  rw [← List.mem_toFinset, Finset.eq_of_subset_of_card_le hsub hcard]
  exact Finset.mem_range.mpr hc

/-- **Soundness.** A passing certificate whose column indices are distinct gives a well-formed
instance with a solution `x` of at most `K` nonzero entries. -/
private theorem check_sound {i : DecodingOfLinearCodesInstance} {c : Certificate}
    (h : check i c = true) (hJ : c.2.1.Nodup) :
    WellFormed i ∧ DecodingOfLinearCodesFeasible i := by
  obtain ⟨rows, y, K⟩ := i
  obtain ⟨S, J, B⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hrows, hK⟩, hSK⟩, hJm⟩, hJB, hcols⟩ := h
  have hcol : ∀ j ∈ J, ∃ bs, columnOk rows y S j bs = true := fun j hj => by
    rw [← List.map_fst_zip hJB.le, List.mem_map] at hj
    obtain ⟨⟨j, bs⟩, hbs, rfl⟩ := hj
    exact ⟨bs, hcols _ hbs⟩
  refine ⟨⟨hrows, hK⟩, maskOf rows.length S, (hammingNorm_maskOf_le _ _).trans hSK, ?_⟩
  funext col
  have hJlt : ∀ j ∈ J, j < y.length := fun j hj => by
    obtain ⟨bs, hok⟩ := hcol j hj
    simp only [columnOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1
  obtain ⟨bs, hok⟩ := hcol col (mem_of_nodup hJ hJm hJlt col.isLt)
  simp only [columnOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨-, hl, he⟩, hp⟩ := hok
  have hbs : List.Forall₂ (fun s b => (rows.getD s []).getD col false = b) S bs := by
    refine List.forall₂_iff_zip.mpr ⟨hl, fun hp => ?_⟩
    have := he _ hp
    simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    exact this.2.symm
  rw [← List.forall₂_map_left_iff (R := (· = ·)), List.forall₂_eq_eq_eq] at hbs
  refine (maskOf_vecMul (rows, y, K) S col).trans ?_
  simp only [target]
  rw [← hp, ← hbs, parity_map]

/-! ### Completeness -/

/-- The indices `r` with `x_r ≠ 0`, in increasing order. -/
private def supportOf {n : ℕ} (x : Fin n → ZMod 2) : List ℕ :=
  ((Finset.univ.filter fun r => x r ≠ 0).sort (· ≤ ·)).map Fin.val

/-- The certificate built from a vector `x`: the indices `r` with `x_r ≠ 0`, in increasing order,
the column indices `0, …, |y| - 1`, and for each column index `j` the list of the entries in column
`j` of the rows with those indices, an entry that does not exist read as `false`. -/
private def certificateOf (i : DecodingOfLinearCodesInstance) (x : Fin i.1.length → ZMod 2) :
    Certificate :=
  (supportOf x, List.range i.2.1.length,
    (List.range i.2.1.length).map fun j => (supportOf x).map fun s => (i.1.getD s []).getD j false)

private theorem length_supportOf {n : ℕ} (x : Fin n → ZMod 2) :
    (supportOf x).length = hammingNorm x := by
  rw [supportOf, List.length_map, Finset.length_sort, hammingNorm]

private theorem maskOf_supportOf {n : ℕ} (x : Fin n → ZMod 2) : maskOf n (supportOf x) = x := by
  funext r
  have hc : (supportOf x).count r.val = if x r ≠ 0 then 1 else 0 := by
    rw [supportOf, List.count_map_of_injective _ _ Fin.val_injective]
    split_ifs with h
    · exact List.count_eq_one_of_mem (Finset.sort_nodup _ _) (by simp [Finset.mem_sort, h])
    · exact List.count_eq_zero_of_not_mem (by simp [Finset.mem_sort, h])
  have key : ∀ a : ZMod 2, ((if a ≠ 0 then 1 else 0 : ℕ) : ZMod 2) = a := by decide
  simp only [maskOf, hc, key]

/-- **Completeness.** A well-formed instance with a solution `x` of at most `K` nonzero entries
passes the certificate built from `x`. -/
private theorem check_complete {i : DecodingOfLinearCodesInstance} (hw : WellFormed i)
    {x : Fin i.1.length → ZMod 2} (hx : hammingNorm x ≤ i.2.2)
    (hxA : x ᵥ* coeffMatrix i = target i) : check i (certificateOf i x) = true := by
  obtain ⟨rows, y, K⟩ := i
  obtain ⟨hrows, hK⟩ := hw
  dsimp only at hrows hK hx
  have hSlt : ∀ s ∈ supportOf x, s < rows.length := fun s hs => by
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hs
    exact r.isLt
  have hpar : ∀ j (hj : j < y.length),
      parity ((supportOf x).map fun s => (rows.getD s []).getD j false) = y.getD j false := by
    intro j hj
    have h1 := maskOf_vecMul (rows, y, K) (supportOf x) ⟨j, hj⟩
    rw [maskOf_supportOf, hxA] at h1
    have h3 : (if y.getD j false then 1 else 0 : ZMod 2) =
        if parity ((supportOf x).map fun s => (rows.getD s []).getD j false) then 1 else 0 := by
      rw [parity_map]
      exact h1
    have key : ∀ a b : Bool, ((if a = true then 1 else 0 : ZMod 2) = if b = true then 1 else 0) →
        a = b := by decide
    exact (key _ _ h3).symm
  simp only [certificateOf, check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨hrows, hK⟩, decide_eq_true ((length_supportOf x).trans_le hx)⟩,
    decide_eq_true List.length_range⟩, decide_eq_true (by simp), fun p hp => ?_⟩
  rw [← List.map_prod_left_eq_zip, List.mem_map] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  rw [List.mem_range] at hj
  simp only [columnOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    List.length_map]
  refine ⟨⟨hj, trivial, fun q hq => ?_⟩, hpar _ hj⟩
  rw [← List.map_prod_left_eq_zip, List.mem_map] at hq
  obtain ⟨s, hs, rfl⟩ := hq
  have hlt := hSlt _ hs
  have hrow : rows.getD s [] ∈ rows := by
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨hlt, by rw [hrows _ hrow]; exact hj⟩, trivial⟩

/-! ### The check on raw bit strings -/

/-- Whether two raw bit strings are both sequences of complete frames with equally many frames. -/
private def sameCountRaw (xs ys : List Bool) : Bool :=
  all2 (fun _ _ _ => true) [] xs ys

/-- The entry `b` for the row index `s`, read on `delimit j ++ R`: `R` is a sequence of frames with
a frame at the index `decodeNat s`, whose payload is a sequence of frames with a frame at the index
`decodeNat j`, and the payload of that frame and `b` have the same first bit (`false` for an empty
bit string). -/
private def entryOkRaw (c s b : List Bool) : Bool :=
  frameLt s (afterFrame c) && frameLt (firstFrame c) (frameAt s (afterFrame c)) &&
    (b.headD false == (frameAt (firstFrame c) (frameAt s (afterFrame c))).headD false)

/-- The exclusive or of the bits of `unframeBits bs`; when `bs` is the canonical encoding of a list
of bits, these are its entries. -/
private def parityRaw (bs : List Bool) : Bool :=
  (scan (fun p b => (xor p b, [])) (fun p => [p])
    false (unframeBits bs)).headD false

/-- The raw form of `columnOk` for the column index `j` and the list `bs`, read on
`delimit R ++ (delimit Y ++ S)`. -/
private def columnOkRaw (c j bs : List Bool) : Bool :=
  frameLt j (firstFrame (afterFrame c)) &&
    all2 entryOkRaw (delimit j ++ firstFrame c) (afterFrame (afterFrame c)) bs &&
    (parityRaw bs == (frameAt j (firstFrame (afterFrame c))).headD false)

/-- `J` is a sequence of frames whose payloads are canonical binary codes of natural numbers (no
trailing `false`) and pairwise distinct. -/
private def distinctRaw (J : List Bool) : Bool :=
  allF (fun _ j => !lastF false j) [] J &&
    countCheck false J [true, true]

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF (fun Y row => sameCountRaw row Y) (firstFrame (afterFrame x)) (firstFrame x) &&
    !(afterFrame (afterFrame x)).isEmpty &&
    !frameLt (afterFrame (afterFrame x)) (firstFrame w) &&
    sameCountRaw (firstFrame (afterFrame w)) (firstFrame (afterFrame x)) &&
    all2 columnOkRaw
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame w))
      (firstFrame (afterFrame w)) (afterFrame (afterFrame w)) &&
    distinctRaw (firstFrame (afterFrame w))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := DecodingOfLinearCodesInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem sameCountRaw_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {xs ys : List Bool} {l : List α} {l' : List β} (hx : bitDecode xs = some l)
    (hy : bitDecode ys = some l') : sameCountRaw xs ys = decide (l.length = l'.length) := by
  rw [sameCountRaw, all2_decode (Q := fun _ _ => true) hx hy (fun _ _ _ _ _ _ => rfl)]
  simp

private theorem entryOkRaw_eq (j R s b : List Bool) {rows : List (List Bool)} {v : Bool}
    (hR : bitDecode R = some rows) (hb : bitDecode (α := Bool) b = some v) :
    entryOkRaw (delimit j ++ R) s b = entryOk rows (decodeNat j) (decodeNat s) v := by
  rw [bool_eq_of_decode hb]
  simp only [entryOkRaw, entryOk, firstFrame_delimit, afterFrame_delimit, frameLt_decode hR,
    List.headD_cons]
  by_cases hs : decodeNat s < rows.length
  · have hrow := frameAt_decode hR hs
    rw [frameLt_decode hrow, List.getD_eq_getElem _ _ hs]
    by_cases hj : decodeNat j < rows[decodeNat s].length
    · rw [bool_eq_of_decode (frameAt_decode hrow hj), List.getD_eq_getElem _ _ hj]
      simp [hs, hj]
    · simp [hs, hj]
  · simp [hs]

private theorem eq_bitEncode_of_decode {x : List Bool} {l : List Bool}
    (h : bitDecode (α := List Bool) x = some l) : x = bitEncode l := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hb]
  change _ = ((l.map bitEncode).map delimit).flatten
  congr 2
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear hb h hm
  induction hf with
  | nil => rfl
  | cons hba _ ih => rw [List.map_cons, ih, bool_eq_of_decode hba]; rfl

private theorem parityRaw_eq {bs : List Bool} {l : List Bool}
    (h : bitDecode (α := List Bool) bs = some l) : parityRaw bs = parity l := by
  have hs (q : Bool) (l : List Bool) :
      scan (fun p b => (xor p b, []))
        (fun p => [p]) q l = [xor q (parity l)] := by
    induction l generalizing q with
    | nil => simp [scan, parity]
    | cons b l ih =>
      simp [scan, ih, parity]
  rw [parityRaw, eq_bitEncode_of_decode h,
    unframeBits_encode, hs]
  simp

private theorem columnOkRaw_eq (R Y Sw j bs : List Bool) {rows : List (List Bool)}
    {y : List Bool} {S : List ℕ} {l : List Bool} (hR : bitDecode R = some rows)
    (hY : bitDecode Y = some y) (hS : bitDecode Sw = some S)
    (hbs : bitDecode (α := List Bool) bs = some l) :
    columnOkRaw (delimit R ++ (delimit Y ++ Sw)) j bs = columnOk rows y S (decodeNat j) l := by
  simp only [columnOkRaw, columnOk, firstFrame_delimit, afterFrame_delimit, frameLt_decode hY]
  rw [all2_decode (P := entryOkRaw) (c := delimit j ++ R) hS hbs (fun s b n v hn hv => by
      rw [entryOkRaw_eq j R s b hR hv, (Option.some.inj hn : decodeNat s = n)]),
    parityRaw_eq hbs]
  by_cases hj : decodeNat j < y.length
  · rw [bool_eq_of_decode (frameAt_decode hY hj), List.getD_eq_getElem _ _ hj]
    rfl
  · simp [hj]

/-- On a decoded instance and certificate, the raw check is the check, together with
`distinctRaw` on the raw column indices. -/
private theorem checkRaw_eq {x w : List Bool} {i : DecodingOfLinearCodesInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = (check i c && distinctRaw (firstFrame (afterFrame w))) := by
  obtain ⟨rows, y, K⟩ := i
  obtain ⟨S, J, B⟩ := c
  obtain ⟨hR, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hY, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hS, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hJ, hB⟩ := decode_pair_fields hw₁
  have eK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  simp only [checkRaw, check]
  rw [allF_decode (P := fun Y row => sameCountRaw row Y) (c := firstFrame (afterFrame x)) hR
      (fun row r hr => sameCountRaw_eq hr hY), frameLt_decode hS,
    sameCountRaw_eq hJ hY,
    all2_decode (P := columnOkRaw)
      (c := delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame w)) hJ hB
      (fun j bs n l hn hl => by
      rw [columnOkRaw_eq _ _ _ j bs hR hY hS hl, (Option.some.inj hn : decodeNat j = n)])]
  have hpos : (!(afterFrame (afterFrame x)).isEmpty) = decide (0 < K) := by
    rw [← eK]
    cases h : afterFrame (afterFrame x) with
    | nil => rfl
    | cons b t =>
      have : decodeNat (b :: t) ≠ 0 := (decodeNat_eq_zero_iff _).not.mpr (List.cons_ne_nil _ _)
      simp [Nat.pos_iff_ne_zero, this]
  have hle : (!decide (K < S.length)) = decide (S.length ≤ K) := by
    simp only [← decide_not, Nat.not_lt]
  rw [hpos, eK, hle]

/-- Raw column indices that pass `distinctRaw` decode to distinct numbers. -/
private theorem nodup_of_distinctRaw {Jw : List Bool} {J : List ℕ}
    (hJ : bitDecode Jw = some J) (h : distinctRaw Jw = true) : J.Nodup := by
  rw [decode_list_nat] at hJ
  obtain ⟨ss, hss, rfl⟩ := Option.map_eq_some_iff.mp hJ
  simp only [distinctRaw, allF, countCheck, hss,
    Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_false_iff_not,
    List.length_cons, List.length_nil, Nat.not_le] at h
  obtain ⟨hcanon, hcount⟩ := h
  refine List.Nodup.map_on (fun a ha b hb hab => ?_)
    (List.nodup_iff_count_le_one.mpr fun a => ?_)
  · rw [← (encodeNat_decodeNat_iff a).mpr (hcanon a ha),
      ← (encodeNat_decodeNat_iff b).mpr (hcanon b hb), hab]
  · by_cases ha : a ∈ ss
    · have := hcount a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega

/-- The canonical encoding of a list of distinct numbers passes `distinctRaw`. -/
private theorem distinctRaw_encode {J : List ℕ} (hJ : J.Nodup) :
    distinctRaw (bitEncode J) = true := by
  have he : bitEncode J = ((J.map encodeNat).map delimit).flatten := rfl
  have hinj : Function.Injective encodeNat := encodingNatBool.encode_injective
  simp only [distinctRaw, allF, countCheck, he,
    undelimitBlocks_flatten_delimit, Bool.and_eq_true, List.all_eq_true, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Bool.not_eq_true',
    lastF_encodeNat, implies_true, true_and, beq_iff_eq,
    decide_eq_false_iff_not, List.length_cons, List.length_nil, Nat.not_le,
    List.count_map_of_injective _ _ hinj]
  intro j hj
  rw [List.count_eq_one_of_mem hJ hj]
  omega

private theorem verify_of_decode {x w : List Bool} {i : DecodingOfLinearCodesInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = (check i c && distinctRaw (firstFrame (afterFrame w))) := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := DecodingOfLinearCodesInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem lastF_eq_scan (z : Bool) (p : List Bool) :
    lastF z p =
      (scan (fun _ b => (!b, []))
        (fun q => [q]) z p).headD false := by
  induction p generalizing z with
  | nil => rfl
  | cons b p ih =>
    simp only [lastF, ih,
      scan, List.nil_append]

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hT : IsPolyTime fun _ : List Bool => true := by
    simpa using polyHead (polyConst [true])
  have hNil := polyConst []
  have hSame {xs ys : List Bool → List Bool} (hxs : IsPolyTime xs) (hys : IsPolyTime ys) :
      IsPolyTime fun s => sameCountRaw (xs s) (ys s) :=
    polyAll2 (P := fun _ _ _ => true) hT hNil hxs hys
  have hEntry : IsPolyTime fun s => entryOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have hrow := polyFrameAt (hA.comp hF) (hF.comp hA)
    exact combine Bool.and (combine Bool.and (polyFrameLt (hA.comp hF) (hF.comp hA))
      (polyFrameLt (hF.comp hF) hrow))
      (combine (· == ·) (polyHead (hA.comp hA)) (polyHead (polyFrameAt (hF.comp hF) hrow)))
  have hParity : IsPolyTime parityRaw :=
    polyHead ((polyBlocks _ _ _).comp
      (polyScan _ _ _))
  have hCol : IsPolyTime fun s => columnOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have hY := (hF.comp hA).comp hF
    exact combine Bool.and (combine Bool.and (polyFrameLt (hA.comp hF) hY)
      (polyAll2 hEntry (polyPack (hA.comp hF) (hF.comp hF)) ((hF.comp hA).comp hA)
        (hA.comp hA)))
      (combine (· == ·) ((hA.comp hA).comp hParity) (polyHead (polyFrameAt (hA.comp hF) hY)))
  have hCanon : IsPolyTime fun s => !lastF false (afterFrame s) := by
    simp only [lastF_eq_scan]
    exact polyNotB (polyHead (hA.comp
      (polyScan _ _ _)))
  have hR := hX.comp hF
  have hY := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hS := hW.comp hF
  have hJ := (hW.comp hA).comp hF
  have hB := (hW.comp hA).comp hA
  have hrows := polyAllF (P := fun Y row => sameCountRaw row Y) (hSame hA hF) hY hR
  have hpos := polyNotB (hK.comp polyIsEmpty)
  have hle := polyNotB (polyFrameLt hK hS)
  have hcols := polyAll2 hCol (polyPack hR (polyPack hY hS)) hJ hB
  have hdist : IsPolyTime fun s => distinctRaw (firstFrame (afterFrame (W s))) :=
    combine Bool.and (polyAllF hCanon hNil hJ)
      ((polyPair hJ
        (polyConst [true, true])).comp
        (isPolyTime_countCheck false))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hrows hpos) hle) (hSame hJ hY)) hcols) hdist

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits :=
    polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable DecodingOfLinearCodesInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      (polyDecodable_prod (polyDecodable_list polyDecodable_bool) polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_list (polyDecodable_list polyDecodable_bool)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_encode_lists_le (L : List (List Bool)) (k : ℕ)
    (h : ∀ bs ∈ L, bs.length ≤ k) : (bitEncode L).length ≤ L.length * (6 * k + 1) := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons bs L ih =>
    have hb := h bs (by simp)
    have hL := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode bs) ++ bitEncode L).length ≤ _
    simp only [List.length_append, length_delimit, length_bitEncode_bits, List.length_cons,
      Nat.add_mul]
    omega

/-- **The certificate is short.** The certificate built from a vector `x` is at most
`16 (|w| + 1)²` bits long on an encoding `w` of the instance. -/
private theorem length_certificateOf_le {w : List Bool} {i : DecodingOfLinearCodesInstance}
    (hw : bitDecode w = some i) (x : Fin i.1.length → ZMod 2) :
    (bitEncode (certificateOf i x)).length ≤ 16 * (w.length + 1) ^ 2 := by
  obtain ⟨rows, y, K⟩ := i
  have hn : rows.length ≤ w.length :=
    decoded_fst_list_length_le hw
  have hm : y.length ≤ w.length :=
    decoded_middle_list_length_le hw
  have hSlen : (supportOf x).length ≤ rows.length := by
    rw [length_supportOf]
    exact (Finset.card_filter_le _ _).trans (Finset.card_fin _).le
  have hSlt : ∀ s ∈ supportOf x, s < rows.length := fun s hs => by
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hs
    exact r.isLt
  have hS := bounded_nat_list_encode_length_le _ _ hSlen hSlt
  have hJ := bounded_nat_list_encode_length_le
    (List.range y.length) y.length (by simp) (by simp)
  have hB := length_encode_lists_le
    ((List.range y.length).map fun j => (supportOf x).map fun s => (rows.getD s []).getD j false)
    rows.length (by simp only [List.mem_map]; rintro _ ⟨j, -, rfl⟩; simpa using hSlen)
  change (delimit (bitEncode (supportOf x)) ++ (delimit (bitEncode (List.range y.length)) ++
    bitEncode ((List.range y.length).map fun j =>
      (supportOf x).map fun s => (rows.getD s []).getD j false))).length ≤ _
  simp only [List.length_append, length_delimit, List.length_map, List.length_range] at hB ⊢
  have h1 : rows.length * (2 * rows.length + 1) ≤ w.length * (2 * w.length + 1) :=
    Nat.mul_le_mul hn (by omega)
  have h2 : y.length * (2 * y.length + 1) ≤ w.length * (2 * w.length + 1) :=
    Nat.mul_le_mul hm (by omega)
  have h3 : y.length * (6 * rows.length + 1) ≤ w.length * (6 * w.length + 1) :=
    Nat.mul_le_mul hm (by omega)
  nlinarith

/-- **DECODING OF LINEAR CODES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem decodingOfLinearCodes_mem_NP :
    decodingOfLinearCodesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DecodingOfLinearCodesInstance) x with
  | none =>
    simp [decodingOfLinearCodesDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [decodingOfLinearCodesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, v, hv, hvA⟩
      refine ⟨bitEncode (certificateOf i v), ?_, ?_⟩
      · simpa using length_certificateOf_le hx v
      · have he : firstFrame (afterFrame (bitEncode (certificateOf i v))) =
            bitEncode (certificateOf i v).2.1 := by
          change firstFrame (afterFrame (delimit _ ++ (delimit _ ++ _))) = _
          rw [afterFrame_delimit, firstFrame_delimit]
        rw [verify_of_decode hx (bitDecode_bitEncode _), he, check_complete hw hv hvA,
          Bool.true_and]
        exact distinctRaw_encode List.nodup_range
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw, Bool.and_eq_true] at hv
        obtain ⟨S, J, B⟩ := c
        obtain ⟨-, hw₁⟩ := decode_pair_fields hw
        exact check_sound hv.1 (nodup_of_distinctRaw (decode_pair_fields hw₁).1 hv.2)

end MetaMathlibExt.Complexity.NPComplete.DecodingOfLinearCodes
