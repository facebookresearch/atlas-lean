/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MatrixDominationUpperTriangularDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith

/-!
# MATRIX DOMINATION for upper triangular matrices belongs to NP

The certificate supplies the indices `0, …, n - 1` and a list of selected positions. To check
that no index was skipped, the verifier checks the count and strict increase up to a final
sentinel `n`. Two loops over these indices visit every cell. All loops are over frames actually
present in the input or certificate, even when a binary dimension or budget is very large.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MatrixDominationUpperTriangular

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MatrixDomination
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Certificate := List ℕ × List (ℕ × ℕ)

-- Compare each index with its successor, using the dimension for the last comparison.
private def increasing (N U : List Bool) : Bool :=
  all2 (fun _ a b => decide (decodeNat a < decodeNat b)) N U (afterFrame (U ++ delimit N))

private theorem increasing_iff {u : List Bool} {U : List ℕ} (hu : bitDecode u = some U)
    (N : List Bool) : increasing N u = true ↔ (U ++ [decodeNat N]).Pairwise (· < ·) := by
  rw [decode_list_nat] at hu
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hu
  have ht : afterFrame (u ++ delimit N) = (((bs ++ [N]).tail).map delimit).flatten := by
    rw [blocks_decode_sound hb]
    cases bs with
    | nil => simpa using afterFrame_delimit N []
    | cons => simp
  have he : bs.map decodeNat ++ [decodeNat N] = (bs ++ [N]).map decodeNat := by simp
  rw [increasing, ht, blocks_decode_sound hb, all2_frames, ← List.isChain_iff_pairwise,
    he, List.isChain_map, List.isChain_iff_forall₂, List.forall₂_iff_zip]
  simp only [List.dropLast_concat, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Prod.forall]

private def oneAt (M r c : List Bool) : Bool :=
  frameLt r M && frameLt c (frameAt r M) && (frameAt c (frameAt r M)).headD false

private theorem oneAt_eq {M : List Bool} {rows : List (List Bool)} (hM : bitDecode M = some rows)
    (r c : List Bool) : oneAt M r c = (rows.getD (decodeNat r) []).getD (decodeNat c) false := by
  rw [oneAt, frameLt_decode hM]
  by_cases hr : decodeNat r < rows.length
  · have hrow := frameAt_decode hM hr
    rw [List.getD_eq_getElem _ _ hr, frameLt_decode hrow]
    by_cases hc : decodeNat c < rows[decodeNat r].length
    · rw [List.getD_eq_getElem _ _ hc, bool_eq_of_decode (frameAt_decode hrow hc)]
      simp [hr, hc]
    · rw [List.getD_eq_default _ _ (not_lt.mp hc)]
      simp [hc]
  · rw [List.getD_eq_default _ _ (not_lt.mp hr)]
    simp [hr]

private def shares (rc p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame rc)) ||
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame rc))

-- Context: the row index, the matrix, and the list of selected positions.
private def cellOK (ctx c : List Bool) : Bool :=
  let r := firstFrame ctx
  let M := firstFrame (afterFrame ctx)
  let C := afterFrame (afterFrame ctx)
  !(oneAt M r c) || (!decide (decodeNat c < decodeNat r) && anyF shares (delimit r ++ c) C)

-- Context: the index list, the matrix, and the list of selected positions.
private def rowOK (ctx r : List Bool) : Bool :=
  allF cellOK (delimit r ++ afterFrame ctx) (firstFrame ctx)

private def checkMatrix (N M K U C : List Bool) : Bool :=
  frameCountEq N M && allF frameCountEq N M && !K.isEmpty &&
    frameCountEq N U && increasing N U && !frameLt K C &&
    allF (fun m p => oneAt m (firstFrame p) (afterFrame p)) M C &&
    allF rowOK (delimit U ++ (delimit M ++ C)) U

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MatrixDominationInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    checkMatrix (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (afterFrame q.2)

private def cellTest (rows : List (List Bool)) (C : List (ℕ × ℕ)) (r c : ℕ) : Bool :=
  !((rows.getD r []).getD c false) || (!decide (c < r) &&
    C.any fun p => decide (p.1 = r) || decide (p.2 = c))

private theorem cellOK_eq {m w : List Bool} {rows : List (List Bool)} {C : List (ℕ × ℕ)}
    (hm : bitDecode m = some rows) (hw : bitDecode w = some C) (r c : List Bool) :
    cellOK (delimit r ++ (delimit m ++ w)) c = cellTest rows C (decodeNat r) (decodeNat c) := by
  simp only [cellOK, firstFrame_delimit, afterFrame_delimit, oneAt_eq hm, cellTest]
  congr 2
  apply anyF_decode hw
  intro p a hp
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
  simp only [shares, firstFrame_delimit, afterFrame_delimit, Option.some.inj h₁, Option.some.inj h₂]

private theorem rowsOK_eq {u m w : List Bool} {U : List ℕ} {rows : List (List Bool)}
    {C : List (ℕ × ℕ)} (hu : bitDecode u = some U) (hm : bitDecode m = some rows)
    (hw : bitDecode w = some C) :
    allF rowOK (delimit u ++ (delimit m ++ w)) u = U.all fun r => U.all (cellTest rows C r) := by
  apply allF_decode hu
  intro r a hr
  simp only [rowOK, firstFrame_delimit, afterFrame_delimit]
  apply allF_decode hu
  intro c b hc
  rw [cellOK_eq hm hw, Option.some.inj hr, Option.some.inj hc]

private theorem verify_iff {x w : List Bool} {i : MatrixDominationInstance} {U : List ℕ}
    {C : List (ℕ × ℕ)} (hx : bitDecode x = some i) (hw : bitDecode w = some (U, C)) :
    verify (x, w) = true ↔ WellFormed i ∧ U.length = i.1 ∧ (U ++ [i.1]).Pairwise (· < ·) ∧
      C.length ≤ i.2.2 ∧ (∀ p ∈ C, Entry i p.1 p.2) ∧
      ∀ r ∈ U, ∀ c ∈ U, Entry i r c → r ≤ c ∧ ∃ p ∈ C, p.1 = r ∨ p.2 = c := by
  obtain ⟨n, rows, k⟩ := i
  obtain ⟨hn, hmk⟩ := decode_pair_fields hx
  obtain ⟨hm, hk⟩ := decode_pair_fields hmk
  obtain ⟨hu, hc⟩ := decode_pair_fields hw
  have hrows : allF frameCountEq (firstFrame x) (firstFrame (afterFrame x)) =
      rows.all fun row => decide (row.length = n) := by
    apply allF_decode hm
    intro b row hb
    rw [frameCountEq_decode hb, Option.some.inj hn]
  have hsel : allF (fun m p => oneAt m (firstFrame p) (afterFrame p))
      (firstFrame (afterFrame x)) (afterFrame w) =
        C.all fun p => (rows.getD p.1 []).getD p.2 false := by
    apply allF_decode hc
    intro p a hp
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
    rw [oneAt_eq hm, Option.some.inj h₁, Option.some.inj h₂]
  have hpos : (!(afterFrame (afterFrame x)).isEmpty) = true ↔ 0 < k := by
    rw [← Option.some.inj hk, Nat.pos_iff_ne_zero, Ne, decodeNat_eq_zero_iff]
    simp
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkMatrix, Bool.and_eq_true,
    hrows, hsel, rowsOK_eq hu hm hc, frameCountEq_decode hm, frameCountEq_decode hu,
    increasing_iff hu, hpos, frameLt_decode hc, Option.some.inj hn, Option.some.inj hk,
    WellFormed, List.all_eq_true, cellTest, List.any_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, not_lt, Entry, and_assoc,
    ← Bool.not_eq_true, ← imp_iff_not_or]

private theorem polyOneAt {M r c : List Bool → List Bool} (hM : IsPolyTime M)
    (hr : IsPolyTime r) (hc : IsPolyTime c) : IsPolyTime fun s => oneAt (M s) (r s) (c s) := by
  have hrow := polyFrameAt hr hM
  exact combine Bool.and (combine Bool.and (polyFrameLt hr hM) (polyFrameLt hc hrow))
    (polyHead (polyFrameAt hc hrow))

private theorem polyCheckMatrix {N M K U C : List Bool → List Bool} (hn : IsPolyTime N)
    (hm : IsPolyTime M) (hk : IsPolyTime K) (hu : IsPolyTime U) (hc : IsPolyTime C) :
    IsPolyTime fun s => checkMatrix (N s) (M s) (K s) (U s) (C s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hs : IsPolyTime fun s => shares (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (a.comp f) (f.comp f)) (polyNatEq (a.comp a) (f.comp a))
  have hcell : IsPolyTime fun s => cellOK (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyOneAt ((f.comp a).comp f) (f.comp f) a))
      (combine Bool.and (polyNotB (polyNatLt a (f.comp f)))
        (polyAnyF hs (polyPack (f.comp f) a) ((f.comp a).comp a)))
  have hrow : IsPolyTime fun s => rowOK (firstFrame s) (afterFrame s) :=
    polyAllF hcell (polyPack a (f.comp a)) (f.comp f)
  have hinc : IsPolyTime fun s => increasing (N s) (U s) :=
    polyAll2 (P := fun _ x y => decide (decodeNat x < decodeNat y))
      (polyNatLt (a.comp f) (a.comp a)) hn hu ((polyAppend hu (hn.comp polyDelimit)).comp a)
  have hshape := combine Bool.and (polyFrameCountEq hn hm)
    (polyAllF (P := frameCountEq) (polyFrameCountEq f a) hn hm)
  have hsize := combine Bool.and (combine Bool.and hshape (polyNotB (hk.comp polyIsEmpty)))
    (polyFrameCountEq hn hu)
  have hbudget := combine Bool.and (combine Bool.and hsize hinc) (polyNotB (polyFrameLt hk hc))
  have hsel := polyAllF (P := fun m p => oneAt m (firstFrame p) (afterFrame p))
    (polyOneAt f (a.comp f) (a.comp a)) hm hc
  exact combine Bool.and (combine Bool.and hbudget hsel)
    (polyAllF hrow (polyPack hu (polyPack hm hc)) hu)

private theorem polyVerify : IsPolyTime verify := by
  have hbits : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hbits
  have hw := polyAfterFrame.comp hbits
  have hd : PolyDecodable MatrixDominationInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_bool)) polyDecodable_nat)
  have ht : PolyDecodable Certificate := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hcheck := polyCheckMatrix (hx.comp polyFirstFrame) ((hx.comp polyAfterFrame).comp
    polyFirstFrame) ((hx.comp polyAfterFrame).comp polyAfterFrame) (hw.comp polyFirstFrame)
    (hw.comp polyAfterFrame)
  apply MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (combine Bool.and (combine Bool.and (hd _ hx) (ht _ hw)) hcheck)
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

private theorem entry_bounds {i : MatrixDominationInstance} (hw : WellFormed i) {r c : ℕ}
    (h : Entry i r c) : r < i.1 ∧ c < i.1 := by
  unfold Entry at h
  have hr : r < i.2.1.length := by
    by_contra! hle
    rw [List.getD_eq_default _ _ hle] at h
    simp at h
  refine ⟨hr.trans_eq hw.1, ?_⟩
  rw [List.getD_eq_getElem _ _ hr] at h
  by_contra! hle
  rw [List.getD_eq_default _ _ ((hw.2.1 _ (List.getElem_mem hr)).trans_le hle)] at h
  contradiction

-- The indices are distinct, below n, and as numerous as the elements of `range n`.
private theorem sound {x w : List Bool} {i : MatrixDominationInstance}
    (hx : bitDecode x = some i) (hv : verify (x, w) = true) :
    WellFormed i ∧ UpperTriangular i ∧ MatrixDominationFeasible i := by
  have hd := hv
  simp only [verify, Bool.and_eq_true] at hd
  obtain ⟨⟨U, C⟩, hw⟩ := Option.isSome_iff_exists.mp hd.1.2
  obtain ⟨hi, hlen, hp, hk, hsel, hall⟩ := (verify_iff hx hw).mp hv
  obtain ⟨hu, -, hlt⟩ := List.pairwise_append.mp hp
  have hset : U.toFinset = Finset.range i.1 := by
    refine Finset.eq_of_subset_of_card_le (fun a ha => Finset.mem_range.mpr ?_) ?_
    · exact hlt a (List.mem_toFinset.mp ha) i.1 List.mem_cons_self
    · rw [List.toFinset_card_of_nodup hu.nodup, hlen, Finset.card_range]
  have hmem (a : ℕ) (ha : a < i.1) : a ∈ U :=
    List.mem_toFinset.mp (hset.symm ▸ Finset.mem_range.mpr ha)
  have hcell (r c : ℕ) (h : Entry i r c) :=
    hall r (hmem r (entry_bounds hi h).1) c (hmem c (entry_bounds hi h).2) h
  refine ⟨hi, fun r c h => (hcell r c h).1, C.toFinset, (List.toFinset_card_le C).trans hk,
    fun p hp => hsel p (List.mem_toFinset.mp hp), fun r c h => ?_⟩
  simpa only [List.mem_toFinset] using (hcell r c h).2

-- At most n² distinct positions are selected, regardless of the binary budget.
private theorem certificate_bound {x : List Bool} {i : MatrixDominationInstance}
    (hx : bitDecode x = some i) (hi : WellFormed i) {C : Finset (ℕ × ℕ)}
    (hsel : ∀ p ∈ C, Entry i p.1 p.2) :
    (bitEncode (List.range i.1, C.toList)).length ≤ 12 * (x.length + 1) ^ 3 := by
  have hn : i.1 ≤ x.length := hi.1.symm.trans_le (decoded_middle_list_length_le hx)
  have hs : C ⊆ Finset.range i.1 ×ˢ Finset.range i.1 := by
    intro p hp
    simpa only [Finset.mem_product, Finset.mem_range] using entry_bounds hi (hsel p hp)
  have hcard : C.toList.length ≤ x.length * x.length := by
    rw [Finset.length_toList]
    apply (Finset.card_le_card hs).trans
    rw [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul hn hn
  have hu := bounded_nat_list_encode_length_le (List.range i.1) x.length (by simpa using hn)
    (fun a ha => (List.mem_range.mp ha).trans_le hn)
  have hsize (a : ℕ) (ha : a < i.1) : a.size ≤ x.length :=
    Nat.size_le.mpr ((ha.trans_le hn).trans Nat.lt_two_pow_self)
  have hc := MinimumEquivalentDigraph.length_encode_list_le C.toList (3 * x.length + 1) (by
    intro p hp
    obtain ⟨hr, hcol⟩ := entry_bounds hi (hsel p (Finset.mem_toList.mp hp))
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := hsize _ hr
    have := hsize _ hcol
    omega)
  have hbound := hc.trans (Nat.mul_le_mul_right _ hcard)
  change (delimit (bitEncode (List.range i.1)) ++ bitEncode C.toList).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

/-- **MATRIX DOMINATION belongs to NP for upper triangular matrices.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem matrixDominationUpperTriangular_mem_NP :
    matrixDominationUpperTriangularDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 12 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MatrixDominationInstance) x with
  | none => simp [matrixDominationUpperTriangularDec, hx, verify]
  | some i =>
    simp only [matrixDominationUpperTriangularDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, ht, C, hk, hsel, hdom⟩
      refine ⟨bitEncode (List.range i.1, C.toList), ?_, ?_⟩
      · simpa using certificate_bound hx hi hsel
      · apply (verify_iff hx (bitDecode_bitEncode (List.range i.1, C.toList))).mpr
        refine ⟨hi, List.length_range, ?_, by simpa using hk, ?_, fun r _ c _ h => ?_⟩
        · rw [← List.range_succ]
          exact List.pairwise_lt_range
        · simpa only [Finset.mem_toList] using hsel
        · exact ⟨ht r c h, by simpa only [Finset.mem_toList] using hdom r c h⟩
    · rintro ⟨w, -, hv⟩
      exact sound hx hv

end MetaMathlibExt.Complexity.NPComplete.MatrixDominationUpperTriangular
