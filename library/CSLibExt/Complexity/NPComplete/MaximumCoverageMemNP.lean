/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumCoverageDefs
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

/-!
# MAXIMUM COVERAGE belongs to NP

A certificate for an instance `(n, S, K, M)` is a pair `(J, C)` of lists of natural numbers: the
indices `J` of the chosen subsets, in any order and possibly repeated, and the list `C` of covered
elements. The check `check` asks that

* every subset in `S` has no repeated elements and only elements less than `n`;
* `J` has at most `K` entries;
* `C` has no repeated elements and at least `M` entries;
* every element of `C` lies in the subset at some index `j` of `J` with `j < |S|`.

The chosen subsets are those whose indices occur in `J`, in their order in `S`, so they form a
sublist of `S` with at most `|J|` entries. Repeated elements are found by
`Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` once every payload has been rewritten
to the canonical binary code of its value, since a bit string can write one number in two ways.

* `check_sound`, `check_complete`: a passing certificate gives a sublist of `S` and a list of
  covered elements, and conversely.
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`).
* `maximumCoverage_mem_NP`: MAXIMUM COVERAGE belongs to NP.

`verify` and `polyVerify` are adapted from those of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumCoverage

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The element `x` lies in the subset at some index `j` of `J` with `j < |S|`. -/
private def coveredBy (S : List (List ℕ)) (J : List ℕ) (x : ℕ) : Bool :=
  J.any fun j => decide (j < S.length) && (S.getD j []).any fun e => decide (e = x)

/-- The check of a certificate `(J, C)` against an instance `(n, S, K, M)`. -/
private def check (i : MaximumCoverageInstance) (c : List ℕ × List ℕ) : Bool :=
  (i.2.1.all fun s => decide s.Nodup && s.all fun x => decide (x < i.1)) &&
    decide (c.1.length ≤ i.2.2.1) && decide c.2.Nodup && decide (i.2.2.2 ≤ c.2.length) &&
    c.2.all (coveredBy i.2.1 c.1)

/-- The subsets of `S` whose positions, counted from `k`, occur in `J`, in their order in `S`. -/
private def chosen (J : List ℕ) : List (List ℕ) → ℕ → List (List ℕ)
  | [], _ => []
  | s :: S, k => if k ∈ J then s :: chosen J S (k + 1) else chosen J S (k + 1)

private theorem chosen_sublist (J : List ℕ) :
    ∀ (S : List (List ℕ)) (k : ℕ), (chosen J S k).Sublist S
  | [], _ => List.Sublist.slnil
  | s :: S, k => by
    by_cases h : k ∈ J
    · simpa [chosen, h] using (chosen_sublist J S (k + 1)).cons_cons s
    · simpa [chosen, h] using (chosen_sublist J S (k + 1)).cons s

private theorem length_chosen (J : List ℕ) :
    ∀ (S : List (List ℕ)) (k : ℕ),
      (chosen J S k).length = ((List.range' k S.length).filter fun j => decide (j ∈ J)).length
  | [], _ => rfl
  | s :: S, k => by
    by_cases h : k ∈ J <;>
      simp [chosen, h, List.range'_succ, length_chosen J S (k + 1)]

/-- The chosen subsets are at most as many as the entries of `J`. -/
private theorem length_chosen_le (J : List ℕ) (S : List (List ℕ)) :
    (chosen J S 0).length ≤ J.length := by
  rw [length_chosen]
  refine (List.subperm_of_subset ((List.nodup_range' _).filter _) fun j hj => ?_).length_le
  simpa using (List.mem_filter.mp hj).2

private theorem mem_chosen (J : List ℕ) :
    ∀ (S : List (List ℕ)) (k j : ℕ) (hj : j < S.length), k + j ∈ J → S[j] ∈ chosen J S k
  | [], _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | s :: S, k, 0, _, h => by
    have hk : k ∈ J := by simpa using h
    simp [chosen, hk]
  | s :: S, k, j + 1, hj, h => by
    have hm := mem_chosen J S (k + 1) j (by simpa using hj)
      (by rwa [show k + 1 + j = k + (j + 1) by omega])
    by_cases hk : k ∈ J <;> simp [chosen, hk, hm]

/-- **Soundness.** A passing certificate `(J, C)` shows that the instance is well formed, and the
subsets at the indices in `J` form a sublist of `S` with at most `K` entries that covers the
elements of `C`. -/
private theorem check_sound {i : MaximumCoverageInstance} {c : List ℕ × List ℕ}
    (h : check i c = true) : WellFormed i ∧ MaximumCoverageFeasible i := by
  obtain ⟨n, S, K, M⟩ := i
  obtain ⟨J, C⟩ := c
  simp only [check, coveredBy, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hS, hJ⟩, hC⟩, hM⟩, hcov⟩ := h
  have hw : WellFormed (n, S, K, M) := hS
  refine ⟨hw, chosen J S 0, chosen_sublist J S 0, (length_chosen_le J S).trans hJ, C, hC, hM,
    fun x hx => ?_⟩
  obtain ⟨j, hjJ, hjS, e, he, rfl⟩ := hcov x hx
  rw [List.getD_eq_getElem _ _ hjS] at he
  exact ⟨(hw _ (List.getElem_mem hjS)).2 _ he, S[j],
    mem_chosen J S 0 j hjS (by simpa using hjJ), he⟩

/-- **Completeness.** A sublist `T` of `S` and a list `C` of covered elements give the passing
certificate `(J, C)`, with `J` the indices in `S` of the subsets in `T`. -/
private theorem check_complete {n K M : ℕ} {S : List (List ℕ)} (hw : WellFormed (n, S, K, M))
    (hf : MaximumCoverageFeasible (n, S, K, M)) :
    ∃ J C : List ℕ, check (n, S, K, M) (J, C) = true ∧ J.length ≤ S.length ∧
      (∀ j ∈ J, j < S.length) ∧ C.length ≤ S.flatten.length ∧ ∀ x ∈ C, x < n := by
  obtain ⟨T, hT, hTK, C, hC, hM, hcov⟩ := hf
  refine ⟨T.map fun s => S.idxOf s, C, ?_, by simpa using hT.length_le, ?_, ?_,
    fun x hx => (hcov x hx).1⟩
  · simp only [check, coveredBy, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.any_eq_true]
    refine ⟨⟨⟨⟨hw, by simpa using hTK⟩, hC⟩, hM⟩, fun x hx => ?_⟩
    obtain ⟨-, s, hs, hxs⟩ := hcov x hx
    have hlt := List.idxOf_lt_length_of_mem (hT.subset hs)
    refine ⟨S.idxOf s, List.mem_map_of_mem hs, hlt, x, ?_, rfl⟩
    rwa [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]
  · intro j hj
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hj
    exact List.idxOf_lt_length_of_mem (hT.subset hs)
  · refine (List.subperm_of_subset hC fun x hx => ?_).length_le
    obtain ⟨-, s, hs, hxs⟩ := hcov x hx
    exact List.mem_flatten.mpr ⟨s, hT.subset hs, hxs⟩

/-! ### Repeated values in a raw list -/

-- `normStep`, `normFinish` and `scan_norm_none` are copies of the private `natStep`, `natFinish`
-- and `scan_nat` of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, and `scan_norm` is adapted
-- from its `scan_nat_aux`.

/-- A step of the scan that rewrites a payload to the canonical binary code of its value: it
copies the bit and remembers it. -/
private def normStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

/-- The end of that scan: `true` after a last bit `false`. -/
private def normFinish (l : Option Bool) : List Bool := if l = some false then [true] else []

private theorem scan_norm (p : List Bool) :
    ∀ l, StreamScan.scan normStep normFinish l p = p ++ normFinish (p.getLast?.or l) := by
  induction p with
  | nil => intro l; rfl
  | cons b p ih =>
    intro l
    simp only [StreamScan.scan, normStep, ih, List.cons_append, List.nil_append]
    cases p with
    | nil => simp
    | cons c cs =>
      cases hz : (c :: cs).getLast? with
      | none => simp at hz
      | some z => simp [hz]

private theorem scan_norm_none (p : List Bool) :
    StreamScan.scan normStep normFinish none p = Cslib.Complexity.FramedCNF.normalizeNat p := by
  rw [scan_norm]
  cases h : p.getLast? with
  | none => simp [normFinish, Cslib.Complexity.FramedCNF.normalizeNat, h]
  | some c => cases c <;> simp [normFinish, Cslib.Complexity.FramedCNF.normalizeNat, h]

/-- No two frames of `r` have the same value. -/
private def distinctRaw (r : List Bool) : Bool :=
  FrameCount.countCheck false (FrameMap.frameMap normStep normFinish none r) [true, true]

private theorem distinctRaw_eq {r : List Bool} {l : List ℕ} (h : bitDecode r = some l) :
    distinctRaw r = decide l.Nodup := by
  have hn : FrameMap.frameMap normStep normFinish none r =
      ((l.map encodeNat).map delimit).flatten := by
    rw [decode_list_nat] at h
    obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [blocks_decode_sound hb, FrameMap.frameMap_frames]
    simp [scan_norm_none, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      Function.comp_def]
  have hinj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  rw [distinctRaw, hn, FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  simp only [List.all_map, Function.comp_def, List.count_map_of_injective _ _ hinj]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.nodup_iff_count_le_one]
  constructor
  · intro hc a
    by_cases ha : a ∈ l
    · have := hc a ha
      simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not,
        not_le] at this
      omega
    · simp [List.count_eq_zero_of_not_mem ha]
  · intro hc a _
    have := hc a
    simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le]
    omega

/-! ### The check on raw bit strings -/

/-- The raw number `e` is below the raw number `m`, read on `delimit m ++ e`. -/
local notation "ltNat" => fun (m e : List Bool) => decide (decodeNat e < decodeNat m)

/-- The raw number `e` equals the raw number `x`, read on `delimit x ++ e`. -/
local notation "eqNat" => fun (x e : List Bool) => decide (decodeNat e = decodeNat x)

/-- A subset `s` with no repeated elements and only elements below `n`, read on
`delimit n ++ s`. -/
private def setOkRaw (n s : List Bool) : Bool :=
  distinctRaw s && allF ltNat n s

/-- The subset at the index `j` of `S` contains `x`, read on `delimit (delimit x ++ S) ++ j`. -/
private def inSetRaw (d j : List Bool) : Bool :=
  frameLt j (afterFrame d) && anyF eqNat (firstFrame d) (frameAt j (afterFrame d))

/-- `coveredBy` for the element `x`, read on `delimit (delimit S ++ J) ++ x`. -/
private def coveredRaw (c x : List Bool) : Bool :=
  anyF inSetRaw (delimit x ++ firstFrame c) (afterFrame c)

/-- `check` on the raw instance `x` and the raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF setOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    !frameLt (firstFrame (afterFrame (afterFrame x))) (firstFrame w) &&
    distinctRaw (afterFrame w) &&
    frameLt (afterFrame (afterFrame (afterFrame x))) (afterFrame w ++ delimit []) &&
    allF coveredRaw (delimit (firstFrame (afterFrame x)) ++ firstFrame w) (afterFrame w)

/-! ### The raw check reads the decoded check -/

private theorem setOkRaw_eq {nw s : List Bool} {l : List ℕ} (hs : bitDecode s = some l) :
    setOkRaw nw s = (decide l.Nodup && l.all fun x => decide (x < decodeNat nw)) := by
  rw [setOkRaw, distinctRaw_eq hs]
  congr 1
  refine allF_decode hs fun b a hb => ?_
  rw [show decodeNat b = a from Option.some.inj hb]

private theorem inSetRaw_eq {Sw jw xw : List Bool} {S : List (List ℕ)}
    (hS : bitDecode Sw = some S) :
    inSetRaw (delimit xw ++ Sw) jw = (decide (decodeNat jw < S.length) &&
      (S.getD (decodeNat jw) []).any fun e => decide (e = decodeNat xw)) := by
  simp only [inSetRaw, firstFrame_delimit, afterFrame_delimit, frameLt_decode hS]
  by_cases hj : decodeNat jw < S.length
  · simp only [hj, decide_true, Bool.true_and, List.getD_eq_getElem _ _ hj]
    exact anyF_decode (frameAt_decode hS hj) fun b e hb => by
      rw [show decodeNat b = e from Option.some.inj hb]
  · simp [hj]

private theorem coveredRaw_eq {Sw Jw xw : List Bool} {S : List (List ℕ)} {J : List ℕ}
    (hS : bitDecode Sw = some S) (hJ : bitDecode Jw = some J) :
    coveredRaw (delimit Sw ++ Jw) xw = coveredBy S J (decodeNat xw) := by
  rw [coveredRaw, firstFrame_delimit, afterFrame_delimit, coveredBy]
  exact anyF_decode hJ fun b j hb => by
    rw [inSetRaw_eq hS, show decodeNat b = j from Option.some.inj hb]

private theorem decode_append_zero {r : List Bool} {l : List ℕ} (h : bitDecode r = some l) :
    bitDecode (α := List ℕ) (r ++ delimit []) = some (l ++ [0]) := by
  rw [decode_list_nat] at h ⊢
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hb,
    show (bs.map delimit).flatten ++ delimit [] = ((bs ++ [[]]).map delimit).flatten by simp,
    undelimitBlocks_flatten_delimit]
  simp
  rfl

/-- On a decoded instance and a decoded certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MaximumCoverageInstance} {c : List ℕ × List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, S, K, M⟩ := i
  obtain ⟨J, C⟩ := c
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨hS, hr'⟩ := decode_pair_fields hr
  obtain ⟨hK, hM⟩ := decode_pair_fields hr'
  obtain ⟨hJ, hC⟩ := decode_pair_fields hw
  have hn' : decodeNat (firstFrame x) = n := Option.some.inj hn
  have hK' : decodeNat (firstFrame (afterFrame (afterFrame x))) = K := Option.some.inj hK
  have hM' : decodeNat (afterFrame (afterFrame (afterFrame x))) = M := Option.some.inj hM
  rw [checkRaw, check, allF_decode hS fun b s hb => setOkRaw_eq hb, hn', frameLt_decode hJ, hK',
    distinctRaw_eq hC, frameLt_decode (decode_append_zero hC), hM',
    allF_decode hC fun b y hb => by rw [coveredRaw_eq hS hJ, Option.some.inj hb]]
  have hle : (!decide (K < J.length)) = decide (J.length ≤ K) := by
    rw [← decide_not, decide_eq_decide]
    exact Nat.not_lt
  simp only [List.length_append, List.length_singleton, Nat.lt_succ_iff, hle]

/-! ### The raw check is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hDist : ∀ {R : List Bool → List Bool}, IsPolyTime R →
      IsPolyTime fun s => distinctRaw (R s) := fun hR =>
    (StreamScan.polyPair (hR.comp (FrameMap.polyFrameMap _ _ _))
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst _)).comp
      (FrameCount.isPolyTime_countCheck false)
  have hSet : IsPolyTime fun s => setOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (hDist hA)
      (polyAllF (P := ltNat) (polyNatLt hA hF) hF hA)
  have hIn : IsPolyTime fun s => inSetRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt hA (hF.comp hA))
      (polyAnyF (P := eqNat) (polyNatEq hA hF) (hF.comp hF) (polyFrameAt hA (hF.comp hA)))
  have hCov : IsPolyTime fun s => coveredRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hIn (polyPack hA (hF.comp hF)) (hF.comp hA)
  have hn := hX.comp hF
  have hS := hX.comp (hA.comp hF)
  have hK := hX.comp ((hA.comp hA).comp hF)
  have hM := hX.comp ((hA.comp hA).comp hA)
  have hJ := hW.comp hF
  have hC := hW.comp hA
  have hC₁ := StreamScan.polyAppend hC
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst (delimit []))
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyAllF hSet hn hS) (polyNotB (polyFrameLt hK hJ)))
    (hDist hC)) (polyFrameLt hM hC₁)) (polyAllF hCov (polyPack hS hJ) hC)

/-! ### The verifier -/

/-- The verifier on an encoded instance and an encoded certificate: both decode, and the raw
check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MaximumCoverageInstance) q.1).isSome &&
    (bitDecode (α := List ℕ × List ℕ) q.2).isSome && checkRaw q.1 q.2

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MaximumCoverageInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hcert : PolyDecodable (List ℕ × List ℕ) :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **MAXIMUM COVERAGE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem maximumCoverage_mem_NP :
    maximumCoverageDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 8 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaximumCoverageInstance) x with
  | none => simp [maximumCoverageDec, hx, verify]
  | some i =>
    obtain ⟨n, S, K, M⟩ := i
    simp only [maximumCoverageDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨J, C, hc, hJS, hJlt, hCS, hCn⟩ := check_complete hw hf
      refine ⟨bitEncode (J, C), ?_, ?_⟩
      · obtain ⟨hn, hr⟩ := decode_pair_fields hx
        obtain ⟨hSd, -⟩ := decode_pair_fields hr
        have hfr := length_frames x
        have hfr' := length_frames (afterFrame x)
        have hSx : S.length ≤ x.length := by
          have := decoded_list_length_le hSd
          omega
        have hflat : S.flatten.length ≤ x.length := by
          have := sum_le_of_decode List.length (fun b a hb => decoded_list_length_le hb) hSd
          rw [List.length_flatten]
          omega
        have hsize : n.size ≤ x.length + 1 := by
          have h₁ := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
          rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
            BinaryNatEncoding.length_encodeNat,
            Option.some.inj hn] at h₁
          omega
        have hJe := bounded_nat_list_encode_length_le J S.length hJS hJlt
        have hCe := list_nat_encode_length_le C (x.length + 1) fun a ha =>
          (Nat.size_le_size (hCn a ha).le).trans hsize
        have he : bitEncode (J, C) = delimit (bitEncode J) ++ bitEncode C := rfl
        have h₁ : S.length * (2 * S.length + 1) ≤ x.length * (2 * x.length + 1) :=
          Nat.mul_le_mul hSx (by omega)
        have h₂ : C.length * (2 * (x.length + 1) + 1) ≤ x.length * (2 * (x.length + 1) + 1) :=
          Nat.mul_le_mul_right _ (hCS.trans hflat)
        simp only [he, List.length_append, length_delimit, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_one]
        nlinarith
      · simp only [verify, hx, Option.isSome_some, bitDecode_bitEncode, Bool.true_and,
          checkRaw_eq hx (bitDecode_bitEncode (J, C)), hc]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨⟨-, hw⟩, hc⟩ := hv
      obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp hw
      exact check_sound (by rwa [checkRaw_eq hx hc'] at hc)

end MetaMathlibExt.Complexity.NPComplete.MaximumCoverage
