/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HittingSetSizeTwoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# HITTING SET with subsets of size at most 2 belongs to NP

A certificate is a list `L` of natural numbers. The check `check i L` asks that the instance
`(n, C, K)` is well formed (`0 < K ≤ n`, and each subset in `C` has at most two entries, each
below `n`, and two different entries when it has two), that `L` has at most `K` entries, and that
each subset in `C` has an entry that `L` lists. Elements are only compared, never enumerated, so
the certificate stays short when `n` and `K` are large.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  hitting set of at most `K` elements, the elements of `{0, …, n - 1}` that `L` lists; and a
  well-formed instance with a hitting set `S'` of at most `K` elements passes the certificate that
  lists, without repetition, the entries of the subsets in `C` that lie in `S'`, which has at most
  `(|x| + 1)²` bits on an encoding `x` (`length_certificateOf_le_of_decode`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `hittingSetSizeTwo_mem_NP`: HITTING SET with subsets of size at most 2 belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HittingSetSizeTwo

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open HittingSet (HittingSetInstance HittingSetFeasible)

/-! ### The check on decoded instances -/

/-- A subset `c` with at most two entries, each below `n`, and two different entries when it has
two. -/
private def subsetOk (n : ℕ) (c : List ℕ) : Bool :=
  !decide (2 < c.length) && c.all (fun e => decide (e < n)) &&
    (!decide (1 < c.length) || !decide (c.getD 0 0 = c.getD 1 0))

/-- The check of a certificate `L` against a decoded instance `(n, C, K)`. -/
private def check (i : HittingSetInstance) (L : List ℕ) : Bool :=
  decide (0 < i.2.2) && !decide (i.1 < i.2.2) && i.2.1.all (subsetOk i.1) &&
    !decide (i.2.2 < L.length) && i.2.1.all fun c => c.any fun e => L.any fun y => decide (y = e)

private theorem subsetOk_iff (n : ℕ) (c : List ℕ) :
    subsetOk n c = true ↔ c.length ≤ 2 ∧ (∀ e ∈ c, e < n) ∧ c.Nodup := by
  match c with
  | [] => simp [subsetOk]
  | [a] => simp [subsetOk]
  | [a, b] => simp [subsetOk, and_assoc]
  | a :: b :: d :: l => simp [subsetOk]

/-- **Soundness.** A passing certificate gives a well-formed instance with a hitting set of at
most `K` elements. -/
private theorem check_sound {i : HittingSetInstance} {L : List ℕ} (h : check i L = true) :
    WellFormed i ∧ HittingSetFeasible i := by
  obtain ⟨n, C, K⟩ := i
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hK, hKn⟩, hC⟩, hL⟩, hhit⟩ := h
  have hsub := fun c hc => (subsetOk_iff n c).mp (hC c hc)
  refine ⟨⟨⟨fun c hc => ⟨(hsub c hc).2.2, (hsub c hc).2.1⟩, hK, by dsimp only; omega⟩,
    fun c hc => (hsub c hc).1⟩, Finset.univ.filter fun x : Fin n => (x : ℕ) ∈ L, ?_, ?_⟩
  · calc (Finset.univ.filter fun x : Fin n => (x : ℕ) ∈ L).card ≤ L.toFinset.card :=
          Finset.card_le_card_of_injOn Fin.val (fun x hx => by simpa using hx)
            Fin.val_injective.injOn
      _ ≤ L.length := List.toFinset_card_le L
      _ ≤ K := by omega
  · intro c hc
    obtain ⟨e, he, y, hy, rfl⟩ := hhit c hc
    exact ⟨⟨y, (hsub c hc).2.1 y he⟩, by simpa using hy, he⟩

/-- The certificate of a hitting set `T`: the entries of the subsets in `C` that lie in `T`,
without repetition. -/
private def certificateOf (C : List (List ℕ)) (T : Finset ℕ) : List ℕ :=
  (C.flatten.filter (· ∈ T)).dedup

private theorem mem_certificateOf {C : List (List ℕ)} {T : Finset ℕ} {y : ℕ} :
    y ∈ certificateOf C T ↔ y ∈ C.flatten ∧ y ∈ T := by
  simp only [certificateOf, List.mem_dedup, List.mem_filter, decide_eq_true_eq]

/-- **Completeness.** A well-formed instance with a hitting set of at most `K` elements passes the
certificate of that hitting set. -/
private theorem check_complete {i : HittingSetInstance} (hw : WellFormed i)
    {S : Finset (Fin i.1)} (hS : S.card ≤ i.2.2) (hhit : ∀ c ∈ i.2.1, ∃ x ∈ S, (x : ℕ) ∈ c) :
    check i (certificateOf i.2.1 (S.map Fin.valEmbedding)) = true := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨⟨hC, hK, hKn⟩, h2⟩ := hw
  dsimp only at S hS hhit hC hK hKn h2 ⊢
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true, not_lt]
  refine ⟨⟨⟨⟨hK, hKn⟩, fun c hc => (subsetOk_iff n c).mpr ⟨h2 c hc, (hC c hc).2, (hC c hc).1⟩⟩,
    ?_⟩, ?_⟩
  · calc (certificateOf C (S.map Fin.valEmbedding)).length
        = (certificateOf C (S.map Fin.valEmbedding)).toFinset.card :=
          (List.toFinset_card_of_nodup (List.nodup_dedup _)).symm
      _ ≤ (S.map Fin.valEmbedding).card :=
          Finset.card_le_card fun y hy => (mem_certificateOf.mp (List.mem_toFinset.mp hy)).2
      _ = S.card := Finset.card_map _
      _ ≤ K := hS
  · intro c hc
    obtain ⟨x, hx, hxc⟩ := hhit c hc
    exact ⟨x, hxc, x, mem_certificateOf.mpr ⟨List.mem_flatten.mpr ⟨c, hc, hxc⟩,
      Finset.mem_map_of_mem _ hx⟩, rfl⟩

/-! ### The check on raw bit strings -/

/-- A subset `c`, read on `delimit N ++ c`: at most two entries, each below `N`, and two different
entries when it has two. -/
private def subsetOkRaw (N c : List Bool) : Bool :=
  !frameLt (encodeNat 2) c && allF (fun N e => decide (decodeNat e < decodeNat N)) N c &&
    (!frameLt (encodeNat 1) c ||
      !decide (decodeNat (frameAt [] c) = decodeNat (frameAt (encodeNat 1) c)))

/-- A certificate entry `y` equal to the entry `e`, read on `delimit e ++ y`. -/
private def eqRaw (e y : List Bool) : Bool :=
  decide (decodeNat y = decodeNat e)

/-- An entry `e` that the certificate `w` lists, read on `delimit w ++ e`. -/
private def memRaw (w e : List Bool) : Bool :=
  anyF eqRaw e w

/-- A subset `c` that meets the certificate `w`, read on `delimit w ++ c`. -/
private def hitRaw (w c : List Bool) : Bool :=
  anyF memRaw w c

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    !decide (decodeNat (firstFrame x) < decodeNat (afterFrame (afterFrame x))) &&
    allF subsetOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    !frameLt (afterFrame (afterFrame x)) w && allF hitRaw w (firstFrame (afterFrame x))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := HittingSetInstance) q.1).isSome && (bitDecode (α := List ℕ) q.2).isSome &&
    checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem decodeNat_frameAt {c : List Bool} {cl : List ℕ}
    (hc : bitDecode (α := List ℕ) c = some cl) {j : List Bool} (hj : decodeNat j < cl.length) :
    decodeNat (frameAt j c) = cl.getD (decodeNat j) 0 := by
  rw [decodeNat_eq_of_decode (frameAt_decode hc hj), List.getD_eq_getElem _ _ hj]

private theorem subsetOkRaw_eq (N c : List Bool) {cl : List ℕ}
    (hc : bitDecode (α := List ℕ) c = some cl) : subsetOkRaw N c = subsetOk (decodeNat N) cl := by
  simp only [subsetOkRaw, subsetOk, frameLt_decode hc, decode_encodeNat]
  rw [allF_decode hc (Q := fun e => decide (e < decodeNat N)) fun e v he => by
    rw [decodeNat_eq_of_decode he]]
  by_cases h1 : 1 < cl.length
  · have h0 : decodeNat ([] : List Bool) < cl.length := by
      rw [show decodeNat ([] : List Bool) = 0 from rfl]
      omega
    have h1' : decodeNat (encodeNat 1) < cl.length := by
      rwa [decode_encodeNat]
    rw [decodeNat_frameAt hc h0, decodeNat_frameAt hc h1', decode_encodeNat]
    rfl
  · simp [h1]

private theorem memRaw_eq (w e : List Bool) {L : List ℕ} {v : ℕ}
    (hw : bitDecode (α := List ℕ) w = some L) (he : bitDecode (α := ℕ) e = some v) :
    memRaw w e = L.any fun y => decide (y = v) := by
  simp only [memRaw]
  rw [anyF_decode hw]
  intro y u hy
  simp only [eqRaw, decodeNat_eq_of_decode hy, decodeNat_eq_of_decode he]

private theorem hitRaw_eq (w c : List Bool) {L cl : List ℕ}
    (hw : bitDecode (α := List ℕ) w = some L) (hc : bitDecode (α := List ℕ) c = some cl) :
    hitRaw w c = cl.any fun e => L.any fun y => decide (y = e) := by
  simp only [hitRaw]
  rw [anyF_decode hc]
  intro e v he
  exact memRaw_eq w e hw he

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : HittingSetInstance} {L : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some L) : checkRaw x w = check i L := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hC, hK⟩ := decode_pair_fields hx₁
  simp only [checkRaw, check]
  rw [allF_decode hC fun c cl hc => subsetOkRaw_eq _ c hc, frameLt_decode hw,
    allF_decode hC fun c cl hc => hitRaw_eq w c hw hc, decodeNat_eq_of_decode hN,
    decodeNat_eq_of_decode hK]
  rfl

private theorem verify_of_decode {x w : List Bool} {i : HittingSetInstance} {L : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some L) : verify (x, w) = check i L := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := HittingSetInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := List ℕ) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hc := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hSub : IsPolyTime fun s => subsetOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNotB (polyFrameLt (hc (encodeNat 2)) hA))
      (polyAllF (P := fun N e => decide (decodeNat e < decodeNat N)) (polyNatLt hA hF) hF hA))
      (combine Bool.or (polyNotB (polyFrameLt (hc (encodeNat 1)) hA))
        (polyNotB (polyNatEq (polyFrameAt (hc []) hA) (polyFrameAt (hc (encodeNat 1)) hA))))
  have hEq : IsPolyTime fun s => eqRaw (firstFrame s) (afterFrame s) := polyNatEq hA hF
  have hMem : IsPolyTime fun s => memRaw (firstFrame s) (afterFrame s) := polyAnyF hEq hA hF
  have hHit : IsPolyTime fun s => hitRaw (firstFrame s) (afterFrame s) := polyAnyF hMem hF hA
  have hN := hX.comp hF
  have hC := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatLt (hc []) hK) (polyNotB (polyNatLt hN hK))) (polyAllF hSub hN hC))
    (polyNotB (polyFrameLt hK hW))) (polyAllF hHit hW hC)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable HittingSetInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat)
  have hcert : PolyDecodable (List ℕ) := polyDecodable_list polyDecodable_nat
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

/-- **The certificate is short.** The certificate of a set `T` against a well-formed instance is
at most `(|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le_of_decode {x : List Bool} {i : HittingSetInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (T : Finset ℕ) :
    (bitEncode (certificateOf i.2.1 T)).length ≤ (x.length + 1) ^ 2 := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨Np, r, rfl, hNp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Cp, Kp, rfl, hCp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  have en : decodeNat Np = n := Option.some.inj hNp
  dsimp only at hw ⊢
  have hcount : (certificateOf C T).length ≤ Cp.length :=
    calc (certificateOf C T).length ≤ C.flatten.length :=
          ((List.dedup_sublist _).trans List.filter_sublist).length_le
      _ = (C.map List.length).sum := List.length_flatten
      _ ≤ Cp.length := sum_le_of_decode List.length
          (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hCp
  have hsize : ∀ y ∈ certificateOf C T, y.size ≤ n.size := by
    intro y hy
    obtain ⟨c, hc, hyc⟩ := List.mem_flatten.mp (mem_certificateOf.mp hy).1
    exact Nat.size_le_size ((hw.1.1 c hc).2 y hyc).le
  have hl := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ _ hsize
  have hsn : n.size ≤ Np.length + 1 := by
    rw [← en, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le Np
  have h₁ : (certificateOf C T).length * (2 * n.size + 1) ≤ Cp.length * (2 * Np.length + 3) :=
    Nat.mul_le_mul hcount (by omega)
  simp only [List.length_append, length_delimit]
  have h₂ : Cp.length * (2 * Np.length + 3) ≤
      (2 * Np.length + 1 + (2 * Cp.length + 1 + Kp.length) + 1) *
        (2 * Np.length + 1 + (2 * Cp.length + 1 + Kp.length) + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [sq]
  omega

/-- **HITTING SET with subsets of size at most 2 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem hittingSetSizeTwo_mem_NP :
    hittingSetSizeTwoDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨(Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := HittingSetInstance) x with
  | none =>
    simp [hittingSetSizeTwoDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [hittingSetSizeTwoDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, S, hS, hhit⟩
      refine ⟨bitEncode (certificateOf i.2.1 (S.map Fin.valEmbedding)), ?_, ?_⟩
      · simpa using length_certificateOf_le_of_decode hx hw _
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hS hhit
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some L =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.HittingSetSizeTwo
