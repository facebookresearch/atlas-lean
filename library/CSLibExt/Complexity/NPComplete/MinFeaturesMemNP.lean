/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinFeaturesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# MIN-FEATURES belongs to NP

A certificate for an instance `(f, X, n)` is a list `L` of input features. The check
`check i L` asks that the instance is well formed, that `n ≤ f`, that `L` has at most `n`
entries, each below `f`, and that any two examples of `X` that agree on every feature of `L` have
the same target value. `L` may list fewer than `n` features, so that an instance with no examples,
whose numbers `f` and `n` need not be small, passes the empty certificate when `n ≤ f`.

* `check_sound`: a passing certificate gives a well-formed instance with a sufficient set of
  exactly `n` features, the features of `L` enlarged inside `{0, …, f - 1}`.
* `check_complete`: a well-formed instance with a sufficient set `S` of exactly `n` features
  passes `certificateOf i S`, the list of the features of `S`, or the empty list when there are
  no examples. That certificate has at most `|x| (2 |x| + 1)` bits on an encoding `x`
  (`length_certificateOf_le`): with an example, `n ≤ f ≤ |x|`, since every example has `f`
  feature values.
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `minFeatures_mem_NP`: MIN-FEATURES belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinFeatures

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- Two examples `x` and `y` agree on every feature of `L`, a feature value missing from an
example's vector counting as false. -/
private def agree (L : List ℕ) (x y : List Bool × Bool) : Bool :=
  L.all fun j => x.1.getD j false == y.1.getD j false

/-- The check of a certificate `L` against a decoded instance `(f, X, n)`. -/
private def check (i : MinFeaturesInstance) (L : List ℕ) : Bool :=
  i.2.1.all (fun x => decide (x.1.length = i.1)) && !decide (i.1 < i.2.2) &&
    !decide (i.2.2 < L.length) && L.all (fun j => decide (j < i.1)) &&
    i.2.1.all fun x => i.2.1.all fun y => !agree L x y || x.2 == y.2

/-- **Soundness.** A passing certificate gives a well-formed instance with a sufficient set of
exactly `n` features. -/
private theorem check_sound {i : MinFeaturesInstance} {L : List ℕ} (h : check i L = true) :
    WellFormed i ∧ MinFeaturesFeasible i := by
  classical
  obtain ⟨f, X, n⟩ := i
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, not_lt] at h
  obtain ⟨⟨⟨⟨hwf, hnf⟩, hLn⟩, hLf⟩, hX⟩ := h
  refine ⟨hwf, ?_⟩
  -- The features of `L`, enlarged to exactly `n` features.
  let T : Finset (Fin f) := Finset.univ.filter fun k => (k : ℕ) ∈ L
  have hT : T.card ≤ n := by
    have hTL : T.card ≤ L.toFinset.card :=
      Finset.card_le_card_of_injOn Fin.val (fun k hk => by simpa [T] using hk)
        (fun a _ b _ hab => Fin.ext hab)
    have := List.toFinset_card_le L
    omega
  obtain ⟨S, hTS, hS⟩ := Finset.exists_superset_card_eq hT (by simpa using hnf)
  refine ⟨S, hS, fun x hx y hy hxy => ?_⟩
  have hag : agree L x y = true := by
    simp only [agree, List.all_eq_true, beq_iff_eq]
    exact fun j hj => hxy ⟨j, hLf j hj⟩ (hTS (by simp [T, hj]))
  rcases hX x hx y hy with h | h
  · rw [hag] at h
    contradiction
  · exact h

/-- The certificate of a set `S` of input features: its features, or the empty list when there
are no examples. -/
private noncomputable def certificateOf (i : MinFeaturesInstance) (S : Finset (Fin i.1)) :
    List ℕ :=
  if i.2.1 = [] then [] else S.toList.map Fin.val

/-- **Completeness.** A well-formed instance with a sufficient set `S` of exactly `n` features
passes the certificate of `S`. -/
private theorem check_complete {i : MinFeaturesInstance} (hw : WellFormed i)
    {S : Finset (Fin i.1)} (hS : S.card = i.2.2)
    (hsuff : ∀ x ∈ i.2.1, ∀ y ∈ i.2.1,
      (∀ j ∈ S, x.1.getD j false = y.1.getD j false) → x.2 = y.2) :
    check i (certificateOf i S) = true := by
  have hnf : i.2.2 ≤ i.1 := hS ▸ card_finset_fin_le S
  unfold certificateOf
  split_ifs with hX
  · simp [check, hX, hnf]
  · simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, not_lt]
    refine ⟨⟨⟨⟨hw, hnf⟩, by simp [hS]⟩, fun j hj => ?_⟩, fun x hx y hy => ?_⟩
    · simp only [List.mem_map, Finset.mem_toList] at hj
      obtain ⟨k, -, rfl⟩ := hj
      exact k.isLt
    · cases hag : agree (S.toList.map Fin.val) x y
      · exact Or.inl rfl
      · refine Or.inr (hsuff x hx y hy fun k hk => ?_)
        simp only [agree, List.all_eq_true, beq_iff_eq] at hag
        exact hag k (List.mem_map_of_mem (Finset.mem_toList.mpr hk))

/-! ### The check on raw bit strings -/

/-- Two vectors `xv` and `yv` that take the same value at the feature `j`, a missing value
counting as false, read on `delimit (delimit xv ++ yv) ++ j`. -/
private def agreeAtRaw (c j : List Bool) : Bool :=
  (frameAt j (firstFrame c)).headD false == (frameAt j (afterFrame c)).headD false

/-- Two examples `x` and `y` that have the same target value if they agree on every feature of
the certificate `L`, read on `delimit (delimit L ++ x) ++ y`. -/
private def pairOkRaw (c y : List Bool) : Bool :=
  !allF agreeAtRaw (delimit (firstFrame (afterFrame c)) ++ firstFrame y) (firstFrame c) ||
    ((afterFrame (afterFrame c)).headD false == (afterFrame y).headD false)

/-- An example `x` that passes `pairOkRaw` with every example of `X`, read on
`delimit (delimit L ++ X) ++ x`. -/
private def rowOkRaw (c x : List Bool) : Bool :=
  allF pairOkRaw (delimit (firstFrame c) ++ x) (afterFrame c)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF (fun F e => frameCountEq F (firstFrame e)) (firstFrame x)
      (firstFrame (afterFrame x)) &&
    !decide (decodeNat (firstFrame x) < decodeNat (afterFrame (afterFrame x))) &&
    !frameLt (afterFrame (afterFrame x)) w &&
    allF (fun F j => decide (decodeNat j < decodeNat F)) (firstFrame x) w &&
    allF rowOkRaw (delimit w ++ firstFrame (afterFrame x)) (firstFrame (afterFrame x))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MinFeaturesInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

/-- The first bit of the frame at index `j` of a decoded vector is its value at `j`, a missing
value counting as false. -/
private theorem headD_frameAt {p v : List Bool} (h : bitDecode (α := List Bool) p = some v)
    (j : List Bool) : (frameAt j p).headD false = v.getD (decodeNat j) false := by
  by_cases hj : decodeNat j < v.length
  · rw [bool_eq_of_decode (frameAt_decode h hj), List.getD_eq_getElem _ _ hj]
    rfl
  · rw [List.getD_eq_default _ _ (by omega)]
    change (undelimitBlocks p).bind (List.mapM bitDecode) = some v at h
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    have hl := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some _ hm
    simp only [frameAt, hb, List.getD_eq_default _ _ (show bs.length ≤ decodeNat j by omega)]
    rfl

private theorem agreeAtRaw_eq {Xv Yv jb xv yv : List Bool} {j : ℕ}
    (hx : bitDecode (α := List Bool) Xv = some xv) (hy : bitDecode (α := List Bool) Yv = some yv)
    (hj : bitDecode (α := ℕ) jb = some j) :
    agreeAtRaw (delimit Xv ++ Yv) jb = (xv.getD j false == yv.getD j false) := by
  have ej : decodeNat jb = j := Option.some.inj hj
  simp only [agreeAtRaw, firstFrame_delimit, afterFrame_delimit, headD_frameAt hx,
    headD_frameAt hy, ej]

private theorem pairOkRaw_eq {w b b' : List Bool} {L : List ℕ} {x y : List Bool × Bool}
    (hw : bitDecode w = some L) (hb : bitDecode b = some x) (hb' : bitDecode b' = some y) :
    pairOkRaw (delimit w ++ b) b' = (!agree L x y || x.2 == y.2) := by
  obtain ⟨xv, xt⟩ := x
  obtain ⟨yv, yt⟩ := y
  obtain ⟨hxv, hxt⟩ := decode_pair_fields hb
  obtain ⟨hyv, hyt⟩ := decode_pair_fields hb'
  simp only [pairOkRaw, firstFrame_delimit, afterFrame_delimit, bool_eq_of_decode hxt,
    bool_eq_of_decode hyt, List.headD_cons]
  rw [allF_decode hw (fun jb j hj => agreeAtRaw_eq hxv hyv hj)]
  rfl

private theorem rowOkRaw_eq {w Xp b : List Bool} {L : List ℕ} {X : List (List Bool × Bool)}
    {x : List Bool × Bool} (hw : bitDecode w = some L) (hX : bitDecode Xp = some X)
    (hb : bitDecode b = some x) :
    rowOkRaw (delimit w ++ Xp) b = X.all fun y => !agree L x y || x.2 == y.2 := by
  simp only [rowOkRaw, firstFrame_delimit, afterFrame_delimit]
  exact allF_decode hX fun b' y hb' => pairOkRaw_eq hw hb hb'

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MinFeaturesInstance} {L : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some L) : checkRaw x w = check i L := by
  obtain ⟨f, X, n⟩ := i
  obtain ⟨hF, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hX, hN⟩ := decode_pair_fields hx₁
  have ef : decodeNat (firstFrame x) = f := Option.some.inj hF
  have en : decodeNat (afterFrame (afterFrame x)) = n := Option.some.inj hN
  simp only [checkRaw, check]
  rw [allF_decode hX (fun e ex he => by
      rw [frameCountEq_decode (decode_pair_fields he).1, ef]),
    allF_decode hw (fun jb j hj => by rw [show decodeNat jb = j from Option.some.inj hj, ef]),
    allF_decode hX (fun b x hb => rowOkRaw_eq hw hX hb), frameLt_decode hw, ef, en]

private theorem verify_of_decode {x w : List Bool} {i : MinFeaturesInstance} {L : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some L) :
    verify (x, w) = check i L := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := MinFeaturesInstance) x = none) (w : List Bool) :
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
  have hAgree : IsPolyTime fun s => agreeAtRaw (firstFrame s) (afterFrame s) :=
    combine (fun a b => a == b) (polyHead (polyFrameAt hA (hF.comp hF)))
      (polyHead (polyFrameAt hA (hF.comp hA)))
  have hPair : IsPolyTime fun s => pairOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (polyNotB (polyAllF hAgree (polyPack ((hF.comp hA).comp hF) (hA.comp hF)) (hF.comp hF)))
      (combine (fun a b => a == b) (polyHead ((hF.comp hA).comp hA)) (polyHead (hA.comp hA)))
  have hRow : IsPolyTime fun s => rowOkRaw (firstFrame s) (afterFrame s) :=
    polyAllF hPair (polyPack (hF.comp hF) hA) (hF.comp hA)
  have hFp := hX.comp hF
  have hXp := (hX.comp hA).comp hF
  have hNp := (hX.comp hA).comp hA
  have hwf := polyAllF (P := fun F e => frameCountEq F (firstFrame e))
    (polyFrameCountEq hF (hA.comp hF)) hFp hXp
  have hnf := polyNotB (polyNatLt hFp hNp)
  have hLn := polyNotB (polyFrameLt hNp hW)
  have hLf := polyAllF (P := fun F j => decide (decodeNat j < decodeNat F)) (polyNatLt hA hF)
    hFp hW
  have hag := polyAllF hRow (polyPack hW hXp) hXp
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hwf hnf) hLn)
    hLf) hag

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MinFeaturesInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod (polyDecodable_list polyDecodable_bool)
        polyDecodable_bool)) polyDecodable_nat)
  have hcert : PolyDecodable (List ℕ) := polyDecodable_list polyDecodable_nat
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

/-- An example of a decoded instance has at most as many feature values as the encoding has
bits. -/
private theorem length_le_of_mem {x : List Bool} {i : MinFeaturesInstance}
    (hx : bitDecode x = some i) {e : List Bool × Bool} (he : e ∈ i.2.1) :
    e.1.length ≤ x.length := by
  obtain ⟨f, X, n⟩ := i
  obtain ⟨Fp, r, rfl, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Xp, Np, rfl, hXp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  have hsum := sum_le_of_decode (fun e : List Bool × Bool => e.1.length)
    (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hb) hXp
  have hmem := List.le_sum_of_mem
    (List.mem_map_of_mem (f := fun e : List Bool × Bool => e.1.length) (show e ∈ X from he))
  simp only [List.length_append, length_delimit]
  omega

/-- **The certificate is short.** The certificate of a set of exactly `n` features of a
well-formed instance is at most `|x| (2 |x| + 1)` bits long on an encoding `x`. -/
private theorem length_certificateOf_le {x : List Bool} {i : MinFeaturesInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {S : Finset (Fin i.1)}
    (hS : S.card = i.2.2) :
    (bitEncode (certificateOf i S)).length ≤ x.length * (2 * x.length + 1) := by
  unfold certificateOf
  split_ifs with hX
  · exact Nat.zero_le _
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hX
    have hf : i.1 ≤ x.length := hw e he ▸ length_le_of_mem hx he
    have hb := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le
      (S.toList.map Fin.val) i.1 (by simpa [hS] using card_finset_fin_le S) (by simp)
    exact hb.trans (Nat.mul_le_mul hf (by omega))

/-- **MIN-FEATURES belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem minFeatures_mem_NP :
    minFeaturesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MinFeaturesInstance) x with
  | none =>
    simp [minFeaturesDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [minFeaturesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, S, hS, hsuff⟩
      refine ⟨bitEncode (certificateOf i S), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hw hS
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hS hsuff
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some L =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MinFeatures
