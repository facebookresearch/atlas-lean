/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KFacilityDispersionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MetricKCenterMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.LevinReduction
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.SatTimeM
import Mathlib.Data.Finset.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# K-FACILITY DISPERSION belongs to NP

* `kFacilityDispersion_mem_NP`: K-FACILITY DISPERSION belongs to NP.

## Implementation notes

Membership is obtained through METRIC K-CENTER, as the membership proof of UPGRADING SPANNING
TREE (`CSLibExt.Complexity.NPComplete.UpgradingSpanningTreeMemNP`) goes through MAXIMUM LEAF
SPANNING TREE. For an instance `(d, k, K)` encoded by a bit string of length `n`, the verifier
runs the SAT verifier `Cslib.CookLevin.satVerifier` on the image of the METRIC K-CENTER instance
`(d, k, R)`, for a number `R` with `3n + 3` binary digits, under the polynomial-time reduction to
SAT that `MetaMathlibExt.cook_levin_SAT_np_complete` gives for
`MetaMathlibExt.Complexity.NPComplete.MetricKCenter.metricKCenter_mem_NP`. Certificates of every
length are handled through `Cslib.Complexity.language_satRel`.

A certificate is a framed list `F` of facilities followed by a certificate for the SAT verifier.
The verifier also checks that the input decodes to an instance, that `F` decodes to a list of
pairwise distinct numbers (with
`MetaMathlibExt.Complexity.NPComplete.BanksWinner.polyNodupNatList`), that `2 ≤ k` and `0 < K`,
that `F` has `k` entries, all below the number of rows of `d`, and that `d(f₁, f₂) < K` holds
exactly when `d(f₁, f₂) = 0`, for all entries `f₁` and `f₂` of `F`.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.KFacilityDispersion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyPair polyBlocks unframeBits
  unframeBits_encode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open KCenter (KCenterInstance)
open MetricKCenter (distance)

/-! ### The facilities on decoded instances -/

/-- The entry of the row `r` at the column `f` is below `K` exactly when it is `0`, an entry past
the end of `r` counting as `0`. -/
private def pairOk (r : List ℕ) (K f : ℕ) : Bool :=
  decide (r.getD f 0 < K) == decide (r.getD f 0 = 0)

/-- The check of a list `F` of facilities against a decoded instance `(D, k, K)`: `1 < k`,
`0 < K`, `F` has `k` entries, all below the number of rows of `D`, and for all entries `f₁` and
`f₂` of `F`, the row of `D` at `f₁` passes `pairOk` at `f₂`. -/
private def facCheck (i : KCenterInstance) (F : List ℕ) : Bool :=
  decide (1 < i.2.1) && decide (0 < i.2.2) && decide (F.length = i.2.1) &&
    F.all (fun f => decide (f < i.1.length)) &&
    F.all fun f₁ => F.all (pairOk (i.1.getD f₁ []) i.2.2)

/-- **Soundness of the facilities check.** Let `(D, k, K)` be an instance in which `d(u, v) = 0`
implies `u = v` for all `u` and `v` below the number of rows. A list of pairwise distinct
facilities that passes `facCheck` gives `1 < k`, `0 < K` and a set of `k` vertices pairwise at
distance at least `K`. -/
private theorem facCheck_sound {i : KCenterInstance}
    (hdiag : ∀ u < i.1.length, ∀ v < i.1.length, distance i u v = 0 → u = v) {F : List ℕ}
    (hnd : F.Nodup) (h : facCheck i F = true) :
    1 < i.2.1 ∧ 0 < i.2.2 ∧ KFacilityDispersionFeasible i := by
  obtain ⟨D, k, K⟩ := i
  simp only [facCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hk, hK⟩, hFk⟩, hFN⟩, hdisp⟩ := h
  have hFN' : ∀ f ∈ F, f < D.length := fun f hf => by
    simpa using List.all_eq_true.mp hFN f hf
  refine ⟨hk, hK, F.toFinset.attachFin fun f hf => hFN' f (List.mem_toFinset.mp hf), ?_, ?_⟩
  · rw [Finset.card_attachFin, List.toFinset_card_of_nodup hnd, hFk]
  · intro f₁ hf₁ f₂ hf₂ hne
    rw [Finset.mem_attachFin, List.mem_toFinset] at hf₁ hf₂
    have h₁ := List.all_eq_true.mp (List.all_eq_true.mp hdisp _ hf₁) _ hf₂
    simp only [pairOk, beq_iff_eq, decide_eq_decide] at h₁
    exact Nat.le_of_not_lt fun hlt => hne (Fin.ext (hdiag _ f₁.isLt _ f₂.isLt (h₁.mp hlt)))

/-- **Completeness of the facilities check.** For a well-formed instance with a set `S` of `k`
vertices pairwise at distance at least `K`, the list of the vertices of `S` passes `facCheck`. -/
private theorem facCheck_complete {i : KCenterInstance} (hw : WellFormed i)
    {S : Finset (Fin i.1.length)} (hS : S.card = i.2.1)
    (hd : ∀ f₁ ∈ S, ∀ f₂ ∈ S, f₁ ≠ f₂ → i.2.2 ≤ distance i f₁ f₂) :
    facCheck i (S.toList.map Fin.val) = true := by
  obtain ⟨D, k, K⟩ := i
  obtain ⟨⟨-, -, hdiag, -, -, -, -, hK0⟩, hk2⟩ := hw
  dsimp only at hS hd hdiag hK0 hk2 ⊢
  simp only [distance] at hd hdiag
  simp only [facCheck, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨hk2, hK0⟩, by rw [List.length_map, Finset.length_toList, hS]⟩, ?_⟩, ?_⟩
  · refine List.all_eq_true.mpr fun f hf => decide_eq_true ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hf
    exact j.isLt
  · refine List.all_eq_true.mpr fun f₁ hf₁ => List.all_eq_true.mpr fun f₂ hf₂ => ?_
    obtain ⟨j₁, hj₁, rfl⟩ := List.mem_map.mp hf₁
    obtain ⟨j₂, hj₂, rfl⟩ := List.mem_map.mp hf₂
    rw [Finset.mem_toList] at hj₁ hj₂
    simp only [pairOk, beq_iff_eq, decide_eq_decide]
    by_cases h : j₁ = j₂
    · have := (hdiag _ j₁.isLt _ j₂.isLt).2 (congrArg Fin.val h)
      constructor <;> intro <;> omega
    · have := hd j₁ hj₁ j₂ hj₂ h
      constructor <;> intro <;> omega

/-! ### The facilities on raw bit strings -/

/-- The frame of a decoded list at a binary index `j` decodes to the entry at the index that `j`
encodes, and to `d`, the value of the empty payload, past the end of the list. -/
private theorem bitDecode_frameAt {α : Type} [BitstringEncoding α] {xs : List Bool}
    {as : List α} (h : bitDecode (α := List α) xs = some as) {d : α}
    (hd : bitDecode (α := α) [] = some d) (j : List Bool) :
    bitDecode (α := α) (frameAt j xs) = some (as.getD (decodeNat j) d) := by
  rcases lt_or_ge (decodeNat j) as.length with hj | hj
  · rw [frameAt_decode h hj, List.getD_eq_getElem _ _ hj]
  · have hlt := frameLt_decode h j
    rw [List.getD_eq_default _ _ hj, ← hd]
    congr 1
    unfold frameLt at hlt
    unfold frameAt
    cases hb : undelimitBlocks xs with
    | none => rfl
    | some bs =>
      simp only [hb, decide_eq_decide] at hlt
      exact List.getD_eq_default _ _ (Nat.le_of_not_lt fun h' => absurd (hlt.mp h') (by omega))

/-- `pairOk` on raw data, read on `delimit (delimit r ++ K) ++ f` for a raw row `r`. -/
private def pairOkRaw (c f : List Bool) : Bool :=
  let e := frameAt f (firstFrame c)
  decide (decodeNat e < decodeNat (afterFrame c)) == e.isEmpty

/-- The row of `D` at the facility `f₁` passes `pairOkRaw` at every frame of `F`, read on
`delimit (delimit F ++ (delimit D ++ K)) ++ f₁`. -/
private def rowOkRaw (c f₁ : List Bool) : Bool :=
  allF pairOkRaw (delimit (frameAt f₁ (firstFrame (afterFrame c))) ++ afterFrame (afterFrame c))
    (firstFrame c)

/-- On decoded data, `pairOkRaw` is `pairOk`. -/
private theorem pairOkRaw_eq {rr Kr f : List Bool} {r : List ℕ} {b : ℕ}
    (hr : bitDecode rr = some r) (hb : bitDecode (α := ℕ) f = some b) :
    pairOkRaw (delimit rr ++ Kr) f = pairOk r (decodeNat Kr) b := by
  have he : decodeNat (frameAt f rr) = r.getD b 0 := by
    rw [← (Option.some.inj hb : decodeNat f = b)]
    exact Option.some.inj (bitDecode_frameAt hr (d := 0) rfl f)
  have hz : (frameAt f rr).isEmpty = decide (r.getD b 0 = 0) := by
    rw [← he, Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_iff, decodeNat_eq_zero_iff]
  simp only [pairOkRaw, pairOk, firstFrame_delimit, afterFrame_delimit, he, hz]

/-- On decoded data, `rowOkRaw` checks `pairOk` of the row of `D` at the facility with every
facility of `F`. -/
private theorem rowOkRaw_eq {Fr Dr Kr f₁ : List Bool} {F : List ℕ} {D : List (List ℕ)} {a : ℕ}
    (hF : bitDecode Fr = some F) (hD : bitDecode Dr = some D)
    (ha : bitDecode (α := ℕ) f₁ = some a) :
    rowOkRaw (delimit Fr ++ (delimit Dr ++ Kr)) f₁ =
      F.all (pairOk (D.getD a []) (decodeNat Kr)) := by
  have hrow := bitDecode_frameAt hD (d := []) rfl f₁
  rw [(Option.some.inj ha : decodeNat f₁ = a)] at hrow
  simp only [rowOkRaw, firstFrame_delimit, afterFrame_delimit]
  exact allF_decode hF fun _ _ hb => pairOkRaw_eq hrow hb

/-- `facCheck` on a raw instance `x = delimit D ++ (delimit k ++ K)` and a raw list `F` of
facilities. -/
private def facRaw (x F : List Bool) : Bool :=
  decide (decodeNat [true] < decodeNat (firstFrame (afterFrame x))) &&
    decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    frameCountEq (firstFrame (afterFrame x)) F &&
    allF (fun D f => frameLt f D) (firstFrame x) F &&
    allF rowOkRaw (delimit F ++ (delimit (firstFrame x) ++ afterFrame (afterFrame x))) F

/-- On decoded data, `facRaw` is `facCheck`. -/
private theorem facRaw_eq {x Fr : List Bool} {i : KCenterInstance} {F : List ℕ}
    (hx : bitDecode x = some i) (hF : bitDecode Fr = some F) : facRaw x Fr = facCheck i F := by
  obtain ⟨D, k, K⟩ := i
  obtain ⟨hD, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hk, hK⟩ := decode_pair_fields hx₁
  have ek : decodeNat (firstFrame (afterFrame x)) = k := Option.some.inj hk
  have eK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  simp only [facRaw, facCheck]
  rw [frameCountEq_decode hF,
    allF_decode hF fun f a ha => by rw [frameLt_decode hD, (Option.some.inj ha : decodeNat f = a)],
    allF_decode hF fun f a ha => rowOkRaw_eq hF hD ha, ek, eK,
    show decodeNat [true] = 1 from rfl, show decodeNat [] = 0 from rfl]

/-- `facRaw` on polynomial-time arguments takes polynomial time. -/
private theorem polyFacRaw {X W : List Bool → List Bool} (hX : IsPolyTime X) (hW : IsPolyTime W) :
    IsPolyTime fun s => facRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hE := polyFrameAt hA (hF.comp hF)
  have hPair : IsPolyTime fun s => pairOkRaw (firstFrame s) (afterFrame s) :=
    combine (· == ·) (polyNatLt hE (hF.comp hA)) (hE.comp polyIsEmpty)
  have hRow : IsPolyTime fun s => rowOkRaw (firstFrame s) (afterFrame s) :=
    polyAllF hPair (polyPack (polyFrameAt hA ((hF.comp hA).comp hF)) ((hF.comp hA).comp hA))
      (hF.comp hF)
  have hD := hX.comp hF
  have hk := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hLt : IsPolyTime fun s => (fun D f => frameLt f D) (firstFrame s) (afterFrame s) :=
    polyFrameLt hA hF
  have c₁ := combine Bool.and (polyNatLt (polyConst [true]) hk) (polyNatLt (polyConst []) hK)
  have c₂ := combine Bool.and (combine Bool.and c₁ (polyFrameCountEq hk hW))
    (polyAllF (P := fun D f => frameLt f D) hLt hD hW)
  exact combine Bool.and c₂ (polyAllF hRow (polyPack hW (polyPack hD hK)) hW)

/-! ### The METRIC K-CENTER instance of an input -/

/-- Three copies of the input followed by `false, false, true`. Read as the binary digits of a
number, least significant first, they give a number with `3n + 3` binary digits for an input of
length `n`. -/
private def bigRadius (x : List Bool) : List Bool := x ++ (x ++ (x ++ [false, false, true]))

/-- An entry of a list of naturals has at most as many binary digits as the encoding of the list
has bits. -/
private theorem size_le_length_bitEncode {r : List ℕ} {e : ℕ} (he : e ∈ r) :
    e.size ≤ (bitEncode r).length := by
  induction r with
  | nil => simp at he
  | cons a r ih =>
    change e.size ≤ (delimit (bitEncode a) ++ bitEncode r).length
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    rcases List.mem_cons.mp he with rfl | he
    · omega
    · have := ih he
      omega

/-- An entry of a decoded matrix has at most `3m + 2` binary digits, where `m` is the length of
the bit string that the matrix is decoded from. -/
private theorem size_entry_le {Dr : List Bool} {D : List (List ℕ)} (hD : bitDecode Dr = some D)
    {r : List ℕ} (hr : r ∈ D) {e : ℕ} (he : e ∈ r) : e.size ≤ 3 * Dr.length + 2 := by
  have hs := sum_le_of_decode (fun r : List ℕ => (bitEncode r).length / 3)
    (fun _ _ hb => Nat.div_le_of_le_mul
      (Cslib.Complexity.PolynomialEncoding.decoded_list_nat_encode_length_le hb)) hD
  have h₁ : (bitEncode r).length / 3 ≤ (D.map fun r : List ℕ => (bitEncode r).length / 3).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hr)
  have h₂ := size_le_length_bitEncode he
  omega

/-- A number with at most `3n + 2` binary digits, for the length `n` of `x`, is below the number
that `bigRadius x` encodes. -/
private theorem lt_decodeNat_bigRadius {x : List Bool} {e : ℕ} (h : e.size ≤ 3 * x.length + 2) :
    e < decodeNat (bigRadius x) := by
  have hn : Cslib.Complexity.FramedCNF.normalizeNat (bigRadius x) = bigRadius x := by
    simp [Cslib.Complexity.FramedCNF.normalizeNat, bigRadius]
  have hs : (decodeNat (bigRadius x)).size = 3 * x.length + 3 := by
    rw [← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hn]
    simp only [bigRadius, List.length_append, List.length_cons, List.length_nil]
    omega
  by_contra hle
  have := Nat.size_le_size (Nat.le_of_not_lt hle)
  omega

/-- The METRIC K-CENTER instance `(d, k, R)` read from a raw instance
`x = delimit d ++ (delimit k ++ K)`, where `R` is the number that `bigRadius x` encodes. -/
private def kCenterInput (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ bigRadius x)

/-- `kCenterInput` takes polynomial time. -/
private theorem polyKCenterInput : IsPolyTime kCenterInput := by
  have hb : IsPolyTime bigRadius := by
    have hi := Cslib.Complexity.PolynomialEncoding.polyId
    exact polyAppend hi (polyAppend hi (polyAppend hi (polyConst [false, false, true])))
  unfold kCenterInput
  exact polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame) hb)

/-- On an input that decodes to `(d, k, K)`, `kCenterInput` decodes to `d`, `k` and the number
that `bigRadius` encodes. -/
private theorem bitDecode_kCenterInput {x : List Bool} {D : List (List ℕ)} {k K : ℕ}
    (hx : bitDecode x = some ((D, k, K) : KCenterInstance)) :
    bitDecode (α := KCenterInstance) (kCenterInput x) = some (D, k, decodeNat (bigRadius x)) := by
  obtain ⟨hD, hx₁⟩ := decode_pair_fields hx
  have hk := (decode_pair_fields hx₁).1
  rw [kCenterInput, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit]
  simp only [Option.bind_some, hD, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, hk]
  rfl

/-- On an input that decodes to a well-formed instance, `kCenterInput` is a yes-instance of
METRIC K-CENTER. -/
private theorem metricKCenterDec_kCenterInput {x : List Bool} {i : KCenterInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) :
    MetricKCenter.metricKCenterDec (kCenterInput x) = true := by
  obtain ⟨D, k, K⟩ := i
  obtain ⟨⟨hkc, hsq, hdiag, hsymm, htri, hk0, hkN, -⟩, -⟩ := hw
  have hD := (decode_pair_fields hx).1
  have hDx := length_frames x
  have hent : ∀ c j, (D.getD c []).getD j 0 < decodeNat (bigRadius x) := by
    intro c j
    rcases lt_or_ge c D.length with hc | hc
    · rw [List.getD_eq_getElem _ _ hc]
      rcases lt_or_ge j D[c].length with hj | hj
      · rw [List.getD_eq_getElem _ _ hj]
        exact lt_decodeNat_bigRadius
          ((size_entry_le hD (List.getElem_mem hc) (List.getElem_mem hj)).trans (by omega))
      · rw [List.getD_eq_default _ _ hj]
        exact lt_decodeNat_bigRadius (by simp)
    · rw [List.getD_eq_default _ _ hc]
      exact lt_decodeNat_bigRadius (by simp)
  have hN : 0 < D.length := lt_of_lt_of_le hk0 hkN
  have hrow : (D.getD 0 []).length = D.length := by
    rw [List.getD_eq_getElem _ _ hN]
    exact hsq _ (List.getElem_mem hN)
  simp only [MetricKCenter.metricKCenterDec, bitDecode_kCenterInput hx, decide_eq_true_eq]
  refine ⟨⟨hkc, hsq, hdiag, hsymm, htri, hk0, hkN, lt_decodeNat_bigRadius (by simp)⟩, [0],
    List.nodup_singleton 0, hk0, fun f hf => ?_, List.replicate D.length 0, List.length_replicate,
    fun c hc => ?_⟩
  · obtain rfl := List.mem_singleton.mp hf
    exact lt_of_lt_of_eq hN hrow.symm
  · have h0 : (List.replicate D.length 0).getD c 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_replicate]
    rw [h0]
    exact ⟨List.mem_singleton_self 0, (hent c 0).le⟩

/-- An input that decodes to `(d, k, K)` with `0 < K` and whose `kCenterInput` is a
yes-instance of METRIC K-CENTER meets the metric conditions. -/
private theorem metric_of_kCenterInput {x : List Bool} {D : List (List ℕ)} {k K : ℕ}
    (hx : bitDecode x = some ((D, k, K) : KCenterInstance))
    (h : MetricKCenter.metricKCenterDec (kCenterInput x) = true) (hK : 0 < K) :
    MetricKCenter.WellFormed (D, k, K) := by
  simp only [MetricKCenter.metricKCenterDec, bitDecode_kCenterInput hx, decide_eq_true_eq] at h
  obtain ⟨⟨hkc, hsq, hdiag, hsymm, htri, hk0, hkN, -⟩, -⟩ := h
  exact ⟨hkc, hsq, hdiag, hsymm, htri, hk0, hkN, hK⟩

/-! ### The verifier -/

/-- The raw check, for a map `g` from bit strings to bit strings, on a raw instance `x` and a raw
certificate `w = delimit F ++ u`: `x` decodes to an instance, `F` decodes to a list of pairwise
distinct numbers, `facRaw x F` holds, and the SAT verifier accepts `g (kCenterInput x)` with the
certificate `u`. -/
private def checkRaw (g : List Bool → List Bool) (x w : List Bool) : Bool :=
  (bitDecode (α := KCenterInstance) x).isSome &&
    (bitDecode (α := List ℕ) (firstFrame w)).any (fun l => decide l.Nodup) &&
    facRaw x (firstFrame w) &&
    (Cslib.CookLevin.satVerifier (g (kCenterInput x), afterFrame w)).ret

/-- For a polynomial-time `g`, `checkRaw g` on polynomial-time arguments takes polynomial time. -/
private theorem polyCheckRaw {g : List Bool → List Bool} (hg : IsPolyTime g)
    {X W : List Bool → List Bool} (hX : IsPolyTime X) (hW : IsPolyTime W) :
    IsPolyTime fun s => checkRaw g (X s) (W s) := by
  have hinst : PolyDecodable KCenterInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hFw := hW.comp polyFirstFrame
  exact combine Bool.and (combine Bool.and (combine Bool.and (hinst _ hX)
      (BanksWinner.polyNodupNatList hFw)) (polyFacRaw hX hFw))
    ((polyPair ((hX.comp polyKCenterInput).comp hg) (hW.comp polyAfterFrame)).comp
      Cslib.Complexity.SatVerifier.Machine.isPolyTime_satVerifier)

-- The use of `cook_levin_SAT_np_complete` and `satVerifier_verifies` follows `graphVerifier_exists`
-- of `CSLibExt.Complexity.NPComplete.UpgradingSpanningTreeMemNP`, and `hV` follows `polyVerify` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
/-- **K-FACILITY DISPERSION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem kFacilityDispersion_mem_NP :
    kFacilityDispersionDec ∈ Cslib.Complexity.NP := by
  obtain ⟨g, hg, hred⟩ := cook_levin_SAT_np_complete.2 _ MetricKCenter.metricKCenter_mem_NP
  obtain ⟨p, hp⟩ := (polyKCenterInput.comp hg).length_bound
  have hV : IsPolyTime fun q : List Bool × List Bool => checkRaw g q.1 q.2 := by
    have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    refine polyFromRaw (polyCheckRaw hg (polyFirstFrame.comp hu) (polyAfterFrame.comp hu))
      fun q => ?_
    change checkRaw g (unframeBits (firstFrame (delimit (bitEncode q.1) ++ bitEncode q.2)))
      (unframeBits (afterFrame (delimit (bitEncode q.1) ++ bitEncode q.2))) = checkRaw g q.1 q.2
    rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]
  refine ⟨2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1 + p, fun q => checkRaw g q.1 q.2, hV,
    fun x => ?_⟩
  cases hx : bitDecode (α := KCenterInstance) x with
  | none => simp [kFacilityDispersionDec, checkRaw, hx]
  | some i =>
    simp only [kFacilityDispersionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, S, hS, hd⟩
      have hsat : Cslib.CookLevin.satDec (g (kCenterInput x)) = true := by
        rw [← hred]
        exact metricKCenterDec_kCenterInput hx hw
      obtain ⟨u, hu, hv⟩ := (Cslib.CookLevin.satVerifier_verifies _).mp hsat
      rw [Polynomial.eval_X] at hu
      have hkN : i.2.1 ≤ i.1.length := by
        obtain ⟨⟨-, -, -, -, -, -, h, -⟩, -⟩ := hw
        exact h
      refine ⟨delimit (bitEncode (S.toList.map Fin.val)) ++ u, ?_, ?_⟩
      · have hN : i.1.length ≤ x.length :=
          Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hx
        have hF := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le
          (S.toList.map Fin.val) i.1.length
          (by rw [List.length_map, Finset.length_toList, hS]; exact hkN)
          (fun f hf => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hf; exact j.isLt)
        have h₁ : i.1.length * (2 * i.1.length + 1) ≤ x.length * (2 * x.length + 1) := by
          gcongr
        have h₂ : u.length ≤ p.eval x.length := hu.trans (hp x)
        simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
        linarith
      · simp only [checkRaw, Bool.and_eq_true, firstFrame_delimit, afterFrame_delimit, hx,
          Option.isSome_some, bitDecode_bitEncode, Option.any_some, decide_eq_true_eq, hv,
          facRaw_eq hx (bitDecode_bitEncode (S.toList.map Fin.val)), facCheck_complete hw hS hd,
          and_true, true_and]
        exact (Finset.nodup_toList S).map Fin.val_injective
    · rintro ⟨w, -, hv⟩
      simp only [checkRaw, Bool.and_eq_true] at hv
      obtain ⟨⟨⟨-, hnd⟩, hfac⟩, hsat⟩ := hv
      cases hF : bitDecode (α := List ℕ) (firstFrame w) with
      | none => simp [hF] at hnd
      | some F =>
        simp only [hF, Option.any_some, decide_eq_true_eq] at hnd
        rw [facRaw_eq hx hF] at hfac
        have hm : MetricKCenter.metricKCenterDec (kCenterInput x) = true := by
          rw [hred, ← Cslib.Complexity.language_satRel]
          exact Cslib.SearchProblemsWanted.SearchRel.language_eq_true_iff.mpr ⟨afterFrame w, hsat⟩
        obtain ⟨D, k, K⟩ := i
        have hK : 0 < K := by
          have h := hfac
          simp only [facCheck, Bool.and_eq_true, decide_eq_true_eq] at h
          exact h.1.1.1.2
        have hmw := metric_of_kCenterInput hx hm hK
        obtain ⟨-, -, hdiag, -⟩ := id hmw
        obtain ⟨hk, -, hfeas⟩ :=
          facCheck_sound (fun u hu v hv h => (hdiag u hu v hv).1 h) hnd hfac
        exact ⟨⟨hmw, hk⟩, hfeas⟩

end MetaMathlibExt.Complexity.NPComplete.KFacilityDispersion
