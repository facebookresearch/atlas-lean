/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KCenterDefs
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
# k-CENTER (GENERALIZED, NONMETRIC) belongs to NP

A certificate is a pair `(F, A)` of lists of natural numbers: the open locations `F` and, for each
client `c`, the location `A_c` that serves it. The check `check i w` asks that the instance
`(D, K, B)` is well formed (every row as long as the first one), that the locations of `F` are
distinct, below the number `n` of locations (the length of the first row) and at most `K` in
number, that `A` has one entry per client, and that every client `c` is served by a location `A_c`
of `F` with `D_c(A_c) ≤ B`. The row-length check enforces `WellFormed i`; the remaining checks
say that `F` and `A` witness `KCenterFeasible i`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed feasible instance,
  and a well-formed feasible instance passes its facilities and assignment.
* The certificate is short: its locations are below `n`, so it has at most `6 (|x| + 1)²` bits on
  an encoding `x` (`length_certificate_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`, comparing locations and costs by the
  values of their binary payloads; the locations of `F` are distinct when no canonical code of a
  location occurs twice (`Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`).
  `checkRaw_eq` relates it to `check`, and `polyVerify` makes it polynomial-time.
* `kCenter_mem_NP`: k-CENTER (GENERALIZED, NONMETRIC) belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KCenter

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: the open locations and, for each client, the location that serves it. -/
private abbrev Certificate := List ℕ × List ℕ

/-- The check of a certificate `(F, A)` against a decoded instance `(D, K, B)`, with `n` the length
of the first row: every row has length `n`, the locations of `F` are below `n`, distinct and at
most `K` in number, `A` has one entry per row, and the entry `a` of `A` for a row `r` is a location
of `F` with `r_a ≤ B`. -/
private def check (i : KCenterInstance) (w : Certificate) : Bool :=
  i.1.all (fun row => decide (row.length = (i.1.getD 0 []).length)) &&
    w.1.all (fun f => decide (f < (i.1.getD 0 []).length)) && decide w.1.Nodup &&
    !decide (i.2.1 < w.1.length) &&
    (decide (i.1.length = w.2.length) &&
      (i.1.zip w.2).all fun p => w.1.any (fun f => decide (f = p.2)) &&
        !decide (i.2.2 < p.1.getD p.2 0))

/-! ### Soundness and completeness -/

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : KCenterInstance} {w : Certificate} (h : check i w = true) :
    WellFormed i ∧ KCenterFeasible i := by
  obtain ⟨D, K, B⟩ := i
  obtain ⟨F, A⟩ := w
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hrow, hF⟩, hnd⟩, hK⟩, hlen, hzip⟩ := h
  refine ⟨fun r hr r' hr' => (hrow r hr).trans (hrow r' hr').symm, F, hnd, hK, hF, A,
    hlen.symm, fun c hc => ?_⟩
  have hcA : c < A.length := hlen ▸ hc
  have hmem : (D[c], A[c]) ∈ D.zip A := by
    rw [List.mem_iff_getElem]
    exact ⟨c, by simp [hc, hcA], by simp⟩
  obtain ⟨⟨f, hf, hfa⟩, hB⟩ := hzip _ hmem
  have hgA : A.getD c 0 = A[c] := by simp [hcA]
  have hgD : D.getD c [] = D[c] := by simp [hc]
  have hfc : f = A[c] := hfa
  rw [hgA, hgD]
  exact ⟨hfc ▸ hf, hB⟩

/-- **Completeness.** A well-formed feasible instance passes a certificate whose locations are
below the length `n` of the first row, with at most `n` locations and one entry per row. -/
private theorem check_complete {i : KCenterInstance} (hw : WellFormed i)
    (hf : KCenterFeasible i) :
    ∃ w : Certificate, check i w = true ∧ w.1.length ≤ (i.1.getD 0 []).length ∧
      w.2.length = i.1.length ∧ (∀ f ∈ w.1, f < (i.1.getD 0 []).length) ∧
      ∀ a ∈ w.2, a < (i.1.getD 0 []).length := by
  obtain ⟨D, K, B⟩ := i
  obtain ⟨F, hnd, hK, hF, A, hlen, hA⟩ := hf
  dsimp only at hnd hK hF hlen hA ⊢
  have hrow : ∀ r ∈ D, r.length = (D.getD 0 []).length := by
    intro r hr
    cases D with
    | nil => simp at hr
    | cons d ds => exact hw r hr d (by simp)
  have hAF : ∀ a ∈ A, a ∈ F := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem ha
    have := (hA c (hlen ▸ hc)).1
    simpa [hc] using this
  have hFlen : F.length ≤ (D.getD 0 []).length := by
    rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_range (D.getD 0 []).length]
    exact Finset.card_le_card fun f hf' => by
      simpa using hF f (List.mem_toFinset.mp hf')
  refine ⟨(F, A), ?_, hFlen, hlen, hF, fun a ha => hF a (hAF a ha)⟩
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.any_eq_true]
  refine ⟨⟨⟨⟨hrow, hF⟩, hnd⟩, hK⟩, hlen.symm, fun p hp => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hp
  have hc' : c < D.length ∧ c < A.length := by simpa [List.length_zip] using hc
  obtain ⟨hf1, hf2⟩ := hA c hc'.1
  have hgA : A.getD c 0 = A[c] := by simp [hc'.2]
  have hgD : D.getD c [] = D[c] := by simp [hc'.1]
  rw [hgA] at hf1 hf2
  rw [hgD] at hf2
  simp only [List.getElem_zip]
  exact ⟨⟨_, hf1, rfl⟩, hf2⟩

/-! ### The certificate is short -/

/-- **The certificate is short.** On an encoding `x` of an instance, a certificate with at most `n`
locations, one entry per row and every location below the length `n` of the first row has at most
`6 (|x| + 1)²` bits. -/
private theorem length_certificate_le {x : List Bool} {i : KCenterInstance}
    (hx : bitDecode x = some i) {w : Certificate} (h₁ : w.1.length ≤ (i.1.getD 0 []).length)
    (h₂ : w.2.length = i.1.length) (h₃ : ∀ f ∈ w.1, f < (i.1.getD 0 []).length)
    (h₄ : ∀ a ∈ w.2, a < (i.1.getD 0 []).length) :
    (bitEncode w).length ≤ 6 * (x.length + 1) ^ 2 := by
  obtain ⟨D, K, B⟩ := i
  obtain ⟨F, A⟩ := w
  obtain ⟨Dp, r, rfl, hD, -⟩ := decoded_pair_parts hx
  dsimp only at h₁ h₂ h₃ h₄
  have hm : D.length ≤ Dp.length := decoded_list_length_le hD
  have hn : (D.getD 0 []).length ≤ Dp.length := by
    have hsum := sum_le_of_decode (α := List ℕ) List.length
      (fun b a hb => decoded_list_length_le hb) hD
    cases D with
    | nil => simp
    | cons d ds =>
      simp only [List.map_cons, List.sum_cons] at hsum
      simp only [List.getD_cons_zero]
      omega
  have hF := bounded_nat_list_encode_length_le F _ h₁ h₃
  have hpow : (D.getD 0 []).length < 2 ^ (D.getD 0 []).length := Nat.lt_two_pow_self
  have hA := list_nat_encode_length_le A (D.getD 0 []).length fun a ha =>
    Nat.size_le.mpr ((h₄ a ha).trans hpow)
  rw [h₂] at hA
  change (delimit (bitEncode F) ++ bitEncode A).length ≤ _
  simp only [List.length_append, length_delimit]
  set X := 2 * Dp.length + 1 + r.length
  have hnX : (D.getD 0 []).length ≤ X := by omega
  have hmX : D.length ≤ X := by omega
  have e₁ : (D.getD 0 []).length * (2 * (D.getD 0 []).length + 1) ≤ X * (2 * X + 1) :=
    Nat.mul_le_mul hnX (by omega)
  have e₂ : D.length * (2 * (D.getD 0 []).length + 1) ≤ X * (2 * X + 1) :=
    Nat.mul_le_mul hmX (by omega)
  nlinarith

/-! ### The check on raw bit strings -/

/-- A row `r` with as many entries as the row `r₀`, read on `r₀` and `r`. -/
private def rowRaw (r₀ r : List Bool) : Bool :=
  all2 (fun _ _ _ => true) [] r r₀

/-- A location `f` below the number of entries of the row `r₀`, read on `r₀` and `f`. -/
private def locRaw (r₀ f : List Bool) : Bool :=
  frameLt f r₀

/-- A location `f` equal to `a`, read on `a` and `f`. -/
private def eqRaw (a f : List Bool) : Bool :=
  decide (decodeNat f = decodeNat a)

/-- A client with row `r` served by the location `a`: `a` is a location of `F`, and the entry of
`r` at position `a` is at most `B`; read on `delimit F ++ B`, `r` and `a`. -/
private def clientRaw (c r a : List Bool) : Bool :=
  anyF eqRaw a (firstFrame c) && !decide (decodeNat (afterFrame c) < decodeNat (frameAt a r))

-- The scan that sends a binary payload to the canonical code of its value: it copies the payload
-- and appends `true` when the payload ends with `false`. The state is the last bit read.
private def natStep : Option Bool → Bool → Option Bool × List Bool
  | _, b => (some b, [b])

private def natFinish (l : Option Bool) : List Bool :=
  if l = some false then [true] else []

-- The canonical codes of the entries of a raw list of binary naturals, one frame each.
private def natCodes (xs : List Bool) : List Bool :=
  FrameMap.frameMap natStep natFinish none xs

/-- The check on a raw instance `x = delimit D ++ delimit K ++ B` and a raw certificate
`w = delimit F ++ A`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF rowRaw (frameAt [] (firstFrame x)) (firstFrame x) &&
    allF locRaw (frameAt [] (firstFrame x)) (firstFrame w) &&
    FrameCount.countCheck false (natCodes (firstFrame w)) [true, true] &&
    !frameLt (firstFrame (afterFrame x)) (firstFrame w) &&
    all2 clientRaw (delimit (firstFrame w) ++ afterFrame (afterFrame x)) (firstFrame x)
      (afterFrame w)

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := KCenterInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

-- A decoded list is the concatenation of the frames of raw payloads, one per element.
private theorem list_parts {α : Type} [BitstringEncoding α] {r : List Bool} {as : List α}
    (h : bitDecode r = some as) :
    ∃ ps : List (List Bool), r = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode p = some a) ps as := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, blocks_decode_sound hps, List.mapM_eq_some_iff_forall₂.mp hm⟩

-- The entry of a decoded row at a binary position, `0` past its end.
private theorem decodeNat_frameAt {r : List Bool} {row : List ℕ} (h : bitDecode r = some row)
    (a : List Bool) : decodeNat (frameAt a r) = row.getD (decodeNat a) 0 := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  simp only [frameAt, undelimitBlocks_flatten_delimit]
  generalize decodeNat a = k
  clear h
  induction hf generalizing k with
  | nil => simpa using (decodeNat_eq_zero_iff []).mpr rfl
  | cons hp _ ih =>
    cases k with
    | zero => simpa using decodeNat_eq_of_decode hp
    | succ k => simpa using ih k

-- The first row of a decoded matrix, the empty row if there is none.
private theorem decode_frameAt_zero {Dp : List Bool} {D : List (List ℕ)}
    (h : bitDecode Dp = some D) : bitDecode (α := List ℕ) (frameAt [] Dp) = some (D.getD 0 []) := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  have hz : decodeNat [] = 0 := (decodeNat_eq_zero_iff []).mpr rfl
  simp only [frameAt, undelimitBlocks_flatten_delimit, hz]
  cases hf with
  | nil => rfl
  | cons hp _ => simpa using hp

-- The scan copies its input and appends `true` after a final `false`.
private theorem scan_natStep (l : Option Bool) (p : List Bool) :
    scan natStep natFinish l p = p ++ natFinish (p.getLast?.or l) := by
  induction p generalizing l with
  | nil => simp [scan]
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append, List.getLast?_cons]
    cases p.getLast? <;> rfl

private theorem natCodes_eq {Fp : List Bool} {F : List ℕ} (h : bitDecode Fp = some F) :
    natCodes Fp = (F.map fun f => delimit (encodeNat f)).flatten := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  rw [natCodes, FrameMap.frameMap_frames]
  congr 1
  clear h
  induction hf with
  | nil => rfl
  | cons hp _ ih =>
    simp only [List.map_cons, ih, List.cons.injEq, and_true]
    rw [scan_natStep, ← decodeNat_eq_of_decode hp,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    cases hl : List.getLast? _ with
    | none => simp [natFinish, Cslib.Complexity.FramedCNF.normalizeNat, hl]
    | some b => cases b <;> simp [natFinish, Cslib.Complexity.FramedCNF.normalizeNat, hl]

-- On the frames of the canonical codes of a list of naturals, the multiplicity check with bound
-- two says that the list has no repeated entry.
private theorem countCheck_codes (vs : List ℕ) :
    FrameCount.countCheck false (vs.map fun v => delimit (encodeNat v)).flatten [true, true] =
      decide vs.Nodup := by
  have hm : (vs.map fun v => delimit (encodeNat v)) = (vs.map encodeNat).map delimit := by
    simp [List.map_map, Function.comp_def]
  have hinj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  rw [hm, FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  simp only [List.all_map, Function.comp_def, List.count_map_of_injective _ _ hinj]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.nodup_iff_count_le_one]
  have hb (a : ℕ) : (decide ([true, true].length ≤ vs.count a) == false) = true ↔
      vs.count a ≤ 1 := by
    simp only [List.length_cons, List.length_nil, beq_false, Bool.not_eq_true',
      decide_eq_false_iff_not, not_le]
    omega
  constructor
  · intro h a
    by_cases ha : a ∈ vs
    · exact (hb a).mp (h a ha)
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    exact (hb a).mpr (h a)

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : KCenterInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨D, K, B⟩ := i
  obtain ⟨F, A⟩ := c
  obtain ⟨hD, hKB⟩ := decode_pair_fields hx
  obtain ⟨hK, hB⟩ := decode_pair_fields hKB
  obtain ⟨hF, hA⟩ := decode_pair_fields hw
  have h₀ := decode_frameAt_zero hD
  have hrows : allF rowRaw (frameAt [] (firstFrame x)) (firstFrame x) =
      D.all fun row => decide (row.length = (D.getD 0 []).length) := by
    refine allF_decode hD fun r row hr => ?_
    rw [rowRaw, all2_decode (Q := fun _ _ => true) hr h₀ fun _ _ _ _ _ _ => rfl]
    simp
  have hlocs : allF locRaw (frameAt [] (firstFrame x)) (firstFrame w) =
      F.all fun f => decide (f < (D.getD 0 []).length) := by
    refine allF_decode hF fun p f hp => ?_
    rw [locRaw, frameLt_decode h₀, decodeNat_eq_of_decode hp]
  have hclients : all2 clientRaw (delimit (firstFrame w) ++ afterFrame (afterFrame x))
      (firstFrame x) (afterFrame w) = (decide (D.length = A.length) &&
        (D.zip A).all fun p => F.any (fun f => decide (f = p.2)) &&
          !decide (B < p.1.getD p.2 0)) := by
    refine all2_decode (Q := fun row av => F.any (fun f => decide (f = av)) &&
      !decide (B < row.getD av 0)) hD hA fun r a row av hr ha => ?_
    have hany : anyF eqRaw a (firstFrame w) = F.any fun f => decide (f = av) := by
      refine anyF_decode hF fun p f hp => ?_
      rw [eqRaw, decodeNat_eq_of_decode hp, decodeNat_eq_of_decode ha]
    rw [clientRaw, firstFrame_delimit, afterFrame_delimit, hany, decodeNat_frameAt hr,
      decodeNat_eq_of_decode ha, decodeNat_eq_of_decode hB]
  rw [checkRaw, hrows, hlocs, natCodes_eq hF, countCheck_codes, frameLt_decode hF,
    decodeNat_eq_of_decode hK, hclients]
  rfl

private theorem verify_of_decode {x w : List Bool} {i : KCenterInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := KCenterInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hT : IsPolyTime fun _ : List Bool => true := by
    simpa [Function.comp_def] using
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []).comp polyIsEmpty
  have hRow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) :=
    polyAll2 (P := fun _ _ _ => true) hT
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hA hF
  have hLoc : IsPolyTime fun s => locRaw (firstFrame s) (afterFrame s) := polyFrameLt hA hF
  have hEq : IsPolyTime fun s => eqRaw (firstFrame s) (afterFrame s) := polyNatEq hA hF
  have hClient : IsPolyTime fun s =>
      clientRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and (polyAnyF hEq (hA.comp hA) (hF.comp hF))
      (polyNotB (polyNatLt (hF.comp hA) (polyFrameAt (hA.comp hA) (hA.comp hF))))
  have hDp := hX.comp hF
  have hKp := (hX.comp hA).comp hF
  have hBp := (hX.comp hA).comp hA
  have hFp := hW.comp hF
  have hAp := hW.comp hA
  have hr₀ := polyFrameAt (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hDp
  have hdist : IsPolyTime fun s =>
      FrameCount.countCheck false (natCodes (firstFrame (W s))) [true, true] :=
    (polyPair (hFp.comp (FrameMap.polyFrameMap _ _ _))
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
        (FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyAllF hRow hr₀ hDp) (polyAllF hLoc hr₀ hFp)) hdist) (polyNotB (polyFrameLt hKp hFp)))
    (polyAll2 hClient (polyPack hFp hBp) hDp hAp)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable KCenterInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Membership in NP -/

/-- **k-CENTER (GENERALIZED, NONMETRIC) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem kCenter_mem_NP :
    kCenterDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 6 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := KCenterInstance) x with
  | none =>
    simp [kCenterDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [kCenterDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, h₁, h₂, h₃, h₄⟩ := check_complete hw hf
      refine ⟨bitEncode c, ?_, ?_⟩
      · simpa using length_certificate_le hx h₁ h₂ h₃ h₄
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.KCenter
