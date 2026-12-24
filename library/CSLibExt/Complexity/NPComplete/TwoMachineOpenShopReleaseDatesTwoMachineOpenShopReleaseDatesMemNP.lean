/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDatesDefs

import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic.FinCases

/-!
# Two-machine open-shop scheduling with release dates belongs to NP

* `twoMachineOpenShopReleaseDates_mem_NP`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDates

open TwoMachineFlowShopReleaseDates (TwoMachineFlowShopReleaseDatesInstance WellFormed)

section Helpers

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding (decoded_pair_parts decoded_list_length_le
  list_nat_encode_length_le blocks_decode_sound mapM_decode_nat)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.Karp (encodeSS isPolyTime_ssCheck)
open Cslib.Complexity.Karp.SSVerify (ssCheck ssCheck_encode pick)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)
open Cslib.Complexity.FramedCNF.NormalizeMachine (isPolyTime_normalizeNat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open IsPolyTime (combine)

private abbrev Bits := List Bool

-- The count and index list let the verifier enumerate pairs of distinct job positions.
-- Each schedule row gives the start and finish on machine 0, then on machine 1.
private abbrev Certificate := ℕ × List ℕ × List (List ℕ)

private def sumEq (a b c : Bits) : Bool :=
  ssCheck (delimit (normalizeNat c) ++
    (delimit (normalizeNat a) ++ delimit (normalizeNat b))) [true, true]

private theorem sumEq_correct (a b c : Bits) :
    sumEq a b c = true ↔ decodeNat a + decodeNat b = decodeNat c := by
  simp only [sumEq, normalizeNat_eq_encode_decode]
  have he : encodeSS [decodeNat a, decodeNat b] (decodeNat c) =
      delimit (encodeNat (decodeNat c)) ++
        (delimit (encodeNat (decodeNat a)) ++ delimit (encodeNat (decodeNat b))) := by
    simp [encodeSS]
  rw [← he, ssCheck_encode]
  simp [pick]

private theorem polySumEq {a b c : Bits → Bits} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime (fun x => sumEq (a x) (b x) (c x)) := by
  exact (polyPair (polyPack (hc.comp isPolyTime_normalizeNat)
    (polyPack (ha.comp isPolyTime_normalizeNat)
      ((hb.comp isPolyTime_normalizeNat).comp polyDelimit)))
    (polyConst [true, true])).comp isPolyTime_ssCheck

private def leBits (a b : Bits) : Bool :=
  !decide (decodeNat b < decodeNat a)

private theorem leBits_correct (a b : Bits) :
    leBits a b = true ↔ decodeNat a ≤ decodeNat b := by simp [leBits]

private theorem polyLeBits {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => leBits (a x) (b x)) :=
  polyNotB (polyNatLt hb ha)

private def numberAt (n : ℕ) (row : Bits) : Bits := frameAt (encodeNat n) row

private theorem polyNumberAt (n : ℕ) {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun x => numberAt n (f x)) :=
  polyFrameAt (polyConst _) hf

private def successor (_ a b : Bits) : Bool := sumEq a (encodeNat 1) b

private def orderedIndices (n js : Bits) : Bool :=
  decide (decodeNat (firstFrame js) = 0) &&
    all2 successor [] js (afterFrame (js ++ delimit n))

private theorem polyOrderedIndices {n js : Bits → Bits} (hn : IsPolyTime n) (hj : IsPolyTime js) :
    IsPolyTime (fun x => orderedIndices (n x) (js x)) := by
  have hs : IsPolyTime (fun s => successor (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s))) :=
    polySumEq (polyAfterFrame.comp polyFirstFrame) (polyConst _)
      (polyAfterFrame.comp polyAfterFrame)
  exact combine Bool.and (polyNatEq (hj.comp polyFirstFrame) (polyConst []))
    (polyAll2 hs (polyConst []) hj
      ((polyAppend hj (hn.comp polyDelimit)).comp polyAfterFrame))

private def jobCheck (d jobs releases rows j : Bits) : Bool :=
  let job := frameAt j jobs
  let row := frameAt j rows
  let r := frameAt j releases
  let s₀ := numberAt 0 row
  let e₀ := numberAt 1 row
  let s₁ := numberAt 2 row
  let e₁ := numberAt 3 row
  frameCountEq (encodeNat 2) job &&
    sumEq s₀ (numberAt 0 job) e₀ && sumEq s₁ (numberAt 1 job) e₁ &&
    leBits e₀ d && leBits e₁ d && leBits r s₀ && leBits r s₁ &&
    (leBits e₀ s₁ || leBits e₁ s₀)

private theorem polyJobCheck {d jobs releases rows j : Bits → Bits} (hd : IsPolyTime d)
    (hj : IsPolyTime jobs) (hr : IsPolyTime releases) (hs : IsPolyTime rows)
    (hi : IsPolyTime j) :
    IsPolyTime (fun x => jobCheck (d x) (jobs x) (releases x) (rows x) (j x)) := by
  have hjob := polyFrameAt hi hj
  have hrow := polyFrameAt hi hs
  have hrel := polyFrameAt hi hr
  have hs₀ := polyNumberAt 0 hrow
  have he₀ := polyNumberAt 1 hrow
  have hs₁ := polyNumberAt 2 hrow
  have he₁ := polyNumberAt 3 hrow
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and
      (polyFrameCountEq (polyConst (encodeNat 2)) hjob)
      (polySumEq hs₀ (polyNumberAt 0 hjob) he₀))
      (polySumEq hs₁ (polyNumberAt 1 hjob) he₁))
      (polyLeBits he₀ hd)) (polyLeBits he₁ hd))
      (polyLeBits hrel hs₀)) (polyLeBits hrel hs₁))
    (combine Bool.or (polyLeBits he₀ hs₁) (polyLeBits he₁ hs₀))

private def pairCheck (rows j k : Bits) : Bool :=
  let a := frameAt j rows
  let b := frameAt k rows
  decide (decodeNat j = decodeNat k) ||
    ((leBits (numberAt 1 a) (numberAt 0 b) || leBits (numberAt 1 b) (numberAt 0 a)) &&
      (leBits (numberAt 3 a) (numberAt 2 b) || leBits (numberAt 3 b) (numberAt 2 a)))

private theorem polyPairCheck {rows j k : Bits → Bits} (hs : IsPolyTime rows) (hj : IsPolyTime j)
    (hk : IsPolyTime k) : IsPolyTime (fun x => pairCheck (rows x) (j x) (k x)) := by
  have ha := polyFrameAt hj hs
  have hb := polyFrameAt hk hs
  exact combine Bool.or (polyNatEq hj hk) (combine Bool.and
    (combine Bool.or (polyLeBits (polyNumberAt 1 ha) (polyNumberAt 0 hb))
      (polyLeBits (polyNumberAt 1 hb) (polyNumberAt 0 ha)))
    (combine Bool.or (polyLeBits (polyNumberAt 3 ha) (polyNumberAt 2 hb))
      (polyLeBits (polyNumberAt 3 hb) (polyNumberAt 2 ha))))

private def jobAtIndex (c j : Bits) : Bool :=
  jobCheck (firstFrame c) (firstFrame (afterFrame c))
    (firstFrame (afterFrame (afterFrame c))) (afterFrame (afterFrame (afterFrame c))) j

private def pairAtIndex (p k : Bits) : Bool :=
  pairCheck (firstFrame p) (afterFrame p) k

private def pairsAtIndex (c j : Bits) : Bool :=
  allF pairAtIndex (delimit (firstFrame c) ++ j) (afterFrame c)

private def verify (x w : Bits) : Bool :=
  let shop := firstFrame x
  let m := firstFrame shop
  let jobs := firstFrame (afterFrame shop)
  let d := afterFrame (afterFrame shop)
  let releases := afterFrame x
  let n := firstFrame w
  let js := firstFrame (afterFrame w)
  let rows := afterFrame (afterFrame w)
  ((bitDecode (α := TwoMachineFlowShopReleaseDatesInstance) x).isSome &&
    (bitDecode (α := Certificate) w).isSome) &&
    decide (decodeNat m = 2) &&
    frameCountEq n jobs && frameCountEq n releases &&
    frameCountEq n rows && frameCountEq n js &&
    orderedIndices n js &&
    allF jobAtIndex (delimit d ++ (delimit jobs ++ (delimit releases ++ rows))) js &&
    allF pairsAtIndex (delimit rows ++ js) js

private theorem polyVerify : IsPolyTime (fun q : Bits × Bits => verify q.1 q.2) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := hf.comp hu
  have hw := ha.comp hu
  have hj := (hx.comp hf).comp ha |>.comp hf
  have hd := (hx.comp hf).comp ha |>.comp ha
  have hr := hx.comp ha
  have hn := hw.comp hf
  have hi := (hw.comp ha).comp hf
  have hs := (hw.comp ha).comp ha
  have hinst : PolyDecodable TwoMachineFlowShopReleaseDatesInstance :=
    polyDecodable_prod (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
        polyDecodable_nat)) (polyDecodable_list polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
  have hjob : IsPolyTime (fun t => jobAtIndex (firstFrame t) (afterFrame t)) :=
    polyJobCheck (hf.comp hf) ((hf.comp ha).comp hf)
      (((hf.comp ha).comp ha).comp hf) (((hf.comp ha).comp ha).comp ha) ha
  have hjobs := polyAllF hjob (polyPack hd (polyPack hj (polyPack hr hs))) hi
  have hp : IsPolyTime (fun t => pairAtIndex (firstFrame t) (afterFrame t)) :=
    polyPairCheck (hf.comp hf) (hf.comp ha) ha
  have houter : IsPolyTime (fun t => pairsAtIndex (firstFrame t) (afterFrame t)) :=
    polyAllF hp (polyPack (hf.comp hf) ha) (hf.comp ha)
  have hpairs := polyAllF houter (polyPack hs hi) hi
  have h := combine Bool.and (hinst _ hx) (hcert _ hw)
  have h := combine Bool.and h (polyNatEq ((hx.comp hf).comp hf) (polyConst (encodeNat 2)))
  have h := combine Bool.and h (polyFrameCountEq hn hj)
  have h := combine Bool.and h (polyFrameCountEq hn hr)
  have h := combine Bool.and h (polyFrameCountEq hn hs)
  have h := combine Bool.and h (polyFrameCountEq hn hi)
  have h := combine Bool.and h (polyOrderedIndices hn hi)
  have h := combine Bool.and (combine Bool.and h hjobs) hpairs
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, verify, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, decode_encodeNat]

private theorem nat_decode {b : Bits} {n : ℕ} (h : bitDecode b = some n) :
    decodeNat b = n :=
  Option.some.inj h

private theorem natAt_correct {b : Bits} {xs : List ℕ} (h : bitDecode b = some xs) (j : Bits) :
    decodeNat (frameAt j b) = xs.getD (decodeNat j) 0 := by
  by_cases hj : decodeNat j < xs.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact nat_decode (frameAt_decode h hj)
  · rw [List.getD_eq_default _ _ (by omega)]
    have hf := frameLt_decode h j
    simp only [hj, decide_false] at hf
    unfold frameAt
    split
    · rename_i bs hb
      have hn : ¬ decodeNat j < bs.length := by
        simpa [frameLt, hb] using hf
      rw [List.getD_eq_default _ _ (by omega)]
      rfl
    · rfl

private theorem numberAt_correct {b : Bits} {xs : List ℕ} (h : bitDecode b = some xs) (j : ℕ) :
    decodeNat (numberAt j b) = xs.getD j 0 := by
  simpa [numberAt, decode_encodeNat] using natAt_correct h (encodeNat j)

private theorem orderedIndices_correct {n : Bits} {js : Bits} {is : List ℕ}
    (h : bitDecode js = some is) (hlen : is.length = decodeNat n) :
    orderedIndices n js = true ↔ is = List.range (decodeNat n) := by
  change (undelimitBlocks js).bind (List.mapM (bitDecode (α := ℕ))) = some is at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [mapM_decode_nat] at hm
  have hs := Option.some.inj hm
  subst is
  have ht : afterFrame ((bs.map delimit).flatten ++ delimit n) =
      (((bs ++ [n]).tail).map delimit).flatten := by
    cases bs with
    | nil =>
      change afterFrame (delimit n) = []
      simpa only [List.append_nil] using afterFrame_delimit n []
    | cons b bs => simp [List.append_assoc]
  have hh : decodeNat (firstFrame (bs.map delimit).flatten) = (bs.map decodeNat).headD 0 := by
    cases bs with
    | nil => rfl
    | cons b bs => simp
  have hl : ((bs ++ [n]).tail).length = bs.length := by simp
  rw [blocks_decode_sound hb, orderedIndices, ht, hh, all2_frames]
  simp only [hl, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, successor, sumEq_correct, decode_encodeNat]
  have hzip : (bs.zip (bs ++ [n]).tail).length = bs.length := by simp [hl]
  have step (i : ℕ) (hi : i < bs.length) :
      ((bs.zip (bs ++ [n]).tail)[i]'(by omega)) =
        (bs[i], (bs ++ [n])[i + 1]'(by simp; omega)) := by
    rw [List.getElem_zip, List.getElem_tail]
  constructor
  · rintro ⟨hzero, hc⟩
    have hval (i : ℕ) (hi : i < bs.length) : decodeNat bs[i] = i := by
      induction i with
      | zero =>
        cases bs with
        | nil => simp at hi
        | cons a as => simpa using hzero
      | succ i ih =>
        have hi' : i < bs.length := by omega
        have hc' := hc _ (List.getElem_mem (l := bs.zip (bs ++ [n]).tail)
          (show i < (bs.zip (bs ++ [n]).tail).length by omega))
        rw [step i hi', List.getElem_append_left (by omega)] at hc'
        simpa [ih hi'] using hc'.symm
    apply List.ext_getElem
    · simpa using hlen
    · intro i hi _
      simpa using hval i (by simpa using hi)
  · intro he
    have hbs : bs.length = decodeNat n := by simpa using hlen
    have hval (i : ℕ) (hi : i < bs.length) : decodeNat bs[i] = i := by
      have hh := congrArg (fun l : List ℕ => l.getD i 0) he
      rw [List.getD_eq_getElem _ _ (by simpa using hi),
        List.getD_eq_getElem _ _ (by simpa [← hbs] using hi)] at hh
      simpa using hh
    refine ⟨?_, ?_⟩
    · rw [he]
      cases h' : decodeNat n <;> simp [List.range_succ_eq_map]
    · intro pair hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have hi' : i < bs.length := by omega
      rw [step i hi']
      have hi'' : i + 1 < (bs ++ [n]).length := by simp; omega
      change decodeNat bs[i] + 1 = decodeNat ((bs ++ [n])[i + 1]'hi'')
      rw [hval i hi']
      by_cases hnext : i + 1 < bs.length
      · rw [List.getElem_append_left hnext, hval _ hnext]
      · have heq : i + 1 = bs.length := by omega
        rw [List.getElem_append_right (by omega)]
        simp [heq, hbs]

private def jobSpec (d : ℕ) (job : List ℕ) (r : ℕ) (row : List ℕ) : Prop :=
  job.length = 2 ∧
    row.getD 0 0 + job.getD 0 0 = row.getD 1 0 ∧
    row.getD 2 0 + job.getD 1 0 = row.getD 3 0 ∧
    row.getD 1 0 ≤ d ∧ row.getD 3 0 ≤ d ∧ r ≤ row.getD 0 0 ∧ r ≤ row.getD 2 0 ∧
    (row.getD 1 0 ≤ row.getD 2 0 ∨ row.getD 3 0 ≤ row.getD 0 0)

private def pairSpec (a b : List ℕ) : Prop :=
  (a.getD 1 0 ≤ b.getD 0 0 ∨ b.getD 1 0 ≤ a.getD 0 0) ∧
    (a.getD 3 0 ≤ b.getD 2 0 ∨ b.getD 3 0 ≤ a.getD 2 0)

private theorem jobCheck_correct {d jobs releases rows j : Bits}
    {J S : List (List ℕ)} {R : List ℕ}
    (hJ : bitDecode jobs = some J) (hR : bitDecode releases = some R)
    (hS : bitDecode rows = some S)
    (hj : decodeNat j < J.length) (hs : decodeNat j < S.length) :
    jobCheck d jobs releases rows j = true ↔
      jobSpec (decodeNat d) (J.getD (decodeNat j) []) (R.getD (decodeNat j) 0)
        (S.getD (decodeNat j) []) := by
  have hjob := frameAt_decode hJ hj
  have hrow := frameAt_decode hS hs
  simp only [jobCheck, jobSpec, Bool.and_eq_true, Bool.or_eq_true, sumEq_correct, leBits_correct,
    frameCountEq_decode hjob, decode_encodeNat, decide_eq_true_eq, numberAt_correct hrow,
    numberAt_correct hjob, natAt_correct hR, List.getD_eq_getElem _ _ hj,
    List.getD_eq_getElem _ _ hs, and_assoc]

private theorem pairCheck_correct {rows j k : Bits} {S : List (List ℕ)}
    (hS : bitDecode rows = some S) (hj : decodeNat j < S.length) (hk : decodeNat k < S.length) :
    pairCheck rows j k = true ↔ decodeNat j ≠ decodeNat k →
      pairSpec (S.getD (decodeNat j) []) (S.getD (decodeNat k) []) := by
  simp only [pairCheck, pairSpec, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    leBits_correct, numberAt_correct (frameAt_decode hS hj),
    numberAt_correct (frameAt_decode hS hk),
    List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
  by_cases h : decodeNat j = decodeNat k <;> simp [h]

private theorem allRange_correct {js c : Bits} {n : ℕ} {P : Bits → Bits → Bool}
    {Q : ℕ → Prop} (hi : bitDecode js = some (List.range n))
    (h : ∀ b a, bitDecode b = some a → a < n → (P c b = true ↔ Q a)) :
    allF P c js = true ↔ ∀ a < n, Q a := by
  change (undelimitBlocks js).bind (List.mapM (bitDecode (α := ℕ))) =
    some (List.range n) at hi
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hi
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  simp only [allF, hb, List.all_eq_true]
  have aux {as : List ℕ} {bs : List Bits}
      (hf : List.Forall₂ (fun b a => bitDecode b = some a) bs as)
      (ha : ∀ a ∈ as, a < n) :
      (∀ b ∈ bs, P c b = true) ↔ ∀ a ∈ as, Q a := by
    induction hf with
    | nil => simp
    | @cons b a bs as hba _ ih =>
      have hat : ∀ a ∈ as, a < n := fun a h => ha a (by simp [h])
      simp only [List.mem_cons, forall_eq_or_imp, ih hat, h b a hba (ha a (by simp))]
  simpa using aux hf (fun _ => List.mem_range.mp)

private theorem jobsCheck_correct {d jobs releases rows js : Bits}
    {J S : List (List ℕ)} {R : List ℕ}
    (hJ : bitDecode jobs = some J) (hR : bitDecode releases = some R)
    (hS : bitDecode rows = some S) (hi : bitDecode js = some (List.range J.length))
    (hLen : S.length = J.length) :
    allF jobAtIndex (delimit d ++ (delimit jobs ++ (delimit releases ++ rows))) js = true ↔
      ∀ j < J.length, jobSpec (decodeNat d) (J.getD j []) (R.getD j 0) (S.getD j []) := by
  apply allRange_correct hi
  intro b a hb ha
  have he := nat_decode hb
  have hj : decodeNat b < J.length := by rwa [he]
  simpa [jobAtIndex, he] using jobCheck_correct hJ hR hS hj (by rwa [hLen])

private theorem pairsCheck_correct {rows js : Bits} {S : List (List ℕ)} {n : ℕ}
    (hS : bitDecode rows = some S) (hi : bitDecode js = some (List.range n))
    (hLen : S.length = n) :
    allF pairsAtIndex (delimit rows ++ js) js = true ↔
      ∀ j < n, ∀ k < n, j ≠ k → pairSpec (S.getD j []) (S.getD k []) := by
  apply allRange_correct hi
  intro j a hj ha
  simp only [pairsAtIndex, firstFrame_delimit, afterFrame_delimit]
  apply allRange_correct hi
  intro k b hk hb
  have he := nat_decode hj
  have he' := nat_decode hk
  have hja : decodeNat j < S.length := by rwa [hLen, he]
  have hkb : decodeNat k < S.length := by rwa [hLen, he']
  simpa [pairAtIndex, he, he'] using pairCheck_correct hS hja hkb

private def ScheduleChecks (J : List (List ℕ)) (d : ℕ) (R : List ℕ) (S : List (List ℕ)) : Prop :=
  (∀ j < J.length, jobSpec d (J.getD j []) (R.getD j 0) (S.getD j [])) ∧
    ∀ j < J.length, ∀ k < J.length, j ≠ k → pairSpec (S.getD j []) (S.getD k [])

private theorem verify_correct {x w : Bits} {m d n : ℕ} {J S : List (List ℕ)}
    {R is : List ℕ} (hx : bitDecode (α := TwoMachineFlowShopReleaseDatesInstance) x =
      some ((m, J, d), R)) (hw : bitDecode (α := Certificate) w = some (n, is, S)) :
    verify x w = true ↔ m = 2 ∧ J.length = n ∧ R.length = n ∧ S.length = n ∧
      is = List.range n ∧ ScheduleChecks J d R S := by
  obtain ⟨hshop, hR⟩ := decode_pair_fields hx
  obtain ⟨hm, htail⟩ := decode_pair_fields hshop
  obtain ⟨hJ, hd⟩ := decode_pair_fields htail
  obtain ⟨hn, hcert⟩ := decode_pair_fields hw
  obtain ⟨hi, hS⟩ := decode_pair_fields hcert
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    decide_eq_true_eq, nat_decode hm, frameCountEq_decode hJ, frameCountEq_decode hR,
    frameCountEq_decode hS, frameCountEq_decode hi, nat_decode hn, and_assoc]
  constructor
  · rintro ⟨hm', hJn, hRn, hSn, hin, hord, hloc, hsep⟩
    have his := (orderedIndices_correct hi (hin.trans (nat_decode hn).symm)).mp hord
    rw [nat_decode hn] at his
    have hrange : bitDecode (firstFrame (afterFrame w)) = some (List.range J.length) := by
      rw [hi, his, hJn]
    have hloc' := (jobsCheck_correct hJ hR hS hrange (hSn.trans hJn.symm)).mp hloc
    rw [nat_decode hd] at hloc'
    exact ⟨hm', hJn, hRn, hSn, his, hloc',
      (pairsCheck_correct hS hrange (hSn.trans hJn.symm)).mp hsep⟩
  · rintro ⟨hm', hJn, hRn, hSn, his, hloc, hsep⟩
    have hrange : bitDecode (firstFrame (afterFrame w)) = some (List.range J.length) := by
      rw [hi, his, hJn]
    have hin : is.length = n := by simp [his]
    refine ⟨hm', hJn, hRn, hSn, hin, ?_, ?_, ?_⟩
    · apply (orderedIndices_correct hi (hin.trans (nat_decode hn).symm)).mpr
      rwa [nat_decode hn]
    · apply (jobsCheck_correct hJ hR hS hrange (hSn.trans hJn.symm)).mpr
      rwa [nat_decode hd]
    · exact (pairsCheck_correct hS hrange (hSn.trans hJn.symm)).mpr hsep

private theorem schedule_sound {J S : List (List ℕ)} {d : ℕ} {R : List ℕ}
    (hR : R.length = J.length) (h : ScheduleChecks J d R S) :
    WellFormed ((2, J, d), R) ∧ TwoMachineOpenShopReleaseDatesFeasible ((2, J, d), R) := by
  refine ⟨⟨rfl, ?_, hR⟩, ?_⟩
  · intro row hr
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
    have hrow := (h.1 j hj).1
    change (J.getD j []).length = 2 at hrow
    rwa [List.getD_eq_getElem _ _ hj] at hrow
  let σ : Fin 2 → Fin J.length → ℕ := fun p j => (S.getD j []).getD (2 * p.val) 0
  have hfinish (p : Fin 2) (j : Fin J.length) :
      σ p j + FlowShopScheduling.len (2, J, d) p j = (S.getD j []).getD (2 * p.val + 1) 0 := by
    fin_cases p
    · exact (h.1 j j.isLt).2.1
    · exact (h.1 j j.isLt).2.2.1
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · intro p j
    change σ p j + FlowShopScheduling.len (2, J, d) p j ≤ d
    rw [hfinish]
    fin_cases p
    · exact (h.1 j j.isLt).2.2.2.1
    · exact (h.1 j j.isLt).2.2.2.2.1
  · intro p j k hjk
    change σ p j + FlowShopScheduling.len (2, J, d) p j ≤ σ p k ∨
      σ p k + FlowShopScheduling.len (2, J, d) p k ≤ σ p j
    rw [hfinish, hfinish]
    have hp := h.2 j j.isLt k k.isLt (fun e => hjk (Fin.ext e))
    fin_cases p
    · exact hp.1
    · exact hp.2
  · intro j p q hpq
    change σ p j + FlowShopScheduling.len (2, J, d) p j ≤ σ q j ∨
      σ q j + FlowShopScheduling.len (2, J, d) q j ≤ σ p j
    rw [hfinish, hfinish]
    have hs := (h.1 j j.isLt).2.2.2.2.2.2.2
    fin_cases p <;> fin_cases q
    · exact (hpq rfl).elim
    · exact hs
    · exact hs.symm
    · exact (hpq rfl).elim
  · intro p j
    obtain ⟨_, _, _, _, _, hr₀, hr₁, _⟩ := h.1 j j.isLt
    fin_cases p
    · exact hr₀
    · exact hr₁

private def scheduleRows (J : List (List ℕ)) (d : ℕ) (σ : Fin 2 → Fin J.length → ℕ) :
    List (List ℕ) :=
  List.ofFn fun j =>
    [σ 0 j, σ 0 j + FlowShopScheduling.len (2, J, d) 0 j,
      σ 1 j, σ 1 j + FlowShopScheduling.len (2, J, d) 1 j]

private theorem scheduleRows_getD (J : List (List ℕ)) (d : ℕ)
    (σ : Fin 2 → Fin J.length → ℕ) (j : ℕ) (hj : j < J.length) :
    (scheduleRows J d σ).getD j [] =
      [σ 0 ⟨j, hj⟩, σ 0 ⟨j, hj⟩ + FlowShopScheduling.len (2, J, d) 0 ⟨j, hj⟩,
        σ 1 ⟨j, hj⟩, σ 1 ⟨j, hj⟩ + FlowShopScheduling.len (2, J, d) 1 ⟨j, hj⟩] := by
  rw [scheduleRows, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]

private theorem schedule_complete {J : List (List ℕ)} {d : ℕ} {R : List ℕ}
    (hw : WellFormed ((2, J, d), R)) {σ : Fin 2 → Fin J.length → ℕ}
    (hd : ∀ p j, σ p j + FlowShopScheduling.len (2, J, d) p j ≤ d)
    (hm : ∀ p j k, j ≠ k → σ p j + FlowShopScheduling.len (2, J, d) p j ≤ σ p k ∨
      σ p k + FlowShopScheduling.len (2, J, d) p k ≤ σ p j)
    (hs : ∀ j p q, p ≠ q → σ p j + FlowShopScheduling.len (2, J, d) p j ≤ σ q j ∨
      σ q j + FlowShopScheduling.len (2, J, d) q j ≤ σ p j)
    (hr : ∀ (p : Fin 2) (j : Fin J.length), R.getD j 0 ≤ σ p j) :
    ScheduleChecks J d R (scheduleRows J d σ) := by
  constructor
  · intro j hj
    have hlen : (J.getD j []).length = 2 := by
      rw [List.getD_eq_getElem _ _ hj]
      exact hw.2.1 _ (List.getElem_mem hj)
    rw [scheduleRows_getD _ _ _ j hj]
    exact ⟨hlen, rfl, rfl, hd 0 ⟨j, hj⟩, hd 1 ⟨j, hj⟩, hr 0 ⟨j, hj⟩, hr 1 ⟨j, hj⟩,
      hs ⟨j, hj⟩ 0 1 (by decide)⟩
  · intro j hj k hk hjk
    have hne : (⟨j, hj⟩ : Fin J.length) ≠ ⟨k, hk⟩ := fun h => hjk (congrArg Fin.val h)
    rw [scheduleRows_getD _ _ _ j hj, scheduleRows_getD _ _ _ k hk]
    exact ⟨hm 0 _ _ hne, hm 1 _ _ hne⟩

private theorem encodedRows_length_le (S : List (List ℕ)) (B : ℕ)
    (h : ∀ row ∈ S, row.length ≤ 4 ∧ ∀ a ∈ row, a.size ≤ B) :
    (bitEncode S).length ≤ S.length * (16 * B + 9) := by
  induction S with
  | nil => exact Nat.zero_le _
  | cons row rows ih =>
    have hc := h row (by simp)
    have hrow := (list_nat_encode_length_le row B hc.2).trans
      (Nat.mul_le_mul_right _ hc.1)
    have htail := ih (fun a ha => h a (by simp [ha]))
    change (delimit (bitEncode row) ++ bitEncode rows).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem inputBounds {x : Bits} {J : List (List ℕ)} {d : ℕ} {R : List ℕ}
    (hx : bitDecode (α := TwoMachineFlowShopReleaseDatesInstance) x = some ((2, J, d), R)) :
    J.length ≤ x.length ∧ d.size ≤ x.length + 1 := by
  obtain ⟨shop, rp, rfl, hs, _⟩ := decoded_pair_parts hx
  obtain ⟨m, tail, rfl, _, ht⟩ := decoded_pair_parts hs
  obtain ⟨jobs, bound, rfl, hj, hd⟩ := decoded_pair_parts ht
  have hcount := decoded_list_length_le hj
  have hsize := length_normalizeNat_le bound
  rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat, nat_decode hd] at hsize
  simp only [length_delimit, List.length_append]
  omega

private theorem certificate_length_le {J : List (List ℕ)} {d : ℕ}
    (σ : Fin 2 → Fin J.length → ℕ)
    (hd : ∀ p j, σ p j + FlowShopScheduling.len (2, J, d) p j ≤ d)
    {L : ℕ} (hn : J.length ≤ L) (hD : d.size ≤ L + 1) :
    (bitEncode ((J.length, List.range J.length, scheduleRows J d σ) : Certificate)).length ≤
      40 * (L + 1) ^ 2 := by
  have hN : J.length.size ≤ L + 1 :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hI : (bitEncode (List.range J.length)).length ≤ L * (2 * (L + 1) + 1) := by
    refine (list_nat_encode_length_le _ (L + 1) ?_).trans ?_
    · intro a ha
      exact (Nat.size_le_size (List.mem_range.mp ha).le).trans hN
    · simpa using Nat.mul_le_mul_right (2 * (L + 1) + 1) hn
  have hS : (bitEncode (scheduleRows J d σ)).length ≤ L * (16 * (L + 1) + 9) := by
    refine (encodedRows_length_le _ (L + 1) ?_).trans ?_
    · intro row hrow
      rw [scheduleRows] at hrow
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
      have h₀ := hd 0 j
      have h₁ := hd 1 j
      refine ⟨by simp, fun a ha => (Nat.size_le_size ?_).trans hD⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> omega
    · simpa [scheduleRows] using Nat.mul_le_mul_right (16 * (L + 1) + 9) hn
  change (delimit (bitEncode J.length) ++
    (delimit (bitEncode (List.range J.length)) ++ bitEncode (scheduleRows J d σ))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

private theorem openShop_memNP : twoMachineOpenShopReleaseDatesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1)^2, fun q => verify q.1 q.2, polyVerify, ?_⟩
  intro x
  cases hx : bitDecode (α := TwoMachineFlowShopReleaseDatesInstance) x with
  | none => simp [twoMachineOpenShopReleaseDatesDec, hx, verify]
  | some i =>
    obtain ⟨⟨m, J, d⟩, R⟩ := i
    simp only [twoMachineOpenShopReleaseDatesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      have hm : m = 2 := hw.1
      subst m
      obtain ⟨σ, hd, hm, hs, hr⟩ := hf
      let cert : Certificate := (J.length, List.range J.length, scheduleRows J d σ)
      have hcert : bitDecode (bitEncode cert) = some cert := bitDecode_bitEncode _
      obtain ⟨hcount, hsize⟩ := inputBounds hx
      refine ⟨bitEncode cert, ?_, ?_⟩
      · simpa using certificate_length_le σ hd hcount hsize
      · apply (verify_correct hx hcert).mpr
        exact ⟨rfl, rfl, hw.2.2, by simp [scheduleRows], rfl,
          schedule_complete hw hd hm hs hr⟩
    · rintro ⟨w, -, hv⟩
      cases hcert : bitDecode (α := Certificate) w with
      | none => simp [verify, hcert] at hv
      | some cert =>
        obtain ⟨n, is, S⟩ := cert
        obtain ⟨rfl, hJ, hR, _, _, h⟩ := (verify_correct hx hcert).mp hv
        exact schedule_sound (hR.trans hJ.symm) h

end Helpers

/-- **OPEN SHOP O2|r_i|Cmax belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem twoMachineOpenShopReleaseDates_mem_NP :
    twoMachineOpenShopReleaseDatesDec ∈ Cslib.Complexity.NP
    := by
  exact openShop_memNP

end MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDates
