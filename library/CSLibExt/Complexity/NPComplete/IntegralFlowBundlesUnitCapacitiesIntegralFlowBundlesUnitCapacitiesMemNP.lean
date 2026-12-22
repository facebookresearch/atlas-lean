/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntegralFlowBundlesUnitCapacitiesDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Unit-capacity integral flow with two-arc bundles belongs to NP

`integralFlowBundlesUnitCapacities_mem_NP` uses a certificate listing the arcs carrying one unit
of flow, together with a unary count of the net inflow at the sink. The verifier checks balance
at endpoints of the listed arcs. Isolated vertices contribute zero, even when the binary vertex
count is large.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntegralFlowBundlesUnitCapacities

open IntegralFlowBundles (IntegralFlowBundlesInstance IntegralFlowBundlesFeasible bundleFlow)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend unframeBits unframeBits_encode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open scoped BigOperators

section Helpers

private abbrev Bits := List Bool
private abbrev Arc := ℕ × ℕ
private abbrev Certificate := List Arc × List ℕ

private theorem polyAnd {f g : Bits → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun x => f x && g x := combine Bool.and hf hg

private theorem polyOr {f g : Bits → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun x => f x || g x := combine Bool.or hf hg

private theorem polyFirst {f : Bits → Bits} (h : IsPolyTime f) :
    IsPolyTime fun s => firstFrame (f s) := h.comp polyFirstFrame

private theorem polyAfter {f : Bits → Bits} (h : IsPolyTime f) :
    IsPolyTime fun s => afterFrame (f s) := h.comp polyAfterFrame

private theorem polyEmpty {f : Bits → Bits} (h : IsPolyTime f) :
    IsPolyTime fun s => (f s).isEmpty := h.comp polyIsEmpty

private theorem polyTrue : IsPolyTime (fun _ : Bits => true) := polyHead (polyConst [true])

/-- One scan step over a list of frames. A matching payload adds one empty frame to the count. -/
private def countStep (P : Bits → Bits → Bool) (s : Bits) : Bits :=
  let c := firstFrame s
  let count := firstFrame (afterFrame s)
  let xs := afterFrame (afterFrame s)
  delimit c ++ (delimit
    (if !xs.isEmpty && P c (firstFrame xs) then false :: count else count) ++ afterFrame xs)

private def countFrames (P : Bits → Bits → Bool) (c xs : Bits) : Bits :=
  let s := delimit c ++ (delimit [] ++ xs)
  firstFrame (afterFrame ((countStep P) ^[(bitEncode s).length + 1] s))

private theorem polyCountFrames {P : Bits → Bits → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s))
    {c xs : Bits → Bits} (hc : IsPolyTime c) (hx : IsPolyTime xs) :
    IsPolyTime fun s => countFrames P (c s) (xs s) := by
  have hC := polyFirstFrame
  have hTail := polyAfter polyAfterFrame
  have hCount := polyFirst polyAfterFrame
  have hP' := (polyPack hC (polyFirst hTail)).comp hP
  have hTest : IsPolyTime fun s =>
      !(afterFrame (afterFrame s)).isEmpty &&
        P (firstFrame s) (firstFrame (afterFrame (afterFrame s))) := by
    apply polyAnd (polyNotB (polyEmpty hTail))
    change IsPolyTime ((fun s => P (firstFrame s) (afterFrame s)) ∘
      fun s => delimit (firstFrame s) ++ firstFrame (afterFrame (afterFrame s))) at hP'
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using hP'
  have hStep : IsPolyTime (countStep P) :=
    polyPack hC (polyPack (polyIte hTest (polyAppend (polyConst [false]) hCount) hCount)
      (polyAfter hTail))
  have hIter := hStep.iterate 12 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have h₁ := length_frames s
    have h₂ := length_frames (afterFrame s)
    have h₃ := length_afterFrame_le (afterFrame (afterFrame s))
    simp only [countStep, List.length_append, length_delimit]
    split <;> (try simp only [List.length_cons]) <;> omega)
  exact ((polyPack hc (polyPack (polyConst []) hx)).comp hIter).comp (polyFirst polyAfterFrame)

private theorem countStep_iterate (P : Bits → Bits → Bool) (c : Bits)
    (xs : List Bits) (acc : Bits) (k : ℕ) (hk : xs.length ≤ k) :
    (countStep P) ^[k] (delimit c ++ (delimit acc ++ (xs.map delimit).flatten)) =
      delimit c ++ (delimit (List.replicate (xs.countP (P c)) false ++ acc) ++ []) := by
  induction k generalizing xs acc with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil =>
      have he : countStep P (delimit c ++ (delimit acc ++ [])) =
          delimit c ++ (delimit acc ++ []) := by
        simp only [countStep, firstFrame_delimit, afterFrame_delimit]
        rfl
      rw [show (([] : List Bits).map delimit).flatten = [] from rfl, he]
      simpa using ih [] acc (by simp)
    | cons p xs =>
      have hl : xs.length ≤ k := by simpa using hk
      have he : (delimit p ++ (xs.map delimit).flatten).isEmpty = false := by
        cases p <;> rfl
      have hstep : countStep P (delimit c ++
          (delimit acc ++ (delimit p ++ (xs.map delimit).flatten))) =
          delimit c ++ (delimit (if P c p then false :: acc else acc) ++
            (xs.map delimit).flatten) := by
        simp only [countStep, firstFrame_delimit, afterFrame_delimit, he, Bool.not_false,
          Bool.true_and]
      simp only [List.map_cons, List.flatten_cons, hstep, List.countP_cons]
      cases hp : P c p with
      | false => simpa [hp] using ih xs acc hl
      | true =>
        simpa [hp, List.replicate_succ', List.append_assoc] using ih xs (false :: acc) hl

private theorem countFrames_decode {α : Type} [BitstringEncoding α]
    {P : Bits → Bits → Bool} {c xs : Bits} {as : List α} {Q : α → Bool}
    (hx : bitDecode xs = some as) (hP : ∀ p a, bitDecode p = some a → P c p = Q a) :
    countFrames P c xs = List.replicate (as.countP Q) false := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some as at hx
  obtain ⟨ps, hp, hd⟩ := Option.bind_eq_some_iff.mp hx
  have hlen := blocks_length_le hp
  have hcount : ps.countP (P c) = as.countP Q := by
    have h := List.mapM_eq_some_iff_forall₂.mp hd
    clear hx hp hd hlen
    induction h with
    | nil => rfl
    | cons hpa _ ih => simp [List.countP_cons, hP _ _ hpa, ih]
  unfold countFrames
  dsimp only
  rw [blocks_decode_sound hp]
  rw [countStep_iterate _ _ _ _ _ (by
    rw [← blocks_decode_sound hp, length_bitEncode_bits]
    simp only [List.length_append, length_delimit, List.length_nil]
    omega)]
  rw [afterFrame_delimit, firstFrame_delimit]
  simp [hcount]

private def lengthEq (xs ys : Bits) : Bool :=
  all2 (fun _ _ _ => true) [] xs ys

private theorem polyLengthEq {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => lengthEq (f s) (g s) :=
  polyAll2 polyTrue (polyConst []) hf hg

private theorem zeroFrames (k : ℕ) :
    bitEncode (List.replicate k (0 : ℕ)) = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change [false] ++ bitEncode (List.replicate k (0 : ℕ)) = _
    rw [ih, List.replicate_succ]
    rfl

private theorem decode_zero_append {w : Bits} {l : List ℕ} (h : bitDecode w = some l) (k : ℕ) :
    bitDecode (List.replicate k false ++ w) = some (List.replicate k 0 ++ l) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
    change bitDecode (α := List ℕ) (delimit [] ++ (List.replicate k false ++ w)) = _
    rw [decode_list_delimit, ih]
    rfl

private theorem lengthEq_zero_append {w : Bits} {l : List ℕ} (h : bitDecode w = some l)
    (k j : ℕ) :
    lengthEq (List.replicate k false) (List.replicate j false ++ w) =
      decide (k = j + l.length) := by
  rw [← zeroFrames k]
  rw [lengthEq, all2_decode (bitDecode_bitEncode _) (decode_zero_append h j)
    (Q := fun _ _ => true) (fun _ _ _ _ _ _ => rfl)]
  simp

private theorem lengthEq_zero (k j : ℕ) :
    lengthEq (List.replicate k false) (List.replicate j false) = decide (k = j) := by
  simpa using lengthEq_zero_append (w := []) (l := []) rfl k j

private def arcEq (a b : Bits) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
    decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))

private theorem nat_decoded {b : Bits} {n : ℕ} (h : bitDecode b = some n) :
    decodeNat b = n := Option.some.inj h

private theorem arcEq_decode {a b : Bits} {u v : Arc}
    (ha : bitDecode a = some u) (hb : bitDecode b = some v) :
    arcEq a b = decide (u = v) := by
  obtain ⟨u₁, u₂⟩ := u
  obtain ⟨v₁, v₂⟩ := v
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
  simp [arcEq, nat_decoded ha₁, nat_decoded ha₂, nat_decoded hb₁, nat_decoded hb₂, Bool.decide_and]

private def arcIn (A a : Bits) : Bool := anyF arcEq a A

private theorem arcIn_decode {A a : Bits} {L : List Arc} {e : Arc}
    (hA : bitDecode A = some L) (ha : bitDecode a = some e) :
    arcIn A a = decide (e ∈ L) := by
  rw [arcIn, anyF_decode hA (fun _ _ hb => arcEq_decode ha hb)]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true]

private def onceRaw (A a : Bits) : Bool := lengthEq (countFrames arcEq a A) [false]

private theorem onceRaw_decode {A a : Bits} {L : List Arc} {e : Arc}
    (hA : bitDecode A = some L) (ha : bitDecode a = some e) :
    onceRaw A a = decide (L.count e = 1) := by
  rw [onceRaw, countFrames_decode hA (fun _ _ hb => arcEq_decode ha hb)]
  have hcount : L.countP (fun b => decide (e = b)) = L.count e := by
    rw [List.count_eq_countP]
    congr 1
    funext b
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq]
    exact ⟨Eq.symm, Eq.symm⟩
  rw [hcount]
  exact lengthEq_zero (L.count e) 1

private def twoMemberRaw (c e : Bits) : Bool :=
  arcEq (firstFrame c) e || arcEq (afterFrame c) e

private def twoSecondRaw (c b : Bits) : Bool :=
  !arcEq (firstFrame c) b && allF twoMemberRaw (delimit (firstFrame c) ++ b) (afterFrame c)

private def twoFirstRaw (A a : Bits) : Bool := anyF twoSecondRaw (delimit a ++ A) A

private def twoRaw (A : Bits) : Bool := anyF twoFirstRaw A A

private theorem twoRaw_decode {A : Bits} {L : List Arc} (hA : bitDecode A = some L) :
    twoRaw A = decide (L.toFinset.card = 2) := by
  have hm (a b e : Bits) (u v w : Arc) (ha : bitDecode a = some u)
      (hb : bitDecode b = some v) (he : bitDecode e = some w) :
      twoMemberRaw (delimit a ++ b) e = (decide (u = w) || decide (v = w)) := by
    simp only [twoMemberRaw, firstFrame_delimit, afterFrame_delimit, arcEq_decode ha he,
      arcEq_decode hb he]
  rw [twoRaw, anyF_decode hA (Q := fun u => L.any fun v =>
    !decide (u = v) && L.all fun w => decide (u = w) || decide (v = w))]
  · apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Finset.card_eq_two]
    constructor
    · rintro ⟨u, hu, v, hv, hne, hs⟩
      refine ⟨u, v, hne, Finset.ext fun w => ?_⟩
      simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hw => (hs w hw).imp Eq.symm Eq.symm, ?_⟩
      rintro (rfl | rfl) <;> assumption
    · rintro ⟨u, v, hne, hs⟩
      refine ⟨u, List.mem_toFinset.mp (by rw [hs]; simp), v,
        List.mem_toFinset.mp (by rw [hs]; simp), hne, fun w hw => ?_⟩
      have he : w ∈ ({u, v} : Finset Arc) := hs ▸ List.mem_toFinset.mpr hw
      exact (show w = u ∨ w = v by simpa using he).imp Eq.symm Eq.symm
  · intro a u ha
    rw [twoFirstRaw, anyF_decode hA]
    intro b v hb
    simp only [twoSecondRaw, firstFrame_delimit, afterFrame_delimit, arcEq_decode ha hb]
    rw [allF_decode hA (fun e w he => hm a b e u v w ha hb he)]

private def bundleWellFormedRaw (A b : Bits) : Bool :=
  decide (decodeNat (afterFrame b) = 1) && twoRaw (firstFrame b) &&
    allF arcIn A (firstFrame b)

private def coveredByRaw (a b : Bits) : Bool := arcIn (firstFrame b) a

private def arcWellFormedRaw (c a : Bits) : Bool :=
  decide (decodeNat (firstFrame a) < decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame a) < decodeNat (firstFrame c)) &&
    !decide (decodeNat (firstFrame a) = decodeNat (afterFrame a)) &&
    onceRaw (afterFrame c) a

private def coveredRaw (B a : Bits) : Bool := anyF coveredByRaw a B

private def wellFormedRaw (N A S T B R : Bits) : Bool :=
  allF arcWellFormedRaw (delimit N ++ A) A &&
    decide (decodeNat S < decodeNat N) && decide (decodeNat T < decodeNat N) &&
    allF bundleWellFormedRaw A B && allF coveredRaw B A && decide (0 < decodeNat R)

private def bundleCapacityRaw (F b : Bits) : Bool :=
  !frameLt (encodeNat 1) (countFrames arcIn (firstFrame b) F)

private def endpointEq (incoming : Bool) (v a : Bits) : Bool :=
  decide (decodeNat v = decodeNat (if incoming then afterFrame a else firstFrame a))

private def balancedRaw (c v : Bits) : Bool :=
  let F := afterFrame (afterFrame c)
  decide (decodeNat v = decodeNat (firstFrame c)) ||
    decide (decodeNat v = decodeNat (firstFrame (afterFrame c))) ||
    lengthEq (countFrames (endpointEq true) v F) (countFrames (endpointEq false) v F)

private def arcBalancedRaw (c a : Bits) : Bool :=
  balancedRaw c (firstFrame a) && balancedRaw c (afterFrame a)

private def feasibleRaw (A S T B R F K : Bits) : Bool :=
  allF arcIn A F && allF onceRaw F F && allF bundleCapacityRaw F B &&
    allF arcBalancedRaw (delimit S ++ (delimit T ++ F)) A &&
    lengthEq (countFrames (endpointEq true) T F) (countFrames (endpointEq false) T F ++ K) &&
    frameLt R (false :: K)

private def tailFrames (k : ℕ) (x : Bits) : Bits := afterFrame^[k] x

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  let N := firstFrame x
  let A := firstFrame (tailFrames 1 x)
  let S := firstFrame (tailFrames 2 x)
  let T := firstFrame (tailFrames 3 x)
  let B := firstFrame (tailFrames 4 x)
  let R := tailFrames 5 x
  (bitDecode (α := IntegralFlowBundlesInstance) x).isSome &&
    (bitDecode (α := Certificate) w).isSome &&
    wellFormedRaw N A S T B R && feasibleRaw A S T B R (firstFrame w) (afterFrame w)

private theorem polyArcEq : IsPolyTime fun s => arcEq (firstFrame s) (afterFrame s) :=
  polyAnd (polyNatEq (polyFirst polyFirstFrame) (polyFirst polyAfterFrame))
    (polyNatEq (polyAfter polyFirstFrame) (polyAfter polyAfterFrame))

private theorem polyArcIn {A a : Bits → Bits} (hA : IsPolyTime A) (ha : IsPolyTime a) :
    IsPolyTime fun s => arcIn (A s) (a s) := polyAnyF polyArcEq ha hA

private theorem polyOnce {A a : Bits → Bits} (hA : IsPolyTime A) (ha : IsPolyTime a) :
    IsPolyTime fun s => onceRaw (A s) (a s) :=
  polyLengthEq (polyCountFrames polyArcEq ha hA) (polyConst [false])

private theorem polyArcEqOf {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => arcEq (a s) (b s) := by
  simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
    (polyPack ha hb).comp polyArcEq

private theorem polyTwo {A : Bits → Bits} (hA : IsPolyTime A) :
    IsPolyTime fun s => twoRaw (A s) := by
  have hF := polyFirstFrame
  have hA' := polyAfterFrame
  have hMember : IsPolyTime fun s => twoMemberRaw (firstFrame s) (afterFrame s) :=
    polyOr (polyArcEqOf (polyFirst hF) hA') (polyArcEqOf (polyAfter hF) hA')
  have hSecond : IsPolyTime fun s => twoSecondRaw (firstFrame s) (afterFrame s) :=
    polyAnd (polyNotB (polyArcEqOf (polyFirst hF) hA'))
      (polyAllF hMember (polyPack (polyFirst hF) hA') (polyAfter hF))
  have hFirst : IsPolyTime fun s => twoFirstRaw (firstFrame s) (afterFrame s) :=
    polyAnyF (P := twoSecondRaw) hSecond (polyPack hA' hF) hF
  exact polyAnyF (P := twoFirstRaw) hFirst hA hA

private theorem polyWellFormed {N A S T B R : Bits → Bits}
    (hN : IsPolyTime N) (hA : IsPolyTime A) (hS : IsPolyTime S) (hT : IsPolyTime T)
    (hB : IsPolyTime B) (hR : IsPolyTime R) :
    IsPolyTime fun s => wellFormedRaw (N s) (A s) (S s) (T s) (B s) (R s) := by
  have hF := polyFirstFrame
  have hD := polyAfterFrame
  have hArc : IsPolyTime fun s => arcWellFormedRaw (firstFrame s) (afterFrame s) :=
    polyAnd (polyAnd (polyAnd
      (polyNatLt (polyFirst hD) (polyFirst hF))
      (polyNatLt (polyAfter hD) (polyFirst hF)))
      (polyNotB (polyNatEq (polyFirst hD) (polyAfter hD))))
      (polyOnce (polyAfter hF) hD)
  have hBundle : IsPolyTime fun s => bundleWellFormedRaw (firstFrame s) (afterFrame s) :=
    polyAnd (polyAnd (polyNatEq (polyAfter hD) (polyConst (encodeNat 1)))
      (polyTwo (polyFirst hD))) (polyAllF (P := arcIn) (polyArcIn hF hD) hF (polyFirst hD))
  have hCover : IsPolyTime fun s => coveredRaw (firstFrame s) (afterFrame s) :=
    polyAnyF (P := coveredByRaw) (polyArcIn (polyFirst hD) hF) hD hF
  exact polyAnd (polyAnd (polyAnd (polyAnd (polyAnd
    (polyAllF hArc (polyPack hN hA) hA) (polyNatLt hS hN)) (polyNatLt hT hN))
    (polyAllF hBundle hA hB)) (polyAllF hCover hB hA)) (polyNatLt (polyConst []) hR)

private theorem polyEndpoint (incoming : Bool) :
    IsPolyTime fun s => endpointEq incoming (firstFrame s) (afterFrame s) := by
  cases incoming
  · exact polyNatEq polyFirstFrame (polyFirst polyAfterFrame)
  · exact polyNatEq polyFirstFrame (polyAfter polyAfterFrame)

private theorem polyBalanced {c v : Bits → Bits} (hc : IsPolyTime c) (hv : IsPolyTime v) :
    IsPolyTime fun s => balancedRaw (c s) (v s) :=
  polyOr (polyOr (polyNatEq hv (polyFirst hc)) (polyNatEq hv (polyFirst (polyAfter hc))))
    (polyLengthEq (polyCountFrames (polyEndpoint true) hv (polyAfter (polyAfter hc)))
      (polyCountFrames (polyEndpoint false) hv (polyAfter (polyAfter hc))))

private theorem polyFeasible {A S T B R F K : Bits → Bits}
    (hA : IsPolyTime A) (hS : IsPolyTime S) (hT : IsPolyTime T) (hB : IsPolyTime B)
    (hR : IsPolyTime R) (hF : IsPolyTime F) (hK : IsPolyTime K) :
    IsPolyTime fun s => feasibleRaw (A s) (S s) (T s) (B s) (R s) (F s) (K s) := by
  have hFirst := polyFirstFrame
  have hAfter := polyAfterFrame
  have hCapacity : IsPolyTime fun s => bundleCapacityRaw (firstFrame s) (afterFrame s) :=
    polyNotB (polyFrameLt (polyConst (encodeNat 1))
      (polyCountFrames (polyArcIn hFirst hAfter) (polyFirst hAfter) hFirst))
  have hBalanced : IsPolyTime fun s => arcBalancedRaw (firstFrame s) (afterFrame s) :=
    polyAnd (polyBalanced hFirst (polyFirst hAfter)) (polyBalanced hFirst (polyAfter hAfter))
  exact polyAnd (polyAnd (polyAnd (polyAnd (polyAnd
    (polyAllF (polyArcIn hFirst hAfter) hA hF) (polyAllF (polyOnce hFirst hAfter) hF hF))
    (polyAllF hCapacity hF hB)) (polyAllF hBalanced (polyPack hS (polyPack hT hF)) hA))
    (polyLengthEq (polyCountFrames (polyEndpoint true) hT hF)
      (polyAppend (polyCountFrames (polyEndpoint false) hT hF) hK)))
    (polyFrameLt hR (polyAppend (polyConst [false]) hK))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX : IsPolyTime fun s => unframeBits (firstFrame s) := polyFirstFrame.comp hu
  have hW : IsPolyTime fun s => unframeBits (afterFrame s) := polyAfterFrame.comp hu
  have h₁ := polyAfter hX
  have h₂ := polyAfter h₁
  have h₃ := polyAfter h₂
  have h₄ := polyAfter h₃
  have hR := polyAfter h₄
  have hArc : PolyDecodable Arc := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hInst : PolyDecodable IntegralFlowBundlesInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hArc)
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod (polyDecodable_list
          (polyDecodable_prod (polyDecodable_list hArc) polyDecodable_nat)) polyDecodable_nat))))
  have hCert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list hArc) (polyDecodable_list polyDecodable_nat)
  have h := polyAnd (polyAnd (polyAnd (hInst _ hX) (hCert _ hW))
    (polyWellFormed (polyFirst hX) (polyFirst h₁) (polyFirst h₂) (polyFirst h₃) (polyFirst h₄) hR))
    (polyFeasible (polyFirst h₁) (polyFirst h₂) (polyFirst h₃) (polyFirst h₄) hR
      (polyFirst hW) (polyAfter hW))
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

private theorem nodup_iff_once (A : List Arc) :
    A.Nodup ↔ ∀ a ∈ A, A.count a = 1 :=
  List.nodup_iff_count_of_mem

private theorem wellFormedRaw_correct {N A S T B R : Bits} {n s t r : ℕ}
    {arcs : List Arc} {bundles : List (List Arc × ℕ)}
    (hn : bitDecode N = some n) (ha : bitDecode A = some arcs) (hs : bitDecode S = some s)
    (ht : bitDecode T = some t) (hb : bitDecode B = some bundles) (hr : bitDecode R = some r) :
    wellFormedRaw N A S T B R = true ↔ WellFormed (n, arcs, s, t, bundles, r) := by
  have hArc (p : Bits) (a : Arc) (hp : bitDecode p = some a) :
      arcWellFormedRaw (delimit N ++ A) p =
        (decide (a.1 < n) && decide (a.2 < n) && !decide (a.1 = a.2) &&
          decide (arcs.count a = 1)) := by
    obtain ⟨a₁, a₂⟩ := a
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
    simp only [arcWellFormedRaw, firstFrame_delimit, afterFrame_delimit, nat_decoded hn,
      nat_decoded h₁, nat_decoded h₂, onceRaw_decode ha hp]
  have hBundle (p : Bits) (b : List Arc × ℕ) (hp : bitDecode p = some b) :
      bundleWellFormedRaw A p =
        (decide (b.2 = 1) && decide (b.1.toFinset.card = 2) &&
          b.1.all fun a => decide (a ∈ arcs)) := by
    obtain ⟨l, c⟩ := b
    obtain ⟨hl, hc⟩ := decode_pair_fields hp
    simp only [bundleWellFormedRaw, nat_decoded hc, twoRaw_decode hl]
    rw [allF_decode hl fun e a he => arcIn_decode ha he]
  have hCover (p : Bits) (a : Arc) (hp : bitDecode p = some a) :
      coveredRaw B p = bundles.any fun b => decide (a ∈ b.1) := by
    rw [coveredRaw, anyF_decode hb]
    intro b pair hpair
    obtain ⟨l, c⟩ := pair
    exact arcIn_decode (decode_pair_fields hpair).1 hp
  simp only [wellFormedRaw, allF_decode ha hArc, allF_decode hb hBundle, allF_decode ha hCover,
    nat_decoded hn, nat_decoded hs, nat_decoded ht, nat_decoded hr, Bool.and_eq_true,
    Bool.not_eq_true', List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    decide_eq_false_iff_not, WellFormed, IntegralFlowBundles.WellFormed, nodup_iff_once]
  constructor
  · rintro ⟨⟨⟨⟨⟨hA, hS⟩, hT⟩, hB⟩, hC⟩, hR⟩
    refine ⟨⟨⟨fun a ha' => (hA a ha').2, ?_⟩, hS, hT, ?_, hC, hR⟩,
      fun b hb' => (hB b hb').1⟩
    · intro a ha'
      obtain ⟨⟨⟨h₁, h₂⟩, hne⟩, -⟩ := hA a ha'
      exact ⟨h₁, h₂, hne⟩
    · intro b hb'
      obtain ⟨⟨hc, -⟩, hm⟩ := hB b hb'
      exact ⟨hm, hc ▸ (by decide : 0 < (1 : ℕ))⟩
  · rintro ⟨⟨⟨hnodup, hA⟩, hS, hT, hB, hC, hR⟩, hunit⟩
    refine ⟨⟨⟨⟨⟨?_, hS⟩, hT⟩, fun b hb' => ⟨hunit b hb', (hB b hb').1⟩⟩, hC⟩, hR⟩
    intro a ha'
    obtain ⟨h₁, h₂, hne⟩ := hA a ha'
    exact ⟨⟨⟨h₁, h₂⟩, hne⟩, hnodup a ha'⟩

private def inCount (F : List Arc) (v : ℕ) : ℕ := F.countP fun a => decide (v = a.2)

private def outCount (F : List Arc) (v : ℕ) : ℕ := F.countP fun a => decide (v = a.1)

private def bundleCount (F I : List Arc) : ℕ := F.countP fun a => decide (a ∈ I)

private abbrev Balanced (F : List Arc) (s t v : ℕ) : Prop :=
  v = s ∨ v = t ∨ inCount F v = outCount F v

private def SparseFlow (i : IntegralFlowBundlesInstance) (F : List Arc) (k : ℕ) : Prop :=
  F ⊆ i.2.1 ∧ F.Nodup ∧ (∀ b ∈ i.2.2.2.2.1, bundleCount F b.1 ≤ 1) ∧
    (∀ a ∈ i.2.1, Balanced F i.2.2.1 i.2.2.2.1 a.1 ∧
      Balanced F i.2.2.1 i.2.2.2.1 a.2) ∧
    inCount F i.2.2.2.1 = outCount F i.2.2.2.1 + k ∧ i.2.2.2.2.2 ≤ k

private theorem inCount_decode {F v : Bits} {arcs : List Arc} {n : ℕ}
    (hF : bitDecode F = some arcs) (hv : bitDecode v = some n) :
    countFrames (endpointEq true) v F = List.replicate (inCount arcs n) false := by
  apply countFrames_decode hF
  intro p a hp
  obtain ⟨u, w⟩ := a
  simp [endpointEq, nat_decoded hv, nat_decoded (decode_pair_fields hp).2]

private theorem outCount_decode {F v : Bits} {arcs : List Arc} {n : ℕ}
    (hF : bitDecode F = some arcs) (hv : bitDecode v = some n) :
    countFrames (endpointEq false) v F = List.replicate (outCount arcs n) false := by
  apply countFrames_decode hF
  intro p a hp
  obtain ⟨u, w⟩ := a
  simp [endpointEq, nat_decoded hv, nat_decoded (decode_pair_fields hp).1]

private theorem feasibleRaw_correct {A S T B R F K : Bits} {n s t r : ℕ}
    {arcs flow : List Arc} {bundles : List (List Arc × ℕ)} {net : List ℕ}
    (ha : bitDecode A = some arcs) (hs : bitDecode S = some s)
    (ht : bitDecode T = some t) (hb : bitDecode B = some bundles)
    (hr : bitDecode R = some r) (hf : bitDecode F = some flow) (hk : bitDecode K = some net) :
    feasibleRaw A S T B R F K = true ↔ SparseFlow (n, arcs, s, t, bundles, r) flow net.length := by
  have hCapacity (p : Bits) (b : List Arc × ℕ) (hp : bitDecode p = some b) :
      bundleCapacityRaw F p = decide (bundleCount flow b.1 ≤ 1) := by
    obtain ⟨l, c⟩ := b
    obtain ⟨hl, -⟩ := decode_pair_fields hp
    rw [bundleCapacityRaw, countFrames_decode hf (fun _ _ he => arcIn_decode hl he),
      ← zeroFrames, frameLt_decode (bitDecode_bitEncode _), decode_encodeNat]
    apply Bool.eq_iff_iff.mpr
    simp only [List.length_replicate, Bool.not_eq_true', decide_eq_false_iff_not,
      bundleCount, not_lt]
    exact ⟨fun h => decide_eq_true h, of_decide_eq_true⟩
  have hBalance (p : Bits) (v : ℕ) (hp : bitDecode p = some v) :
      balancedRaw (delimit S ++ (delimit T ++ F)) p = decide (Balanced flow s t v) := by
    simp only [balancedRaw, firstFrame_delimit, afterFrame_delimit, nat_decoded hp,
      nat_decoded hs, nat_decoded ht, inCount_decode hf hp, outCount_decode hf hp,
      lengthEq_zero]
    exact Bool.or_assoc _ _ _
  have hArc (p : Bits) (a : Arc) (hp : bitDecode p = some a) :
      arcBalancedRaw (delimit S ++ (delimit T ++ F)) p =
        (decide (Balanced flow s t a.1) && decide (Balanced flow s t a.2)) := by
    obtain ⟨u, v⟩ := a
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
    exact congrArg₂ (· && ·) (hBalance _ _ h₁) (hBalance _ _ h₂)
  have hReq : frameLt R (false :: K) = decide (r ≤ net.length) := by
    change frameLt R (List.replicate 1 false ++ K) = _
    rw [frameLt_decode (decode_zero_append hk 1), nat_decoded hr]
    simp
  simp only [feasibleRaw, allF_decode hf (fun _ _ he => arcIn_decode ha he),
    allF_decode hf (fun _ _ he => onceRaw_decode hf he), allF_decode hb hCapacity,
    allF_decode ha hArc, inCount_decode hf ht, outCount_decode hf ht, lengthEq_zero_append hk,
    hReq, SparseFlow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    nodup_iff_once]
  tauto

private theorem verify_correct {x w : Bits} {i : IntegralFlowBundlesInstance} {c : Certificate}
    (hi : bitDecode x = some i) (hc : bitDecode w = some c) :
    verify (x, w) = true ↔ WellFormed i ∧ SparseFlow i c.1 c.2.length := by
  obtain ⟨n, A, s, t, B, r⟩ := i
  obtain ⟨F, K⟩ := c
  obtain ⟨hn, hi₁⟩ := decode_pair_fields hi
  obtain ⟨ha, hi₂⟩ := decode_pair_fields hi₁
  obtain ⟨hs, hi₃⟩ := decode_pair_fields hi₂
  obtain ⟨ht, hi₄⟩ := decode_pair_fields hi₃
  obtain ⟨hb, hr⟩ := decode_pair_fields hi₄
  obtain ⟨hf, hk⟩ := decode_pair_fields hc
  simp only [verify, hi, hc, Option.isSome_some, Bool.true_and, Bool.and_eq_true]
  exact and_congr (wellFormedRaw_correct hn ha hs ht hb hr)
    (feasibleRaw_correct ha hs ht hb hr hf hk)

private def indicator {n : ℕ} (F : List Arc) (u v : Fin n) : ℕ :=
  if (u.val, v.val) ∈ F then 1 else 0

private theorem sum_eq_count {α : Type} [Fintype α] (e : α ↪ Arc)
    {F : List Arc} (hF : F.Nodup) (P : Arc → Bool)
    (hP : ∀ a ∈ F, P a = true → ∃ u, e u = a) :
    (∑ u, if e u ∈ F ∧ P (e u) = true then 1 else 0 : ℕ) = F.countP P := by
  classical
  rw [← Finset.sum_filter, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hF.filter P)]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  refine Finset.card_bij (fun u _ => e u) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · intro u hu
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter]
      using hu
  · intro a ha
    have hm := List.mem_filter.mp (List.mem_toFinset.mp ha)
    obtain ⟨u, rfl⟩ := hP a hm.1 hm.2
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩

private theorem inCount_eq_sum {n : ℕ} {F : List Arc} (hF : F.Nodup)
    (hrange : ∀ a ∈ F, a.1 < n ∧ a.2 < n) (v : Fin n) :
    (∑ u, indicator F u v) = inCount F v.val := by
  let e : Fin n ↪ Arc := ⟨fun u => (u.val, v.val), fun _ _ h => Fin.ext (congrArg Prod.fst h)⟩
  refine Eq.trans ?_ (sum_eq_count e hF _ ?_)
  · apply Finset.sum_congr rfl
    intro u _
    change (if (u.val, v.val) ∈ F then (1 : ℕ) else 0) =
      (if (u.val, v.val) ∈ F ∧ decide (v.val = v.val) = true then 1 else 0)
    simp
  · rintro ⟨u, w⟩ ha he
    have hv : v.val = w := of_decide_eq_true he
    exact ⟨⟨u, (hrange _ ha).1⟩, Prod.ext rfl hv⟩

private theorem outCount_eq_sum {n : ℕ} {F : List Arc} (hF : F.Nodup)
    (hrange : ∀ a ∈ F, a.1 < n ∧ a.2 < n) (v : Fin n) :
    (∑ u, indicator F v u) = outCount F v.val := by
  let e : Fin n ↪ Arc := ⟨fun u => (v.val, u.val), fun _ _ h => Fin.ext (congrArg Prod.snd h)⟩
  refine Eq.trans ?_ (sum_eq_count e hF _ ?_)
  · apply Finset.sum_congr rfl
    intro u _
    change (if (v.val, u.val) ∈ F then (1 : ℕ) else 0) =
      (if (v.val, u.val) ∈ F ∧ decide (v.val = v.val) = true then 1 else 0)
    simp
  · rintro ⟨u, w⟩ ha he
    have hv : v.val = u := of_decide_eq_true he
    exact ⟨⟨w, (hrange _ ha).2⟩, Prod.ext hv rfl⟩

private theorem bundleCount_eq_sum {n : ℕ} {F : List Arc} (hF : F.Nodup)
    (hrange : ∀ a ∈ F, a.1 < n ∧ a.2 < n) (I : List Arc) :
    bundleFlow I (indicator (n := n) F) = bundleCount F I := by
  let e : Fin n × Fin n ↪ Arc :=
    ⟨fun a => (a.1.val, a.2.val), fun _ _ h =>
      Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))⟩
  unfold bundleFlow bundleCount
  rw [Finset.sum_filter]
  refine Eq.trans ?_ (sum_eq_count e hF (fun a => decide (a ∈ I)) ?_)
  · apply Finset.sum_congr rfl
    intro a _
    change (if e a ∈ I then (if e a ∈ F then 1 else 0) else 0) = _
    by_cases hi : e a ∈ I <;> simp [hi]
  · rintro ⟨u, v⟩ ha -
    obtain ⟨hu, hv⟩ := hrange (u, v) ha
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩

private theorem sparse_sound {i : IntegralFlowBundlesInstance} {F : List Arc} {k : ℕ}
    (hw : WellFormed i) (h : SparseFlow i F k) : IntegralFlowBundlesFeasible i := by
  obtain ⟨hsub, hnodup, hcap, hbal, hnet, hreq⟩ := h
  have hrange a (ha : a ∈ F) : a.1 < i.1 ∧ a.2 < i.1 :=
    ⟨(hw.1.1.2 a (hsub ha)).1, (hw.1.1.2 a (hsub ha)).2.1⟩
  let hs := hw.1.2.1
  let ht := hw.1.2.2.1
  refine ⟨hs, ht, indicator F, ?_, ?_, ?_, ?_⟩
  · intro u v hnot
    exact ite_eq_right (fun hmem => hnot (hsub hmem))
  · intro b hb
    rw [(hw.2 b hb).1, bundleCount_eq_sum hnodup hrange]
    exact hcap b hb
  · intro v hvs hvt
    rw [inCount_eq_sum hnodup hrange, outCount_eq_sum hnodup hrange]
    have hv₁ : v.val ≠ i.2.2.1 := fun h => hvs (Fin.ext h)
    have hv₂ : v.val ≠ i.2.2.2.1 := fun h => hvt (Fin.ext h)
    have fromBalance : Balanced F i.2.2.1 i.2.2.2.1 v.val →
        inCount F v.val = outCount F v.val := by
      rintro (he | he | he)
      · exact (hv₁ he).elim
      · exact (hv₂ he).elim
      · exact he
    by_cases hEnd : ∃ a ∈ i.2.1, v.val = a.1 ∨ v.val = a.2
    · obtain ⟨a, ha, he | he⟩ := hEnd
      · exact fromBalance (he ▸ (hbal a ha).1)
      · exact fromBalance (he ▸ (hbal a ha).2)
    · have hn₁ : inCount F v.val = 0 :=
        List.countP_eq_zero.mpr fun a ha he => hEnd ⟨a, hsub ha, Or.inr (of_decide_eq_true he)⟩
      have hn₂ : outCount F v.val = 0 :=
        List.countP_eq_zero.mpr fun a ha he => hEnd ⟨a, hsub ha, Or.inl (of_decide_eq_true he)⟩
      rw [hn₁, hn₂]
  · rw [← Nat.cast_sum, ← Nat.cast_sum, inCount_eq_sum hnodup hrange,
      outCount_eq_sum hnodup hrange]
    change (i.2.2.2.2.2 : ℤ) ≤ (inCount F i.2.2.2.1 : ℤ) - (outCount F i.2.2.2.1 : ℤ)
    omega

private theorem sparse_complete {i : IntegralFlowBundlesInstance}
    (hw : WellFormed i) (h : IntegralFlowBundlesFeasible i) :
    ∃ F k, SparseFlow i F k ∧ F.length ≤ i.2.1.length ∧ k ≤ F.length := by
  classical
  obtain ⟨hs, ht, f, hf, hcap, hbal, hnet⟩ := h
  have hbinary (u v : Fin i.1) : f u v ≤ 1 := by
    by_cases ha : (u.val, v.val) ∈ i.2.1
    · obtain ⟨b, hb, hab⟩ := hw.1.2.2.2.2.1 _ ha
      have he : (u, v) ∈ Finset.univ.filter
          (fun e : Fin i.1 × Fin i.1 => (e.1.val, e.2.val) ∈ b.1) := by simp [hab]
      have hl : f u v ≤ bundleFlow b.1 f :=
        Finset.single_le_sum (f := fun e : Fin i.1 × Fin i.1 => f e.1 e.2)
          (fun _ _ => Nat.zero_le _) he
      exact hl.trans ((hcap b hb).trans_eq (hw.2 b hb).1)
    · simp [hf u v ha]
  let P (a : Arc) : Bool :=
    if h : a.1 < i.1 ∧ a.2 < i.1 then
      decide (f ⟨a.1, h.1⟩ ⟨a.2, h.2⟩ = 1)
    else false
  let F := i.2.1.filter P
  have hsub : F ⊆ i.2.1 := by
    intro a ha
    exact (List.mem_filter.mp ha).1
  have hnodup : F.Nodup := hw.1.1.1.filter P
  have hrange a (ha : a ∈ F) : a.1 < i.1 ∧ a.2 < i.1 :=
    ⟨(hw.1.1.2 a (hsub ha)).1, (hw.1.1.2 a (hsub ha)).2.1⟩
  have heq : f = indicator F := by
    funext u v
    have hu : u.val < i.1 ∧ v.val < i.1 := ⟨u.isLt, v.isLt⟩
    have hb := hbinary u v
    by_cases ha : (u.val, v.val) ∈ i.2.1
    · have hmem : (u.val, v.val) ∈ F ↔ f u v = 1 := by
        simp only [F, List.mem_filter, ha, true_and, P, dite_eq_left hu, decide_eq_true_eq]
      rw [indicator]
      by_cases h₁ : f u v = 1
      · rw [ite_eq_left (hmem.mpr h₁), h₁]
      · rw [ite_eq_right (fun h => h₁ (hmem.mp h))]
        omega
    · simp [indicator, F, ha, hf u v ha]
  rw [heq] at hcap hbal hnet
  have hbal' (v : Fin i.1) : Balanced F i.2.2.1 i.2.2.2.1 v.val := by
    by_cases hv₁ : v.val = i.2.2.1
    · exact Or.inl hv₁
    by_cases hv₂ : v.val = i.2.2.2.1
    · exact Or.inr (Or.inl hv₂)
    · exact Or.inr (Or.inr (by
        rw [← inCount_eq_sum hnodup hrange v, ← outCount_eq_sum hnodup hrange v]
        exact hbal v (fun h => hv₁ (congrArg Fin.val h)) (fun h => hv₂ (congrArg Fin.val h))))
  rw [← Nat.cast_sum, ← Nat.cast_sum, inCount_eq_sum hnodup hrange,
    outCount_eq_sum hnodup hrange] at hnet
  let k := inCount F i.2.2.2.1 - outCount F i.2.2.2.1
  have hnet' : (i.2.2.2.2.2 : ℤ) ≤ (inCount F i.2.2.2.1 : ℤ) - (outCount F i.2.2.2.1 : ℤ) :=
    hnet
  have hcount : inCount F i.2.2.2.1 ≤ F.length := List.countP_le_length
  refine ⟨F, k, ⟨hsub, hnodup, ?_, ?_, ?_, ?_⟩, List.length_filter_le _ _, ?_⟩
  · intro b hb
    rw [← bundleCount_eq_sum hnodup hrange, ← (hw.2 b hb).1]
    exact hcap b hb
  · intro a ha
    have hr := hw.1.1.2 a ha
    exact ⟨hbal' ⟨a.1, hr.1⟩, hbal' ⟨a.2, hr.2.1⟩⟩
  · dsimp [k]
    omega
  · dsimp [k]
    omega
  · dsimp [k]
    omega

private theorem length_arcList (F : List Arc) (m : ℕ)
    (hm : ∀ a ∈ F, a.1.size ≤ m ∧ a.2.size ≤ m) :
    (bitEncode F).length ≤ F.length * (6 * m + 3) := by
  induction F with
  | nil =>
    change 0 ≤ 0 * (6 * m + 3)
    exact Nat.zero_le _
  | cons a F ih =>
    have ha := hm a (by simp)
    have hF := ih (fun b hb => hm b (by simp [hb]))
    change (delimit (bitEncode a) ++ bitEncode F).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul]
    omega

private theorem certificate_length {x : Bits} {i : IntegralFlowBundlesInstance} {F : List Arc}
    {k : ℕ} (hi : bitDecode x = some i) (hw : WellFormed i)
    (hs : SparseFlow i F k) (hF : F.length ≤ i.2.1.length) (hk : k ≤ F.length) :
    (bitEncode (F, List.replicate k (0 : ℕ))).length ≤ 20 * (x.length + 1) ^ 2 := by
  obtain ⟨n, A, s, t, B, r⟩ := i
  obtain ⟨hn, htail⟩ := decode_pair_fields hi
  have ha : A.length ≤ x.length :=
    (decoded_fst_list_length_le htail).trans (length_afterFrame_le x)
  have hn' : n.size ≤ x.length + 1 := by
    have hb := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, nat_decoded hn,
      BinaryNatEncoding.length_encodeNat] at hb
    have := length_frames x
    omega
  have he (a : Arc) (ha' : a ∈ F) : a.1.size ≤ x.length + 1 ∧ a.2.size ≤ x.length + 1 := by
    have h := hw.1.1.2 a (hs.1 ha')
    exact ⟨(Nat.size_le_size h.1.le).trans hn', (Nat.size_le_size h.2.1.le).trans hn'⟩
  have hb := (length_arcList F (x.length + 1) he).trans
    (Nat.mul_le_mul_right (6 * (x.length + 1) + 3) (hF.trans ha))
  change (delimit (bitEncode F) ++ bitEncode (List.replicate k (0 : ℕ))).length ≤ _
  rw [List.length_append, length_delimit, zeroFrames, List.length_replicate]
  have hk' := hk.trans (hF.trans ha)
  nlinarith

end Helpers

/-- **INTEGRAL FLOW WITH BUNDLES with unit capacities and two-arc bundles belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem integralFlowBundlesUnitCapacities_mem_NP :
    integralFlowBundlesUnitCapacitiesDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hi : bitDecode (α := IntegralFlowBundlesInstance) x with
  | none => simp [integralFlowBundlesUnitCapacitiesDec, verify, hi]
  | some i =>
    simp only [integralFlowBundlesUnitCapacitiesDec, hi, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨F, k, hs, hF, hk⟩ := sparse_complete hw hf
      refine ⟨bitEncode (F, List.replicate k (0 : ℕ)), ?_, ?_⟩
      · simpa using certificate_length hi hw hs hF hk
      · exact (verify_correct hi (bitDecode_bitEncode _)).mpr
          ⟨hw, by simpa using hs⟩
    · rintro ⟨w, -, h⟩
      cases hc : bitDecode (α := Certificate) w with
      | none => simp [verify, hc] at h
      | some c =>
        obtain ⟨hw, hs⟩ := (verify_correct hi hc).mp h
        exact ⟨hw, sparse_sound hw hs⟩

end MetaMathlibExt.Complexity.NPComplete.IntegralFlowBundlesUnitCapacities
